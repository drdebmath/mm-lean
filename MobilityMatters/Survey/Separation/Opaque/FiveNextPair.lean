module

public import MobilityMatters.Survey.Separation.Opaque.FiveInside
public import MobilityMatters.Survey.Separation.Opaque.FourRise

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: the next pair of ends comes after one end went inside

Hub task #7228 (continues #7215, items 1 to 4 of its list), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm
as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings and the ends that go inside belong to Lemma 3, pp. 18-19).
**(1) and (2) are proved.  (3), a bound on `N`, is proved only for schedules with short epochs; for a general fair schedule it is OPEN.  (4) is proved in part.**
No survey row is booked.  `Leaves5` stays OPEN.  `Widenings5` is FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not
results.  `Pair o p e f` says: `e`, `f` are the two ends, level, and all other robots are strictly lower; `e` is the end of the side `o`.  `N` is
`fiveInsideMoves c r v`, the number of rounds from `r` to `v - 1` in which a robot that is no end moves.

| source | Lean name | status |
|---|---|---|
| while `f` is alone on top, no end goes inside | `fiveNextPair_out`, `fiveNextPair_quiet` | PROVED, hypotheses: `Chooser χ`, `Run`, not all in one column, `f` is an end and alone on the highest level |
| and the ends are not level | `fiveNextPair_uneven` | PROVED, hypotheses: `f` is an end and alone on the highest level |
| `f` is alone on top for at most `2 n + 1` epochs | `fiveNextPair_epochs` | PROVED, hypotheses: those of `fiveNextPair_quiet` in all these rounds |
| what holds when the next pair is there | `FiveNextPairAt` | DEFINED |
| `FiveInside.fiveInside_next` without its hypothesis on the rounds after `r` (item 3 of the list of #7215) | `fiveNextPair_next` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` at `r`, `e` goes inside in round `r`, `f` does not, `FiveBillsState` at `r` with `B ≥ 0`, `δ ≥ 1 / 2` |
| **(2): the next pair comes within `2 n + 2` epochs** | `fiveNextPair_comes` | PROVED, the same hypotheses |
| (3): `N ≤ (2 n + 2) L + 1` | `fiveNextPair_short` | PROVED, the same hypotheses and one on the schedule: after `r` every robot is active in every `L` consecutive rounds |
| (3) for every fair schedule | no name | OPEN: neither proved nor refuted |
| an end that goes inside sees a lower robot that is further out than its new place | `fiveNextPair_heirs` | PROVED, hypotheses: distinct robots, signs `1` or `-1`, not all in one column, the end goes inwards |
| (4): both ends go inside in one round | `fiveNextPair_both` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair`, both ends go inwards: all robots are below the old level, and an end whose heir did not move is no end any more |
| (4): who the ends are if the heirs move, and when the next pair comes | no name | OPEN |
| when the left end goes inside | `fiveNextPair_goes` | PROVED for every choice, hypotheses: those in its statement |
| **(1): an example run for the hypotheses of `fiveNextPair_comes`** | `fiveNextPair_run` | PROVED, hypothesis: `Chooser χ` |
| **an example run in which both ends go inside in one round** | `fiveNextPair_run_both` | PROVED, hypothesis: `Chooser χ` |
| how often an end goes inside | `FiveWidenings.Leaves5` | OPEN, not used |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as an all-choices statement for every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| the other open statements | `Wides5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## (2)

After `e` went inside in round `r`, `f` is alone on the highest level.  An end goes inside only if nobody is above it.  The end of the side `o` has `f` above it, so it
climbs whenever it is active (`FiveLifts.Round.climb`); and `f` would need a robot on its own level.  So **no end goes inside before the next pair**, and the hypothesis of
`fiveInside_next` that none does is not needed.  Also the ends are not level in this time.  By `FiveWidenings.epochs_before_level` there are at most
`2 n + 1` epochs before level ends, plus a cost for the ends that go inside, and this cost is `0` here.  The bound counts from round `r + 1`.

## (3)

With `L` as in the table (`L = 1` in FSYNC) `N` is at most the number of rounds, and so the state of the next pair depends only on the old one, on `n` and on `L`.
In general one epoch can have any number of rounds, and the other robots may move in many of them while the end of the side `o` sleeps.  No bound on this, and no run
against one, is given here.

## (4)

The robot on the heir place (`Leaves3`) is further out than every place to which an end goes (`fiveNextPair_deep`).  So if the two heirs do not move in this round, neither `e`
nor `f` is an end afterwards.  In `fiveNextPair_run_both` the two heirs are the next pair at once, on a lower level, and *less than half* as far apart as the first pair.  So
**the factor `3 / 2` of (2) fails when both ends go inside in one round.**

## The example runs

* `fiveNextPair_run`: the five robots of `FourRise.heir5`, two colours.  Robot `4` is outside the disc and hidden from the left end `0`.  In round `0` only robot `0` is active and goes inside; later all
  are active.  The next pair is there by round `13`, at least `3` apart instead of `2`.
* `fiveNextPair_run_both`: four robots, two colours, a robot on each heir place; in round `0` the two ends are active.

## What is left, as a flat list

1. A bound on `N` for every fair schedule, or a family of runs against it.
2. Both ends go inside in one round: the ends if an heir moves in the same round, how the state changes, and when the next pair comes.
3. `Leaves5`: how often an end goes inside, over all pairs.  The factor `3 / 2` alone bounds nothing, and by (4) it does not always hold.
4. A start with more than two robots on the highest level, where `Pair` fails.
5. The landings outside.  (`Widenings5` itself is FALSE for every `k`, `SixGoalEndsThree.sixGoalEndsThree_widenings`, hub task #7859; there is no way from rounds to its epochs to find.)

No search was run for this task.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveNextPair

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
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (keepsDistinct_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveInside

noncomputable section

open Classical

/-! ## (2) The next pair comes -/

section Next

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)}
  {c : ℕ → Config n} {k r T N : ℕ}

/-- **While `f` is alone on top no end of the side `o` goes inside**, for every choice: it has somebody above it, so it climbs or sleeps. -/
theorem fiveNextPair_out (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c k)) (ho : o = 1 ∨ o = -1) (hf : Outer (-o) (c k) f)
    (low : ∀ j, j ≠ f → c k j 1 < c k f 1) (he : Outer o (c k) e) : o * c k e 0 ≤ o * c (k + 1) e 0 := by
  have ne : e ≠ f := fun h => by
    rw [h] at he; exact lt_irrefl _ (outer_opp hb ho he hf)
  have R := run_rounds hχ hr k
  by_cases hσ : e ∈ σ k
  · exact (R.climb o e ho hb he hσ ⟨f, low e ne⟩).1.le
  · rw [R.idle e hσ]

/-- While `f` is alone on top no end goes inside. -/
theorem fiveNextPair_quiet (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c k)) (ho : o = 1 ∨ o = -1) (hf : Outer (-o) (c k) f)
    (low : ∀ j, j ≠ f → c k j 1 < c k f 1) : ¬ Departure (c k) (c (k + 1)) := by
  rintro ⟨o', e', ho', he', h⟩
  have h3 : o' = o ∨ o' = -o := by rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> norm_num
  rcases h3 with rfl | rfl
  · exact absurd (fiveNextPair_out hχ hr hb ho hf low he') (not_le.2 h)
  · obtain rfl := outer_unique he' hf
    have top : ¬ Over (c k) e' := fun ⟨j, hj⟩ => by
      by_cases je : j = e'
      · rw [je] at hj; exact lt_irrefl _ hj
      · exact lt_asymm hj (low j je)
    rcases (run_rounds hχ hr k).top _ e' ho' hb he' top with h' | ⟨h', -⟩ | ⟨-, d, dne, -, hd, -⟩
    · rw [h'] at h; exact lt_irrefl _ h
    · exact lt_asymm h h'
    · exact absurd hd (low d dne).ne

/-- While `f` is alone on top the ends are not level. -/
theorem fiveNextPair_uneven (ho : o = 1 ∨ o = -1) (hf : Outer (-o) p f) (low : ∀ j, j ≠ f → p j 1 < p f 1) : ¬ Level p := by
  rintro ⟨a, b, ⟨h1, h2⟩, hl⟩
  have hab : a ≠ b := fun h => by rw [h] at h1; exact lt_irrefl _ h1
  by_cases fa : f = a
  · have := low b (by rw [fa]; exact hab.symm)
    rw [fa] at this; linarith
  by_cases fb : f = b
  · have := low a (by rw [fb]; exact hab)
    rw [fb] at this; linarith
  obtain ⟨h3, h4⟩ := h2 f fa fb
  have h5 := hf.le a
  have h6 := hf.le b
  rcases ho with rfl | rfl <;> linarith

/-- **`f` is alone on top for at most `2 n + 1` consecutive epochs**, for every choice. -/
theorem fiveNextPair_epochs (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (ho : o = 1 ∨ o = -1)
    (h : ∀ k, r < k → k ≤ T → Outer (-o) (c k) f ∧ ∀ j, j ≠ f → c k j 1 < c k f 1) (hE : EpochsBetween σ N (r + 1) T) :
    N ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · omega
  obtain ⟨t, h0, h1, hE⟩ := epochs_of_between hE
  have h2 : t 0 ≤ t 1 := Epochs.mono hE (Nat.zero_le 1) hN
  have h3 := epochs_before_level hχ hr f hN hE fun s a b => by
    obtain ⟨h4, h5⟩ := h s (by omega) (by omega)
    exact fiveNextPair_uneven ho h4 h5
  have h4 : leaveCost σ c (t 1) (t N) = 0 := by
    unfold leaveCost departures
    refine Finset.sum_eq_zero fun s hs => ?_
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
    obtain ⟨s3, s4⟩ := Finset.mem_Ico.1 s1
    obtain ⟨h4, h5⟩ := h s (by omega) (by omega)
    exact absurd s2 (fiveNextPair_quiet hχ hr (run_broad hχ hr hb s (by omega)) ho h4 h5)
  omega

/-- **The next pair at `v`**: from `r + 1` until `v` robot `f` is alone on top, on its old level, and it is the end of its side; at `v` the robot `e'` has come to this level, `e'` and
`f` are the ends, at least `3 / 2` times as far apart as `e` and `f` at `r`, and the state is that of `FiveInside.fiveInside_next`. -/
structure FiveNextPairAt (o : ℝ) (c : ℕ → Config n) (e f : Fin n) (B δ : ℝ) (r v : ℕ) (e' : Fin n) : Prop where
  late : r + 1 < v
  alone : ∀ k, r < k → k < v → c k f 1 = c r f 1 ∧ ∀ j, j ≠ f → c k j 1 < c k f 1
  same : c v f 1 = c r f 1
  pair : Pair o (c v) e' f
  wide : 3 / 2 * fiveFarWidth o (c r) e f ≤ fiveFarWidth o (c v) e' f
  state : FiveBillsState o (c v) e' f √(1 + 4 / 3 * (δ + fiveInsideMoves c r v / 2) ^ 2) (max B 1 + 2 * fiveInsideMoves c r v + 1)
    (max (2 / 3 * (δ + fiveInsideMoves c r v / 2)) (1 / 2))

variable {A B δ : ℝ}

/-- **`FiveInside.fiveInside_next` without its hypothesis on the rounds after `r`**: no end of the side `o` goes inside again before the next pair. -/
theorem fiveNextPair_next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c (r + 1) f 0 ≤ o * c r f 0) (B0 : 0 ≤ B) (δ0 : 1 / 2 ≤ δ) (hS : FiveBillsState o (c r) e f A B δ) :
    ∀ T, r + 1 ≤ T →
      ((∀ k, r < k → k ≤ T → c k f 1 = c r f 1 ∧ Outer (-o) (c k) f ∧ ∀ j, j ≠ f → c k j 1 < c k f 1) ∧
        ∃ W, fiveFarWidth o (c r) e f ≤ W ∧
          FiveInsideHigh o (c T) f W (max B 1 + 2 * fiveInsideMoves c r T) (δ + fiveInsideMoves c r T / 2)) ∨
      ∃ v e', v ≤ T ∧ FiveNextPairAt o c e f B δ r v e' := by
  intro T hT
  have hb := fiveInside_broad H
  induction T, hT using Nat.le_induction with
  | base =>
    rcases fiveInside_next hχ hr H he hf B0 δ0 hS (r + 1) le_rfl fun k a b => by omega with ⟨h1, W, h2, h3⟩ | ⟨v, e', a1, a2, -⟩
    · refine Or.inl ⟨fun k a b => ?_, W, h2, h3⟩
      obtain rfl : k = r + 1 := by omega
      exact ⟨(h1 _ a b).1, h3.out, (h1 _ a b).2⟩
    · omega
  | succ T h ih =>
    rcases ih with ⟨h1, -⟩ | ⟨v, e', a1, a2⟩
    · have hin : ∀ k, r < k → k < T + 1 → ∀ e', Outer o (c k) e' → o * c k e' 0 ≤ o * c (k + 1) e' 0 := fun k a b e' he' =>
        fiveNextPair_out hχ hr (run_broad hχ hr hb k a.le) H.ho (h1 k a (by omega)).2.1 (h1 k a (by omega)).2.2 he'
      rcases fiveInside_next hχ hr H he hf B0 δ0 hS (T + 1) (by omega) hin with ⟨g1, W, g2, g3⟩ | ⟨v, e', a1, a2, a3, a4, a5, a6, a7⟩
      · refine Or.inl ⟨fun k a b => ?_, W, g2, g3⟩
        rcases Nat.lt_or_ge T k with hk | hk
        · obtain rfl : k = T + 1 := by omega
          exact ⟨(g1 _ a b).1, g3.out, (g1 _ a b).2⟩
        · exact h1 k a hk
      · exact Or.inr ⟨v, e', a2, a1, a3, a4, a5, a6, a7⟩
    · exact Or.inr ⟨v, e', by omega, a2⟩

/-- **(2) The next pair comes within `2 n + 2` epochs** after the round in which the end `e` went inside, for every choice, with the state of `FiveInside`. -/
theorem fiveNextPair_comes (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c (r + 1) f 0 ≤ o * c r f 0) (B0 : 0 ≤ B) (δ0 : 1 / 2 ≤ δ) (hS : FiveBillsState o (c r) e f A B δ) :
    ∃ v e', FiveNextPairAt o c e f B δ r v e' ∧ ∀ T, EpochsBetween σ (2 * n + 2) (r + 1) T → v ≤ T := by
  have key : ∀ T, EpochsBetween σ (2 * n + 2) (r + 1) T → ∃ v e', v ≤ T ∧ FiveNextPairAt o c e f B δ r v e' := fun T hE => by
    have hT : r + 1 ≤ T := by
      obtain ⟨t, h0, h1, h2⟩ := epochs_of_between hE
      have := Epochs.mono h2 (Nat.zero_le (2 * n + 2)) le_rfl
      omega
    rcases fiveNextPair_next hχ hr H he hf B0 δ0 hS T hT with ⟨h1, -⟩ | h
    · have := fiveNextPair_epochs hχ hr (fiveInside_broad H) H.ho (fun k a b => (h1 k a b).2) hE
      omega
    · exact h
  obtain ⟨T, hT⟩ := exists_epochsBetween hr.ssync.2 (2 * n + 2) (r + 1)
  obtain ⟨v, e', -, hv⟩ := key T hT
  refine ⟨v, e', hv, fun T hT => ?_⟩
  obtain ⟨v', e'', h1, h2⟩ := key T hT
  by_contra hno
  have h3 := (hv.alone v' (by have := h2.late; omega) (by omega)).2 e'' h2.pair.ne.symm
  rw [h2.pair.lev] at h3
  exact lt_irrefl _ h3

/-! ### `N`, if the schedule has short epochs -/

theorem fiveNextPair_moves (c : ℕ → Config n) (r v : ℕ) : fiveInsideMoves c r v ≤ v - r := by
  unfold fiveInsideMoves
  exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico])

theorem fiveNextPair_blocks {L : ℕ} : ∀ {N s : ℕ}, (∀ t, s ≤ t → ∀ i, ∃ u, t ≤ u ∧ u < t + L ∧ i ∈ σ u) → EpochsBetween σ N s (s + N * L)
  | 0, s, _ => by show s ≤ s + 0 * L; omega
  | N + 1, s, h => ⟨s + L, ⟨by omega, h s le_rfl⟩, by
      rw [show s + (N + 1) * L = s + L + N * L by ring]
      exact fiveNextPair_blocks fun t ht => h t (by omega)⟩

/-- **The next pair and a bound on `N`, if after `r` every robot is active in every `L` consecutive rounds** (`L = 1` in FSYNC): the next pair is there after at most
`(2 n + 2) L + 1` rounds, and so `N` is at most this number. -/
theorem fiveNextPair_short (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c (r + 1) f 0 ≤ o * c r f 0) (B0 : 0 ≤ B) (δ0 : 1 / 2 ≤ δ) (hS : FiveBillsState o (c r) e f A B δ) {L : ℕ}
    (hL : ∀ t, r + 1 ≤ t → ∀ i, ∃ u, t ≤ u ∧ u < t + L ∧ i ∈ σ u) :
    ∃ v e', FiveNextPairAt o c e f B δ r v e' ∧ v ≤ r + 1 + (2 * n + 2) * L ∧ fiveInsideMoves c r v ≤ (2 * n + 2) * L + 1 := by
  obtain ⟨v, e', h1, h2⟩ := fiveNextPair_comes hχ hr H he hf B0 δ0 hS
  have h3 := h2 _ (fiveNextPair_blocks hL)
  exact ⟨v, e', h1, h3, (fiveNextPair_moves c r v).trans (by omega)⟩

end Next

/-! ## (4) The heir is further out than the end that went inside -/

section Heir

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f a b : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)}
  {c : ℕ → Config n} {r : ℕ}

theorem fiveNextPair_cos (hm : 0 < m) : 0 < Real.cos (brk m) ∧ 0 < Real.sin (brk m) ∧ Real.cos (brk m) < 1 := by
  obtain ⟨h1, h2⟩ := RevisedThree.brk_bounds hm
  have hp := Real.pi_pos
  have h3 : 0 < Real.sin (brk m) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩, h3, by nlinarith [Real.sin_sq_add_cos_sq (brk m)]⟩

/-- The place where an end goes is nearer to the middle column than the heir place. -/
theorem fiveNextPair_deep (hm : 0 < m) {D : View m} {a b z : P} (S : Finset P) (hab : a 0 < b 0) (ho : o = 1 ∨ o = -1) :
    o * perform3 D a b z S (.go ((chart D).grid o (freeIdx (chart D) o))) 0 < o * midX a b + radius a b * Real.cos (brk m) := by
  have hR := radius_pos' hab
  obtain ⟨f1, f2, -⟩ := freeIdx_spec (E := chart D) hm o
  have ha := RevisedThree.alpha_bounds (D := chart D) hm
  have hD := RevisedThree.alpha_bounds (D := D) hm
  have eα : (chart D).alpha = D.alpha := alpha_num (chart_n (D := D) hm)
  have hp := Real.pi_pos
  obtain ⟨b1, b2⟩ := RevisedThree.brk_bounds hm
  have f1' : (1 : ℝ) ≤ freeIdx (chart D) o := by exact_mod_cast f1
  have g0 : D.alpha / 2 < (freeIdx (chart D) o : ℝ) * (chart D).alpha := by rw [eα]; nlinarith [hD.1]
  have g1 : (freeIdx (chart D) o : ℝ) * (chart D).alpha ≤ Real.pi / 2 := (StageGrid.grid_ang (D := chart D) hm f2.le).2
  have g2 : 0 < (freeIdx (chart D) o : ℝ) * (chart D).alpha := hD.1.trans g0
  have w1 : brk m < warp D ((freeIdx (chart D) o : ℝ) * (chart D).alpha) := by
    by_contra hno
    have h1 : unwarp D (brk m) = D.alpha / 2 := by rw [← ThreeGrid.warp_heir (D := D) hm, ThreeGrid.unwarp_warp hm]
    have h2 := ThreeGrid.unwarp_warp (D := D) hm ((freeIdx (chart D) o : ℝ) * (chart D).alpha)
    rcases (not_lt.1 hno).lt_or_eq with h | h
    · have := ThreeGrid.unwarp_lt (D := D) hm h
      rw [h1, h2] at this; linarith
    · rw [h, h1] at h2; linarith
  have w2 := (ThreeGrid.warp_bounds (D := D) hm g2 g1).2
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith) w2 w1
  have eg : (chart D).grid o (freeIdx (chart D) o) = polar o ((freeIdx (chart D) o : ℝ) * (chart D).alpha) 1 := rfl
  show o * (Program.perform a b z S (.go (bend (warp D) ((chart D).grid o (freeIdx (chart D) o)))) 0) < _
  rw [eg, bend_polar (warp_half hm) ho g2 g1]
  have e3 : Program.perform a b z S (.go (polar o (warp D ((freeIdx (chart D) o : ℝ) * (chart D).alpha)) 1)) 0 =
      midX a b + radius a b * (o * 1 * Real.cos (warp D ((freeIdx (chart D) o : ℝ) * (chart D).alpha))) := by
    simp [Program.perform, polar]
  rw [e3]
  have := mul_lt_mul_of_pos_left hc hR
  rcases ho with rfl | rfl <;> linarith

/-- The robot that makes an end go inside, in the plane. -/
theorem fiveNextPair_heir (hm : 0 < m) (ho : o = 1 ∨ o = -1) (hab : q a 0 < q b 0)
    (hL : Leaves3 (q a) (q b) (q e) (globalView col q e) ((globalView col q e).image Prod.fst) o) :
    ∃ h, h ≠ e ∧ SeesOpaque q e h ∧ o * q h 0 = o * midX (q a) (q b) + radius (q a) (q b) * Real.cos (brk m) ∧ q h 1 < q a 1 := by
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
  obtain ⟨-, hs, -⟩ := fiveNextPair_cos hm
  have e1 := congrArg Prod.fst h1
  have e2 := congrArg Prod.snd h1
  simp only [Program.unit, Program.polar] at e1 e2
  rw [div_eq_iff hR.ne'] at e1 e2
  refine ⟨j, je, sj, ?_, by nlinarith⟩
  have e3 : q j 0 = midX (q a) (q b) + o * 1 * Real.cos (brk m) * radius (q a) (q b) := by linarith
  rw [e3]
  rcases ho with rfl | rfl <;> ring

/-- **An end that goes inside leaves a robot further out**, in its frame. -/
theorem fiveNextPair_leave (hm : 0 < m)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (hS : ((globalView col q e).image Prod.fst).Nonempty)
    (h : o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 < o * q e 0) :
    ∃ j, j ≠ e ∧ SeesOpaque q e j ∧ o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 < o * q j 0 ∧
      o * q j 0 < o * q e 0 ∧ q j 1 < q e 1 := by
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
  obtain ⟨-, -, c1⟩ := fiveNextPair_cos hm
  unfold endRule5 at h ⊢
  rcases hT with ⟨rfl, hT⟩ | ⟨rfl, hT, hT'⟩
  · simp only [ite_eq_left hT] at h ⊢
    split_ifs at h ⊢ with c2 c3
    · linarith
    · unfold endDest3 at h ⊢
      split_ifs at h ⊢ with d
      · obtain ⟨hbS, -⟩ := right_mem hS
        obtain ⟨b, -, -, hb⟩ := mem_vis.1 hbS
        have hab : q e 0 < q b 0 := by
          rw [hb]; rcases hT _ hbS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (c2.1 _ hbS)
        rw [← hb] at d ⊢
        obtain ⟨j, j1, j2, j3, j4⟩ := fiveNextPair_heir hm (Or.inr rfl) hab d
        have hR := mul_lt_mul_of_pos_left c1 (radius_pos' hab)
        refine ⟨j, j1, j2, by rw [j3]; exact fiveNextPair_deep hm _ hab (Or.inr rfl), ?_, j4⟩
        rw [j3]
        rw [radius_of hab] at hR ⊢
        unfold midX; linarith
      · exact absurd h (lt_irrefl _)
    · linarith
  · simp only [ite_eq_right hT'] at h ⊢
    split_ifs at h ⊢ with c2 c3
    · linarith
    · unfold endDest3 at h ⊢
      split_ifs at h ⊢ with d
      · obtain ⟨haS, -⟩ := left_mem hS
        obtain ⟨a, -, -, ha⟩ := mem_vis.1 haS
        have hab : q a 0 < q e 0 := by
          rw [ha]; rcases hT _ haS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (c2.1 _ haS)
        rw [← ha] at d ⊢
        obtain ⟨j, j1, j2, j3, j4⟩ := fiveNextPair_heir hm (Or.inl rfl) hab d
        have hR := mul_lt_mul_of_pos_left c1 (radius_pos' hab)
        refine ⟨j, j1, j2, by rw [j3]; exact fiveNextPair_deep hm _ hab (Or.inl rfl), ?_, by rw [← d.1]; exact j4⟩
        rw [j3]
        rw [radius_of hab] at hR ⊢
        unfold midX; linarith
      · exact absurd h (lt_irrefl _)
    · linarith

/-- **An end that goes inside sees a lower robot that is further out than its new place**, the robot on the heir place; for every choice. -/
theorem fiveNextPair_heirs (hp : Function.Injective p) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h : o * step5 χ n m col τ s p e 0 < o * p e 0) :
    ∃ j, j ≠ e ∧ SeesOpaque p e j ∧ o * step5 χ n m col τ s p e 0 < o * p j 0 ∧ o * p j 0 < o * p e 0 ∧ p j 1 < p e 1 := by
  have hσ : e ∈ τ := by
    by_contra h'
    rw [show step5 χ n m col τ s p e = p e from ite_eq_right h'] at h; exact lt_irrefl _ h
  obtain ⟨hv, e1⟩ := fiveInside_turn (χ := χ) (m := m) (col := col) hp hb ho he hs hσ
  have hq := fl_inj (hs e) hp
  have hne : ((globalView col (fl (s e) p) e).image Prod.fst).Nonempty := by
    obtain ⟨i, j, h⟩ := hb
    obtain ⟨k, hk⟩ : ∃ k, k ≠ e := by
      by_cases h' : i = e
      · exact ⟨j, fun h2 => by rw [h', h2] at h; exact lt_irrefl _ h⟩
      · exact ⟨i, h'⟩
    obtain ⟨y, hy, -⟩ := ray_vis (col := col) hq hk
    exact ⟨y, hy⟩
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) ho).2]
  have e3 : ∀ x : P, o * Program.flip (s e) x 0 = o * s e * x 0 := fun x => by rw [flip_zero', mul_assoc]
  rw [e1, e3] at h ⊢
  obtain ⟨j, j1, j2, j3, j4, j5⟩ := fiveNextPair_leave (Fin.pos (col e)) hv hne (by rw [flip_zero', e2]; exact h)
  rw [flip_zero', e2] at j3
  rw [flip_zero', flip_zero', e2, e2] at j4
  rw [flip_one', flip_one'] at j5
  exact ⟨j, j1, (sees_flip (hs e) p e j).1 j2, j3, j4, j5⟩

/-- **(4) Both ends go inside in one round**, for every choice: all robots are then below the old level; each of the two saw a third robot, further out than its
new place; and if this robot did not move in the round, the end that went inside is no end any more. -/
theorem fiveNextPair_both (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c r f 0 < o * c (r + 1) f 0) :
    (∀ j, c (r + 1) j 1 < c r e 1) ∧ ¬ Outer (-o) (c (r + 1)) e ∧ ¬ Outer o (c (r + 1)) f ∧
      (∃ j, j ≠ e ∧ j ≠ f ∧ SeesOpaque (c r) e j ∧ o * c (r + 1) e 0 < o * c r j 0 ∧ (c (r + 1) j = c r j → ¬ Outer o (c (r + 1)) e)) ∧
      ∃ j, j ≠ e ∧ j ≠ f ∧ SeesOpaque (c r) f j ∧ o * c r j 0 < o * c (r + 1) f 0 ∧ (c (r + 1) j = c r j → ¬ Outer (-o) (c (r + 1)) f) := by
  refine ⟨fiveInside_both hχ hr H he hf, ?_⟩
  obtain ⟨s, hs, es⟩ := hr.step r
  have hb := fiveInside_broad H
  have hf' : -o * c (r + 1) f 0 < -o * c r f 0 := by linarith
  have L1 := (fiveInside_lands (m := m) (col := col) (χ := χ) (hr.inj r) H (τ := σ r) hs (by rw [← es]; exact he)).1
  have L2 := (fiveInside_lands (m := m) (col := col) (χ := χ) (hr.inj r) (Pair.swap H) (τ := σ r) hs (by rw [← es]; exact hf')).1
  obtain ⟨j, j1, j2, j3, j4, -⟩ := fiveNextPair_heirs (m := m) (col := col) (χ := χ) (hr.inj r) hb H.ho H.he (τ := σ r) hs (by rw [← es]; exact he)
  obtain ⟨i, i1, i2, i3, i4, -⟩ := fiveNextPair_heirs (m := m) (col := col) (χ := χ) (hr.inj r) hb (fiveInside_neg H.ho) H.hf (τ := σ r) hs
    (by rw [← es]; exact hf')
  rw [← es] at L1 L2 j3 i3
  have hlt := H.lt
  refine ⟨fun h => ?_, fun h => ?_, ⟨j, j1, fun h => ?_, j2, j3, fun h h' => ?_⟩, i, fun h => ?_, i1, i2, by linarith, fun h h' => ?_⟩
  · have := h.le f; linarith
  · have := h.le e; linarith
  · rw [h] at j3; linarith
  · have := h'.le j; rw [h] at this; linarith
  · rw [h] at i3; linarith
  · have := h'.le i; rw [h] at this; linarith

end Heir

/-! ## (1) Runs in which ends go inside -/

section Goes

variable {n m : ℕ} {q : Config n} {col : Fin n → Fin m} {a b j : Fin n}

/-- **The left end goes inside**, for every choice: `FourRise.end_leaves_by` for the fifth revision. -/
theorem fiveNextPair_goes (χ : Choice) (hl : q a 1 = q b 1) (hL : ∀ l, l ≠ a → q a 0 < q l 0) (hR : ∀ l, l ≠ b → q l 0 < q b 0)
    (hab : a ≠ b) (sb : SeesOpaque q a b)
    (hS : ∀ l, l ≠ a → l ≠ b → SeesOpaque q a l → q l 1 < q a 1 ∧ OnCirc (q a) (q b) (q l))
    (ja : j ≠ a) (sj : SeesOpaque q a j) (hj : Program.unit (q a) (q b) (q j) = polar (-1) (brk m) 1)
    (hc : ∃ l l', l ≠ a ∧ l' ≠ a ∧ SeesOpaque q a l ∧ SeesOpaque q a l' ∧ col l ≠ col l') :
    q a 0 < rule5By χ (q a) (globalView col q a) 0 := by
  have hm : 0 < m := Fin.pos (col a)
  have hlt := hL b hab.symm
  have hB : q b ∈ (globalView col q a).image Prod.fst := mem_vis.2 ⟨b, hab.symm, sb, rfl⟩
  have hT : LeftTerm (q a) ((globalView col q a).image Prod.fst) := by
    intro x hx; obtain ⟨l, h1, -, rfl⟩ := mem_vis.1 hx; exact Or.inl (hL l h1)
  have hE : rightEnd ((globalView col q a).image Prod.fst) = q b :=
    InnerPoint.rightEnd_eq hB fun x hx hne => by
      obtain ⟨l, -, -, rfl⟩ := mem_vis.1 hx; exact hR l fun e => hne (by rw [e])
  have hV : ∀ l, l ≠ a → SeesOpaque q a l → (Program.unit (q a) (q b) (q l), col l) ∈
      (viewAt (q a) (q b) (q a) (globalView col q a)).seen := fun l h1 h2 =>
    Finset.mem_image.2 ⟨(q l, col l), Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩, rfl⟩
  have hLv : Leaves3 (q a) (q b) (q a) (globalView col q a) ((globalView col q a).image Prod.fst) (-1) := by
    refine ⟨hl, fun x hx h3 h4 => ?_, ?_, ?_⟩
    · obtain ⟨l, h1, h2, rfl⟩ := mem_vis.1 hx
      exact hS l h1 (fun e => h4 (by rw [e])) h2
    · obtain ⟨l, l', h1, h2, h3, h4, h5⟩ := hc
      exact Finset.one_lt_card.2 ⟨col l, Finset.mem_image.2 ⟨_, hV l h1 h3, rfl⟩, col l',
        Finset.mem_image.2 ⟨_, hV l' h2 h4, rfl⟩, h5⟩
    · have e := FourRise.heir_plane hm (viewAt (q a) (q b) (q a) (globalView col q a)) (Or.inr rfl)
      have hlow : (heirPt (chart (viewAt (q a) (q b) (q a) (globalView col q a))) (-1)).2 < 0 := by
        have h0 := RevisedThree.alpha_bounds (D := chart (viewAt (q a) (q b) (q a) (globalView col q a))) hm
        exact (polar_low (Or.inr rfl) h0.1 h0.2.le).2
      refine ⟨(bend (unwarp (viewAt (q a) (q b) (q a) (globalView col q a))) (Program.unit (q a) (q b) (q j)), col j),
        Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, hV j ja sj, rfl⟩, ?_, ?_⟩, by simp only; rw [hj]; exact e⟩
      · intro h; simp only at h; rw [hj, e] at h; rw [h] at hlow; norm_num [endL] at hlow
      · intro h; simp only at h; rw [hj, e] at h; rw [h] at hlow; norm_num [endR] at hlow
  have hcol : (∀ x ∈ (globalView col q a).image Prod.fst, x 0 ≠ q a 0) ∧ ∀ x ∈ (globalView col q a).image Prod.fst, x 1 ≤ q a 1 := by
    constructor <;> intro x hx <;> obtain ⟨l, h1, h2, rfl⟩ := mem_vis.1 hx
    · exact (hL l h1).ne'
    · by_cases lb : l = b
      · rw [lb, hl]
      · exact (hS l h1 lb h2).1.le
  have hW : ¬ Wide5 (q a) (q b) ((globalView col q a).image Prod.fst) := by
    rintro ⟨-, x, hx, h1, h2⟩
    obtain ⟨l, h3, h4, rfl⟩ := mem_vis.1 hx
    by_cases lb : l = b
    · rw [lb, hl] at h1; exact lt_irrefl _ h1
    · exact h2 (le_of_eq (hS l h3 lb h4).2)
  have G := (end_go (col := col) hm (Or.inl ⟨rfl, rfl, rfl⟩) hlt hLv).1
  have e : rule5By χ (q a) (globalView col q a) = perform3 (viewAt (q a) (q b) (q a) (globalView col q a)) (q a) (q b) (q a)
      ((globalView col q a).image Prod.fst) (.go ((chart (viewAt (q a) (q b) (q a) (globalView col q a))).grid (-1)
        (freeIdx (chart (viewAt (q a) (q b) (q a) (globalView col q a))) (-1)))) := by
    unfold rule5By endRule5
    rw [ite_eq_left (Or.inl hT), ite_eq_left hcol, ite_eq_left hT, hE, ite_eq_right hW]
    unfold endDest3
    exact ite_eq_left hLv
  rw [e]; linarith

/-- The run of the fifth revision from `p` with the schedule `σ` and the signs `s`. -/
def fiveNextPairRun (χ : Choice) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (s : ℕ → Fin n → ℝ) (p : Config n) : ℕ → Config n
  | 0 => p
  | t + 1 => step5 χ n m col (σ t) (s t) (fiveNextPairRun χ col σ s p t)

theorem fiveNextPair_isRun {χ : Choice} (hχ : Chooser χ) (tw : Twice col) {σ : RoundSchedule (Fin n)} (hσ : IsSSync σ) {s : ℕ → Fin n → ℝ}
    (hs : ∀ t i, s t i = 1 ∨ s t i = -1) {p : Config n} (hp : Function.Injective p) : Run (step5 χ) col σ (fiveNextPairRun χ col σ s p) := by
  refine ⟨tw, hσ, fun t => ?_, fun t => ⟨s t, hs t, rfl⟩⟩
  induction t with
  | zero => exact hp
  | succ t ih => exact keepsDistinct_step5 hχ n m col tw _ _ _ (hs t) ih

/-- The robots of `A` in round `0`, then all. -/
def fiveNextPairSched (A : Set (Fin n)) : RoundSchedule (Fin n) := fun t => if t = 0 then A else Set.univ

theorem fiveNextPair_sched {A : Set (Fin n)} (hA : A.Nonempty) : IsSSync (fiveNextPairSched A) := by
  refine ⟨fun t => ?_, fun a t => ⟨t + 1, by omega, ?_⟩⟩
  · unfold fiveNextPairSched
    split_ifs
    · exact hA
    · obtain ⟨x, -⟩ := hA; exact ⟨x, trivial⟩
  · unfold fiveNextPairSched
    rw [ite_eq_right (by omega)]; trivial

end Goes

section One

open FourRise (heir5 hcol hcol_twice brk_two heir5_unit heir5_cols heir5_injective heir5_places heir5_sees heir5_hidden)

variable {χ : Choice}

theorem fiveNextPair_heir5_pair : Pair (-1) heir5 0 1 := by
  obtain ⟨h1, h2, h3⟩ := heir5_cols
  have e0 : heir5 0 1 = 0 := by simp [heir5]
  have e1 : heir5 1 1 = 0 := by simp [heir5]
  exact ⟨Or.inr rfl, fun j hj => Or.inl (by linarith [h1 j hj]), fun j hj => Or.inl (by linarith [h2 j hj]),
    by linarith [h1 1 (by decide)], by rw [e0, e1], fun j a b => by rw [e0]; exact h3 j a b⟩

theorem fiveNextPair_heir5_state : FiveBillsState (-1) heir5 0 1 2 2 1 := by
  obtain ⟨h1, h2, h3⟩ := brk_two
  have hs : Real.sin (brk 2) ≤ 1 := Real.sin_le_one _
  intro i i0 i1
  fin_cases i
  · exact absurd rfl i0
  · exact absurd rfl i1
  · refine ⟨Or.inl ?_, ?_⟩
    · simp [Cap, heir5]; nlinarith
    · simp [fiveFarWidth, heir5]; linarith
  · refine ⟨Or.inl ?_, ?_⟩
    · norm_num [Cap, heir5]
    · norm_num [fiveFarWidth, heir5]
  · refine ⟨Or.inr ⟨?_, ?_⟩, ?_⟩ <;> norm_num [InD, fiveFarWidth, heir5]

/-- The left end of `FourRise.heir5` goes inside. -/
theorem fiveNextPair_heir5_goes : heir5 0 0 < step5 χ 5 2 hcol {0} (fun _ => 1) heir5 0 0 := by
  rw [step_one (Set.mem_singleton _)]
  have e0 : heir5 0 1 = 0 := by simp [heir5]
  have e1 : heir5 1 1 = 0 := by simp [heir5]
  refine fiveNextPair_goes χ (a := 0) (b := 1) (j := 2) (by rw [e0, e1]) heir5_cols.1 heir5_cols.2.1 (by decide)
    (heir5_sees (by decide) (by decide)) (fun l l0 l1 sl => ?_) (by decide) (heir5_sees (by decide) (by decide)) ?_
    ⟨1, 2, by decide, by decide, heir5_sees (by decide) (by decide), heir5_sees (by decide) (by decide), by decide⟩
  · exact ⟨by rw [e0]; exact heir5_cols.2.2 l l0 l1, heir5_places.1 l fun h => heir5_hidden (h ▸ sl)⟩
  · rw [heir5_unit]; simp [polar, heir5]

/-- **(1) An example run**, for every `Chooser χ`: five robots of two colours, all hypotheses of `fiveNextPair_comes` and `fiveInside_next` hold with `r = 0`,
the left end goes inside in round `0`, and the next pair is there by round `13`, at least `3` apart; the first pair is `2` apart. -/
theorem fiveNextPair_run (hχ : Chooser χ) : ∃ (col : Fin 5 → Fin 2) (σ : RoundSchedule (Fin 5)) (c : ℕ → Config 5),
    Run (step5 χ) col σ c ∧ Pair (-1) (c 0) 0 1 ∧ -1 * c 1 0 0 < -1 * c 0 0 0 ∧ c 1 1 = c 0 1 ∧ FiveBillsState (-1) (c 0) 0 1 2 2 1 ∧
      fiveFarWidth (-1) (c 0) 0 1 = 2 ∧ ∃ v e', FiveNextPairAt (-1) c 0 1 2 1 0 v e' ∧ v ≤ 13 ∧ 3 ≤ fiveFarWidth (-1) (c v) e' 1 := by
  have hr := fiveNextPair_isRun hχ hcol_twice (fiveNextPair_sched (A := {0}) ⟨0, rfl⟩) (s := fun _ _ => 1) (fun _ _ => Or.inl rfl) heir5_injective
  have hg := fiveNextPair_heir5_goes (χ := χ)
  have c1 : fiveNextPairRun χ hcol (fiveNextPairSched {0}) (fun _ _ => 1) heir5 1 = step5 χ 5 2 hcol {0} (fun _ => 1) heir5 := rfl
  have c0 : fiveNextPairRun χ hcol (fiveNextPairSched {0}) (fun _ _ => 1) heir5 0 = heir5 := rfl
  have i1 : step5 χ 5 2 hcol {0} (fun _ => 1) heir5 1 = heir5 1 := ite_eq_right (by simp)
  have w0 : fiveFarWidth (-1) heir5 0 1 = 2 := by norm_num [fiveFarWidth, heir5]
  generalize fiveNextPairRun χ hcol (fiveNextPairSched {0}) (fun _ _ => 1) heir5 = c at hr c0 c1
  have he : -1 * c (0 + 1) 0 0 < -1 * c 0 0 0 := by rw [zero_add, c0, c1]; linarith
  have hf : c (0 + 1) 1 = c 0 1 := by rw [zero_add, c0, c1, i1]
  have H : Pair (-1) (c 0) 0 1 := by rw [c0]; exact fiveNextPair_heir5_pair
  have hS : FiveBillsState (-1) (c 0) 0 1 2 2 1 := by rw [c0]; exact fiveNextPair_heir5_state
  obtain ⟨v, e', h1, h2, -⟩ := fiveNextPair_short hχ hr H he (by rw [hf]) (by norm_num) (by norm_num) hS (L := 1) fun t ht i =>
    ⟨t, le_rfl, by omega, by unfold fiveNextPairSched; rw [ite_eq_right (by omega)]; trivial⟩
  have h3 := h1.wide
  rw [c0, w0] at h3
  exact ⟨hcol, _, c, hr, H, he, hf, hS, by rw [c0]; exact w0, v, e', h1, by omega, by linarith⟩

end One

section Two

open FourRise (brk_two)

variable {χ : Choice}

/-- The left end of a square of robots on one semicircle, with the heir places on both sides, goes inside. -/
theorem fiveNextPair_square {q : Config 4} {col : Fin 4 → Fin 2} {a b j l : Fin 4} (hq : Function.Injective q)
    (all : ∀ i, i = a ∨ i = b ∨ i = j ∨ i = l) (ab : a ≠ b) (ja : j ≠ a) (qa : q a = !₂[-1, 0]) (qb : q b = !₂[1, 0])
    (qj : q j = !₂[-Real.cos (brk 2), -Real.sin (brk 2)]) (ql : q l = !₂[Real.cos (brk 2), -Real.sin (brk 2)]) (hc : col b ≠ col j) :
    -1 < rule5By χ (q a) (globalView col q a) 0 := by
  obtain ⟨h1, h2, h3⟩ := brk_two
  have h4 : Real.cos (brk 2) < 1 := by nlinarith
  have circ : ∀ y : P, OnCirc (q a) (q b) y ↔ y 0 ^ 2 + y 1 ^ 2 = 1 := fun y => by
    rw [qa, qb]; norm_num [OnCirc, midX, radius]
  have on : ∀ i, OnCirc (q a) (q b) (q i) := fun i => by
    rw [circ]
    rcases all i with rfl | rfl | rfl | rfl
    · rw [qa]; norm_num
    · rw [qb]; norm_num
    · rw [qj]; simp
    · rw [ql]; simp
  have sees : ∀ i, i ≠ a → SeesOpaque q a i := fun i hi => by
    by_contra h
    obtain ⟨d, -, -, ⟨t, t0, t1, e0, e1⟩, -⟩ := StageInside.nearest hq h
    exact (ThreeWaiting.seg_in (le_of_eq (on a)) (le_of_eq (on i)) (hq.ne hi.symm) t0 t1 e0 e1).2 (on d)
  have ea : q a 0 = -1 ∧ q a 1 = 0 := by rw [qa]; simp
  have eb : q b 0 = 1 ∧ q b 1 = 0 := by rw [qb]; simp
  have ej : q j 0 = -Real.cos (brk 2) ∧ q j 1 = -Real.sin (brk 2) := by rw [qj]; simp
  have el : q l 0 = Real.cos (brk 2) ∧ q l 1 = -Real.sin (brk 2) := by rw [ql]; simp
  have G := fiveNextPair_goes (col := col) χ (a := a) (b := b) (j := j) (by rw [ea.2, eb.2])
    (fun i hi => by
      rcases all i with rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      · rw [ea.1, eb.1]; norm_num
      · rw [ea.1, ej.1]; linarith
      · rw [ea.1, el.1]; linarith)
    (fun i hi => by
      rcases all i with rfl | rfl | rfl | rfl
      · rw [ea.1, eb.1]; norm_num
      · exact absurd rfl hi
      · rw [eb.1, ej.1]; linarith
      · rw [eb.1, el.1]; linarith)
    ab (sees b ab.symm)
    (fun i ia ib _ => ⟨by
      rcases all i with rfl | rfl | rfl | rfl
      · exact absurd rfl ia
      · exact absurd rfl ib
      · rw [ea.2, ej.2]; linarith
      · rw [ea.2, el.2]; linarith, on i⟩)
    ja (sees j ja)
    (by rw [qa, qb, qj]; refine Prod.ext ?_ ?_ <;> norm_num [Program.unit, midX, radius, polar])
    ⟨b, j, ab.symm, ja, sees b ab.symm, sees j ja, hc⟩
  rwa [ea.1] at G

/-- **The start of the second example**: two level ends and a robot on each heir place. -/
def fiveNextPairSquare : Config 4 :=
  ![!₂[-1, 0], !₂[1, 0], !₂[-Real.cos (brk 2), -Real.sin (brk 2)], !₂[Real.cos (brk 2), -Real.sin (brk 2)]]

theorem fiveNextPair_square_inj : Function.Injective fiveNextPairSquare := by
  obtain ⟨h1, h2, h3⟩ := brk_two
  have h4 : Real.cos (brk 2) < 1 := by nlinarith
  intro i j h
  have h0 := congrArg (fun q : P => q 0) h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [fiveNextPairSquare] at h0; done) |
    (exfalso; norm_num [fiveNextPairSquare] at h0; linarith)

/-- The heir places for two colours are nearer to each other than half of the diameter. -/
theorem fiveNextPair_half : Real.cos (brk 2) < 1 / 2 := by
  have hp := Real.pi_pos
  have h : brk 2 = 3 * Real.pi / 8 := by unfold brk; push_cast; ring
  rw [← Real.cos_pi_div_three, h]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by linarith) (by linarith)

/-- **(4) An example run in which both ends go inside in one round**, for every `Chooser χ`: four robots of two colours.  The two heirs stay, they are the next pair at once, on a lower
level, and **less than half as far apart** as the first pair.  So the factor `3 / 2` of `FiveNextPairAt` fails when both ends go inside. -/
theorem fiveNextPair_run_both (hχ : Chooser χ) : ∃ (col : Fin 4 → Fin 2) (σ : RoundSchedule (Fin 4)) (c : ℕ → Config 4),
    Run (step5 χ) col σ c ∧ Pair 1 (c 0) 1 0 ∧ 1 * c 1 1 0 < 1 * c 0 1 0 ∧ 1 * c 0 0 0 < 1 * c 1 0 0 ∧
      Pair 1 (c 1) 3 2 ∧ c 1 3 1 < c 0 1 1 ∧ fiveFarWidth 1 (c 1) 3 2 < 1 / 2 * fiveFarWidth 1 (c 0) 1 0 := by
  obtain ⟨h1, h2, h3⟩ := brk_two
  have h4 := fiveNextPair_half
  let col : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let s : Fin 4 → ℝ := ![1, -1, 1, 1]
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i => by fin_cases i <;> simp [s]
  have hinj := fiveNextPair_square_inj
  have hr := fiveNextPair_isRun (col := col) hχ (by unfold Twice; decide) (fiveNextPair_sched (A := {0, 1}) ⟨0, by simp⟩) (s := fun _ => s)
    (fun _ => hs) hinj
  have c1 : fiveNextPairRun χ col (fiveNextPairSched {0, 1}) (fun _ => s) fiveNextPairSquare 1 =
    step5 χ 4 2 col {0, 1} s fiveNextPairSquare := rfl
  have c0 : fiveNextPairRun χ col (fiveNextPairSched {0, 1}) (fun _ => s) fiveNextPairSquare 0 = fiveNextPairSquare := rfl
  have q0 : fiveNextPairSquare 0 0 = -1 ∧ fiveNextPairSquare 0 1 = 0 := by simp [fiveNextPairSquare]
  have q1 : fiveNextPairSquare 1 0 = 1 ∧ fiveNextPairSquare 1 1 = 0 := by simp [fiveNextPairSquare]
  have q2 : fiveNextPairSquare 2 0 = -Real.cos (brk 2) ∧ fiveNextPairSquare 2 1 = -Real.sin (brk 2) := by simp [fiveNextPairSquare]
  have q3 : fiveNextPairSquare 3 0 = Real.cos (brk 2) ∧ fiveNextPairSquare 3 1 = -Real.sin (brk 2) := by simp [fiveNextPairSquare]
  have four : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have H : Pair 1 fiveNextPairSquare 1 0 := by
    refine ⟨Or.inl rfl, fun j hj => Or.inl ?_, fun j hj => Or.inl ?_, by rw [q0.1, q1.1]; norm_num, by rw [q0.2, q1.2], fun j j1 j0 => ?_⟩
    · rcases four j with rfl | rfl | rfl | rfl
      · rw [q0.1, q1.1]; norm_num
      · exact absurd rfl hj
      · rw [q2.1, q1.1]; linarith
      · rw [q3.1, q1.1]; linarith
    · rcases four j with rfl | rfl | rfl | rfl
      · exact absurd rfl hj
      · rw [q0.1, q1.1]; norm_num
      · rw [q2.1, q0.1]; linarith
      · rw [q3.1, q0.1]; linarith
    · rcases four j with rfl | rfl | rfl | rfl
      · exact absurd rfl j0
      · exact absurd rfl j1
      · rw [q2.2, q1.2]; linarith
      · rw [q3.2, q1.2]; linarith
  -- the two moves
  have st : ∀ i : Fin 4, i ∈ ({0, 1} : Set (Fin 4)) → step5 χ 4 2 col {0, 1} s fiveNextPairSquare i =
      Program.flip (s i) (rule5By χ (fl (s i) fiveNextPairSquare i) (globalView col (fl (s i) fiveNextPairSquare) i)) := fun i hi => by
    rw [← dest5 (hs i)]; exact ite_eq_left hi
  have g0 : -1 < step5 χ 4 2 col {0, 1} s fiveNextPairSquare 0 0 := by
    have hI := fl_inj (Or.inl rfl) hinj
    have G := fiveNextPair_square (χ := χ) (col := col) (a := 0) (b := 1) (j := 2) (l := 3) hI four (by decide) (by decide)
      (by ext i; fin_cases i <;> simp [Program.flip, fiveNextPairSquare]) (by ext i; fin_cases i <;> simp [Program.flip, fiveNextPairSquare])
      (by ext i; fin_cases i <;> simp [Program.flip, fiveNextPairSquare]) (by ext i; fin_cases i <;> simp [Program.flip, fiveNextPairSquare])
      (by decide)
    rw [st 0 (by simp), flip_zero', show s 0 = 1 from rfl, one_mul]; exact G
  have g1 : step5 χ 4 2 col {0, 1} s fiveNextPairSquare 1 0 < 1 := by
    have hI := fl_inj (Or.inr rfl) hinj
    have G := fiveNextPair_square (χ := χ) (col := col) (a := 1) (b := 0) (j := 3) (l := 2) hI
      (by decide) (by decide) (by decide)
      (by ext i; fin_cases i <;> simp [Program.flip, fiveNextPairSquare]) (by ext i; fin_cases i <;> simp [Program.flip, fiveNextPairSquare])
      (by ext i; fin_cases i <;> simp [Program.flip, fiveNextPairSquare]) (by ext i; fin_cases i <;> simp [Program.flip, fiveNextPairSquare])
      (by decide)
    rw [st 1 (by simp), flip_zero', show s 1 = -1 from rfl]; linarith
  have i2 : step5 χ 4 2 col {0, 1} s fiveNextPairSquare 2 = fiveNextPairSquare 2 := ite_eq_right (by simp)
  have i3 : step5 χ 4 2 col {0, 1} s fiveNextPairSquare 3 = fiveNextPairSquare 3 := ite_eq_right (by simp)
  -- where the two ends land
  have L1 := fiveInside_lands (m := 2) (col := col) (χ := χ) hinj H (τ := {0, 1}) hs (by rw [q1.1]; linarith)
  have L0 := fiveInside_lands (m := 2) (col := col) (χ := χ) hinj (Pair.swap H) (τ := {0, 1}) hs (by rw [q0.1]; linarith)
  obtain ⟨j, -, -, j3, j4, -⟩ := fiveNextPair_heirs (m := 2) (col := col) (χ := χ) hinj (fiveInside_broad H) H.ho H.he (τ := {0, 1}) hs
    (by rw [q1.1]; linarith)
  obtain ⟨i, -, -, k3, k4, -⟩ := fiveNextPair_heirs (m := 2) (col := col) (χ := χ) hinj (fiveInside_broad H) (Pair.swap H).ho H.hf (τ := {0, 1}) hs
    (by rw [q0.1]; linarith)
  rw [i2.symm] at q2
  rw [i3.symm] at q3
  generalize fiveNextPairRun χ col (fiveNextPairSched {0, 1}) (fun _ => s) fiveNextPairSquare = c at hr c0 c1
  rw [q0.1, q1.1, q1.2] at L1
  rw [q0.1, q1.1, q0.2] at L0
  rw [q1.1] at j4
  rw [q0.1] at k4
  have j5 : step5 χ 4 2 col {0, 1} s fiveNextPairSquare 1 0 < Real.cos (brk 2) := by
    rcases four j with rfl | rfl | rfl | rfl
    · rw [q0.1] at j3; linarith [L1.1]
    · rw [q1.1] at j4; linarith
    · rw [← i2, q2.1] at j3; linarith [L1.1]
    · rw [← i3, q3.1] at j3; linarith
  have k5 : -Real.cos (brk 2) < step5 χ 4 2 col {0, 1} s fiveNextPairSquare 0 0 := by
    rcases four i with rfl | rfl | rfl | rfl
    · rw [q0.1] at k4; linarith
    · rw [q1.1] at k3; linarith [L0.1]
    · rw [← i2, q2.1] at k3; linarith
    · rw [← i3, q3.1] at k3; linarith [L0.1]
  obtain ⟨a1, a2, a3⟩ := L1
  obtain ⟨b1, b2, b3⟩ := L0
  rw [← c1] at q2 q3 g0 g1 a1 a2 a3 b1 b2 b3 j5 k5
  have y1 : c 1 1 1 < -Real.sin (brk 2) := by nlinarith
  have y0 : c 1 0 1 < -Real.sin (brk 2) := by nlinarith
  refine ⟨col, _, c, hr, by rw [c0]; exact H, by rw [c0, q1.1]; linarith, by rw [c0, q0.1]; linarith, ?_, by rw [c0, q3.2, q1.2]; linarith, ?_⟩
  · refine ⟨Or.inl rfl, fun j hj => Or.inl ?_, fun j hj => Or.inl ?_, by rw [q2.1, q3.1]; linarith, by rw [q2.2, q3.2], fun j j1 j0 => ?_⟩
    · rcases four j with rfl | rfl | rfl | rfl
      · rw [q3.1]; linarith
      · rw [q3.1]; linarith
      · rw [q2.1, q3.1]; linarith
      · exact absurd rfl hj
    · rcases four j with rfl | rfl | rfl | rfl
      · rw [q2.1]; linarith
      · rw [q2.1]; linarith
      · exact absurd rfl hj
      · rw [q2.1, q3.1]; linarith
    · rcases four j with rfl | rfl | rfl | rfl
      · rw [q3.2]; exact y0
      · rw [q3.2]; exact y1
      · exact absurd rfl j0
      · exact absurd rfl j1
  · unfold fiveFarWidth
    rw [c0, q0.1, q1.1, q2.1, q3.1]; linarith

end Two

end

end MobilityMatters.Survey.Separation.Opaque.FiveNextPair
