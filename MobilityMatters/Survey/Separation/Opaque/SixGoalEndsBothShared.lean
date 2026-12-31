module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingShared
public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothMove

/-!
# Six robots with the same two ends: a late way out of both ends is the last one, unless all four robots between them are in one column after it

Hub task #7992 (continues #7961, `Opaque/SixGoalEndsBothMove.lean`), on **our revised program** (`step5`, sixth revision, B; `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go further out belong to Lemma 3, pp. 18-19).  No survey row is booked.

**SOLVED, for every choice**: BOTH ends move in a late way out, and right after it the four robots between them are not all in one column.  Then nobody leaves the disc any more, the ends rest, and `Goal3` comes (`_goal`).  ONE such way out is enough.
This covers a shared outer column on ONE side in full (two or three robots in it), and shared outer columns on BOTH sides if they are two columns (two robots in each).
**OPEN**: a way out of both ends right after which all four are in ONE column (`SixGoalEndsBothSharedOne`, a condition on one configuration), and the residual `SixGoalEndsMovingSharedLeft` of one end.  `_left` names both, in the new residual `SixGoalEndsBothSharedLeft`.
It lies in the old one (`_smaller`), and strictly (`_occurs`).

Two kinds of statements are kept apart.  `_goal`, `_left`, `_three` ASSUME that the two ends are a `Pair` in all later rounds (a hypothesis on the whole run).  `_occurs` gives a run with a round as in `_goal`; it is about that ONE round and does not claim that the `Pair` stays for ever.

"The disc" is the closed disc over the ends, "the circle" its boundary.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower.  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.  "Near": `SixGoalEndsEpochsNear`.  "Low landing": `SixGoalEndsReturnLow`.
"Blind": sees neither end.  "Loose": strictly inside the disc.  "Short step": `SixGoalInsideNear`; "long step": `SixGoalInsideMovesLong`.  `W` is the distance of the ends before the way out; `D` the number of columns of the four robots, `C` the number of them on the circle.
"The state" is `SixGoalEndsBothMoveAt` with `δ = 23/10 W`; "a round" is `SixGoalEveryStartRound`, "a clean round" `SixGoalInsideMovesClean`.

## Status

Every theorem about a run has the hypotheses `Chooser χ` and `Run (step5 χ) col σ c` (a fair semi-synchronous schedule); those about one round get the first from it.  They are not repeated.  "Four": four robots between the ends.  "A loose robot": some robot is strictly inside.

| statement | theorem | status and hypotheses |
|---|---|---|
| **`Goal3` after ONE late way out of BOTH ends** | `sixGoalEndsBothShared_goal` | PROVED for six robots.  Hypotheses: `Pair (-1)` with the same `a`, `b` in every round from `s` on; all four near before round `s`; no low landing in round `s`; both ends move in it; not all four are in one column after it |
| what every late way out looks like without `Goal3`: `SixGoalEndsBothSharedLeft` | `sixGoalEndsBothShared_left` | PROVED for six robots.  Hypotheses: the same `Pair` from `T` on; always at least three of the four in the disc; never `Goal3` from `T` on |
| `Goal3` from round `T` on | `sixGoalEndsBothShared_three` | PROVED for six robots.  Hypotheses: the same `Pair` from `T` on; always at least three of the four in the disc; from `T` on no round is in `SixGoalEndsBothSharedLeft` |
| the new residual lies in the old one | `sixGoalEndsBothShared_smaller` | PROVED for six robots.  Hypotheses: `a ≠ b`; `SixGoalEndsBothSharedLeft` |
| it is strictly smaller | `sixGoalEndsBothShared_occurs` (with `_cfg`) | PROVED for every choice, an example: one colour, a fair run, the first round, both outer columns shared.  All hypotheses of `_goal` on this round hold in it.  That the `Pair` stays for ever is NOT claimed |
| **two robots in one column after the round: each end saw two robots before it** | `sixGoalEndsBothShared_two` | PROVED.  Distinct robots, `Pair o` before the round, two robots between the ends in one column after it |
| the state after the way out | `sixGoalEndsBothShared_start`, `_begin` | PROVED.  `_start`: `Pair (-1)` after the round, each end goes out by at least `4 W`, all between the old columns and at depth at most `3/2 W`, not all in one column.  `_begin`: four; the hypotheses of `_goal`, the `Pair` only before and after round `s`; two robots in one column after it |
| **nobody leaves the disc, round after round** | `sixGoalEndsBothShared_stay` | PROVED.  Four; `SixGoalEndsBothSharedState` in round `u`; `Pair (-1)` and not `Goal3` in all rounds from `u` on |
| the width grows only with `D + C` | `sixGoalEndsBothShared_grow` | PROVED.  Short steps in the set; robots of the circle stay there; in the column of an outermost robot that moves two robots part or one arrives on the circle; not all in one column; a bound for the width before |
| in the column of an outermost robot that moves two robots part, or one arrives on the circle | `sixGoalEndsBothShared_token` | PROVED.  The state, a round, a loose robot; the robot is weakly outermost and moves; the set holds its column |
| columns and robots of the circle counted together; `D` and `C` do not fall | `sixGoalEndsBothShared_count`, `_mono` | PROVED.  Hypotheses as in the statements |
| a move by sight; a weakly outermost robot sees an end | `sixGoalEndsBothShared_sight`, `_sees` | PROVED.  `_sight`: the state, a round, a loose robot; the robot sees an end and moves.  `_sees`: distinct robots, `Pair (-1)` |
| **two level robots on both sides of a third one are not deeper than at first** | `SixGoalEndsBothSharedShort.level` | PROVED.  `SixGoalEndsBothSharedShort`, the state, four; one of the two is loose (if the third one is on the circle the bound is `256/243 W` larger) |
| before a long step: a blind robot; the landings; nobody leaves the disc | `SixGoalEndsBothSharedShort.blind`, `.land`, `.stays` | PROVED.  `SixGoalEndsBothSharedShort`, the state, a round, four; `.land`, `.stays` also a loose robot; `.blind`: the robot is blind and moves; `.land`: it moves |
| the first columns of a leftmost and a rightmost robot differ; the largest bound | `SixGoalEndsBothSharedShort.spread`, `.top` | PROVED.  `SixGoalEndsBothSharedShort`; `.top` also `0 < W` |
| at most one robot is blind | `sixGoalEndsBothShared_oneBlind` | PROVED.  `Pair (-1)`, all in the disc, distinct robots, four.  (`SixGoalEndsBothMoveFree.oneBlind` without its condition on the outer columns; the computation is taken from there) |
| before a long step all four are loose | `SixGoalEndsBothSharedShort.longLoose` | PROVED.  `SixGoalEndsBothSharedShort`, the state, a clean round, a long step of a blind robot |
| the bounds go on for a round | `SixGoalEndsBothSharedShort.next`, `.enter`, `SixGoalEndsBothSharedLate.next` | PROVED.  The state, a clean round; `.next` of `Short`: all steps short; `.enter`: a step that is not short; `Late.next`: `SixGoalInsideMovesDead` |
| after a long step: arrivals; the landings; nobody leaves the disc; the largest bound | `SixGoalEndsBothSharedLate.token`, `.land`, `.stays`, `.top` | PROVED.  `SixGoalEndsBothSharedLate`, the state, a round, a loose robot, `SixGoalInsideMovesDead`; `.land`, `.stays` also four; `.token`, `.land`: the robot moves; `.land`: it does not land on the circle.  `.top`: `SixGoalEndsBothSharedLate`, `0 < W` |
| bounds for `D` and `C`; real numbers | `sixGoalEndsBothShared_onLe`, `_colsLe`, `_colsLt`, `_colsTwo`, `_colsThree`, `_eMono`, `_eTop`, `_eBlind`, `_eMate`, `_lMono`, `_powReal`, `_powLe`, `_rayReal` | PROVED.  Hypotheses as in the statements |
| the shapes | `SixGoalEndsBothSharedOne`, `Left`, `State`, `Short`, `Late`, `Outer`, `sixGoalEndsBothSharedCols`, `On`, `Cnt`, `Mates`, `E`, `L`, `Cfg` | DEFINED |

## The proof

If two robots share a column after the way out, each end saw two robots before it: otherwise all four are on one ray from an end, all of them see the other end, all steps are short, and different columns stay different.
So each end goes out by at least `4 W`.  All robots are then at depth at most `3/2 W` and at least `3 W` from the column of each end, and a robot of the new circle is deeper than `377/90 W`.  Nobody leaves the disc as long as the loose robots stay above that.  The outer columns are not followed one by one; columns and arrivals are counted.
* **The width.**  While the steps are short, different columns stay different, so `D` does not fall, and robots of the circle rest, so `C` does not fall.  An outermost robot moves by less than a third of the width, and only if its column parts or one of its robots arrives on the circle.  So the width is at most `(4/3)^(D - 2 + C) W`.
* **Level robots.**  A blind robot lands over two level robots `k`, `l`, one on each side.  A loose outermost robot is deeper than `3/2 W` only if it sank over a robot of the circle of its own first column.
  `k` and `l` would need two such robots, but only one robot is left.  So `k`, `l` are at depth at most `3/2 W`, and the landing is deeper by at most two thirds of the width.
* **Sinks over a robot of the circle.**  Such a sink goes down by less than a third of the width, and it raises `D`.  So a robot makes few of them.  All depths are at most `(3/2 + 544/243) W`.
* **After a long step.**  Before it all four are loose, and only one robot is blind; the other three are counted as before.  After it nobody is blind any more.  One column can be lost, which costs one factor `4/3`.  A robot that sank with two columns is close to the robot of the circle it left, so its next sink is short.  All depths are at most `(3/2 + 1888/729) W`.

## What is not covered

* **A late way out of both ends right after which all four robots are in ONE column** (`SixGoalEndsBothSharedOne`).  Neither excluded nor shown to happen.  There a step is short only against the ends, so the bounds above in units of `W` do not hold.
* **The residual of one end**, `SixGoalEndsMovingSharedLeft` (`SixGoalEndsMovingShared.lean`): three or four robots in the outermost column next to the only end that moved, or a growth factor below 64/9.
* **Whether a run exists in which the `Pair` stays for ever.**  Neither such a run nor a proof that there is none is given.
* That late ways out do not end in one column.  It is a hypothesis of `_goal` and `_three`.
* Rounds with a low landing: `_goal` asks that the round of the way out has none.  Whether low landings can come for ever is open.
* Runs in which less than three of the four are in the disc again and again (for `_left` and `_three`).
* A bound on the number of epochs until `Goal3`.
* Ways in, changing ends, and starts without a `Pair`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* Other numbers of robots: `_goal`, `_left`, `_three` are for six.
* The algorithm as printed.

Everything marked PROVED is a proof in Lean; no computation is used and no search was made for this task.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothShared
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
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.SixGoalCircle
open MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen
open MobilityMatters.Survey.Separation.Opaque.SixGoalInside
open MobilityMatters.Survey.Separation.Opaque.SixGoalReturns
open MobilityMatters.Survey.Separation.Opaque.SixGoalEveryStart
open MobilityMatters.Survey.Separation.Opaque.SixGoalInsideMoves
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsNever
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsReturn
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLow
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLate
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsShared
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingShared
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothMove

noncomputable section

open Classical

/-! ## Counting columns and robots of the circle -/

section Count

variable {ι : Type*} {S : Finset ι} {f g : ι → ℝ} {c c' : ι → Prop}

/-- **Columns and robots of the circle are counted together**: robots in different columns stay in different columns, robots of the circle stay there, and in each column of `M` some two robots part or some robot arrives on the circle. -/
theorem sixGoalEndsBothShared_count (sep : ∀ v ∈ S, ∀ w ∈ S, f v ≠ f w → g v ≠ g w) (cc : ∀ v ∈ S, c v → c' v) {M : Finset ℝ} (hM : M ⊆ S.image f)
    (tok : ∀ k ∈ M, (∃ v ∈ S, ∃ w ∈ S, f v = k ∧ f w = k ∧ g v ≠ g w) ∨ ∃ v ∈ S, f v = k ∧ c' v ∧ ¬ c v) : (S.image f).card + (S.filter c).card + M.card ≤ (S.image g).card + (S.filter c').card := by
  have h1 : (S.image g).card = ∑ k ∈ S.image f, ((S.filter fun v => f v = k).image g).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext y
      simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨f v, ⟨v, hv, rfl⟩, v, ⟨hv, rfl⟩, rfl⟩
      · rintro ⟨k, -, v, ⟨hv, -⟩, rfl⟩; exact ⟨v, hv, rfl⟩
    · intro k _ k' _ kk
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy hy'
      simp only [Finset.mem_image, Finset.mem_filter] at hy hy'
      obtain ⟨v, ⟨hv, e⟩, e1⟩ := hy
      obtain ⟨w, ⟨hw, e'⟩, e2⟩ := hy'
      exact sep v hv w hw (by rw [e, e']; exact kk) (e1.trans e2.symm)
  have fib : ∀ d : ι → Prop, (S.filter d).card = ∑ k ∈ S.image f, ((S.filter d).filter fun v => f v = k).card := fun d =>
    Finset.card_eq_sum_card_fiberwise fun v hv => Finset.mem_image_of_mem f (Finset.mem_filter.1 hv).1
  have h2 : M.card = ∑ k ∈ S.image f, if k ∈ M then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext k; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hM h, h⟩, And.right⟩
  rw [h1, fib c, fib c', h2, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨u, hu, uk⟩ := Finset.mem_image.1 hk
  have n1 : 1 ≤ ((S.filter fun v => f v = k).image g).card := Finset.card_pos.2 ⟨g u, Finset.mem_image_of_mem g (Finset.mem_filter.2 ⟨hu, uk⟩)⟩
  have sub : ((S.filter c).filter fun v => f v = k) ⊆ ((S.filter c').filter fun v => f v = k) := fun v hv => by
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨⟨hv.1.1, cc v hv.1.1 hv.1.2⟩, hv.2⟩
  have n2 := Finset.card_le_card sub
  by_cases h : k ∈ M
  · rw [ite_eq_left h]
    rcases tok k h with ⟨v, hv, w, hw, e, e', ne⟩ | ⟨v, hv, e, h1, h2⟩
    · have : 1 < ((S.filter fun v => f v = k).image g).card :=
        Finset.one_lt_card.2 ⟨g v, Finset.mem_image_of_mem g (Finset.mem_filter.2 ⟨hv, e⟩), g w, Finset.mem_image_of_mem g (Finset.mem_filter.2 ⟨hw, e'⟩), ne⟩
      omega
    · have : ((S.filter c).filter fun v => f v = k).card < ((S.filter c').filter fun v => f v = k).card :=
        Finset.card_lt_card ⟨sub, fun h => h2 (Finset.mem_filter.1 (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hv, h1⟩, e⟩))).1).2⟩
      omega
  · rw [ite_eq_right h]; omega

theorem sixGoalEndsBothShared_powReal {k m k' : ℕ} {X d : ℝ} (h : k + m ≤ k') (X0 : 0 ≤ X) (hd : d ≤ (1 + m * (1 / 3)) * X) : (4 / 3 : ℝ) ^ k * d ≤ (4 / 3 : ℝ) ^ k' * X := by
  have h1 : (1 + m * (1 / 3) : ℝ) ≤ (1 + 1 / 3) ^ m := one_add_mul_le_pow (by norm_num) m
  have h2 : (4 / 3 : ℝ) ^ (k + m) ≤ (4 / 3 : ℝ) ^ k' := pow_le_pow_right₀ (by norm_num) h
  have h3 : (0 : ℝ) < (4 / 3 : ℝ) ^ k := by positivity
  calc (4 / 3 : ℝ) ^ k * d ≤ (4 / 3 : ℝ) ^ k * ((1 + 1 / 3) ^ m * X) := mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_right h1 X0)) h3.le
    _ = (4 / 3 : ℝ) ^ (k + m) * X := by rw [pow_add, show (1 + 1 / 3 : ℝ) = 4 / 3 by norm_num]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 X0

end Count

/-! ## The width of the four robots -/

section Width

variable {n m : ℕ} {p q p0 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {W δ ρ X : ℝ} {a b k l u v w x y z : Fin n} {S : Finset (Fin n)} {A B : P}

/-- The number of columns of the robots of `S`. -/
def sixGoalEndsBothSharedCols (p : Config n) (S : Finset (Fin n)) : ℕ := (S.image fun v => p v 0).card

/-- The number of robots of `S` on the circle over `A`, `B`. -/
def sixGoalEndsBothSharedOn (A B : P) (p : Config n) (S : Finset (Fin n)) : ℕ := (S.filter fun v => OnCirc A B (p v)).card

/-- `v` is weakly outermost in `S`: nobody is further left, or nobody is further right. -/
def SixGoalEndsBothSharedOuter (p : Config n) (S : Finset (Fin n)) (v : Fin n) : Prop := (∀ w ∈ S, p v 0 ≤ p w 0) ∨ ∀ w ∈ S, p w 0 ≤ p v 0

/-- **The width grows only with a new column or a new robot of the circle**: all steps in `S` are short, and in the column of an outermost robot that moves two robots part or one arrives on the circle. -/
theorem sixGoalEndsBothShared_grow (near : ∀ v ∈ S, SixGoalInsideNear p v (q v)) (rest : ∀ v ∈ S, OnCirc A B (p v) → OnCirc A B (q v))
    (tok : ∀ v ∈ S, q v ≠ p v → SixGoalEndsBothSharedOuter p S v → (∃ w ∈ S, p w 0 = p v 0 ∧ q w 0 ≠ q v 0) ∨ ∃ w ∈ S, p w 0 = p v 0 ∧ OnCirc A B (q w) ∧ ¬ OnCirc A B (p w))
    (two : ∃ v ∈ S, ∃ w ∈ S, p v 0 ≠ p w 0) (hX : ∀ v ∈ S, ∀ w ∈ S, p v 0 - p w 0 ≤ X) :
    ∀ y z : ℝ, (∃ v ∈ S, y ≤ max (p v 0) (q v 0)) → (∃ w ∈ S, min (p w 0) (q w 0) ≤ z) →
      (4 / 3 : ℝ) ^ (sixGoalEndsBothSharedCols p S + sixGoalEndsBothSharedOn A B p S) * (y - z) ≤ (4 / 3 : ℝ) ^ (sixGoalEndsBothSharedCols q S + sixGoalEndsBothSharedOn A B q S) * X := by
  rintro y z ⟨v, hv, top⟩ ⟨w, hw, bot⟩
  obtain ⟨j, hj, maxj⟩ := S.exists_max_image (fun v => q v 0) ⟨v, hv⟩
  obtain ⟨i, hi, mini⟩ := S.exists_min_image (fun v => q v 0) ⟨v, hv⟩
  have ord : ∀ {v w}, v ∈ S → w ∈ S → p v 0 < p w 0 → q v 0 < q w 0 := fun {v w} hv hw h => by
    have := sixGoalInside_order (Or.inl rfl) (near v hv) (near w hw) (by linarith : (1 : ℝ) * p v 0 < 1 * p w 0)
    linarith
  have oj : ∀ w ∈ S, p w 0 ≤ p j 0 := fun w hw => by
    by_contra h; exact absurd (maxj w hw) (not_le.2 (ord hj hw (not_le.1 h)))
  have oi : ∀ w ∈ S, p i 0 ≤ p w 0 := fun w hw => by
    by_contra h; exact absurd (mini w hw) (not_le.2 (ord hw hi (not_le.1 h)))
  have ij : p i 0 < p j 0 := by
    obtain ⟨v, hv, w, hw, ne⟩ := two
    rcases lt_or_gt_of_ne ne with h | h
    · linarith [oi v hv, oj w hw]
    · linarith [oi w hw, oj v hv]
  have wd := hX j hj i hi
  have X0 : 0 ≤ X := by linarith
  have cnt : ∀ M : Finset ℝ, (∀ k ∈ M, ∃ v ∈ S, p v 0 = k ∧ q v ≠ p v ∧ SixGoalEndsBothSharedOuter p S v) →
      sixGoalEndsBothSharedCols p S + sixGoalEndsBothSharedOn A B p S + M.card ≤ sixGoalEndsBothSharedCols q S + sixGoalEndsBothSharedOn A B q S := fun M hM => by
    refine sixGoalEndsBothShared_count (fun v hv w hw ne => ?_) rest (fun k hk => ?_) fun k hk => ?_
    · rcases lt_or_gt_of_ne ne with h | h
      · exact (ord hv hw h).ne
      · exact (ord hw hv h).ne'
    · obtain ⟨v, hv, e, -⟩ := hM k hk; exact Finset.mem_image.2 ⟨v, hv, e⟩
    · obtain ⟨v, hv, e, h1, h2⟩ := hM k hk
      rcases tok v hv h1 h2 with ⟨w, hw, e1, ne⟩ | ⟨w, hw, e1, h⟩
      · exact Or.inl ⟨w, hw, v, hv, e1.trans e, e, ne⟩
      · exact Or.inr ⟨w, hw, e1.trans e, h⟩
  have si : q i ≠ p i → p i 0 - q i 0 ≤ X / 3 := fun h => by
    have := (near i hi).resolve_left h j ij.ne'
    rw [abs_of_pos (show 0 < p j 0 - p i 0 by linarith)] at this
    linarith [neg_le_abs (q i 0 - p i 0)]
  have sj : q j ≠ p j → q j 0 - p j 0 ≤ X / 3 := fun h => by
    have := (near j hj).resolve_left h i ij.ne
    rw [abs_of_neg (show p i 0 - p j 0 < 0 by linarith)] at this
    linarith [le_abs_self (q j 0 - p j 0)]
  have top := top.trans (max_le_max (oj v hv) (maxj v hv))
  have bot := (min_le_min (oi w hw) (mini w hw)).trans bot
  simp only at top bot
  have tj : q j ≠ p j → y ≤ p j 0 + X / 3 := fun h => top.trans (max_le (by linarith) (by linarith [sj h]))
  have ti : q i ≠ p i → p i 0 - X / 3 ≤ z := fun h => (le_min (by linarith) (by linarith [si h])).trans bot
  by_cases mi : q i = p i <;> by_cases mj : q j = p j
  · refine sixGoalEndsBothShared_powReal (m := 0) (by simpa using cnt ∅ (by simp)) X0 ?_
    rw [mi, min_self] at bot; rw [mj, max_self] at top; push_cast; linarith
  · refine sixGoalEndsBothShared_powReal (m := 1) (by simpa using cnt {p j 0} fun k hk => ⟨j, hj, (Finset.mem_singleton.1 hk).symm, mj, Or.inr oj⟩) X0 ?_
    have := tj mj
    rw [mi, min_self] at bot; push_cast; linarith
  · refine sixGoalEndsBothShared_powReal (m := 1) (by simpa using cnt {p i 0} fun k hk => ⟨i, hi, (Finset.mem_singleton.1 hk).symm, mi, Or.inl oi⟩) X0 ?_
    have := ti mi
    rw [mj, max_self] at top; push_cast; linarith
  · have c := cnt {p i 0, p j 0} fun k hk => by
      rcases Finset.mem_insert.1 hk with h | h
      · exact ⟨i, hi, h.symm, mi, Or.inl oi⟩
      · exact ⟨j, hj, (Finset.mem_singleton.1 h).symm, mj, Or.inr oj⟩
    rw [Finset.card_pair ij.ne] at c
    refine sixGoalEndsBothShared_powReal (m := 2) c X0 ?_
    have := ti mi
    have := tj mj
    push_cast; linarith

/-- **A move of a robot that sees an end** in the state: a short step to the circle, or a sink over a robot of its column, or between two others of its level. -/
theorem sixGoalEndsBothShared_sight (S : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (hx : x ≠ a ∧ x ≠ b) (so : SeesOpaque p x a ∨ SeesOpaque p x b) (hm : q x ≠ p x) :
    ¬ OnCirc (p a) (p b) (p x) ∧ SixGoalInsideNear p x (q x) ∧ (ρ ≤ q x 0 - p a 0 ∧ ρ ≤ p b 0 - q x 0) ∧ q x 1 < p a 1 ∧ q x 0 ≠ p x 0 ∧ (OnCirc (p a) (p b) (q x) ∨ ((∀ r, p r 0 ≠ p x 0 → 3 * (p x 1 - q x 1) < |p r 0 - p x 0|) ∧
      ((∃ v, (v ≠ a ∧ v ≠ b) ∧ v ≠ x ∧ p v 0 = p x 0 ∧ p v 1 < p x 1 ∧ p v 1 < q x 1) ∨ ∃ k l, (k ≠ a ∧ k ≠ b) ∧ (l ≠ a ∧ l ≠ b) ∧ p k 1 = p x 1 ∧ p l 1 = p x 1 ∧ p k 0 < p x 0 ∧ p x 0 < p l 0))) := by
  obtain ⟨nc, Mv, sd, h⟩ := S.sight R ins hx so hm
  refine ⟨nc, Or.inr Mv.short, sd, Mv.low, Mv.ne, ?_⟩
  rcases h with ⟨h, -⟩ | ⟨re, dr⟩
  · exact Or.inl h
  have xlow := S.H.low x hx.1 hx.2
  rcases re with ⟨v, vx, sv, v0, v1⟩ | ⟨k, l, -, -, k1, l1, k0, l0⟩
  · rcases Mv.kind with ⟨-, -, h⟩ | ⟨h, -⟩
    swap
    · exact absurd h nc
    rcases h with h | ⟨-, h⟩
    · exact Or.inl h
    exact Or.inr ⟨dr, Or.inl ⟨v, sixGoalEndsBothMove_inner S.H (v1.trans xlow), vx, v0, v1, h v vx sv v0 v1⟩⟩
  · exact Or.inr ⟨dr, Or.inr ⟨k, l, sixGoalEndsBothMove_inner S.H (by rw [k1]; exact xlow), sixGoalEndsBothMove_inner S.H (by rw [l1]; exact xlow), k1, l1, k0, l0⟩⟩

/-- A weakly outermost robot sees an end. -/
theorem sixGoalEndsBothShared_sees (hp : Function.Injective p) (H : Pair (-1) p a b) (hv : v ≠ a ∧ v ≠ b) (o : SixGoalEndsBothSharedOuter p (fiveQuietInner a b) v) : SeesOpaque p v a ∨ SeesOpaque p v b := by
  rcases o with o | o
  · exact Or.inl (sixGoalEndsShared_sees hp H hv fun w w1 w2 => by linarith [o w (fiveQuiet_inner.2 ⟨w1, w2⟩)])
  · exact Or.inr (sixGoalEndsShared_sees hp (Pair.swap H) hv.symm fun w w1 w2 => by linarith [o w (fiveQuiet_inner.2 ⟨w2, w1⟩)])

/-- In the column of a weakly outermost robot that moves two robots part, or one arrives on the circle. -/
theorem sixGoalEndsBothShared_token (T : SixGoalEndsBothMoveAt W δ ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (hS : ∀ w, (w ≠ a ∧ w ≠ b) → p w 0 = p v 0 → w ∈ S) (sub : ∀ w ∈ S, w ≠ a ∧ w ≠ b)
    (hv : v ≠ a ∧ v ≠ b) (hm : q v ≠ p v) (o : SixGoalEndsBothSharedOuter p (fiveQuietInner a b) v) : (∃ w ∈ S, p w 0 = p v 0 ∧ q w 0 ≠ q v 0) ∨ ∃ w ∈ S, p w 0 = p v 0 ∧ OnCirc (p a) (p b) (q w) ∧ ¬ OnCirc (p a) (p b) (p w) := by
  refine or_iff_not_imp_left.2 fun no => ?_
  push Not at no
  obtain ⟨u, hu, low⟩ := (S.filter fun w => p w 0 = p v 0).exists_min_image (fun w => p w 1) ⟨v, Finset.mem_filter.2 ⟨hS v hv rfl, rfl⟩⟩
  obtain ⟨uS, u0⟩ := Finset.mem_filter.1 hu
  have hu := sub u uS
  have ne := (sixGoalEndsBothShared_sight T R ins hv (sixGoalEndsBothShared_sees R.inj T.H hv o) hm).2.2.2.2.1
  have mu : q u ≠ p u := fun h => ne (by rw [← no u uS u0, h, u0])
  have ou : SixGoalEndsBothSharedOuter p (fiveQuietInner a b) u := by unfold SixGoalEndsBothSharedOuter at o ⊢; rw [u0]; exact o
  obtain ⟨nc, -, -, -, -, h⟩ := sixGoalEndsBothShared_sight T R ins hu (sixGoalEndsBothShared_sees R.inj T.H hu ou) mu
  rcases h with h | ⟨-, ⟨w, hw, -, w0, w1, -⟩ | ⟨k, l, hk, hl, -, -, k0, l0⟩⟩
  · exact ⟨u, uS, u0, h, nc⟩
  · exact absurd (low w (Finset.mem_filter.2 ⟨hS w hw (w0.trans u0), w0.trans u0⟩)) (not_le.2 w1)
  · rcases ou with ou | ou
    · exact absurd (ou k (fiveQuiet_inner.2 hk)) (not_le.2 k0)
    · exact absurd (ou l (fiveQuiet_inner.2 hl)) (not_le.2 l0)

end Width

/-! ## While no long step was made -/

section Short

variable {n m : ℕ} {p q p0 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {W ρ X : ℝ} {a b g k l u v w x y z : Fin n} {S : Finset (Fin n)} {A B : P} {D C : ℕ}

/-- The number of columns plus the number of robots on the circle, for the robots between the ends. -/
def sixGoalEndsBothSharedCnt (p : Config n) (a b : Fin n) : ℕ := sixGoalEndsBothSharedCols p (fiveQuietInner a b) + sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)

/-- How much deeper than at first a robot strictly inside can be with `D` columns and `C` robots on the circle, in units of `W`, before a long step. -/
def sixGoalEndsBothSharedE (D C : ℕ) : ℝ := if D ≤ 2 then 0 else if D = 3 then (if C = 0 then 8 / 9 else 32 / 27) else if C = 0 then 32 / 27 else 544 / 243

theorem sixGoalEndsBothShared_eMono {D' C' : ℕ} (h : D ≤ D') (h' : C ≤ C') : sixGoalEndsBothSharedE D C ≤ sixGoalEndsBothSharedE D' C' := by
  unfold sixGoalEndsBothSharedE
  split_ifs <;> first | omega | norm_num

theorem sixGoalEndsBothShared_eTop : sixGoalEndsBothSharedE D C ≤ 544 / 243 := by
  unfold sixGoalEndsBothSharedE
  split_ifs <;> norm_num

theorem sixGoalEndsBothShared_eBlind (h : 3 ≤ D) (h' : D ≤ 4) (hC : C ≤ 1) : 3 / 8 * (4 / 3 : ℝ) ^ (D + C) ≤ sixGoalEndsBothSharedE D C := by
  interval_cases D <;> interval_cases C <;> norm_num [sixGoalEndsBothSharedE]

theorem sixGoalEndsBothShared_eMate (h : 2 ≤ D) (h' : D ≤ 3) (hC : 1 ≤ C) (hC' : C ≤ 3) : sixGoalEndsBothSharedE D C + 3 / 16 * (4 / 3 : ℝ) ^ (D + C) ≤ sixGoalEndsBothSharedE (D + 1) C := by
  interval_cases D <;> interval_cases C <;> norm_num [sixGoalEndsBothSharedE]

/-- The number of robots of the circle that were in the column of `v` at first and are not in it now. -/
def sixGoalEndsBothSharedMates (p0 p : Config n) (a b v : Fin n) : ℕ := ((fiveQuietInner a b).filter fun g => OnCirc (p a) (p b) (p g) ∧ p0 g 0 = p0 v 0 ∧ p g 0 ≠ p v 0).card

/-- **The state of the four robots before a long step**: different first columns keep their order, and they are not all one; the width is bounded by the number of columns and of robots of the circle; a loose outermost robot is deeper than at first only by the robots of the circle of its first column;
and all loose robots are bounded by `sixGoalEndsBothSharedE`. -/
structure SixGoalEndsBothSharedShort (W : ℝ) (p0 p : Config n) (a b : Fin n) : Prop where
  ord : ∀ v ∈ fiveQuietInner a b, ∀ w ∈ fiveQuietInner a b, p0 v 0 < p0 w 0 → p v 0 < p w 0
  two : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, p0 v 0 < p0 w 0
  wide : ∀ v ∈ fiveQuietInner a b, ∀ w ∈ fiveQuietInner a b, p v 0 - p w 0 ≤ 9 / 16 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W
  outer : ∀ v, SixGoalReturnsLoose p a b v → SixGoalEndsBothSharedOuter p (fiveQuietInner a b) v → p a 1 - p v 1 ≤ 3 / 2 * W + sixGoalEndsBothSharedMates p0 p a b v * (256 / 243 * W)
  low : ∀ v, SixGoalReturnsLoose p a b v → p a 1 - p v 1 ≤ 3 / 2 * W + sixGoalEndsBothSharedE (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) (sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) * W

/-- Robots of `T` that are not on the circle. -/
theorem sixGoalEndsBothShared_onLe {T : Finset (Fin n)} (four : (fiveQuietInner a b).card = 4) (sub : T ⊆ fiveQuietInner a b) (nc : ∀ v ∈ T, ¬ OnCirc A B (p v)) : sixGoalEndsBothSharedOn A B p (fiveQuietInner a b) + T.card ≤ 4 := by
  unfold sixGoalEndsBothSharedOn
  rw [← four, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) sub)
  · rw [Finset.disjoint_left]; exact fun v h h' => nc v h' (Finset.mem_filter.1 h).2

theorem sixGoalEndsBothShared_colsLe (four : (fiveQuietInner a b).card = 4) : sixGoalEndsBothSharedCols p (fiveQuietInner a b) ≤ 4 := four ▸ Finset.card_image_le

/-- With a shared column there are at most three columns. -/
theorem sixGoalEndsBothShared_colsLt (four : (fiveQuietInner a b).card = 4) (hv : v ≠ a ∧ v ≠ b) (hw : w ≠ a ∧ w ≠ b) (vw : v ≠ w) (e : p v 0 = p w 0) : sixGoalEndsBothSharedCols p (fiveQuietInner a b) ≤ 3 := by
  have h := sixGoalEndsBothShared_colsLe (p := p) four
  by_contra no
  have : sixGoalEndsBothSharedCols p (fiveQuietInner a b) = (fiveQuietInner a b).card := by omega
  exact vw (Finset.card_image_iff.1 this (Finset.mem_coe.2 (fiveQuiet_inner.2 hv)) (Finset.mem_coe.2 (fiveQuiet_inner.2 hw)) e)

theorem sixGoalEndsBothShared_colsTwo (hv : v ∈ S) (hw : w ∈ S) (h : p v 0 ≠ p w 0) : 2 ≤ sixGoalEndsBothSharedCols p S :=
  Finset.one_lt_card.2 ⟨p v 0, Finset.mem_image_of_mem _ hv, p w 0, Finset.mem_image_of_mem _ hw, h⟩

theorem sixGoalEndsBothShared_colsThree (hk : k ∈ S) (hx : x ∈ S) (hl : l ∈ S) (h : p k 0 < p x 0) (h' : p x 0 < p l 0) : 3 ≤ sixGoalEndsBothSharedCols p S :=
  Finset.two_lt_card.2 ⟨p k 0, Finset.mem_image_of_mem _ hk, p x 0, Finset.mem_image_of_mem _ hx, p l 0, Finset.mem_image_of_mem _ hl, h.ne, (h.trans h').ne, h'.ne⟩

/-- Short steps lose no column and no robot of the circle, and a column that parts counts. -/
theorem sixGoalEndsBothShared_mono (near : ∀ v ∈ S, SixGoalInsideNear p v (q v)) (rest : ∀ v ∈ S, OnCirc A B (p v) → OnCirc A B (q v)) :
    sixGoalEndsBothSharedCols p S ≤ sixGoalEndsBothSharedCols q S ∧ sixGoalEndsBothSharedOn A B p S ≤ sixGoalEndsBothSharedOn A B q S ∧
      ∀ v ∈ S, ∀ w ∈ S, p v 0 = p w 0 → q v 0 ≠ q w 0 → sixGoalEndsBothSharedCols p S + 1 ≤ sixGoalEndsBothSharedCols q S := by
  have sep : ∀ v ∈ S, ∀ w ∈ S, p v 0 ≠ p w 0 → q v 0 ≠ q w 0 := fun v hv w hw h => sixGoalEndsBothMove_apart (near v hv) (near w hw) h
  have key := fun M hM tok => sixGoalEndsBothShared_count (S := S) (f := fun v => p v 0) (g := fun v => q v 0) (c := fun _ => False) (c' := fun _ => False) sep (fun _ _ h => h) (M := M) hM tok
  refine ⟨?_, Finset.card_le_card fun v hv => ?_, fun v hv w hw e ne => ?_⟩
  · simpa [sixGoalEndsBothSharedCols] using key ∅ (by simp) (by simp)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv; exact Finset.mem_filter.2 ⟨h1, rest v h1 h2⟩
  · simpa [sixGoalEndsBothSharedCols] using key {p v 0} (fun k hk => by rw [Finset.mem_singleton.1 hk]; exact Finset.mem_image_of_mem _ hv) fun k hk => Or.inl ⟨v, hv, w, hw, (Finset.mem_singleton.1 hk).symm, by rw [Finset.mem_singleton.1 hk]; exact e.symm, ne⟩

/-- The first column of a leftmost robot is not that of a rightmost one. -/
theorem SixGoalEndsBothSharedShort.spread (K : SixGoalEndsBothSharedShort W p0 p a b) (hv : v ∈ fiveQuietInner a b) (hw : w ∈ fiveQuietInner a b) (h : ∀ u ∈ fiveQuietInner a b, p v 0 ≤ p u 0) (h' : ∀ u ∈ fiveQuietInner a b, p u 0 ≤ p w 0) : p0 v 0 ≠ p0 w 0 := fun e => by
  have mono : ∀ {u t}, u ∈ fiveQuietInner a b → t ∈ fiveQuietInner a b → p u 0 ≤ p t 0 → p0 u 0 ≤ p0 t 0 := fun {u t} hu ht h => by
    by_contra no; exact absurd h (not_le.2 (K.ord t ht u hu (not_le.1 no)))
  obtain ⟨x, hx, y, hy, lt⟩ := K.two
  linarith [mono hv hx (h x hx), mono hy hw (h' y hy)]

theorem SixGoalEndsBothSharedShort.top (K : SixGoalEndsBothSharedShort W p0 p a b) (W0 : 0 < W) (hv : SixGoalReturnsLoose p a b v) : p a 1 - p v 1 ≤ 3 / 2 * W + 544 / 243 * W := by
  have := K.low v hv
  have := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_eTop (D := sixGoalEndsBothSharedCols p (fiveQuietInner a b)) (C := sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b))) W0.le
  linarith

/-- **Two level robots on both sides of a third one, one of them loose**: both are loose, and not deeper than at first, if the third one is not on the circle. -/
theorem SixGoalEndsBothSharedShort.level (K : SixGoalEndsBothSharedShort W p0 p a b) (T : SixGoalEndsBothMoveAt W (23 / 10 * W) ρ p0 p a b) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) (hk : k ≠ a ∧ k ≠ b) (hl : l ≠ a ∧ l ≠ b) (kx : p k 0 < p x 0) (xl : p x 0 < p l 0)
    (lev : p k 1 = p l 1) (one : SixGoalReturnsLoose p a b k ∨ SixGoalReturnsLoose p a b l) : (SixGoalReturnsLoose p a b k ∧ SixGoalReturnsLoose p a b l) ∧ p a 1 - p k 1 ≤ 3 / 2 * W + (if OnCirc (p a) (p b) (p x) then 1 else 0) * (256 / 243 * W) := by
  have W0 := T.W0
  have lk : SixGoalReturnsLoose p a b k ∧ SixGoalReturnsLoose p a b l := by
    rcases one with h | h
    · refine ⟨h, T.loose hl fun hC => ?_⟩
      have := T.deep hl hC; have := K.top W0 h; linarith
    · refine ⟨T.loose hk fun hC => ?_, h⟩
      have := T.deep hk hC; have := K.top W0 h; linarith
  refine ⟨lk, ?_⟩
  obtain ⟨lk, ll⟩ := lk
  have ne0 : ∀ {v w : Fin n}, p v 0 < p w 0 → v ≠ w := fun h e => by rw [e] at h; exact lt_irrefl _ h
  obtain ⟨r, hr, rx, rk, rl, all⟩ := sixGoalInsideMoves_fourth four hx hk hl (ne0 kx).symm (ne0 xl) (ne0 (kx.trans xl))
  have ix := fiveQuiet_inner.2 hx
  have ik := fiveQuiet_inner.2 hk
  have il := fiveQuiet_inner.2 hl
  have ir := fiveQuiet_inner.2 hr
  have fin : ∀ {v}, SixGoalReturnsLoose p a b v → SixGoalEndsBothSharedOuter p (fiveQuietInner a b) v → (∀ g, (g ≠ a ∧ g ≠ b) → OnCirc (p a) (p b) (p g) → p0 g 0 = p0 v 0 → p g 0 ≠ p v 0 → g = x) →
      p a 1 - p v 1 ≤ 3 / 2 * W + (if OnCirc (p a) (p b) (p x) then 1 else 0) * (256 / 243 * W) := fun {v} lv ov h => by
    refine (K.outer v lv ov).trans ?_
    have : sixGoalEndsBothSharedMates p0 p a b v ≤ if OnCirc (p a) (p b) (p x) then 1 else 0 := by
      have sub : ((fiveQuietInner a b).filter fun g => OnCirc (p a) (p b) (p g) ∧ p0 g 0 = p0 v 0 ∧ p g 0 ≠ p v 0) ⊆ if OnCirc (p a) (p b) (p x) then {x} else ∅ := fun g hg => by
        obtain ⟨h0, h1, h2, h3⟩ := Finset.mem_filter.1 hg
        have e := h g (fiveQuiet_inner.1 h0) h1 h2 h3
        rw [e] at h1; rw [ite_eq_left h1, e]; exact Finset.mem_singleton_self x
      refine (Finset.card_le_card sub).trans ?_
      split_ifs <;> simp
    have : (sixGoalEndsBothSharedMates p0 p a b v : ℝ) ≤ if OnCirc (p a) (p b) (p x) then 1 else 0 := by
      have := (Nat.cast_le (α := ℝ)).2 this
      refine this.trans (le_of_eq ?_)
      split_ifs <;> simp
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ 256 / 243 * W by linarith)
    linarith
  rcases lt_or_ge (p r 0) (p k 0) with h | h
  · have o : ∀ u ∈ fiveQuietInner a b, p u 0 ≤ p l 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
    have o' : ∀ u ∈ fiveQuietInner a b, p r 0 ≤ p u 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
    rw [lev]
    refine fin ll (Or.inr o) fun g hg g1 g2 g3 => ?_
    rcases all g hg with e | e | e | e
    · exact e
    · exact absurd (e ▸ g1) lk.2.2
    · exact absurd (by rw [e]) g3
    · exact absurd (e ▸ g2) (K.spread ir il o' o)
  rcases lt_or_ge (p l 0) (p r 0) with h' | h'
  · have o : ∀ u ∈ fiveQuietInner a b, p u 0 ≤ p r 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
    have o' : ∀ u ∈ fiveQuietInner a b, p k 0 ≤ p u 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
    refine fin lk (Or.inl o') fun g hg g1 g2 g3 => ?_
    rcases all g hg with e | e | e | e
    · exact e
    · exact absurd (by rw [e]) g3
    · exact absurd (e ▸ g1) ll.2.2
    · exact absurd (e ▸ g2).symm (K.spread ik ir o' o)
  have o : ∀ u ∈ fiveQuietInner a b, p u 0 ≤ p l 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
  have o' : ∀ u ∈ fiveQuietInner a b, p k 0 ≤ p u 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
  have sp := K.spread ik il o' o
  by_cases e0 : p0 r 0 = p0 k 0
  · rw [lev]
    refine fin ll (Or.inr o) fun g hg g1 g2 g3 => ?_
    rcases all g hg with e | e | e | e
    · exact e
    · exact absurd (e ▸ g1) lk.2.2
    · exact absurd (by rw [e]) g3
    · rw [e, e0] at g2; exact absurd g2 sp
  · refine fin lk (Or.inl o') fun g hg g1 g2 g3 => ?_
    rcases all g hg with e | e | e | e
    · exact e
    · exact absurd (by rw [e]) g3
    · exact absurd (e ▸ g1) ll.2.2
    · exact absurd (e ▸ g2) e0

theorem sixGoalEndsBothShared_powLe {N M : ℕ} (W0 : 0 < W) (h : N ≤ M) : (4 / 3 : ℝ) ^ N * W ≤ (4 / 3 : ℝ) ^ M * W := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) W0.le

/-- **A robot that sees neither end** and moves before a long step: it is loose, at least two others are loose, and it lands between two robots and not deep. -/
theorem SixGoalEndsBothSharedShort.blind (K : SixGoalEndsBothSharedShort W p0 p a b) (T : SixGoalEndsBothMoveAt W (23 / 10 * W) ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) (na : ¬ SeesOpaque p x a) (nb : ¬ SeesOpaque p x b) (hm : q x ≠ p x) :
    SixGoalReturnsLoose p a b x ∧ sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) ≤ 1 ∧ 3 ≤ sixGoalEndsBothSharedCols p (fiveQuietInner a b) ∧ p a 1 - q x 1 ≤ 3 / 2 * W + 3 / 8 * ((4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W) ∧ q x 1 < p a 1 ∧
      ∃ k l, (k ≠ a ∧ k ≠ b) ∧ (l ≠ a ∧ l ≠ b) ∧ p k 0 ≤ q x 0 ∧ q x 0 ≤ p l 0 := by
  have hp := R.inj
  have H := T.H
  have W0 := T.W0
  have hm' : step5 χ n m col τ s p x ≠ p x := by rw [← R.at' x]; exact hm
  obtain ⟨g, g', lg, lg', gx, gx', gg, -, -, B, B'⟩ := sixGoalReturns_blind hp H hx.1 hx.2 na nb (T.D x hx.1 hx.2)
  have one : ∀ {k l : Fin n}, (k ≠ a ∧ k ≠ b) → (l ≠ a ∧ l ≠ b) → k ≠ x → l ≠ x → k ≠ l → SixGoalReturnsLoose p a b k ∨ SixGoalReturnsLoose p a b l := fun {k l} hk hl kx lx kl => by
    by_contra no
    obtain ⟨n1, n2⟩ := not_or.1 no
    exact sixGoalCircle_five four.le (fiveQuiet_inner.2 hx) (fiveQuiet_inner.2 hk) (fiveQuiet_inner.2 hl) (fiveQuiet_inner.2 lg.1) (fiveQuiet_inner.2 lg'.1) kx.symm lx.symm gx.symm gx'.symm kl (fun h => n1 (h ▸ lg)) (fun h => n1 (h ▸ lg')) (fun h => n2 (h ▸ lg)) (fun h => n2 (h ▸ lg')) gg
  have ne0 : ∀ {v w : Fin n}, p v 0 < p w 0 → v ≠ w := fun h e => by rw [e] at h; exact lt_irrefl _ h
  obtain ⟨k, hk, l, hl, k0, l0, lev, up, dn, land⟩ := sixGoalEndsNever_blind (m := m) (col := col) (τ := τ) R.ch hp R.sg H four.le (fiveQuiet_inner.2 hx) na nb hm'
  have ck := fiveQuiet_inner.1 hk
  have cl := fiveQuiet_inner.1 hl
  have kl := H.low k ck.1 ck.2
  obtain ⟨k', r', h, h', Q⟩ := sixGoalInsideMoves_blind (m := m) (col := col) (τ := τ) R.ch hp H four.le R.sg (T.D x hx.1 hx.2) hx.1 hx.2 na nb hm' (dn.trans kl)
  have c1 : p k' 0 < p x 0 := by linarith [Q.T.ck]
  have c2 : p x 0 < p r' 0 := by linarith [Q.T.cr]
  have kd := (K.level T four hx ck cl k0 l0 lev (one ck cl (ne0 k0) (ne0 l0).symm (ne0 (k0.trans l0)))).2
  have kd' := (K.level T four hx Q.ki Q.ri c1 c2 Q.T.lev (one Q.ki Q.ri Q.T.nk Q.T.nr (ne0 (c1.trans c2)))).2
  obtain ⟨-, -, xd⟩ := sixGoalEndsBothMove_overReal Q.T.lev (c1.trans c2) Q.disc
  have w1 := K.wide l hl k hk
  have w2 := K.wide r' (fiveQuiet_inner.2 Q.ri) k' (fiveQuiet_inner.2 Q.ki)
  have cols := sixGoalEndsBothShared_colsLe (p := p) four
  -- the robot is not on the circle
  have nc : ¬ OnCirc (p a) (p b) (p x) := fun hC => by
    have c := sixGoalEndsBothShared_onLe (A := p a) (B := p b) (p := p) (T := {g, g'}) four (fun v hv => by rcases Finset.mem_insert.1 hv with h | h; exacts [h ▸ fiveQuiet_inner.2 lg.1, Finset.mem_singleton.1 h ▸ fiveQuiet_inner.2 lg'.1])
      fun v hv => by rcases Finset.mem_insert.1 hv with h | h; exacts [h ▸ lg.2.2, Finset.mem_singleton.1 h ▸ lg'.2.2]
    rw [Finset.card_pair gg] at c
    have := sixGoalEndsBothShared_powLe W0 (show sixGoalEndsBothSharedCnt p a b ≤ 6 by unfold sixGoalEndsBothSharedCnt; omega)
    have dp := T.deep hx hC
    rw [ite_eq_left hC] at kd'
    norm_num at this
    linarith
  have lx := T.loose hx nc
  rw [ite_eq_right nc] at kd kd'
  have c := sixGoalEndsBothShared_onLe (A := p a) (B := p b) (p := p) (T := {x, g, g'}) four
    (fun v hv => by rcases Finset.mem_insert.1 hv with h | hv; exact h ▸ fiveQuiet_inner.2 hx; rcases Finset.mem_insert.1 hv with h | h; exacts [h ▸ fiveQuiet_inner.2 lg.1, Finset.mem_singleton.1 h ▸ fiveQuiet_inner.2 lg'.1])
    fun v hv => by rcases Finset.mem_insert.1 hv with h | hv; exact h ▸ nc; rcases Finset.mem_insert.1 hv with h | h; exacts [h ▸ lg.2.2, Finset.mem_singleton.1 h ▸ lg'.2.2]
  rw [Finset.card_eq_three.2 ⟨x, g, g', gx.symm, gx'.symm, gg, rfl⟩] at c
  rw [← R.at' x] at dn land
  refine ⟨lx, by omega, sixGoalEndsBothShared_colsThree hk (fiveQuiet_inner.2 hx) hl k0 l0, ?_, dn.trans kl, k, l, ck, cl, ?_⟩
  · rcases land with D | ⟨-, Z⟩
    · obtain ⟨-, -, d⟩ := sixGoalEndsBothMove_overReal lev (k0.trans l0) D
      linarith
    · have d1 := Z.deep k (ne_of_lt k0)
      have d2 := Z.deep l (ne_of_gt l0)
      rw [abs_of_neg (by linarith)] at d1
      rw [abs_of_pos (by linarith)] at d2
      linarith
  · rcases land with D | ⟨-, Z⟩
    · obtain ⟨d1, d2, -⟩ := sixGoalEndsBothMove_overReal lev (k0.trans l0) D
      exact ⟨d1, d2⟩
    · have w1 := Z.wide k (ne_of_lt k0)
      have w2 := Z.wide l (ne_of_gt l0)
      rw [abs_of_neg (show p k 0 - p x 0 < 0 by linarith)] at w1
      rw [abs_of_pos (show 0 < p l 0 - p x 0 by linarith)] at w2
      have := le_abs_self (q x 0 - p x 0)
      have := neg_le_abs (q x 0 - p x 0)
      constructor <;> linarith

/-- **The landings of one round** before a long step was made: on the circle; or not deeper than the bound; or a sink over a robot of the circle in the same column. -/
theorem SixGoalEndsBothSharedShort.land (K : SixGoalEndsBothSharedShort W p0 p a b) (T : SixGoalEndsBothMoveAt W (23 / 10 * W) ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) (hm : q x ≠ p x) :
    ¬ OnCirc (p a) (p b) (p x) ∧ (ρ ≤ q x 0 - p a 0 ∧ ρ ≤ p b 0 - q x 0) ∧ q x 1 < p a 1 ∧ (OnCirc (p a) (p b) (q x) ∨
      p a 1 - q x 1 ≤ 3 / 2 * W + sixGoalEndsBothSharedE (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) (sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) * W ∨
      ∃ u, (u ≠ a ∧ u ≠ b) ∧ u ≠ x ∧ OnCirc (p a) (p b) (p u) ∧ p u 0 = p x 0 ∧ q x 0 ≠ p x 0 ∧ sixGoalEndsBothSharedCols p (fiveQuietInner a b) ≤ 3 ∧ p x 1 - q x 1 ≤ 3 / 16 * ((4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W) ∧
        p a 1 - q x 1 ≤ 3 / 2 * W + sixGoalEndsBothSharedE (sixGoalEndsBothSharedCols p (fiveQuietInner a b) + 1) (sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) * W) := by
  have W0 := T.W0
  have cols := sixGoalEndsBothShared_colsLe (p := p) four
  have ix := fiveQuiet_inner.2 hx
  have Y0 : 0 < (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W := by positivity
  by_cases so : SeesOpaque p x a ∨ SeesOpaque p x b
  swap
  · obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨lx, h1, h2, h3, h4, k, l, hk, hl, h5, h6⟩ := K.blind T R four hx na nb hm
    refine ⟨lx.2.2, ⟨by linarith [(T.side k hk.1 hk.2).1], by linarith [(T.side l hl.1 hl.2).2]⟩, h4, Or.inr (Or.inl (h3.trans ?_))⟩
    have := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_eBlind h2 cols h1) W0.le
    unfold sixGoalEndsBothSharedCnt; linarith
  obtain ⟨nc, -, sd, dn, ne, h⟩ := sixGoalEndsBothShared_sight T R ins hx so hm
  refine ⟨nc, sd, dn, h.imp_right ?_⟩
  have lx := T.loose hx nc
  have dx := K.low x lx
  rintro ⟨dr, ⟨u, hu, ux, u0, u1, u2⟩ | ⟨k, l, hk, hl, k1, l1, k0, l0⟩⟩
  · by_cases uc : OnCirc (p a) (p b) (p u)
    · obtain ⟨v, hv, w, hw, vw⟩ := K.two
      have vw := K.ord v hv w hw vw
      have dw : p x 1 - q x 1 ≤ 3 / 16 * ((4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W) := by
        have key : ∀ r ∈ fiveQuietInner a b, p r 0 ≠ p x 0 → p x 1 - q x 1 ≤ 3 / 16 * ((4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W) := fun r hr h => by
          have h1 := dr r h
          have h2 : |p r 0 - p x 0| ≤ 9 / 16 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W := abs_le.2 ⟨by linarith [K.wide x ix r hr], K.wide r hr x ix⟩
          linarith
        by_cases h : p v 0 = p x 0
        · exact key w hw (by rw [← h]; exact vw.ne')
        · exact key v hv h
      have c3 := sixGoalEndsBothShared_colsLt four hu hx ux u0
      have c2 := sixGoalEndsBothShared_colsTwo hv hw vw.ne
      have o1 : 1 ≤ sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨fiveQuiet_inner.2 hu, uc⟩⟩
      have o3 := sixGoalEndsBothShared_onLe (A := p a) (B := p b) (p := p) (T := {x}) four (Finset.singleton_subset_iff.2 ix) fun v hv => Finset.mem_singleton.1 hv ▸ nc
      rw [Finset.card_singleton] at o3
      refine Or.inr ⟨u, hu, ux, uc, u0, ne, c3, dw, ?_⟩
      have := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_eMate c2 c3 o1 (by omega)) W0.le
      unfold sixGoalEndsBothSharedCnt at dw
      linarith
    · have := K.low u (T.loose hu uc)
      exact Or.inl (by linarith)
  · left
    have xlow := T.H.low x hx.1 hx.2
    have lk : SixGoalReturnsLoose p a b k := T.loose hk fun h => by have := T.deep hk h; have := K.top W0 lx; linarith
    obtain ⟨⟨-, ll⟩, d⟩ := K.level T four hx hk hl k0 l0 (k1.trans l1.symm) (Or.inl lk)
    rw [ite_eq_right nc] at d
    have ne0 : ∀ {v w : Fin n}, p v 0 < p w 0 → v ≠ w := fun h e => by rw [e] at h; exact lt_irrefl _ h
    have c := sixGoalEndsBothShared_onLe (A := p a) (B := p b) (p := p) (T := {k, x, l}) four
      (fun v hv => by rcases Finset.mem_insert.1 hv with h | hv; exact h ▸ fiveQuiet_inner.2 hk; rcases Finset.mem_insert.1 hv with h | h; exacts [h ▸ ix, Finset.mem_singleton.1 h ▸ fiveQuiet_inner.2 hl])
      fun v hv => by rcases Finset.mem_insert.1 hv with h | hv; exact h ▸ lk.2.2; rcases Finset.mem_insert.1 hv with h | h; exacts [h ▸ nc, Finset.mem_singleton.1 h ▸ ll.2.2]
    rw [Finset.card_eq_three.2 ⟨k, x, l, ne0 k0, ne0 (k0.trans l0), ne0 l0, rfl⟩] at c
    have := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_eBlind (sixGoalEndsBothShared_colsThree (fiveQuiet_inner.2 hk) ix (fiveQuiet_inner.2 hl) k0 l0) cols (show sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) ≤ 1 by omega)) W0.le
    have w := K.wide l (fiveQuiet_inner.2 hl) k (fiveQuiet_inner.2 hk)
    have d1 := dr k (ne_of_lt k0)
    have d2 := dr l (ne_of_gt l0)
    rw [abs_of_neg (by linarith)] at d1
    rw [abs_of_pos (by linarith)] at d2
    unfold sixGoalEndsBothSharedCnt at w Y0
    linarith

/-- **Nobody leaves the disc in this round**, and all landings are in the middle. -/
theorem SixGoalEndsBothSharedShort.stays (K : SixGoalEndsBothSharedShort W p0 p a b) (T : SixGoalEndsBothMoveAt W (23 / 10 * W) ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) :
    InDisc (p a) (p b) (q x) ∧ (ρ ≤ q x 0 - p a 0 ∧ ρ ≤ p b 0 - q x 0) := by
  have W0 := T.W0
  by_cases hm : q x = p x
  · rw [hm]; exact ⟨T.D x hx.1 hx.2, T.side x hx.1 hx.2⟩
  obtain ⟨-, sd, dn, h⟩ := K.land T R ins four hx hm
  refine ⟨?_, sd⟩
  have key : ∀ {D C}, p a 1 - q x 1 ≤ 3 / 2 * W + sixGoalEndsBothSharedE D C * W → InDisc (p a) (p b) (q x) := fun {D C} h => by
    have := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_eTop (D := D) (C := C)) W0.le
    exact (T.shallow sd.1 sd.2 dn (by linarith)).1
  rcases h with h | h | ⟨-, -, -, -, -, -, -, -, h⟩
  · exact le_of_eq h
  · exact key h
  · exact key h

/-- **One round with short steps.** -/
theorem SixGoalEndsBothSharedShort.next (K : SixGoalEndsBothSharedShort W p0 p a b) (T : SixGoalEndsBothMoveAt W (23 / 10 * W) ρ p0 p a b) (Cl : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalInsideNear p v (q v)) : SixGoalEndsBothSharedShort W p0 q a b := by
  have W0 := T.W0
  have R := Cl.R
  have cols := sixGoalEndsBothShared_colsLe (p := p) Cl.four
  have rs : ∀ v ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p v) → q v = p v := fun v hv h => by
    by_contra hm; exact (K.land T R Cl.ins Cl.four (fiveQuiet_inner.1 hv) hm).1 h
  have rest : ∀ v ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p v) → OnCirc (p a) (p b) (q v) := fun v hv h => by rw [rs v hv h]; exact h
  have ord : ∀ {v w}, v ∈ fiveQuietInner a b → w ∈ fiveQuietInner a b → p v 0 < p w 0 → q v 0 < q w 0 := fun {v w} hv hw h => by
    have := sixGoalInside_order (Or.inl rfl) (N v hv) (N w hw) (by linarith : (1 : ℝ) * p v 0 < 1 * p w 0)
    linarith
  have sep : ∀ {v w}, v ∈ fiveQuietInner a b → w ∈ fiveQuietInner a b → p v 0 ≠ p w 0 → q v 0 ≠ q w 0 := fun {v w} hv hw h => sixGoalEndsBothMove_apart (N v hv) (N w hw) h
  obtain ⟨m1, m2, m3⟩ := sixGoalEndsBothShared_mono N rest
  obtain ⟨v1, hv1, w1, hw1, two⟩ := K.two
  have two := K.ord v1 hv1 w1 hw1 two
  have back : ∀ {v}, v ∈ fiveQuietInner a b → SixGoalEndsBothSharedOuter q (fiveQuietInner a b) v → SixGoalEndsBothSharedOuter p (fiveQuietInner a b) v := fun {v} hv h =>
    h.imp (fun h w hw => by by_contra no; exact absurd (h w hw) (not_le.2 (ord hw hv (not_le.1 no)))) fun h w hw => by by_contra no; exact absurd (h w hw) (not_le.2 (ord hv hw (not_le.1 no)))
  have same : ∀ {v w}, v ∈ fiveQuietInner a b → w ∈ fiveQuietInner a b → p v 0 = p w 0 → p0 v 0 = p0 w 0 := fun {v w} hv hw h => by
    by_contra ne
    rcases lt_or_gt_of_ne ne with g | g
    · exact (K.ord v hv w hw g).ne h
    · exact (K.ord w hw v hv g).ne' h
  refine ⟨fun v hv w hw h => ord hv hw (K.ord v hv w hw h), K.two, ?_, fun v lv ov => ?_, fun v lv => ?_⟩
  · have G := sixGoalEndsBothShared_grow N rest (fun v hv hm o => sixGoalEndsBothShared_token T R Cl.ins (fun w hw _ => fiveQuiet_inner.2 hw) (fun w hw => fiveQuiet_inner.1 hw) (fiveQuiet_inner.1 hv) hm o) ⟨v1, hv1, w1, hw1, two.ne⟩ K.wide
    intro v hv w hw
    have h := G (q v 0) (q w 0) ⟨v, hv, le_max_right _ _⟩ ⟨w, hw, min_le_right _ _⟩
    have p1 : (0 : ℝ) < (4 / 3 : ℝ) ^ (sixGoalEndsBothSharedCols p (fiveQuietInner a b) + sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) := by positivity
    unfold sixGoalEndsBothSharedCnt at h ⊢
    rw [R.ee, R.ef]
    refine le_of_mul_le_mul_left (h.trans (le_of_eq ?_)) p1
    ring
  · obtain ⟨hv, nc⟩ := Cl.looseQ lv
    have iv := fiveQuiet_inner.2 hv
    have ov' := back iv ov
    rw [R.ee]
    -- the robots of the circle of the first column that have parted stay so
    have mates : ∀ u, u ∈ fiveQuietInner a b → p u 0 = p v 0 → sixGoalEndsBothSharedMates p0 p a b u ≤ sixGoalEndsBothSharedMates p0 q a b v := fun u hu e => Finset.card_le_card fun g hg => by
      obtain ⟨h0, h1, h2, h3⟩ := Finset.mem_filter.1 hg
      exact Finset.mem_filter.2 ⟨h0, by rw [R.ee, R.ef]; exact rest g h0 h1, h2.trans (same hu iv e), sep h0 iv (by rw [← e]; exact h3)⟩
    have up : ∀ {k k' : ℕ}, k ≤ k' → (k : ℝ) * (256 / 243 * W) ≤ k' * (256 / 243 * W) := fun h => mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (by linarith)
    by_cases hm : q v = p v
    · rw [hm] at nc ⊢
      have := K.outer v (T.loose hv nc) ov'
      linarith [up (mates v iv rfl)]
    obtain ⟨nc', -, -, -, ne, h⟩ := sixGoalEndsBothShared_sight T R Cl.ins hv (sixGoalEndsBothShared_sees R.inj T.H hv ov') hm
    have old := K.outer v (T.loose hv nc') ov'
    obtain ⟨dr, ⟨u, hu, uv, u0, u1, u2⟩ | ⟨k, l, hk, hl, -, -, k0, l0⟩⟩ := h.resolve_left nc
    swap
    · rcases ov' with o | o
      · exact absurd (o k (fiveQuiet_inner.2 hk)) (not_le.2 k0)
      · exact absurd (o l (fiveQuiet_inner.2 hl)) (not_le.2 l0)
    have iu := fiveQuiet_inner.2 hu
    by_cases uc : OnCirc (p a) (p b) (p u)
    · have c3 := sixGoalEndsBothShared_colsLt Cl.four hu hv uv u0
      have o3 := sixGoalEndsBothShared_onLe (A := p a) (B := p b) (p := p) (T := {v}) Cl.four (Finset.singleton_subset_iff.2 iv) fun w hw => Finset.mem_singleton.1 hw ▸ nc'
      rw [Finset.card_singleton] at o3
      have pw := sixGoalEndsBothShared_powLe W0 (show sixGoalEndsBothSharedCnt p a b ≤ 6 by unfold sixGoalEndsBothSharedCnt; omega)
      norm_num at pw
      obtain ⟨r, hr, r0⟩ : ∃ r ∈ fiveQuietInner a b, p r 0 ≠ p v 0 := by
        by_cases h : p v1 0 = p v 0
        · exact ⟨w1, hw1, by rw [← h]; exact two.ne'⟩
        · exact ⟨v1, hv1, h⟩
      have h1 := dr r r0
      have h2 : |p r 0 - p v 0| ≤ 9 / 16 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W := abs_le.2 ⟨by linarith [K.wide v iv r hr], K.wide r hr v iv⟩
      have more : sixGoalEndsBothSharedMates p0 p a b v + 1 ≤ sixGoalEndsBothSharedMates p0 q a b v := by
        refine Finset.card_lt_card ⟨fun g hg => ?_, fun h => ?_⟩
        · obtain ⟨h0, h1, h2, h3⟩ := Finset.mem_filter.1 hg
          exact Finset.mem_filter.2 ⟨h0, by rw [R.ee, R.ef]; exact rest g h0 h1, h2, sep h0 iv h3⟩
        · have := h (Finset.mem_filter.2 ⟨iu, by rw [R.ee, R.ef]; exact rest u iu uc, same iu iv u0, by rw [rs u iu uc, u0]; exact ne.symm⟩)
          exact (Finset.mem_filter.1 this).2.2.2 u0
      have := up more
      push_cast at this
      linarith
    · have ou : SixGoalEndsBothSharedOuter p (fiveQuietInner a b) u := by unfold SixGoalEndsBothSharedOuter at ov' ⊢; rw [u0]; exact ov'
      have := K.outer u (T.loose hu uc) ou
      linarith [up (mates u iu u0)]
  · obtain ⟨hv, nc⟩ := Cl.looseQ lv
    have iv := fiveQuiet_inner.2 hv
    rw [R.ee, R.ef]
    have mono : ∀ {D D' C C' : ℕ}, D ≤ D' → C ≤ C' → sixGoalEndsBothSharedE D C * W ≤ sixGoalEndsBothSharedE D' C' * W := fun h h' => mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_eMono h h') W0.le
    by_cases hm : q v = p v
    · rw [hm] at nc ⊢
      linarith [K.low v (T.loose hv nc), mono m1 m2]
    obtain ⟨-, -, -, h⟩ := K.land T R Cl.ins Cl.four hv hm
    rcases h.resolve_left nc with h | ⟨u, hu, ux, uc, u0, ne, -, -, h⟩
    · linarith [mono m1 m2]
    · have := m3 u (fiveQuiet_inner.2 hu) v iv u0 (by rw [rs u (fiveQuiet_inner.2 hu) uc, u0]; exact ne.symm)
      linarith [mono this m2]

end Short

/-! ## A long step, and after it -/

section Late

variable {n m : ℕ} {p q p0 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {W ρ : ℝ} {a b g h h' k r l u v w x y z : Fin n}

/-- **At most one robot of the disc sees neither end**, with four robots between the ends. -/
theorem sixGoalEndsBothShared_oneBlind (H : Pair (-1) p a b) (D : ∀ v, v ≠ a → v ≠ b → InDisc (p a) (p b) (p v)) (hp : Function.Injective p) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) (hz : z ≠ a ∧ z ≠ b)
    (xa : ¬ SeesOpaque p x a) (xb : ¬ SeesOpaque p x b) (za : ¬ SeesOpaque p z a) (zb : ¬ SeesOpaque p z b) : x = z := by
  by_contra xz
  have lev := H.lev
  obtain ⟨i, hi, oi⟩ := (fiveQuietInner a b).exists_min_image (fun v => p v 0) ⟨x, fiveQuiet_inner.2 hx⟩
  obtain ⟨j, hj, oj⟩ := (fiveQuietInner a b).exists_max_image (fun v => p v 0) ⟨x, fiveQuiet_inner.2 hx⟩
  have ci := fiveQuiet_inner.1 hi
  have cj := fiveQuiet_inner.1 hj
  have oi' : ∀ v, v ≠ a ∧ v ≠ b → p i 0 ≤ p v 0 := fun v hv => oi v (fiveQuiet_inner.2 hv)
  have oj' : ∀ v, v ≠ a ∧ v ≠ b → p v 0 ≤ p j 0 := fun v hv => oj v (fiveQuiet_inner.2 hv)
  obtain ⟨g, g', lg, lg', gx, gx', -, -, -, B, B'⟩ := sixGoalReturns_blind hp H hx.1 hx.2 xa xb (D x hx.1 hx.2)
  obtain ⟨h, h', lh, lh', hz', hz'', -, -, -, A, A'⟩ := sixGoalReturns_blind hp H hz.1 hz.2 za zb (D z hz.1 hz.2)
  obtain ⟨xa0, xb0⟩ := fiveQuiet_strict H (fiveQuiet_inner.2 hx)
  obtain ⟨za0, zb0⟩ := fiveQuiet_strict H (fiveQuiet_inner.2 hz)
  have T1 := sixGoalInsideMoves_turnB B
  have T2 := sixGoalInsideMoves_turnB B'
  have T3 := sixGoalInsideMoves_turnB A
  have T4 := sixGoalInsideMoves_turnB A'
  have c1 : p g 0 < p x 0 := by obtain ⟨t, t0, t1, e0, -⟩ := B; nlinarith
  have c2 : p x 0 < p g' 0 := by obtain ⟨t, t0, t1, e0, -⟩ := B'; nlinarith
  have c3 : p h 0 < p z 0 := by obtain ⟨t, t0, t1, e0, -⟩ := A; nlinarith
  have c4 : p z 0 < p h' 0 := by obtain ⟨t, t0, t1, e0, -⟩ := A'; nlinarith
  have xi' : p i 0 < p x 0 := (oi' g lg.1).trans_lt c1
  have zi' : p i 0 < p z 0 := (oi' h lh.1).trans_lt c3
  have xj' : p x 0 < p j 0 := c2.trans_le (oj' g' lg'.1)
  have zj' : p z 0 < p j 0 := c4.trans_le (oj' h' lh'.1)
  have ne0 : ∀ {v w : Fin n}, p v 0 < p w 0 → v ≠ w := fun h e => by rw [e] at h; exact lt_irrefl _ h
  have who : ∀ {y y' g : Fin n}, (y ≠ a ∧ y ≠ b) → (y' ≠ a ∧ y' ≠ b) → y ≠ y' → y ≠ i → y ≠ j → y' ≠ i → y' ≠ j → (g ≠ a ∧ g ≠ b) → g ≠ y → g = i ∨ g = j ∨ g = y' := fun {y y' g} hy hy' yy n1 n2 n3 n4 hg gy => by
    by_contra no
    push Not at no
    exact sixGoalCircle_five four.le (fiveQuiet_inner.2 hy) (fiveQuiet_inner.2 hy') hi hj (fiveQuiet_inner.2 hg) yy n1 n2 gy.symm n3 n4 no.2.2.symm (ne0 (xi'.trans xj')) no.1.symm no.2.1.symm
  have gw := who hx hz xz (ne0 xi').symm (ne0 xj') (ne0 zi').symm (ne0 zj') lg.1 gx
  have gw' := who hx hz xz (ne0 xi').symm (ne0 xj') (ne0 zi').symm (ne0 zj') lg'.1 gx'
  have hw := who hz hx (Ne.symm xz) (ne0 zi').symm (ne0 zj') (ne0 xi').symm (ne0 xj') lh.1 hz'
  have hw' := who hz hx (Ne.symm xz) (ne0 zi').symm (ne0 zj') (ne0 xi').symm (ne0 xj') lh'.1 hz''
  have ia := (fiveQuiet_strict H hi).1
  have jb := (fiveQuiet_strict H hj).2
  have xl := H.low x hx.1 hx.2
  have zl := H.low z hz.1 hz.2
  -- both are on the line through `a`, and on the line through `b`
  have la : (p x 0 - p a 0) * (p z 1 - p a 1) = (p x 1 - p a 1) * (p z 0 - p a 0) := by
    unfold turn at T1 T3
    rcases gw with rfl | rfl | rfl
    · rcases hw with rfl | rfl | rfl
      · have : (p h 0 - p a 0) * ((p x 0 - p a 0) * (p z 1 - p a 1) - (p x 1 - p a 1) * (p z 0 - p a 0)) = 0 := by linear_combination (p x 0 - p a 0) * T3 - (p z 0 - p a 0) * T1
        rcases mul_eq_zero.1 this with h | h <;> linarith
      · linarith
      · linear_combination T3
    · linarith
    · linear_combination -T1
  have lb : (p x 0 - p b 0) * (p z 1 - p a 1) = (p x 1 - p a 1) * (p z 0 - p b 0) := by
    unfold turn at T2 T4
    rw [lev] at T2 T4
    rcases gw' with rfl | rfl | rfl
    · linarith
    · rcases hw' with rfl | rfl | rfl
      · linarith
      · have : (p h' 0 - p b 0) * ((p x 0 - p b 0) * (p z 1 - p a 1) - (p x 1 - p a 1) * (p z 0 - p b 0)) = 0 := by linear_combination (p x 0 - p b 0) * T4 - (p z 0 - p b 0) * T2
        rcases mul_eq_zero.1 this with h | h <;> linarith
      · linear_combination T4
    · linear_combination -T2
  have e1 : p x 1 = p z 1 := by
    have : (p b 0 - p a 0) * (p z 1 - p x 1) = 0 := by linear_combination la - lb
    rcases mul_eq_zero.1 this with h | h <;> linarith
  refine xz (hp (P_ext ?_ e1))
  rw [e1] at la
  have : (p z 1 - p a 1) * (p x 0 - p z 0) = 0 := by linear_combination la
  rcases mul_eq_zero.1 this with h | h <;> linarith

/-- How much deeper than at first a robot strictly inside can be with `D` columns after a long step, in units of `W`. -/
def sixGoalEndsBothSharedL (D : ℕ) : ℝ := if D ≤ 2 then 8 / 9 else if D = 3 then 32 / 27 else 1888 / 729

theorem sixGoalEndsBothShared_lMono {D D' : ℕ} (h : D ≤ D') : sixGoalEndsBothSharedL D ≤ sixGoalEndsBothSharedL D' := by
  unfold sixGoalEndsBothSharedL
  split_ifs <;> first | omega | norm_num

/-- **The state after a long step**: not all robots are in one column; the width is bounded as before, with one factor 4/3 more; a loose robot is bounded by `sixGoalEndsBothSharedL`, or there are three columns, and it is close to the column of a robot of the circle. -/
structure SixGoalEndsBothSharedLate (W : ℝ) (p : Config n) (a b : Fin n) : Prop where
  two : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, p v 0 ≠ p w 0
  wide : ∀ v ∈ fiveQuietInner a b, ∀ w ∈ fiveQuietInner a b, p v 0 - p w 0 ≤ 3 / 4 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W
  low : ∀ v, SixGoalReturnsLoose p a b v → p a 1 - p v 1 ≤ 3 / 2 * W + sixGoalEndsBothSharedL (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) * W ∨
    (sixGoalEndsBothSharedCols p (fiveQuietInner a b) = 3 ∧ p a 1 - p v 1 ≤ 3 / 2 * W + 472 / 243 * W ∧
      ∃ g ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p g) ∧ p g 0 ≠ p v 0 ∧ |p g 0 - p v 0| ≤ 4 / 9 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) * W)

theorem SixGoalEndsBothSharedLate.top (L : SixGoalEndsBothSharedLate W p a b) (W0 : 0 < W) : SixGoalEndsBothMoveLow (23 / 10 * W + 17 / 9 * W) p a b := fun v lv => by
  have t : sixGoalEndsBothSharedL (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) ≤ 1888 / 729 := by unfold sixGoalEndsBothSharedL; split_ifs <;> norm_num
  have := mul_le_mul_of_nonneg_right t W0.le
  rcases L.low v lv with h | ⟨-, h, -⟩ <;> linarith

/-- In the column of a robot that moves two robots part, or one arrives on the circle. -/
theorem SixGoalEndsBothSharedLate.token (L : SixGoalEndsBothSharedLate W p a b) (T : SixGoalEndsBothMoveAt W (23 / 10 * W) ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (dead : SixGoalInsideMovesDead p a b) (hv : v ≠ a ∧ v ≠ b) (hm : q v ≠ p v) :
    (∃ w ∈ fiveQuietInner a b, p w 0 = p v 0 ∧ q w 0 ≠ q v 0) ∨ ∃ w ∈ fiveQuietInner a b, p w 0 = p v 0 ∧ OnCirc (p a) (p b) (q w) ∧ ¬ OnCirc (p a) (p b) (p w) := by
  refine or_iff_not_imp_left.2 fun no => ?_
  push Not at no
  obtain ⟨u, hu, low⟩ := ((fiveQuietInner a b).filter fun w => p w 0 = p v 0).exists_min_image (fun w => p w 1) ⟨v, Finset.mem_filter.2 ⟨fiveQuiet_inner.2 hv, rfl⟩⟩
  obtain ⟨iu, u0⟩ := Finset.mem_filter.1 hu
  have top := L.top T.W0
  have ne := (T.deadLand R ins dead top hv hm).2.1.ne
  have mu : q u ≠ p u := fun h => ne (by rw [← no u iu u0, h, u0])
  obtain ⟨nc, -, -, h⟩ := T.deadLand R ins dead top (fiveQuiet_inner.1 iu) mu
  rcases h with h | ⟨w, hw, -, w0, w1, -⟩
  · exact ⟨u, iu, u0, h, nc⟩
  · exact absurd (low w (Finset.mem_filter.2 ⟨fiveQuiet_inner.2 hw, w0.trans u0⟩)) (not_le.2 w1)

/-- **The landings of one round after a long step**, strictly inside: over a loose robot of the same column, or over one of the circle, and then the bound for the new number of columns holds. -/
theorem SixGoalEndsBothSharedLate.land (L : SixGoalEndsBothSharedLate W p a b) (T : SixGoalEndsBothMoveAt W (23 / 10 * W) ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) (dead : SixGoalInsideMovesDead p a b)
    (hx : x ≠ a ∧ x ≠ b) (hm : q x ≠ p x) (nq : ¬ OnCirc (p a) (p b) (q x)) : ∃ u, (u ≠ a ∧ u ≠ b) ∧ u ≠ x ∧ p u 0 = p x 0 ∧ q x 0 ≠ p x 0 ∧ ((¬ OnCirc (p a) (p b) (p u) ∧ p a 1 - q x 1 ≤ p a 1 - p u 1) ∨
      (OnCirc (p a) (p b) (p u) ∧ ((sixGoalEndsBothSharedCols p (fiveQuietInner a b) = 2 ∧ p a 1 - q x 1 ≤ 3 / 2 * W + 472 / 243 * W ∧ |p u 0 - q x 0| ≤ 4 / 9 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) * W) ∨
        (sixGoalEndsBothSharedCols p (fiveQuietInner a b) = 3 ∧ p a 1 - q x 1 ≤ 3 / 2 * W + 1888 / 729 * W)))) := by
  have W0 := T.W0
  have ix := fiveQuiet_inner.2 hx
  obtain ⟨nc, Mv, -, h⟩ := T.deadLand R ins dead (L.top W0) hx hm
  obtain ⟨u, hu, ux, u0, u1, u2, dr⟩ := h.resolve_left nq
  refine ⟨u, hu, ux, u0, Mv.ne, ?_⟩
  by_cases uc : OnCirc (p a) (p b) (p u)
  swap
  · exact Or.inl ⟨uc, by linarith⟩
  refine Or.inr ⟨uc, ?_⟩
  obtain ⟨v, hv, w, hw, vw⟩ := L.two
  have c3 := sixGoalEndsBothShared_colsLt four hu hx ux u0
  have c2 := sixGoalEndsBothShared_colsTwo hv hw vw
  have o3 := sixGoalEndsBothShared_onLe (A := p a) (B := p b) (p := p) (T := {x}) four (Finset.singleton_subset_iff.2 ix) fun v hv => Finset.mem_singleton.1 hv ▸ nc
  rw [Finset.card_singleton] at o3
  obtain ⟨r, hr, r0⟩ : ∃ r ∈ fiveQuietInner a b, p r 0 ≠ p x 0 := by
    by_cases h : p v 0 = p x 0
    · exact ⟨w, hw, by rw [← h]; exact vw.symm⟩
    · exact ⟨v, hv, h⟩
  have h1 := dr r r0
  have h2 : |p r 0 - p x 0| ≤ 3 / 4 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W := abs_le.2 ⟨by linarith [L.wide x ix r hr], L.wide r hr x ix⟩
  have h3 := Mv.short r r0
  have lx := L.low x (T.loose hx nc)
  rcases (show sixGoalEndsBothSharedCols p (fiveQuietInner a b) = 2 ∨ sixGoalEndsBothSharedCols p (fiveQuietInner a b) = 3 by omega) with c | c
  · left
    have pw := sixGoalEndsBothShared_powLe W0 (show sixGoalEndsBothSharedCnt p a b ≤ 5 by unfold sixGoalEndsBothSharedCnt; omega)
    norm_num at pw
    rw [c] at lx
    have lx := lx.resolve_right fun h => by omega
    norm_num [sixGoalEndsBothSharedL] at lx
    refine ⟨c, by linarith, ?_⟩
    rw [u0, abs_sub_comm]
    unfold sixGoalEndsBothSharedCnt at h2
    rw [c, pow_add] at h2
    norm_num at h2
    linarith
  · right
    refine ⟨c, ?_⟩
    rcases lx with lx | ⟨-, lx, g, hg, gc, g0, g1⟩
    · have pw := sixGoalEndsBothShared_powLe W0 (show sixGoalEndsBothSharedCnt p a b ≤ 6 by unfold sixGoalEndsBothSharedCnt; omega)
      norm_num at pw
      rw [c] at lx
      norm_num [sixGoalEndsBothSharedL] at lx
      linarith
    · have pw := sixGoalEndsBothShared_powLe W0 (show sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) ≤ 3 by omega)
      norm_num at pw
      have := dr g g0
      linarith

/-- **Nobody leaves the disc in a round after a long step**, and all landings are in the middle. -/
theorem SixGoalEndsBothSharedLate.stays (L : SixGoalEndsBothSharedLate W p a b) (T : SixGoalEndsBothMoveAt W (23 / 10 * W) ρ p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) (dead : SixGoalInsideMovesDead p a b)
    (hx : x ≠ a ∧ x ≠ b) : InDisc (p a) (p b) (q x) ∧ (ρ ≤ q x 0 - p a 0 ∧ ρ ≤ p b 0 - q x 0) := by
  have W0 := T.W0
  by_cases hm : q x = p x
  · rw [hm]; exact ⟨T.D x hx.1 hx.2, T.side x hx.1 hx.2⟩
  obtain ⟨-, Mv, sd, -⟩ := T.deadLand R ins dead (L.top W0) hx hm
  refine ⟨?_, sd⟩
  by_cases nq : OnCirc (p a) (p b) (q x)
  · exact le_of_eq nq
  obtain ⟨u, hu, -, -, -, h⟩ := L.land T R ins four dead hx hm nq
  refine (T.shallow sd.1 sd.2 Mv.low ?_).1
  rcases h with ⟨uc, h⟩ | ⟨-, ⟨-, h, -⟩ | ⟨-, h⟩⟩
  · exact h.trans (L.top W0 u (T.loose hu uc))
  · linarith
  · linarith

/-- **One round after a long step.** -/
theorem SixGoalEndsBothSharedLate.next (L : SixGoalEndsBothSharedLate W p a b) (T : SixGoalEndsBothMoveAt W (23 / 10 * W) ρ p0 p a b) (Cl : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (dead : SixGoalInsideMovesDead p a b) : SixGoalEndsBothSharedLate W q a b := by
  have W0 := T.W0
  have R := Cl.R
  have N : ∀ v ∈ fiveQuietInner a b, SixGoalInsideNear p v (q v) := fun v hv => Cl.near dead.1 (fiveQuiet_inner.1 hv)
  have cols := sixGoalEndsBothShared_colsLe (p := q) Cl.four
  have rs : ∀ v ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p v) → q v = p v := fun v hv h => by
    by_contra hm; exact (T.deadLand R Cl.ins dead (L.top W0) (fiveQuiet_inner.1 hv) hm).1 h
  have rest : ∀ v ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p v) → OnCirc (p a) (p b) (q v) := fun v hv h => by rw [rs v hv h]; exact h
  have sep : ∀ {v w}, v ∈ fiveQuietInner a b → w ∈ fiveQuietInner a b → p v 0 ≠ p w 0 → q v 0 ≠ q w 0 := fun {v w} hv hw h => sixGoalEndsBothMove_apart (N v hv) (N w hw) h
  obtain ⟨m1, m2, m3⟩ := sixGoalEndsBothShared_mono N rest
  obtain ⟨v1, hv1, w1, hw1, two⟩ := L.two
  refine ⟨⟨v1, hv1, w1, hw1, sep hv1 hw1 two⟩, ?_, fun v lv => ?_⟩
  · have G := sixGoalEndsBothShared_grow N rest (fun v hv hm _ => L.token T R Cl.ins dead (fiveQuiet_inner.1 hv) hm) ⟨v1, hv1, w1, hw1, two⟩ L.wide
    intro v hv w hw
    have h := G (q v 0) (q w 0) ⟨v, hv, le_max_right _ _⟩ ⟨w, hw, min_le_right _ _⟩
    have p1 : (0 : ℝ) < (4 / 3 : ℝ) ^ (sixGoalEndsBothSharedCols p (fiveQuietInner a b) + sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) := by positivity
    unfold sixGoalEndsBothSharedCnt at h ⊢
    rw [R.ee, R.ef]
    refine le_of_mul_le_mul_left (h.trans (le_of_eq ?_)) p1
    ring
  obtain ⟨hv, nc⟩ := Cl.looseQ lv
  have iv := fiveQuiet_inner.2 hv
  rw [R.ee, R.ef]
  have mono := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_lMono m1) W0.le
  -- with four columns the last bound holds
  have last : 4 ≤ sixGoalEndsBothSharedCols q (fiveQuietInner a b) → sixGoalEndsBothSharedL (sixGoalEndsBothSharedCols q (fiveQuietInner a b)) * W = 1888 / 729 * W := fun h => by
    rw [show sixGoalEndsBothSharedCols q (fiveQuietInner a b) = 4 by omega]; norm_num [sixGoalEndsBothSharedL]
  have pow : ∀ {k k' : ℕ}, k ≤ k' → 4 / 9 * (4 / 3 : ℝ) ^ k * W ≤ 4 / 9 * (4 / 3 : ℝ) ^ k' * W := fun h => by linarith [sixGoalEndsBothShared_powLe W0 h]
  by_cases hm : q v = p v
  · rw [hm] at nc ⊢
    rcases L.low v (T.loose hv nc) with h | ⟨c, h, g, hg, gc, g0, g1⟩
    · exact Or.inl (by linarith)
    · by_cases c4 : 4 ≤ sixGoalEndsBothSharedCols q (fiveQuietInner a b)
      · left; rw [last c4]; linarith
      · refine Or.inr ⟨by omega, h, g, hg, rest g hg gc, ?_, ?_⟩ <;> rw [rs g hg gc]
        · exact g0
        · exact g1.trans (pow m2)
  obtain ⟨u, hu, uv, u0, ne, h⟩ := L.land T R Cl.ins Cl.four dead hv hm nc
  have iu := fiveQuiet_inner.2 hu
  rcases h with ⟨uc, h⟩ | ⟨uc, h⟩
  · rcases L.low u (T.loose hu uc) with g | ⟨c, g', g, hg, gc, g0, g1⟩
    · exact Or.inl (by linarith)
    by_cases c4 : 4 ≤ sixGoalEndsBothSharedCols q (fiveQuietInner a b)
    · left; rw [last c4]; linarith
    -- the column did not part, so a robot of it arrived on the circle
    have ar : sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) + 1 ≤ sixGoalEndsBothSharedOn (p a) (p b) q (fiveQuietInner a b) := by
      rcases L.token T R Cl.ins dead hv hm with ⟨w, hw, w0, w1⟩ | ⟨w, hw, w0, w1, w2⟩
      · have := m3 w hw v iv w0 w1; omega
      · exact Finset.card_lt_card ⟨fun y hy => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1, rest y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy).2⟩, fun h => w2 (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hw, w1⟩))).2⟩
    rw [u0] at g0 g1
    refine Or.inr ⟨by omega, by linarith, g, hg, rest g hg gc, sep hg iv g0, ?_⟩
    rw [rs g hg gc]
    have st := (N v iv).resolve_left hm g g0
    have tri := abs_sub_le (p g 0) (p v 0) (q v 0)
    rw [abs_sub_comm (p v 0) (q v 0)] at tri
    refine le_trans ?_ (pow ar)
    rw [pow_succ]
    linarith
  · have rq := rs u iu uc
    have more := m3 u iu v iv u0 (by rw [rq, u0]; exact ne.symm)
    rcases h with ⟨c, h, d⟩ | ⟨c, h⟩
    · by_cases c4 : 4 ≤ sixGoalEndsBothSharedCols q (fiveQuietInner a b)
      · left; rw [last c4]; linarith
      · refine Or.inr ⟨by omega, h, u, iu, rest u iu uc, ?_, ?_⟩ <;> rw [rq]
        · rw [u0]; exact ne.symm
        · exact d.trans (pow m2)
    · left; rw [last (by omega)]; exact h

/-- **Before a long step all four robots are strictly inside.** -/
theorem SixGoalEndsBothSharedShort.longLoose (K : SixGoalEndsBothSharedShort W p0 p a b) (T : SixGoalEndsBothMoveAt W (23 / 10 * W) ρ p0 p a b) (Cl : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (na : ¬ SeesOpaque p x a) (nb : ¬ SeesOpaque p x b) (Q : SixGoalInsideMovesLong (-1) p a b x k r h h' (q x)) (hv : v ≠ a ∧ v ≠ b) :
    ¬ OnCirc (p a) (p b) (p v) := fun vc => by
  have hp := Cl.R.inj
  have H := T.H
  have W0 := T.W0
  obtain ⟨lx, on, -⟩ := K.blind T Cl.R Cl.four Q.xi na nb Q.ne
  have kx : p k 0 < p x 0 := by linarith [Q.ck]
  have xr : p x 0 < p r 0 := by linarith [Q.cr]
  have kr' : k ≠ r := fun h => by rw [h] at kx; linarith
  have vd := T.deep hv vc
  have one : SixGoalReturnsLoose p a b k ∨ SixGoalReturnsLoose p a b r := by
    obtain ⟨g, g', lg, lg', gx, gx', gg, -⟩ := sixGoalReturns_blind hp H Q.xi.1 Q.xi.2 na nb (T.D x Q.xi.1 Q.xi.2)
    by_contra no
    obtain ⟨n1, n2⟩ := not_or.1 no
    exact sixGoalCircle_five Cl.four.le (fiveQuiet_inner.2 Q.xi) (fiveQuiet_inner.2 Q.ki) (fiveQuiet_inner.2 Q.ri) (fiveQuiet_inner.2 lg.1) (fiveQuiet_inner.2 lg'.1) Q.kx.symm Q.rx.symm gx.symm gx'.symm kr' (fun h => n1 (h ▸ lg)) (fun h => n1 (h ▸ lg')) (fun h => n2 (h ▸ lg)) (fun h => n2 (h ▸ lg')) gg
  have kd := (K.level T Cl.four Q.xi Q.ki Q.ri kx xr Q.lev one).2
  rw [ite_eq_right lx.2.2] at kd
  have cols := sixGoalEndsBothShared_colsLe (p := p) Cl.four
  have wd := K.wide r (fiveQuiet_inner.2 Q.ri) k (fiveQuiet_inner.2 Q.ki)
  have pw := sixGoalEndsBothShared_powLe W0 (show sixGoalEndsBothSharedCnt p a b ≤ 5 by unfold sixGoalEndsBothSharedCnt; omega)
  norm_num at pw
  have dep : ∀ {w : Fin n}, OnCirc (p k) (p r) (p w) → p a 1 - p w 1 ≤ 3 * W := fun h => by
    have := (sixGoalEndsBothMove_overReal Q.lev (kx.trans xr) (le_of_eq h)).2.2
    linarith
  have vx : v ≠ x := fun h => lx.2.2 (h ▸ vc)
  by_cases sv : SeesOpaque p x v
  · have := dep (Q.seen v vx sv); linarith
  have xd := dep Q.cx
  obtain ⟨u, u1, u2, ⟨t, t0, t1, -, e1⟩, -⟩ := StageInside.nearest hp sv
  have ux : p u 1 < p x 1 := by nlinarith
  have hu := sixGoalEndsBothMove_inner H (ux.trans (H.low x Q.xi.1 Q.xi.2))
  have up := Q.up
  have rl := Q.lev
  exact sixGoalCircle_five Cl.four.le (fiveQuiet_inner.2 Q.xi) (fiveQuiet_inner.2 Q.ki) (fiveQuiet_inner.2 Q.ri) (fiveQuiet_inner.2 hv) (fiveQuiet_inner.2 hu) Q.kx.symm Q.rx.symm vx.symm u1.symm kr' (fun h => by rw [h] at up; linarith) (fun h => by rw [h] at up; linarith)
    (fun h => by rw [rl, h] at up; linarith) (fun h => by rw [rl, h] at up; linarith) u2.symm

/-- **The round of the first long step.** -/
theorem SixGoalEndsBothSharedShort.enter (K : SixGoalEndsBothSharedShort W p0 p a b) (T : SixGoalEndsBothMoveAt W (23 / 10 * W) ρ p0 p a b) (Cl : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (hx : x ≠ a ∧ x ≠ b) (far : ¬ SixGoalInsideNear p x (q x)) : SixGoalInsideMovesDead q a b ∧ SixGoalEndsBothSharedLate W q a b := by
  have W0 := T.W0
  have R := Cl.R
  obtain ⟨na, nb, k, r, h, h', Q⟩ := (sixGoalEndsBothMove_step Cl hx).resolve_left far
  refine ⟨Cl.long Q, ?_⟩
  have all := fun {v} (hv : v ≠ a ∧ v ≠ b) => K.longLoose T Cl na nb Q hv
  have ix := fiveQuiet_inner.2 hx
  have kx : p k 0 < p x 0 := by linarith [Q.ck]
  have xr : p x 0 < p r 0 := by linarith [Q.cr]
  have cols := sixGoalEndsBothShared_colsLe (p := p) Cl.four
  have on0 : sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun {v} hv => all (fiveQuiet_inner.1 hv))
  have c3 := sixGoalEndsBothShared_colsThree (fiveQuiet_inner.2 Q.ki) ix (fiveQuiet_inner.2 Q.ri) kx xr
  -- the other three robots make short steps
  obtain ⟨S, hS⟩ : ∃ S, S = (fiveQuietInner a b).erase x := ⟨_, rfl⟩
  have mS : ∀ {v}, v ∈ S ↔ v ≠ x ∧ (v ≠ a ∧ v ≠ b) := fun {v} => by rw [hS, Finset.mem_erase, fiveQuiet_inner]
  have kS : k ∈ S := mS.2 ⟨Q.kx, Q.ki⟩
  have rS : r ∈ S := mS.2 ⟨Q.rx, Q.ri⟩
  have N : ∀ v ∈ S, SixGoalInsideNear p v (q v) := fun v hv => (sixGoalEndsBothMove_step Cl (mS.1 hv).2).resolve_right fun ⟨va, vb, _⟩ => (mS.1 hv).1 (sixGoalEndsBothShared_oneBlind T.H T.D R.inj Cl.four (mS.1 hv).2 hx va vb na nb)
  have rest : ∀ v ∈ S, OnCirc (p a) (p b) (p v) → OnCirc (p a) (p b) (q v) := fun v hv h => absurd h (all (mS.1 hv).2)
  have m1 := (sixGoalEndsBothShared_mono N rest).1
  have e1 : sixGoalEndsBothSharedCols p (fiveQuietInner a b) ≤ sixGoalEndsBothSharedCols p S + 1 := by
    unfold sixGoalEndsBothSharedCols
    rw [← Finset.insert_erase ix, ← hS, Finset.image_insert]
    exact Finset.card_insert_le _ _
  have sub : S ⊆ fiveQuietInner a b := by rw [hS]; exact Finset.erase_subset _ _
  have e2 : sixGoalEndsBothSharedCols q S ≤ sixGoalEndsBothSharedCols q (fiveQuietInner a b) := Finset.card_le_card (Finset.image_subset_image sub)
  have e3 : sixGoalEndsBothSharedOn (p a) (p b) q S ≤ sixGoalEndsBothSharedOn (p a) (p b) q (fiveQuietInner a b) := Finset.card_le_card (Finset.filter_subset_filter _ sub)
  have o0 : sixGoalEndsBothSharedOn (p a) (p b) p S = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun {v} hv => all (mS.1 hv).2)
  have outer : ∀ {v}, SixGoalEndsBothSharedOuter p S v → SixGoalEndsBothSharedOuter p (fiveQuietInner a b) v ∧ p v 0 ≠ p x 0 := fun {v} o => by
    rcases o with o | o
    · have := (o k kS).trans_lt kx
      exact ⟨Or.inl fun w hw => by
        by_cases e : w = x
        · rw [e]; exact this.le
        · exact o w (mS.2 ⟨e, fiveQuiet_inner.1 hw⟩), this.ne⟩
    · have := xr.trans_le (o r rS)
      exact ⟨Or.inr fun w hw => by
        by_cases e : w = x
        · rw [e]; exact this.le
        · exact o w (mS.2 ⟨e, fiveQuiet_inner.1 hw⟩), this.ne'⟩
  have G := sixGoalEndsBothShared_grow N rest (fun v hv hm o => sixGoalEndsBothShared_token T R Cl.ins (fun w hw e => mS.2 ⟨fun h => (outer o).2 (by rw [← e, h]), hw⟩) (fun w hw => (mS.1 hw).2) (mS.1 hv).2 hm (outer o).1) ⟨k, kS, r, rS, (kx.trans xr).ne⟩
    fun v hv w hw => K.wide v (sub hv) w (sub hw)
  have wd : ∀ y z : ℝ, (∃ v ∈ S, y ≤ max (p v 0) (q v 0)) → (∃ w ∈ S, min (p w 0) (q w 0) ≤ z) → y - z ≤ 3 / 4 * (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt q a b * W := fun y z hy hz => by
    have h := G y z hy hz
    unfold sixGoalEndsBothSharedCnt at h ⊢
    rw [R.ee, R.ef]
    rw [o0, on0, add_zero, add_zero] at h
    have p1 : (0 : ℝ) < (4 / 3 : ℝ) ^ sixGoalEndsBothSharedCols p S := by positivity
    have h1 := sixGoalEndsBothShared_powLe W0 e1
    have h2 := sixGoalEndsBothShared_powLe W0 (add_le_add e2 e3)
    refine le_of_mul_le_mul_left (h.trans ?_) p1
    have p2 : (0 : ℝ) < (4 / 3 : ℝ) ^ (sixGoalEndsBothSharedCols q S + sixGoalEndsBothSharedOn (p a) (p b) q S) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 p2.le
    have h4 := mul_le_mul_of_nonneg_left h2 p1.le
    rw [pow_succ] at h3
    linarith
  obtain ⟨X1, X2, X3⟩ := sixGoalEndsBothMove_overReal Q.lev (kx.trans xr) (le_of_eq Q.cX)
  have hi : ∀ v ∈ fiveQuietInner a b, ∃ w ∈ S, q v 0 ≤ max (p w 0) (q w 0) := fun v hv => by
    by_cases e : v = x
    · exact ⟨r, rS, by rw [e]; exact X2.trans (le_max_left _ _)⟩
    · exact ⟨v, mS.2 ⟨e, fiveQuiet_inner.1 hv⟩, le_max_right _ _⟩
  have lo : ∀ v ∈ fiveQuietInner a b, ∃ w ∈ S, min (p w 0) (q w 0) ≤ q v 0 := fun v hv => by
    by_cases e : v = x
    · exact ⟨k, kS, by rw [e]; exact (min_le_left _ _).trans X1⟩
    · exact ⟨v, mS.2 ⟨e, fiveQuiet_inner.1 hv⟩, min_le_right _ _⟩
  have two := sixGoalEndsBothMove_apart (N k kS) (N r rS) (kx.trans xr).ne
  refine ⟨⟨k, sub kS, r, sub rS, two⟩, fun v hv w hw => wd _ _ (hi v hv) (lo w hw), fun v lv => Or.inl ?_⟩
  obtain ⟨hv, nc⟩ := Cl.looseQ lv
  rw [R.ee]
  have t := sixGoalEndsBothShared_colsTwo (sub kS) (sub rS) two
  -- the bounds for the old and the new number of columns
  have bd : sixGoalEndsBothSharedE (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) 0 * W ≤ sixGoalEndsBothSharedL (sixGoalEndsBothSharedCols q (fiveQuietInner a b)) * W ∧
      9 / 32 * ((4 / 3 : ℝ) ^ sixGoalEndsBothSharedCnt p a b * W) ≤ sixGoalEndsBothSharedL (sixGoalEndsBothSharedCols q (fiveQuietInner a b)) * W := by
    unfold sixGoalEndsBothSharedCnt
    rw [on0]
    rcases (show sixGoalEndsBothSharedCols p (fiveQuietInner a b) = 3 ∨ sixGoalEndsBothSharedCols p (fiveQuietInner a b) = 4 by omega) with c | c
    · have := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_lMono t) W0.le
      rw [c]
      norm_num [sixGoalEndsBothSharedE]
      norm_num [sixGoalEndsBothSharedL] at this ⊢
      constructor <;> linarith
    · have := mul_le_mul_of_nonneg_right (sixGoalEndsBothShared_lMono (show 3 ≤ sixGoalEndsBothSharedCols q (fiveQuietInner a b) by omega)) W0.le
      rw [c]
      norm_num [sixGoalEndsBothSharedE]
      norm_num [sixGoalEndsBothSharedL] at this ⊢
      constructor <;> linarith
  by_cases e : v = x
  · rw [e]
    obtain ⟨lx, -⟩ := K.blind T R Cl.four hx na nb Q.ne
    have kd := (K.level T Cl.four hx Q.ki Q.ri kx xr Q.lev (Or.inl (T.loose Q.ki (all Q.ki)))).2
    rw [ite_eq_right lx.2.2] at kd
    have := K.wide r (sub rS) k (sub kS)
    linarith [bd.2]
  · by_cases hm : q v = p v
    · rw [hm]
      have := K.low v (T.loose hv (all hv))
      rw [on0] at this
      linarith [bd.1]
    obtain ⟨-, -, -, h⟩ := K.land T R Cl.ins Cl.four hv hm
    rcases h.resolve_left nc with h | ⟨u, hu, -, uc, -⟩
    · rw [on0] at h; linarith [bd.1]
    · exact absurd uc (all hu)

end Late

/-! ## Nobody leaves the disc any more -/

section Stay

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {W ρ : ℝ} {a b : Fin n} {p0 : Config n} {u : ℕ}

/-- **The state of the rounds after a way out of both ends** after which not all robots are in one column. -/
def SixGoalEndsBothSharedState (W ρ : ℝ) (p0 p : Config n) (a b : Fin n) : Prop :=
  SixGoalEndsBothMoveAt W (23 / 10 * W) ρ p0 p a b ∧ (SixGoalEndsBothSharedShort W p0 p a b ∨ (SixGoalInsideMovesDead p a b ∧ SixGoalEndsBothSharedLate W p a b))

/-- **Nobody leaves the disc, round after round, and the ends rest**, as long as `Goal3` does not come. -/
theorem sixGoalEndsBothShared_stay (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (T : SixGoalEndsBothSharedState W ρ p0 (c u) a b) (P : ∀ r, u ≤ r → Pair (-1) (c r) a b) (never : ∀ r, u ≤ r → ¬ Goal3 n m col (c r)) :
    ∀ r, u ≤ r → SixGoalEndsBothSharedState W ρ p0 (c r) a b := fun r h => by
  induction r, h using Nat.le_induction with
  | base => exact T
  | succ r h ih =>
    obtain ⟨S, T⟩ := ih
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
    obtain ⟨ea, eb⟩ := sixGoalEndsLate_endsRest hχ hr S.H (P (r + 1) (by omega)) S.D (fiveQuiet_inner.1 hy)
    obtain ⟨s, hs, es⟩ := hr.step r
    have R : SixGoalEveryStartRound χ col (σ r) s (-1) (c r) (c (r + 1)) a b := ⟨hχ, hr.inj r, hs, es, S.H, P (r + 1) (by omega), ea, eb⟩
    have ins := sixGoalEndsLate_loose S.H S.D (never r h)
    have st : ∀ v, v ≠ a → v ≠ b → InDisc (c r a) (c r b) (c (r + 1) v) ∧ (ρ ≤ c (r + 1) v 0 - c r a 0 ∧ ρ ≤ c r b 0 - c (r + 1) v 0) := fun v v1 v2 => by
      rcases T with K | ⟨dead, L⟩
      · exact K.stays S R ins four ⟨v1, v2⟩
      · exact L.stays S R ins four dead ⟨v1, v2⟩
    have C : SixGoalInsideMovesClean χ col (σ r) s (-1) (c r) (c (r + 1)) a b := ⟨R, hr.inj (r + 1), four, S.D, fun v v1 v2 => (st v v1 v2).1, ins, fun v v1 v2 v3 v4 => absurd v4 (S.irr v v1 v2 v3)⟩
    refine ⟨S.next C fun v v1 v2 => (st v v1 v2).2, ?_⟩
    rcases T with K | ⟨dead, L⟩
    · by_cases N : ∀ v ∈ fiveQuietInner a b, SixGoalInsideNear (c r) v (c (r + 1) v)
      · exact Or.inl (K.next S C N)
      · push Not at N
        obtain ⟨x, hx, far⟩ := N
        exact Or.inr (K.enter S C (fiveQuiet_inner.1 hx) far)
    · exact Or.inr ⟨C.dead dead, L.next S C dead⟩

end Stay

/-! ## The way out itself -/

section Out

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {p : Config n} {o : ℝ} {a b e f v w : Fin n} {s : ℕ}

/-- Two robots on one ray from the end `e` that are both on the circle over the ends: they are at one height. -/
theorem sixGoalEndsBothShared_rayReal {U V Y Z F : ℝ} (F0 : F ≠ 0) (U0 : U ≠ 0) (Z0 : Z ≠ 0) (cr : U * Z = V * Y) (c1 : U * (U - F) + V ^ 2 = 0) (c2 : Y * (Y - F) + Z ^ 2 = 0) : V = Z := by
  have h1 : F * (Y * V ^ 2 - U * Z ^ 2) = 0 := by linear_combination Z ^ 2 * c1 - V ^ 2 * c2 - (U * Z + V * Y) * cr
  have h2 := (mul_eq_zero.1 h1).resolve_left F0
  have h3 : U * (Z * (V - Z)) = 0 := by linear_combination h2 + V * cr
  have h4 := (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left U0)).resolve_left Z0
  linarith

/-- **An end that sees at most one robot between the ends keeps the columns apart**: if two robots between the ends are in one column after the round, then before it each end saw two of them.  Otherwise all are on one ray from the end, all see the other end, and all steps are short. -/
theorem sixGoalEndsBothShared_two {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : v ≠ e ∧ v ≠ f) (hw : w ≠ e ∧ w ≠ f) (vw : v ≠ w) (same : step5 χ n m col τ s p v 0 = step5 χ n m col τ s p w 0) :
    ∃ v w, (v ≠ e ∧ v ≠ f) ∧ (w ≠ e ∧ w ≠ f) ∧ v ≠ w ∧ SeesOpaque p e v ∧ SeesOpaque p e w := by
  by_contra no
  have lev := H.lev
  have F0 : p f 0 - p e 0 ≠ 0 := fun h => by
    obtain ⟨h1, h2⟩ := H.strict hv.1 hv.2
    rw [show p f 0 = p e 0 by linarith] at h1; linarith
  have col0 : ∀ {u}, u ≠ e ∧ u ≠ f → p u 0 - p e 0 ≠ 0 := fun {u} hu h => by
    have := (H.strict hu.1 hu.2).2
    rw [show p u 0 = p e 0 by linarith] at this; exact lt_irrefl _ this
  have key : ∀ {k}, k ≠ e ∧ k ≠ f → ∃ v, (v ≠ e ∧ v ≠ f) ∧ SeesOpaque p e v ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ p v 0 = p e 0 + t * (p k 0 - p e 0) ∧ p v 1 = p e 1 + t * (p k 1 - p e 1) := fun {k} hk => by
    by_cases h : SeesOpaque p e k
    · exact ⟨k, hk, h, 1, one_pos, le_rfl, by ring, by ring⟩
    obtain ⟨v, v1, v2, ⟨t, t0, t1, e0, e1⟩, sv⟩ := StageInside.nearest hp h
    have := H.low k hk.1 hk.2
    refine ⟨v, ⟨v1, fun h => ?_⟩, sv, t, t0, t1.le, e0, e1⟩
    rw [h, H.lev] at e1
    nlinarith
  obtain ⟨g, hg, sg, -⟩ := key hv
  have g1 := H.low g hg.1 hg.2
  have ray : ∀ {u}, u ≠ e ∧ u ≠ f → (p u 0 - p e 0) * (p g 1 - p e 1) = (p u 1 - p e 1) * (p g 0 - p e 0) := fun {u} hu => by
    obtain ⟨g', hg', sg', t, -, -, e0, e1⟩ := key hu
    have : g' = g := by by_contra h; exact no ⟨g', g, hg', hg, h, sg', sg⟩
    rw [this] at e0 e1
    rw [e0, e1]; ring
  have cross : ∀ {u y}, u ≠ e ∧ u ≠ f → y ≠ e ∧ y ≠ f → (p u 0 - p e 0) * (p y 1 - p e 1) = (p u 1 - p e 1) * (p y 0 - p e 0) := fun {u y} hu hy => by
    have : (p g 1 - p e 1) * ((p u 0 - p e 0) * (p y 1 - p e 1) - (p u 1 - p e 1) * (p y 0 - p e 0)) = 0 := by linear_combination (p y 1 - p e 1) * ray hu - (p u 1 - p e 1) * ray hy
    have := (mul_eq_zero.1 this).resolve_left (by linarith)
    linarith
  have height : ∀ {u y}, u ≠ e ∧ u ≠ f → y ≠ e ∧ y ≠ f → p u 1 = p y 1 → u = y := fun {u y} hu hy h => by
    have c := cross hu hy
    have : (p y 1 - p e 1) * (p u 0 - p y 0) = 0 := by rw [h] at c; linear_combination c
    have := (mul_eq_zero.1 this).resolve_left (by linarith [H.low y hy.1 hy.2])
    exact hp (P_ext (by linarith) h)
  have near : ∀ {u y}, u ≠ e ∧ u ≠ f → y ≠ e ∧ y ≠ f → u ≠ y → SixGoalInsideNear p u (step5 χ n m col τ s p u) := fun {u y} hu hy uy => by
    have ul := H.low u hu.1 hu.2
    have yl := H.low y hy.1 hy.2
    have sf : SeesOpaque p u f := by
      by_contra h
      obtain ⟨l, l1, l2, ⟨t, t0, t1, e0, e1⟩, -⟩ := StageInside.nearest hp h
      have hl : l ≠ e ∧ l ≠ f := ⟨fun h => by rw [h, lev] at e1; nlinarith, l2⟩
      have c := cross hu hl
      rw [e0, e1, lev] at c
      have : (p u 1 - p e 1) * (t * (p f 0 - p e 0)) = 0 := by linear_combination -c
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact (mul_ne_zero t0.ne' F0) h
    by_cases hm : step5 χ n m col τ s p u = p u
    · exact Or.inl hm
    refine Or.inr (fiveQuiet_move hχ hp H hs hu.1 hu.2 (Or.inr sf) (fun hC => ?_) hm).2.2.short
    obtain ⟨z, hz, zu, sz⟩ : ∃ z, (z ≠ e ∧ z ≠ f) ∧ z ≠ u ∧ SeesOpaque p u z := by
      by_cases h : SeesOpaque p u y
      · exact ⟨y, hy, uy.symm, h⟩
      obtain ⟨l, l1, l2, ⟨t, t0, t1, e0, e1⟩, sl⟩ := StageInside.nearest hp h
      have : p l 1 < p e 1 := by rw [e1]; nlinarith
      exact ⟨l, ⟨fun h => by rw [h] at this; exact lt_irrefl _ this, fun h => by rw [h, lev] at this; exact lt_irrefl _ this⟩, l1, sl⟩
    refine ⟨z, zu, hz.1, hz.2, sz, fun hz' => zu (height hu hz ?_).symm⟩
    rw [sixGoalInside_circIff lev.symm] at hC hz'
    have := sixGoalEndsBothShared_rayReal F0 (col0 hu) (show p z 1 - p e 1 ≠ 0 by linarith [H.low z hz.1 hz.2]) (cross hu hz) (by linear_combination hC) (by linear_combination hz')
    linarith
  refine sixGoalEndsBothMove_apart (q := step5 χ n m col τ s p) (near hv hw vw) (near hw hv vw.symm) (fun h => vw (height hv hw ?_)) same
  have c := cross hv hw
  have : (p w 0 - p e 0) * (p v 1 - p w 1) = 0 := by rw [h] at c; linear_combination -c
  have := (mul_eq_zero.1 this).resolve_left (col0 hw)
  linarith

/-- **From the way out to the state after it**: each end goes out by at least `4 W`, and all robots are at depth at most `3/2 W`. -/
theorem sixGoalEndsBothShared_start {W : ℝ} {p q : Config n} (K : Pair (-1) q a b) (W0 : 0 < W) (hW : p b 0 - p a 0 = W) (oa : 4 * W ≤ p a 0 - q a 0) (ob : 4 * W ≤ q b 0 - p b 0) (G : ∀ v, v ≠ a → v ≠ b → p a 0 ≤ q v 0 ∧ q v 0 ≤ p b 0 ∧ q a 1 - q v 1 ≤ 3 / 2 * W)
    (two : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, q v 0 ≠ q w 0) : SixGoalEndsBothSharedState W (3 * W) q q a b := by
  have wide : 3 * (3 * W) ≤ q b 0 - q a 0 := by linarith
  have top : (23 / 10 * W + 17 / 9 * W) ^ 2 < 2 * (3 * W) ^ 2 := by nlinarith [sq_pos_of_pos W0]
  have side : ∀ v, v ≠ a → v ≠ b → 3 * W ≤ q v 0 - q a 0 ∧ 3 * W ≤ q b 0 - q v 0 := fun v v1 v2 => by
    obtain ⟨g1, g2, -⟩ := G v v1 v2
    constructor <;> linarith
  have off : ∀ v, v ≠ a → v ≠ b → InDisc (q a) (q b) (q v) ∧ ¬ OnCirc (q a) (q b) (q v) := fun v v1 v2 => by
    obtain ⟨s1, s2⟩ := side v v1 v2
    have h3 := sixGoalEndsBothMove_areaReal (show 0 < 3 * W by linarith) wide (by ring) s1 s2
    have low := K.low v v1 v2
    rw [sixGoalInside_discIff K.lev.symm, sixGoalInside_circIff K.lev.symm]
    have h4 : (q a 1 - q v 1) ^ 2 ≤ (23 / 10 * W + 17 / 9 * W) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith [(G v v1 v2).2.2]) 2
    constructor
    · nlinarith
    · intro h; nlinarith
  obtain ⟨v1, hv1, w1, hw1, ne⟩ := two
  refine ⟨⟨K, rfl, rfl, W0, by linarith, by linarith, wide, top, fun v v1 v2 => (off v v1 v2).1, fun v v1 v2 h => absurd h (off v v1 v2).2, side⟩, Or.inl ⟨fun _ _ _ _ h => h, ?_, fun v hv w hw => ?_, fun v lv _ => ?_, fun v lv => ?_⟩⟩
  · rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨v1, hv1, w1, hw1, h⟩
    · exact ⟨w1, hw1, v1, hv1, h⟩
  · have c2 := sixGoalEndsBothShared_colsTwo hv1 hw1 ne
    have := sixGoalEndsBothShared_powLe W0 (show 2 ≤ sixGoalEndsBothSharedCnt q a b by unfold sixGoalEndsBothSharedCnt; omega)
    norm_num at this
    have g := G v (fiveQuiet_inner.1 hv).1 (fiveQuiet_inner.1 hv).2
    have g' := G w (fiveQuiet_inner.1 hw).1 (fiveQuiet_inner.1 hw).2
    linarith
  · have : 0 ≤ (sixGoalEndsBothSharedMates q q a b v : ℝ) * (256 / 243 * W) := by positivity
    linarith [(G v lv.1.1 lv.1.2).2.2]
  · have : 0 ≤ sixGoalEndsBothSharedE (sixGoalEndsBothSharedCols q (fiveQuietInner a b)) (sixGoalEndsBothSharedOn (q a) (q b) q (fiveQuietInner a b)) * W := by
      refine mul_nonneg ?_ W0.le
      unfold sixGoalEndsBothSharedE; split_ifs <;> norm_num
    linarith [(G v lv.1.1 lv.1.2).2.2]

/-- **The state after a way out of both ends** before which all were near, without a low landing, if two robots share a column right after it and not all robots are in one column. -/
theorem sixGoalEndsBothShared_begin (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (four : (fiveQuietInner a b).card = 4) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (ma : c (s + 1) a ≠ c s a) (mb : c (s + 1) b ≠ c s b) (hv : v ≠ a ∧ v ≠ b) (hw : w ≠ a ∧ w ≠ b) (vw : v ≠ w) (same : c (s + 1) v 0 = c (s + 1) w 0) (two : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, c (s + 1) v 0 ≠ c (s + 1) w 0) :
    ∃ W, SixGoalEndsBothSharedState W (3 * W) (c (s + 1)) (c (s + 1)) a b := by
  have hab := fiveQuiet_lt H
  obtain ⟨-, h1, h2, lev, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K (fiveQuiet_inner.2 hv))
  have H' : Pair 1 (c s) b a := by have := Pair.swap H; rwa [neg_neg] at this
  have oa := ((FiveBills.fiveBills_end hχ hr H (by linarith)).resolve_left ma).2.1
  have ob := ((FiveBills.fiveBills_end hχ hr H' (by linarith)).resolve_left mb).2.1
  unfold FiveFar.fiveFarWidth at oa ob
  obtain ⟨W, hW⟩ : ∃ W, W = c s b 0 - c s a 0 := ⟨_, rfl⟩
  have W0 : 0 < W := by linarith
  obtain ⟨g, hs, es⟩ := hr.step s
  have same' := same
  rw [es] at same'
  -- each end sees two robots between the ends
  have fa : 5 * W ≤ c s b 0 - c (s + 1) a 0 := by
    obtain ⟨v, w, hv, hw, vw, sv, sw⟩ := sixGoalEndsBothShared_two hχ (hr.inj s) H hs hv hw vw same'
    have := sixGoalEndsLate_five (χ := χ) (col := col) (τ := σ s) (hr.inj s) H hs hv hw vw sv sw (by rw [← es]; linarith)
    rw [← es] at this; linarith
  have fb : 5 * W ≤ c (s + 1) b 0 - c s a 0 := by
    obtain ⟨v, w, hv, hw, vw, sv, sw⟩ := sixGoalEndsBothShared_two hχ (hr.inj s) H' hs hv.symm hw.symm vw same'
    have := sixGoalEndsLate_five (χ := χ) (col := col) (τ := σ s) (hr.inj s) H' hs hv hw vw sv sw (by rw [← es]; linarith)
    rw [← es] at this; linarith
  have land : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c (s + 1) v) ∨ ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, c s k 0 < c s l 0 ∧ c s k 1 = c s l 1 ∧ InDisc (c s k) (c s l) (c (s + 1) v) := fun v hv => by
    by_cases hm : c (s + 1) v = c s v
    · rw [hm]; exact Or.inl (N v hv)
    rcases sixGoalEndsReturn_land hχ hr four.le H hv hm with h | ⟨-, -, k, hk, l, hl, h1, h2, h3, -, h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, hk, l, hl, h1.trans h2, h3, h⟩
    · exact absurd ⟨v, hv, hm, Or.inl h⟩ L
  refine ⟨W, sixGoalEndsBothShared_start (p := c s) K W0 hW.symm (by linarith) (by linarith) (fun v v1 v2 => ?_) two⟩
  have g : SixGoalEndsLateNear 4 (-1) (c s a) (c s b) (c (s + 1) v) := by
    rcases land v (fiveQuiet_inner.2 ⟨v1, v2⟩) with h | ⟨k, hk, l, hl, c1, lv, D⟩
    · obtain ⟨g1, g2, g3, g4⟩ := sixGoalEndsLate_nearL h
      have w0 : 0 ≤ -1 * c s a 0 - -1 * c s b 0 := by linarith
      exact ⟨g1.trans (by nlinarith [mul_nonneg w0 g3]), g2.trans (by nlinarith [mul_nonneg w0 (sub_nonneg.2 g4)]), g3, g4⟩
    · exact sixGoalEndsLate_overNear (Or.inr rfl) (sixGoalEndsLate_nearL (N k hk)) (sixGoalEndsLate_nearL (N l hl)) lv (by linarith) D
  obtain ⟨g1, g2, g3, g4⟩ := g
  refine ⟨by linarith, by linarith, ?_⟩
  rw [show -1 * c s a 0 - -1 * c s b 0 = W by linarith] at g1 g2
  rw [lev]
  refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
  nlinarith

end Out

/-! ## Six robots -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {s T : ℕ}

/-- **All robots between the ends are in one column**: a condition on ONE configuration. -/
def SixGoalEndsBothSharedOne {n : ℕ} (q : Config n) (a b : Fin n) : Prop := ∀ v ∈ fiveQuietInner a b, ∀ w ∈ fiveQuietInner a b, q v 0 = q w 0

/-- **One late way out of BOTH ends is enough for `Goal3`, unless all four robots between the ends are in one column right after it**: all four were near before it, no landing of this round is low, and the two ends stay a `Pair` for ever (a hypothesis on the whole run). -/
theorem sixGoalEndsBothShared_goal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, s ≤ r → Pair (-1) (c r) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (ma : c (s + 1) a ≠ c s a) (mb : c (s + 1) b ≠ c s b) (I : ¬ SixGoalEndsBothSharedOne (c (s + 1)) a b) : ∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r) := by
  by_cases single : SixGoalEndsLateSingle (c (s + 1)) a b
  · exact sixGoalEndsBothMove_goal hχ hr P N L ma mb single
  by_contra never
  push Not at never
  have four := sixGoalEndsNever_card (P s le_rfl).ne.symm
  obtain ⟨v, hv, w, hw, vw, same⟩ : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, v ≠ w ∧ c (s + 1) v 0 = c (s + 1) w 0 := by
    by_contra no
    push Not at no
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
    obtain ⟨i, hi, oi⟩ := (fiveQuietInner a b).exists_min_image (fun v => c (s + 1) v 0) ⟨y, hy⟩
    obtain ⟨j, hj, oj⟩ := (fiveQuietInner a b).exists_max_image (fun v => c (s + 1) v 0) ⟨y, hy⟩
    exact single ⟨⟨i, hi, fun v hv h => lt_of_le_of_ne (oi v hv) (no i hi v hv h.symm)⟩, j, hj, fun v hv h => lt_of_le_of_ne (oj v hv) (no v hv j hj h)⟩
  have two : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, c (s + 1) v 0 ≠ c (s + 1) w 0 := by
    unfold SixGoalEndsBothSharedOne at I; push Not at I; exact I
  obtain ⟨r, hr1, Mr⟩ := sixGoalEndsReturn_busy hχ hr never (s + 1) le_rfl
  rw [sixGoalEndsMove_who (P r (by omega))] at Mr
  obtain ⟨W, T⟩ := sixGoalEndsBothShared_begin hχ hr (P s le_rfl) (P (s + 1) (by omega)) four N L ma mb (fiveQuiet_inner.1 hv) (fiveQuiet_inner.1 hw) vw same two
  have S := (sixGoalEndsBothShared_stay hχ hr four T (fun r h => P r (by omega)) never r hr1).1
  obtain ⟨h1, h2⟩ := sixGoalEndsLate_endsRest hχ hr S.H (P (r + 1) (by omega)) S.D (fiveQuiet_inner.1 hv)
  exact Mr.elim (fun h => h h1) fun h => h h2

/-- **What is left of late ways out**: of one end, the residual of `SixGoalEndsMovingShared.lean`; of both ends, that all four robots are in one column right after it. -/
def SixGoalEndsBothSharedLeft {n : ℕ} (p q : Config n) (a b : Fin n) : Prop := SixGoalEndsMovingSharedLeft p q a b ∨ (q a ≠ p a ∧ q b ≠ p b ∧ SixGoalEndsBothSharedOne q a b)

/-- The new residual is contained in the old one, for the same round. -/
theorem sixGoalEndsBothShared_smaller {p q : Config 6} (ab : a ≠ b) (h : SixGoalEndsBothSharedLeft p q a b) : SixGoalEndsBothMoveLeft p q a b := by
  rcases h with h | ⟨ma, mb, h⟩
  · exact Or.inl (sixGoalEndsMovingShared_smaller h)
  · refine Or.inr ⟨ma, mb, fun I => ?_⟩
    obtain ⟨⟨i, hi, oi⟩, -⟩ := I
    have four := sixGoalEndsNever_card ab
    obtain ⟨v, hv, vi⟩ := Finset.exists_mem_ne (show 1 < (fiveQuietInner a b).card by omega) i
    exact (oi v hv vi).ne (h i hi v hv)

/-- **Every late way out in a run without `Goal3`** with the same ends for ever and always at least three of the four in the disc is in the new residual. -/
theorem sixGoalEndsBothShared_left (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    ∃ S, T ≤ S ∧ ∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) → SixGoalEndsBothSharedLeft (c r) (c (r + 1)) a b := by
  have ab : a ≠ b := (P T le_rfl).ne.symm
  have four := sixGoalEndsNever_card ab
  have low : ∀ r, T ≤ r → ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b := fun r h =>
    sixGoalEndsReturn_noLow hχ hr four.le (P r h) (P (r + 1) (by omega)) (sixGoalEndsReturn_one ab (three r h)) (sixGoalEndsReturn_one ab (three (r + 1) (by omega)))
  obtain ⟨S, TS, G⟩ := sixGoalEndsReturn_settle hχ hr four.le P (sixGoalEndsReturn_busy hχ hr never) low
  obtain ⟨S', TS', G'⟩ := sixGoalEndsMovingShared_both hχ hr P three never
  refine ⟨max S S', TS.trans (le_max_left _ _), fun r h M => ?_⟩
  have h1 := (le_max_left S S').trans h
  rcases G' r ((le_max_right S S').trans h) M with ⟨ma, mb⟩ | g
  · refine Or.inr ⟨ma, mb, ?_⟩
    by_contra I
    obtain ⟨t, t1, t2⟩ := sixGoalEndsBothShared_goal hχ hr (fun t h => P t (by omega)) (G r h1).1 (low r (by omega)) ma mb I
    exact never t (by omega) t2
  · exact Or.inl g

/-- **`Goal3`, if no round from `T` on is in the new residual.** -/
theorem sixGoalEndsBothShared_three (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (free : ∀ r, T ≤ r → ¬ SixGoalEndsBothSharedLeft (c r) (c (r + 1)) a b) : ∃ r, T ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  obtain ⟨S, TS, G⟩ := sixGoalEndsBothShared_left hχ hr P three never
  obtain ⟨r, hr1, M⟩ := sixGoalEndsReturn_busy hχ hr never S TS
  exact free r (by omega) (G r hr1 M)

end Six

/-! ## Such a round occurs -/

section Occurs

/-- Six places: the ends `0`, `1` at the columns `0`, `100`; the robots `2`, `4` share the column `45`, and `3`, `5` share the column `60`: both outer columns are shared. -/
def sixGoalEndsBothSharedCfg : Config 6 := ![!₂[0, 0], !₂[100, 0], !₂[45, -10], !₂[60, -30], !₂[45, -60], !₂[60, -10]]

theorem sixGoalEndsBothShared_cfg :
    (sixGoalEndsBothSharedCfg 0 0 = 0 ∧ sixGoalEndsBothSharedCfg 0 1 = 0) ∧ (sixGoalEndsBothSharedCfg 1 0 = 100 ∧ sixGoalEndsBothSharedCfg 1 1 = 0) ∧ (sixGoalEndsBothSharedCfg 2 0 = 45 ∧ sixGoalEndsBothSharedCfg 2 1 = -10) ∧
    (sixGoalEndsBothSharedCfg 3 0 = 60 ∧ sixGoalEndsBothSharedCfg 3 1 = -30) ∧ (sixGoalEndsBothSharedCfg 4 0 = 45 ∧ sixGoalEndsBothSharedCfg 4 1 = -60) ∧ (sixGoalEndsBothSharedCfg 5 0 = 60 ∧ sixGoalEndsBothSharedCfg 5 1 = -10) := by
  simp [sixGoalEndsBothSharedCfg]

/-- **The hypotheses of `sixGoalEndsBothShared_goal` on the ROUND can be met**, for every choice: a fair run of six robots of one colour whose first round is a way out of both ends, all four near before it, no low landing, both outer columns shared after it, and `Goal3` neither before nor after it.  The round is in the old residual `SixGoalEndsBothMoveLeft` and not in the new one.
It is a statement about ONE round: that the `Pair` stays for ever in this run is not claimed. -/
theorem sixGoalEndsBothShared_occurs {χ : Choice} (hχ : Chooser χ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) (fun _ => (0 : Fin 1)) σ c ∧ Pair (-1) (c 0) 0 1 ∧ Pair (-1) (c 1) 0 1 ∧
    (∀ v ∈ fiveQuietInner (0 : Fin 6) 1, SixGoalEndsEpochsNear (c 0 0) (c 0 1) (c 0 v)) ∧ ¬ SixGoalEndsReturnLow (c 0) (c 1) 0 1 ∧ c 1 0 ≠ c 0 0 ∧ c 1 1 ≠ c 0 1 ∧ SixGoalEndsBothMoveLeft (c 0) (c 1) 0 1 ∧ ¬ SixGoalEndsBothSharedOne (c 1) 0 1 ∧ ¬ SixGoalEndsBothSharedLeft (c 0) (c 1) 0 1 ∧
    ¬ Goal3 6 1 (fun _ => 0) (c 0) ∧ ¬ Goal3 6 1 (fun _ => 0) (c 1) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsBothShared_cfg
  have inj : Function.Injective sixGoalEndsBothSharedCfg := by
    intro i j hij
    have e0 := congrArg (fun y : P => y 0) hij
    have e1 := congrArg (fun y : P => y 1) hij
    rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp only [a0, b0, q0, l0, k0, y0] at e0; norm_num at e0; done)
      | (exfalso; simp only [q1, k1, l1, y1] at e1; norm_num at e1)
  have hr := fiveNextPair_isRun (col := fun _ : Fin 6 => (0 : Fin 1)) hχ SixGoalEndsThree.sixGoalEndsThree_twice sixGoalEndsBothMove_ssync (s := fun _ _ => 1) (fun _ _ => Or.inl rfl) inj
  obtain ⟨c, hc⟩ : ∃ c, c = fiveNextPairRun χ (fun _ : Fin 6 => (0 : Fin 1)) sixGoalEndsBothMoveSched (fun _ _ => 1) sixGoalEndsBothSharedCfg := ⟨_, rfl⟩
  have c0 : c 0 = sixGoalEndsBothSharedCfg := by rw [hc]; rfl
  rw [← hc] at hr
  have rest : ∀ i, i ≠ 0 → i ≠ 1 → c 1 i = c 0 i := fun i h h1 => run_rounds_idle hr 0 i fun h' => h'.elim h h1
  rw [← c0] at a0 a1 b0 b1 q0 q1 l0 l1 k0 k1 y0 y1
  have P0 : Pair (-1) (c 0) 0 1 := fiveSettledRun_pair (by rw [a0, b0]; norm_num) (by rw [a1, b1]) fun j hj => by
    obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
    rw [a0, a1, b0]
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · rw [q0, q1]; norm_num
    · rw [l0, l1]; norm_num
    · rw [k0, k1]; norm_num
    · rw [y0, y1]; norm_num
  have P0' : Pair 1 (c 0) 1 0 := by have := Pair.swap P0; rwa [neg_neg] at this
  have lb : (1 : ℝ) * c 0 1 0 < 1 * c 1 1 0 := by
    refine (sixGoalEndsMove_outIff hχ hr P0').2 ⟨Or.inr rfl, 4, by decide, by decide, ?_, ?_⟩
    · refine FiveLevel.sees_of_turn fun l h1 h2 => ?_
      unfold turn
      rw [b0, b1, k0, k1]
      rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [a0, a1]; norm_num
      · exact absurd rfl h1
      · rw [q0, q1]; norm_num
      · rw [l0, l1]; norm_num
      · exact absurd rfl h2
      · rw [y0, y1]; norm_num
    · unfold Cap; rw [a0, b0, b1, k0, k1]; norm_num
  have la : (-1 : ℝ) * c 0 0 0 < -1 * c 1 0 0 := by
    refine (sixGoalEndsMove_outIff hχ hr P0).2 ⟨Or.inl rfl, 4, by decide, by decide, ?_, ?_⟩
    · refine FiveLevel.sees_of_turn fun l h1 h2 => ?_
      unfold turn
      rw [a0, a1, k0, k1]
      rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h1
      · rw [b0, b1]; norm_num
      · rw [q0, q1]; norm_num
      · rw [l0, l1]; norm_num
      · exact absurd rfl h2
      · rw [y0, y1]; norm_num
    · unfold Cap; rw [a0, a1, b0, k0, k1]; norm_num
  obtain ⟨P1, a1', -⟩ := sixGoalEndsMove_outTo hχ hr P0 la (by linarith)
  have P1 : Pair (-1) (c 1) 0 1 := P1
  have a1' : c 1 0 1 = 0 := a1'.trans a1
  have na : c 1 0 ≠ c 0 0 := fun h => by rw [h] at la; exact lt_irrefl _ la
  have nb : c 1 1 ≠ c 0 1 := fun h => by rw [h] at lb; exact lt_irrefl _ lb
  rw [a0] at la
  rw [b0] at lb
  have out : ¬ InDisc (c 0 0) (c 0 1) (c 0 4) := by rw [inDisc_iff (by rw [a0, b0]; norm_num), a0, a1, b0, k0, k1]; norm_num
  have i2 : (2 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have i4 : (4 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have i5 : (5 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have one : ¬ SixGoalEndsBothSharedOne (c 1) 0 1 := fun h => by
    have := h 4 i4 5 i5
    rw [rest 4 (by decide) (by decide), rest 5 (by decide) (by decide), k0, y0] at this
    norm_num at this
  refine ⟨_, c, hr, P0, P1, fun v hv => ?_, ?_, na, nb, Or.inr ⟨na, nb, ?_⟩, one, ?_, FiveOutside.fiveOutside_goal P0 i4 out, ?_⟩
  · obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    constructor <;> rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl j0
      | exact absurd rfl j1
      | (simp only [a0, a1, b0, q0, q1, l0, l1, k0, k1, y0, y1]; norm_num)
  · rintro ⟨z, hz, h, -⟩
    exact h (rest z (fiveQuiet_inner.1 hz).1 (fiveQuiet_inner.1 hz).2)
  · rintro ⟨⟨i, hi, oi⟩, -⟩
    obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hi
    have h2 := oi 2 i2
    have h4 := oi 4 i4
    rw [rest i j0 j1, rest 2 (by decide) (by decide), q0] at h2
    rw [rest i j0 j1, rest 4 (by decide) (by decide), k0] at h4
    rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · rw [q0] at h4; exact lt_irrefl _ (h4 (by decide))
    · rw [l0] at h2; have := h2 (by decide); norm_num at this
    · rw [k0] at h2; exact lt_irrefl _ (h2 (by decide))
    · rw [y0] at h2; have := h2 (by decide); norm_num at this
  · rintro (h | ⟨-, -, h⟩)
    · rcases h.1.1 with ⟨h, -⟩ | ⟨-, h⟩
      · exact na h
      · exact nb h
    · exact one h
  · rintro (h | ⟨h, -⟩)
    · obtain ⟨a', b', D, hC⟩ := h
      have E : Ends (c 1) 0 1 := ⟨fiveQuiet_lt P1, fun i ia ib => fiveQuiet_strict P1 (fiveQuiet_inner.2 ⟨ia, ib⟩)⟩
      obtain ⟨e1, e2⟩ := TwoGrid.ends_unique E (TwoGrid.diam_ends D)
      have := onCirc_of_onC D (hC 2)
      rw [e1, e2, onCirc_iff (fiveQuiet_lt P1)] at this
      rw [rest 2 (by decide) (by decide), a1', q0, q1] at this
      nlinarith
    · obtain ⟨i, j, h⟩ := h
      exact h rfl

end Occurs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothShared
