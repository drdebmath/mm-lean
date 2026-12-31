module

public import MobilityMatters.Survey.Separation.Opaque.FiveBills

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: landings outside by a robot that leaves a shared column

Hub task #7214 (continues #7204 and #7186), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the
algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings belong to Lemma 3,
pp. 18-19).  **PARTIAL: a bound for one kind of landing only.  Whether the number of all rounds with a landing outside (`FiveMirror.Stray`) is
at most linear in `n` is neither proved nor refuted; `Widenings5` is FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.**  No survey row is booked.

`Pair o p e f` says: `e`, `f` are the two ends, level, and all other robots are lower.  A move of a robot below is *brief* (`FiveFar.FiveFarBrief`) if it goes
less than a third of the way to every other column, and *long* otherwise.

| source | Lean name | status |
|---|---|---|
| a robot below that moves goes briefly into another column, or it makes a long move | `fiveStrays_kind` | PROVED, hypotheses: `Chooser χ` (every one), distinct robots, signs `1` or `-1`, `Pair` |
| brief moves keep the strict order of the columns | `fiveStrays_lt`, `fiveStrays_order` | PROVED; for the run: no long move of the two robots from `t` to `T` |
| a round in which two robots of one column part, both without a long move | `FiveStraysPart` | DEFINED |
| the number of long moves of a round; of the columns below the ends | `fiveStraysLongs`, `fiveStraysCols` | DEFINED |
| **the number of these rounds, over all series: at most `n - 2` and the number of long moves** | `fiveStrays_parts` | PROVED, for every run of places, no hypothesis on the program |
| a robot that makes a brief move out of a column in which another robot below rests | `fiveStrays_leaves` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` in this round |
| in a round without `FiveStraysPart` all robots of the column of a brief mover move too, or make a long move | `fiveStrays_mates` | PROVED, the same hypotheses |
| all landings outside against the rest | `fiveStrays_strays` | PROVED, for every run of places |
| a bound on the landings outside in rounds without `FiveStraysPart`, or on the long moves | no name | OPEN |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as an all-choices statement for every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The count

Two robots of different columns that both move briefly, or rest, do not meet in one column and do not change sides.  So the partition of the robots below into
columns gets only finer, apart from long moves.  The number of columns is at most `n - 2`, it falls by at most the number of long moves of a round,
and it rises if two robots of one column part.  Nothing is asked of the ends, so the count runs over all series, and also through rounds in which an end goes inside, as
long as the same two robots are meant by `e` and `f`.

## What this says on the rule, and what not

By reading `looseRule5By` and `midRule5By` (not proved here): a robot below level ends in sight goes down by `sinkBy` for one of three reasons.  It is above another robot
of its own column, it has robots on both sides on its level, or it is on the level of its two ends in sight.  The count covers the first reason, unless each other
robot of the column goes to the same new column in this round or makes a long move (`fiveStrays_mates`).  It says nothing on the other two reasons, and nothing on the moves down onto a circle over a level
pair by a robot alone in its column, which are the landings of `FiveMirror.blind_moves` and of the chains of #7176.

**No search was run for this task**, neither for a family with many landings outside nor the control that the task names.

## What is left, as a flat list

1. The landings outside of robots alone in their column: down onto a circle over a level pair, or down from a level with robots on both sides.
2. Rounds in which all robots of a column move to one new column together.
3. A bound on the long moves over a pair that is not that of the ends.
4. As before: ends that go inside, and robots on the level of the ends.  (`Widenings5` itself is FALSE for every `k`, `SixGoalEndsThree.sixGoalEndsThree_widenings`, hub task #7859; there is no way from rounds to its epochs to find.)
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveStrays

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
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5 dest5_kind)
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveFar

noncomputable section

open Classical

/-! ## One move -/

section Move

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f j k : Fin n} {χ : Choice}

/-- **A robot below the ends stays, or goes briefly into another column, or makes a long move**, for every choice. -/
theorem fiveStrays_kind (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) :
    step5 χ n m col τ s p j = p j ∨ step5 χ n m col τ s p j 0 ≠ p j 0 ∨ ¬ FiveFarBrief p j (step5 χ n m col τ s p j) := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have K := dest5_kind (col := col) (Fin.pos (col j)) hχ hp (hs j) j
  have e1 : step5 χ n m col τ s p j = destOf (revisedFive χ) col (s j) p j := ite_eq_left hσ
  rw [← e1] at K
  clear e1
  generalize step5 χ n m col τ s p j = x at K ⊢
  obtain ⟨s1, s2⟩ := H.strict je jf
  have ends : (∃ r, p r 0 < p j 0) ∧ ∃ r, p j 0 < p r 0 := by
    rcases H.ho with ho | ho <;> rw [ho] at s1 s2
    · exact ⟨⟨f, by linarith⟩, ⟨e, by linarith⟩⟩
    · exact ⟨⟨e, by linarith⟩, ⟨f, by linarith⟩⟩
  obtain ⟨⟨u, hu⟩, v, hv⟩ := ends
  cases K with
  | stay h => exact Or.inl h
  | left h h0 =>
    rcases h u (fun h => by rw [h] at hu; exact lt_irrefl _ hu) with h | ⟨h, -⟩ <;> linarith
  | right h h0 =>
    rcases h v (fun h => by rw [h] at hv; exact lt_irrefl _ hv) with h | ⟨h, -⟩ <;> linarith
  | short h0 => exact Or.inr (Or.inl h0)
  | long a b hl hab hi si hlow hx hx1 =>
    by_cases h0 : x 0 = p j 0
    swap
    · exact Or.inr (Or.inl h0)
    left
    have c1 := (onCirc_iff hab).1 hx
    have c2 := (onCirc_iff hab).1 hi
    rw [h0, ← c2] at c1
    have hne : p j 1 ≠ p a 1 := fun h => by
      rw [h, sub_self, zero_pow two_ne_zero] at c1
      have := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 c1)
      linarith
    have ja : j ≠ a := fun h => hne (by rw [h])
    have jb : j ≠ b := fun h => hne (by rw [h, hl])
    have hj := hlow j (mem_bod.2 ⟨ja, jb, hi⟩)
    refine P_ext h0 ?_
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 c1 with h | h <;> linarith

/-- Who stays makes a brief move. -/
theorem fiveStrays_stay (p : Config n) (j : Fin n) : FiveFarBrief p j (p j) := fun r hr => by
  rw [sub_self, abs_zero]
  have := abs_pos.2 (sub_ne_zero.2 hr)
  linarith

/-- **Brief moves keep the strict order of two columns.** -/
theorem fiveStrays_lt {x y : P} (h1 : FiveFarBrief p j x) (h2 : FiveFarBrief p k y) (h : p j 0 < p k 0) : x 0 < y 0 := by
  have a1 := h1 k h.ne'
  have a2 := h2 j h.ne
  rw [abs_of_pos (sub_pos.2 h)] at a1
  rw [abs_of_neg (sub_neg.2 h)] at a2
  have b1 := (abs_lt.1 a1).2
  have b2 := (abs_lt.1 a2).1
  linarith

/-- Robots that come to one column by brief moves were in one column. -/
theorem fiveStrays_eq {x y : P} (h1 : FiveFarBrief p j x) (h2 : FiveFarBrief p k y) (h : x 0 = y 0) : p j 0 = p k 0 := by
  rcases lt_trichotomy (p j 0) (p k 0) with h3 | h3 | h3
  · exact absurd h (fiveStrays_lt h1 h2 h3).ne
  · exact h3
  · exact absurd h (fiveStrays_lt h2 h1 h3).ne'

end Move

/-! ## The number of columns -/

section Count

/-- If `v` separates more than `u` on `A`, it has at least as many values, and more if it separates two that `u` does not. -/
theorem fiveStrays_image {ι : Type*} (A : Finset ι) (u v : ι → ℝ) (h : ∀ i ∈ A, ∀ k ∈ A, v i = v k → u i = u k) :
    (A.image u).card ≤ (A.image v).card ∧
      ((∃ i ∈ A, ∃ k ∈ A, u i = u k ∧ v i ≠ v k) → (A.image u).card + 1 ≤ (A.image v).card) := by
  have ex : ∀ y, ∃ z, y ∈ A.image u → ∃ i ∈ A, u i = y ∧ z = v i := fun y => by
    by_cases hy : y ∈ A.image u
    · obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hy
      exact ⟨v i, fun _ => ⟨i, hi, e, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose F hF using ex
  have inj : Set.InjOn F (A.image u : Finset ℝ) := fun y hy y' hy' he => by
    obtain ⟨i, hi, e1, e2⟩ := hF y hy
    obtain ⟨k, hk, e3, e4⟩ := hF y' hy'
    rw [← e1, ← e3]
    exact h i hi k hk (by rw [← e2, ← e4]; exact he)
  have sub : (A.image u).image F ⊆ A.image v := fun z hz => by
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hz
    obtain ⟨i, hi, -, e2⟩ := hF y hy
    exact Finset.mem_image.2 ⟨i, hi, by rw [← e2]; exact e⟩
  have hc := Finset.card_image_of_injOn inj
  refine ⟨by rw [← hc]; exact Finset.card_le_card sub, ?_⟩
  rintro ⟨i, hi, k, hk, e, hne⟩
  rw [← hc]
  have back : ∀ l ∈ A, v l ∈ (A.image u).image F → F (u l) = v l := fun l hl hm => by
    obtain ⟨y, hy, e1⟩ := Finset.mem_image.1 hm
    obtain ⟨r, hr, e2, e3⟩ := hF y hy
    have : u r = u l := h r hr l hl (by rw [← e3]; exact e1)
    rw [← this, e2]; exact e1
  refine Nat.succ_le_of_lt (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sub, fun hE => hne ?_⟩))
  rw [← back i hi (by rw [hE]; exact Finset.mem_image_of_mem v hi), ← back k hk (by rw [hE]; exact Finset.mem_image_of_mem v hk), e]

variable {n : ℕ} {c : ℕ → Config n} {e f j k : Fin n} {t T r : ℕ}

/-- The robots other than the two ends. -/
def fiveStraysBelow (e f : Fin n) : Finset (Fin n) := (Finset.univ.erase e).erase f

theorem fiveStrays_mem : j ∈ fiveStraysBelow e f ↔ j ≠ e ∧ j ≠ f := by
  unfold fiveStraysBelow
  rw [Finset.mem_erase, Finset.mem_erase]
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, Finset.mem_univ j⟩⟩

/-- The number of columns with a robot below the ends. -/
def fiveStraysCols (p : Config n) (e f : Fin n) : ℕ := ((fiveStraysBelow e f).image fun j => p j 0).card

/-- How many robots below the ends make a long move from `p` to `p'`. -/
def fiveStraysLongs (p p' : Config n) (e f : Fin n) : ℕ := ((fiveStraysBelow e f).filter fun j => ¬ FiveFarBrief p j (p' j)).card

/-- **In round `r` two robots of one column below the ends part**, and neither makes a long move. -/
def FiveStraysPart (c : ℕ → Config n) (e f : Fin n) (r : ℕ) : Prop :=
  ∃ j k, j ≠ e ∧ j ≠ f ∧ k ≠ e ∧ k ≠ f ∧ FiveFarBrief (c r) j (c (r + 1) j) ∧ FiveFarBrief (c r) k (c (r + 1) k) ∧
    c r j 0 = c r k 0 ∧ c (r + 1) j 0 ≠ c (r + 1) k 0

theorem fiveStrays_cols_le (hef : f ≠ e) (p : Config n) : fiveStraysCols p e f ≤ n - 2 := by
  refine Finset.card_image_le.trans ?_
  unfold fiveStraysBelow
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hef, Finset.mem_univ f⟩), Finset.card_erase_of_mem (Finset.mem_univ e),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- **One round**: the number of columns falls by at most the number of long moves, and by one less if two robots of a column part. -/
theorem fiveStrays_round (c : ℕ → Config n) (e f : Fin n) (r : ℕ) :
    fiveStraysCols (c r) e f + (if FiveStraysPart c e f r then 1 else 0) ≤
      fiveStraysCols (c (r + 1)) e f + fiveStraysLongs (c r) (c (r + 1)) e f := by
  obtain ⟨A, hA⟩ : ∃ A, A = (fiveStraysBelow e f).filter fun j => FiveFarBrief (c r) j (c (r + 1) j) := ⟨_, rfl⟩
  have memA : ∀ i, i ∈ A ↔ (i ≠ e ∧ i ≠ f) ∧ FiveFarBrief (c r) i (c (r + 1) i) := fun i => by
    rw [hA, Finset.mem_filter, fiveStrays_mem]
  obtain ⟨h1, h2⟩ := fiveStrays_image A (fun j => c r j 0) (fun j => c (r + 1) j 0) fun i hi k hk he =>
    fiveStrays_eq ((memA i).1 hi).2 ((memA k).1 hk).2 he
  have h3 : fiveStraysCols (c r) e f ≤ (A.image fun j => c r j 0).card + fiveStraysLongs (c r) (c (r + 1)) e f := by
    have hsub : (fiveStraysBelow e f).image (fun j => c r j 0) ⊆ A.image (fun j => c r j 0) ∪
        ((fiveStraysBelow e f).filter fun j => ¬ FiveFarBrief (c r) j (c (r + 1) j)).image fun j => c r j 0 := fun y hy => by
      obtain ⟨i, hi, e1⟩ := Finset.mem_image.1 hy
      by_cases hB : FiveFarBrief (c r) i (c (r + 1) i)
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, (memA i).2 ⟨fiveStrays_mem.1 hi, hB⟩, e1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hi, hB⟩, e1⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  have h4 : (A.image fun j => c (r + 1) j 0).card ≤ fiveStraysCols (c (r + 1)) e f :=
    Finset.card_le_card (Finset.image_subset_image (by rw [hA]; exact Finset.filter_subset _ _))
  split_ifs with hP
  · obtain ⟨j, k, je, jf, ke, kf, bj, bk, e1, e2⟩ := hP
    have := h2 ⟨j, (memA j).2 ⟨⟨je, jf⟩, bj⟩, k, (memA k).2 ⟨⟨ke, kf⟩, bk⟩, e1, e2⟩
    omega
  · omega

/-- **The rounds in which two robots of one column part, over all series**: at most `n - 2` and the number of long moves. -/
theorem fiveStrays_parts (hef : f ≠ e) (htT : t ≤ T) :
    ((Finset.Ico t T).filter fun r => FiveStraysPart c e f r).card ≤
      (n - 2) + ∑ r ∈ Finset.Ico t T, fiveStraysLongs (c r) (c (r + 1)) e f := by
  have key : ((Finset.Ico t T).filter fun r => FiveStraysPart c e f r).card + fiveStraysCols (c t) e f ≤
      fiveStraysCols (c T) e f + ∑ r ∈ Finset.Ico t T, fiveStraysLongs (c r) (c (r + 1)) e f := by
    rw [Finset.card_filter]
    induction T, htT using Nat.le_induction with
    | base => simp
    | succ T h ih =>
      rw [Finset.sum_Ico_succ_top h, Finset.sum_Ico_succ_top h]
      have := fiveStrays_round c e f T
      omega
  have := fiveStrays_cols_le hef (c T)
  omega

/-- **All landings outside**: at most `n - 2`, the long moves, and the rounds with a landing outside in which no two robots of a column part. -/
theorem fiveStrays_strays (hef : f ≠ e) (htT : t ≤ T) :
    strays c e f t T ≤ (n - 2) + ∑ r ∈ Finset.Ico t T, fiveStraysLongs (c r) (c (r + 1)) e f +
      ((Finset.Ico t T).filter fun r => Stray c e f r ∧ ¬ FiveStraysPart c e f r).card := by
  refine le_trans ?_ (Nat.add_le_add_right (fiveStrays_parts (c := c) hef htT) _)
  refine le_trans (Finset.card_le_card fun r hr => ?_) (Finset.card_union_le _ _)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr
  by_cases hP : FiveStraysPart c e f r
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, hP⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h2, hP⟩)

/-- Two robots that make no long move from `t` to `T` keep the strict order of their columns. -/
theorem fiveStrays_order (htT : t ≤ T) (hj : ∀ r, t ≤ r → r < T → FiveFarBrief (c r) j (c (r + 1) j))
    (hk : ∀ r, t ≤ r → r < T → FiveFarBrief (c r) k (c (r + 1) k)) (h : c t j 0 < c t k 0) : c T j 0 < c T k 0 := by
  induction T, htT using Nat.le_induction with
  | base => exact h
  | succ T h1 ih =>
    exact fiveStrays_lt (hj T h1 (by omega)) (hk T h1 (by omega))
      (ih (fun r a b => hj r a (by omega)) fun r a b => hk r a (by omega))

end Count

/-! ## In a run -/

section Runs

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f j k : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {r : ℕ}

/-- **Who goes briefly out of a column in which another robot below rests, parts from it**, for every choice. -/
theorem fiveStrays_leaves (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (je : j ≠ e) (jf : j ≠ f)
    (ke : k ≠ e) (kf : k ≠ f) (hj : c (r + 1) j ≠ c r j) (hB : FiveFarBrief (c r) j (c (r + 1) j)) (hk : c (r + 1) k = c r k)
    (h : c r j 0 = c r k 0) : FiveStraysPart c e f r := by
  refine ⟨j, k, je, jf, ke, kf, hB, by rw [hk]; exact fiveStrays_stay _ _, h, ?_⟩
  obtain ⟨s, hs, es⟩ := hr.step r
  have K := fiveStrays_kind (m := m) (col := col) hχ (hr.inj r) H (τ := σ r) hs je jf
  rw [← es] at K
  rw [hk, ← h]
  exact (K.resolve_left hj).resolve_right (not_not.2 hB)

/-- **In a round without `FiveStraysPart` nobody rests in the column that a brief mover leaves.** -/
theorem fiveStrays_mates (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (hP : ¬ FiveStraysPart c e f r)
    (je : j ≠ e) (jf : j ≠ f) (ke : k ≠ e) (kf : k ≠ f) (hj : c (r + 1) j ≠ c r j) (hB : FiveFarBrief (c r) j (c (r + 1) j))
    (h : c r j 0 = c r k 0) :
    c (r + 1) k ≠ c r k ∧ (c (r + 1) k 0 = c (r + 1) j 0 ∨ ¬ FiveFarBrief (c r) k (c (r + 1) k)) := by
  refine ⟨fun hk => hP (fiveStrays_leaves hχ hr H je jf ke kf hj hB hk h), ?_⟩
  by_cases hBk : FiveFarBrief (c r) k (c (r + 1) k)
  · left
    by_contra hne
    exact hP ⟨j, k, je, jf, ke, kf, hB, hBk, h, fun h => hne h.symm⟩
  · exact Or.inr hBk

end Runs

end

end MobilityMatters.Survey.Separation.Opaque.FiveStrays
