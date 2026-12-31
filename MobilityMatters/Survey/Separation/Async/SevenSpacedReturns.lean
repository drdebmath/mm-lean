module

public import MobilityMatters.Survey.Separation.Async.SevenSlowReturns
public import MobilityMatters.Survey.Separation.Async.SevenStretch
public import MobilityMatters.Survey.Separation.Async.SevenOver

@[expose] public section

/-!
# Seventh revision for `separation/async`: slow returns while the other leader is outside its base

Hub task 7188.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SpacedReturns` and `SlowReturns` are neither proved nor refuted here.**  One case is proved completely, with its count:
for even `n`, as long as the other leader is outside its base and no good view gives it a new target, a leader has at most
**one** return with four epochs between its two *Looks*.

| source | Lean | status |
|---|---|---|
| ours, S3 repaired, on pp. 187-189 | `SevenSlowReturns.SpacedReturns`, `SevenSlowReturns.SlowReturns` | STATED ONLY, **OPEN** |
| ours: with a leader outside, a follower stays or goes to `1/10` below a complete break | `SevenSpacedReturns.foll_rule` | PROVED, any places |
| ours: with a leader outside, a leader goes home, or breaks | `SevenSpacedReturns.lead_rule` | PROVED, end bases (`b ≠ 0`, so even `n`) |
| ours: a complete break that is not settled has all followers on one level | `SevenSpacedReturns.wait_level` | PROVED, for the states `Kd`, `Hm`, `Fo` |
| ours: two good *Looks* of one leader, the first after four epochs, one epoch between them: the start is over | `SevenSpacedReturns.one_return` | PROVED, even `n`, other leader outside and not called |
| ours: ... so at most one slow return | `SevenSpacedReturns.quiet_count` | PROVED, a special case of `SlowReturns` (even `n`, the same condition) |
| ours: between two slow returns that begin with the other leader outside, a good view moves that leader | `SevenSpacedReturns.called_between` | PROVED, even `n` |

No open statement is used as a hypothesis: not `Span`, and not `FewReturns`, `PhiDrops`, `StartLength`, `StartEnds`.
"Outside" is `SevenReturns.Past` with `0 < o`: place and target are at least `o` outside the end base.  The condition on
even `n` and on the other leader are gaps of our proof, not restrictions of the paper.

## Why

A leader outside its base makes all views unsound, so a good view is a homecoming.  Write `m` for the leader outside.

1. After one epoch `m` only goes down.  After the second one no follower has a target above its place, or more than `1/10`
   below `m`: followers only move in complete breaks.  After the third one the pending moves of the leaders are breaks or
   homecomings of that time.  Then a complete break is settled, or all followers are already `1/10` below it.  So after the
   fourth epoch **no follower moves**.
2. So two homecomings are on one row `ρ`.  Between them `m` goes only down and out, and it is on the home line both times:
   it is at the same place `o` outside.  If `o < 2/5`, a *Look* of `m` between them would move it.  If `o = 2/5`, it moves
   only when the other leader waits lower; but that leader then stays low, and the next homecoming does not come.
3. So no pending move spoils the second homecoming: it is `Homing`, and the start is over.

## Attack on the count: evidence, not a proof

Own C++ program with the literal rule, **80-bit floating point, tolerance `10⁻¹²`, not exact arithmetic**, about 14
CPU-minutes.

* **Replay**: the runs on the rays of task 7162, slowed down in task 7178, hold at this tolerance too: `n/2 - 2` returns with
  one epoch between the *Looks*, for `n = 6, 8, 12, 16`.
* **Walks in rounds**, 96038 of them, `n = 6, 7, 8, 10`, two colours, from the starts of task 7162, of task 7173, mixtures of
  both and random rows; every robot looks once in a round and may keep its move pending until the next round: all were over
  after at most `38` rounds; at most `1` return with a pause of one round, `0` with two or three.
* **Scored search** for returns with a pause of one, two and three epochs, from the same starts: at most `1`, `0`, `0`.
  **It fails its control**: from the start of the replay it does not find the `2` and `3` returns for `n = 8, 10`.  So this
  negative result has no weight.
* **By hand**: in the run of task 7173 the returns need a pending move of the other leader, and in that of task 7162 a way of
  less than `1/3`, at least `δ` in each epoch.  In a stretch of `width / δ` epochs both moves end.  No combination of the two
  with a whole stretch between the *Looks* was found.

## What is left (a flat list)

1. Even `n`, the other leader **not outside**, or called by a good view between the returns: the number of such calls.  By
   `called_between` every second slow return that begins with the other leader outside costs one call of it.
2. Even `n`, both leaders inside or on their bases: returns in sound views with a whole stretch between.
3. Odd `n`: one leader, on the middle column.
4. The sum of the cases, for `SpacedReturns`.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace SevenSpacedReturns

open Settle (Cells same_lead same_inner inner_or lead_one inner_ex)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd Toward)
open SevenReturns (offs_mix offs_out offs_half offs_inj)

/-! ## The rules while a leader is outside its base -/

section grid

variable {n m : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ q β b : ℝ} {i j k : Fin n}
  {Q : GridView m} {s z : ℝ × ℝ}

/-- Some leader is outside its base. -/
def Far (x : Fin n → ℝ × ℝ) : Prop := ∃ b k, Leads x b k ∧ Outside b (x k).1

/-- Every robot is in the view. -/
theorem in_view (hQ : Sight (lower (x i).2 x) col i Q) (c : Fin m) (j : Fin n) :
    ∃ q ∈ insert (((x i).1, 0), c) Q, q.1.1 = (x j).1 := by
  by_cases hj : j = i
  · subst hj; exact ⟨_, Finset.mem_insert_self _ _, rfl⟩
  · exact ⟨_, Finset.mem_insert_of_mem (hQ.mem hj), rfl⟩

/-- **A follower stays**, or the break is complete and it goes to `1/10` below. -/
theorem foll_rule (hfar : Far x) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Inner n (x i).1) :
    s = ((x i).1, 0) ∨ ∃ h, WaitX x h ∧ s = ((x i).1, h - 1 / 10 - (x i).2) := by
  have hv := view_pts hQ
  rcases hs with ⟨-, H, -, ⟨-, h⟩ | ⟨h, -⟩⟩ | ⟨-, ⟨-, h, hW, ⟨-, hs⟩ | ⟨h', -⟩⟩ | ⟨-, ⟨-, hs⟩ | ⟨h', -⟩⟩⟩
  · exact .inl h
  · exact absurd hi h
  · exact .inr ⟨h + (x i).2, (waitAt_iff hv).1 hW, by rw [hs]; exact Prod.ext rfl (by simp only; ring)⟩
  · exact absurd hi h'
  · rcases hs with ⟨⟨c, -, f, -, hS⟩, -⟩ | ⟨-, hs⟩
    · exfalso
      obtain ⟨b, k, hk, ho⟩ := hfar
      obtain ⟨q, hq, e1⟩ := in_view hQ c k
      have hm := Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1)) hq
      exact (hS.1 b hk.1 _ hm (by show Wide q.1.1 b; rw [e1]; exact hk.2)).2 (by show Outside b q.1.1; rw [e1]; exact ho)
    · exact .inl hs
  · exact absurd hi h'

/-- **The destinations of a leader** of an end base `b`: home; stay; down to the other leader; along its height, out to `1/2`
if a follower is more than `1/10` below, or to `2/5`; down, if it is not at `2/5`. -/
theorem lead_rule (hn : 5 ≤ n) (hb : b ≠ 0) (hfar : Far x) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) (hl : Leads x b i) :
    (∃ H, HomeX x H ∧ s = (b, H - (x i).2)) ∨ s = ((x i).1, 0) ∨
    (offs b (x i).1 = 2 / 5 ∧ ∃ b' j, b' ≠ b ∧ Leads x b' j ∧ offs b' (x j).1 = 2 / 5 ∧ (x j).2 < (x i).2 ∧
      s = ((x i).1, (x j).2 - (x i).2)) ∨
    (s.2 = 0 ∧ ∃ g, Inner n (x g).1 ∧ (x g).2 + 1 / 10 < (x i).2) ∨ (s.2 = 0 ∧ offs b s.1 = 2 / 5) ∨
    (offs b (x i).1 ≠ 2 / 5 ∧ s.1 = (x i).1 ∧ s.2 ≤ 0) := by
  have hv := view_pts hQ
  rcases hs with ⟨-, H, hH, ⟨h, -⟩ | ⟨-, b', hb', hw', h⟩⟩ | ⟨-, ⟨-, h, -, ⟨h', -⟩ | ⟨-, hs⟩⟩ | ⟨-, ⟨h', -⟩ |
    ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd hl.2 (h b hl.1)
  · have e1 := wide_unique hn hb' hl.1 hw' hl.2
    rw [e1] at h
    exact .inl ⟨H + (x i).2, (homeAt_iff hv).1 hH, by rw [h]; exact Prod.ext rfl (by simp only; ring)⟩
  · exact absurd hl.2 (h' b hl.1)
  · exact .inr (.inl hs)
  · exact absurd hl.2 (h' b hl.1)
  have e1 := wide_unique hn hb' hl.1 hw' hl.2
  rw [e1] at hs
  rcases hs with ⟨⟨c, -, hS⟩, -⟩ | ⟨-, v, ⟨⟨q, hq, hf, hv1⟩, -⟩, hB⟩
  · exfalso
    obtain ⟨b₀, k, hk, ho⟩ := hfar
    obtain ⟨q, hq, e2⟩ := in_view hQ c k
    exact (hS.1 b₀ hk.1 _ hq (by rw [e2]; exact hk.2)).2 (by rw [e2]; exact ho)
  obtain ⟨q1, q2⟩ := tidy_inner hn hq hf
  obtain ⟨g, -, rfl⟩ := (hQ q).1 q1
  have hv1 : (x g).2 - (x i).2 = v := hv1
  rcases hB with ⟨a, ⟨-, l, hlQ, ⟨b'', hb'', hne, hw'', ho, h3, -⟩, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h5, rfl⟩⟩⟩ |
    ⟨a, ⟨-, rfl⟩ | ⟨h5, ⟨h6, rfl⟩ | ⟨-, rfl⟩⟩⟩
  · obtain ⟨j, -, rfl⟩ := (hQ l).1 hlQ
    have h3 : (x j).2 - (x i).2 < 0 := h3
    exact .inr (.inr (.inl ⟨a, b'', j, hne, ⟨hb'', hw''⟩, ho, by linarith, rfl⟩))
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr (.inl ⟨rfl, g, q2, by linarith [not_le.1 h5]⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, offs_out hb _⟩))))
  · exact .inr (.inr (.inr (.inl ⟨rfl, g, q2, by linarith [h6.2]⟩)))
  · exact .inr (.inr (.inr (.inr (.inr ⟨a, rfl, by show v - 2 * _ - 2 ≤ (0 : ℝ); linarith [not_le.1 h5]⟩))))

/-! ## The pending moves -/

/-- A target `z` at the height of the leader: a follower is more than `1/10` below, or `z` is between the leader and `2/5`. -/
def Side (x : Fin n → ℝ × ℝ) (b : ℝ) (j : Fin n) (z : ℝ × ℝ) : Prop :=
  (∃ g, Inner n (x g).1 ∧ (x g).2 + 1 / 10 < (x j).2) ∨ (offs b (x j).1 ≤ offs b z.1 ∧ offs b z.1 ≤ 2 / 5) ∨
    (2 / 5 ≤ offs b z.1 ∧ offs b z.1 ≤ offs b (x j).1)

/-- **A pending move of a break**: straight down, or sideways. -/
def Kd (x y : Fin n → ℝ × ℝ) (b : ℝ) (j : Fin n) : Prop :=
  (y j).2 ≤ (x j).2 ∧ ((y j).1 = (x j).1 ∨ ((y j).2 = (x j).2 ∧ Side x b j (y j)))

/-- **A pending homecoming** to a row `H` with no follower above it. -/
def Hm (x y : Fin n → ℝ × ℝ) (b : ℝ) (j : Fin n) : Prop :=
  ∃ H, (∀ g, Inner n (x g).1 → (x g).2 ≤ H) ∧
    (0 ≤ offs b (y j).1 ∧ offs b (y j).1 ≤ offs b (x j).1 ∧ offs b (x j).1 ≤ 2 / 5) ∧
    (x j).2 = H + offs b (x j).1 / 4 ∧ (y j).2 = H + offs b (y j).1 / 4

/-- **A pending move of the follower `f`**: none, or down, not more than `1/10` below the leader `k`. -/
def Fo (x y : Fin n → ℝ × ℝ) (k f : Fin n) : Prop :=
  (y f).2 = (x f).2 ∨ ((x k).2 - 1 / 10 ≤ (y f).2 ∧ (y f).2 ≤ (x f).2)

/-- The new target `z` of a leader, if it does not go home. -/
def Brk (x : Fin n → ℝ × ℝ) (b : ℝ) (i : Fin n) (z : ℝ × ℝ) : Prop :=
  z.2 ≤ (x i).2 ∧ (z = x i ∨ (offs b (x i).1 = 2 / 5 ∧ z.1 = (x i).1 ∧
    ∃ b' j, b' ≠ b ∧ Leads x b' j ∧ offs b' (x j).1 = 2 / 5 ∧ (x j).2 < (x i).2) ∨
    (z.2 = (x i).2 ∧ Side x b i z) ∨ (offs b (x i).1 ≠ 2 / 5 ∧ z.1 = (x i).1))

theorem lead_next (hn : 5 ≤ n) (hb : b ≠ 0) (hfar : Far x) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) (hl : Leads x b i) (hT : Toward q (x i) z s) :
    (∃ H, HomeX x H ∧ s = (b, H - (x i).2)) ∨ Brk x b i z := by
  have hr := lead_rule hn hb hfar hQ hs hl
  obtain ⟨β, b0, b1, rfl, -⟩ := hT
  have b1' := sub_nonneg.2 b1
  have z2 : (partWay (x i) (s.1, s.2 + (x i).2) β).2 = (x i).2 + β * s.2 := by rw [part_snd]; ring
  have zo : offs b (partWay (x i) (s.1, s.2 + (x i).2) β).1 = offs b (x i).1 + β * (offs b s.1 - offs b (x i).1) := by
    rw [part_fst, offs_mix hb]
  have z1 : s.1 = (x i).1 → (partWay (x i) (s.1, s.2 + (x i).2) β).1 = (x i).1 := fun h => by
    rw [part_fst, h]; ring
  refine hr.imp id ?_
  rintro (h | ⟨a, b', j, hne, hj, hoj, hlt, h⟩ | ⟨h, hg⟩ | ⟨h, ho⟩ | ⟨a, h, h'⟩)
  · have h1 : s.1 = (x i).1 := by rw [h]
    have h3 : s.2 = 0 := by rw [h]
    refine ⟨by rw [z2, h3]; linarith, .inl (Prod.ext (z1 h1) (by rw [z2, h3]; ring))⟩
  · have h1 : s.1 = (x i).1 := by rw [h]
    have h3 : s.2 = (x j).2 - (x i).2 := by rw [h]
    refine ⟨?_, .inr (.inl ⟨a, z1 h1, b', j, hne, hj, hoj, hlt⟩)⟩
    rw [z2, h3]
    linarith [mul_nonneg b0 (sub_nonneg.2 hlt.le)]
  · have h3 : (partWay (x i) (s.1, s.2 + (x i).2) β).2 = (x i).2 := by rw [z2, h]; ring
    exact ⟨h3.le, .inr (.inr (.inl ⟨h3, .inl hg⟩))⟩
  · have h3 : (partWay (x i) (s.1, s.2 + (x i).2) β).2 = (x i).2 := by rw [z2, h]; ring
    refine ⟨h3.le, .inr (.inr (.inl ⟨h3, .inr ?_⟩))⟩
    rw [zo, ho]
    rcases le_total (offs b (x i).1) (2 / 5) with h4 | h4
    · have p1 := mul_nonneg b0 (sub_nonneg.2 h4)
      have p2 := mul_nonneg b1' (sub_nonneg.2 h4)
      exact .inl ⟨by linarith, by linarith⟩
    · have p1 := mul_nonneg b0 (sub_nonneg.2 h4)
      have p2 := mul_nonneg b1' (sub_nonneg.2 h4)
      exact .inr ⟨by linarith, by linarith⟩
  · refine ⟨?_, .inr (.inr (.inr ⟨a, z1 h⟩))⟩
    rw [z2]
    linarith [mul_nonneg b0 (neg_nonneg.2 h')]

theorem Brk.kd (h : Brk x b i (y i)) : Kd x y b i := by
  obtain ⟨h1, h | ⟨-, h, -⟩ | h | ⟨-, h⟩⟩ := h
  · exact ⟨h1, .inl (by rw [h])⟩
  · exact ⟨h1, .inl h⟩
  · exact ⟨h1, .inr h⟩
  · exact ⟨h1, .inl h⟩

theorem kd_rest (h : y j = x j) : Kd x y b j := ⟨by rw [h], .inl (by rw [h])⟩

/-- A move keeps the kind of the pending move, if no follower rises. -/
theorem kd_move (hb : b ≠ 0) (_b0 : 0 ≤ β) (b1 : β ≤ 1) (hj : x' j = partWay (x j) (y j) β)
    (hg : ∀ g, Inner n (x g).1 → Inner n (x' g).1 ∧ (x' g).2 ≤ (x g).2) (hy : y' j = y j) (h : Kd x y b j) :
    Kd x' y' b j := by
  have b1' := sub_nonneg.2 b1
  obtain ⟨h1, h⟩ := h
  have p1 := mul_nonneg b1' (sub_nonneg.2 h1)
  have e2 : (x' j).2 = (x j).2 + β * ((y j).2 - (x j).2) := by rw [hj, part_snd]
  have e1 : (x' j).1 = (x j).1 + β * ((y j).1 - (x j).1) := by rw [hj, part_fst]
  refine ⟨by rw [hy, e2]; linarith, ?_⟩
  rw [hy]
  rcases h with h | ⟨h, hS⟩
  · left; rw [e1, h]; ring
  have e3 : (x' j).2 = (x j).2 := by rw [e2, h]; ring
  refine .inr ⟨by rw [e3, h], ?_⟩
  have eo : offs b (x' j).1 = offs b (x j).1 + β * (offs b (y j).1 - offs b (x j).1) := by rw [e1, offs_mix hb]
  rcases hS with ⟨g, g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
  · obtain ⟨a, a'⟩ := hg g g1
    exact .inl ⟨g, a, by rw [e3]; linarith⟩
  · have p2 := mul_nonneg b1' (sub_nonneg.2 g1)
    exact .inr (.inl ⟨by rw [eo]; linarith, g2⟩)
  · have p2 := mul_nonneg b1' (sub_nonneg.2 g2)
    exact .inr (.inr ⟨g1, by rw [eo]; linarith⟩)

theorem hm_move (hb : b ≠ 0) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hj : x' j = partWay (x j) (y j) β)
    (hg : ∀ g, Inner n (x' g).1 → Inner n (x g).1 ∧ (x' g).2 ≤ (x g).2) (hy : y' j = y j) (h : Hm x y b j) :
    Hm x' y' b j := by
  have b1' := sub_nonneg.2 b1
  obtain ⟨H, h1, ⟨h2, h3, h4⟩, h5, h6⟩ := h
  have eo : offs b (x' j).1 = offs b (x j).1 + β * (offs b (y j).1 - offs b (x j).1) := by
    rw [hj, part_fst, offs_mix hb]
  have p1 := mul_nonneg b1' (sub_nonneg.2 h3)
  have p2 := mul_nonneg b0 (sub_nonneg.2 h3)
  have e2 : (x' j).2 = H + offs b (x' j).1 / 4 := by rw [eo, hj, part_snd, h5, h6]; ring
  refine ⟨H, fun g hg' => (hg g hg').2.trans (h1 g (hg g hg').1), ?_, e2, by rw [hy]; exact h6⟩
  rw [hy, eo]
  exact ⟨h2, by linarith, by linarith⟩

/-- **A complete break that is not settled has all followers `1/10` below it.** -/
theorem wait_level {h : ℝ} (hW : WaitX x h) (hk : Leads x b k) (hL : ∀ b j, Leads x b j → Kd x y b j ∨ Hm x y b j)
    (hF : ∀ f, Inner n (x f).1 → Fo x y k f) (hno : ¬ Settled x y) :
    ∀ f, Inner n (x f).1 → (x f).2 = h - 1 / 10 := by
  by_contra hne
  refine hno fun b' j hj => ⟨⟨(hW.1 b' j hj).1, ?_⟩, fun f hf => ⟨?_, ?_⟩⟩
  · obtain ⟨w1, w2⟩ := hW.1 b' j hj
    rcases hL b' j hj with ⟨-, h' | ⟨-, ⟨g, g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩⟩⟩ | ⟨H, h1, -, h3, -⟩
    · rw [h']; exact w1
    · linarith [hW.2 g g1]
    · linarith
    · linarith
    · exfalso
      refine hne fun f hf => le_antisymm ?_ (hW.2 f hf)
      have := h1 f hf
      rw [w1] at h3
      linarith
  · rw [(hW.1 b' j hj).2]; exact hW.2 f hf
  · have w2 := (hW.1 b k hk).2
    have w3 := hW.2 f hf
    rw [(hW.1 b' j hj).2]
    rcases hF f hf with h' | ⟨h', -⟩ <;> linarith

/-- A leader at `2/5` or further out, below the home line of `ρ`, sees no homecoming. -/
theorem low_not_home (hn : 5 ≤ n) (hc : Cells x e) {ρ H h : ℝ} (hρ : ∀ f, Inner n (x f).1 → (x f).2 = ρ) (hl : Leads x b j)
    (ho : 2 / 5 ≤ offs b (x j).1) (hh : (x j).2 ≤ h) (hlt : h < ρ + 1 / 10) (hH : HomeX x H) : False := by
  obtain ⟨f, hf⟩ := inner_ex hn hc
  have e1 := (hρ f hf).symm.trans (hH.1 f hf)
  obtain ⟨⟨-, a⟩, a'⟩ := hH.2.1 b j hl
  linarith

end grid

/-! ## The run -/

section runs

open SevenOver (Looking unit_event robot_event completes_aims)
open SevenReturns (Stay Past Gone stay_start stay_run lead_same past_succ past_run look_goes outer_not_sound)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}

theorem carry {S : ℕ → Prop} {a t : ℕ} (hat : a ≤ t) (h : S a) (hs : ∀ u, a ≤ u → u < t → S u → S (u + 1)) : S t := by
  have key : ∀ u, a ≤ u → u ≤ t → S u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => h
    | succ u hu ih => exact fun hut => hs u hu (by omega) (ih (by omega))
  exact key t hat le_rfl

/-- After a robot has completed a move there is a time, now or at the next step, at which it rests at that target. -/
theorem rest_at (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hS : ∀ t, Stay r α c e t) {i : Fin w.1.n} {q : ℕ} (hq : r.Completes q i) :
    ∃ q', q ≤ q' ∧ q' ≤ q + 1 ∧ placesAt r α c q' i = aimsAt r α c q i ∧ aimsAt r α c q' i = aimsAt r α c q i := by
  rcases robot_event hδ hr hn h2 (hS q).framed i with ⟨β, -, -, -, k⟩ | hk
  · exact ⟨q + 1, by omega, le_rfl, completes_aims hq, k⟩
  · exact ⟨q, le_rfl, by omega, hk.2.1.symm, rfl⟩

/-- **What holds for robot `i` when it rests and after each of its *Looks*, and is kept by moves, holds after one epoch.** -/
theorem settle (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hS : ∀ t, Stay r α c e t) (i : Fin w.1.n) {S : ℕ → Prop} {a b T : ℕ} (he : r.Epoch a b)
    (h1 : ∀ u, a ≤ u → u < T → aimsAt r α c (u + 1) i = placesAt r α c (u + 1) i → S (u + 1))
    (h3 : ∀ u, a ≤ u → u < T → Looking r α c u i → S (u + 1))
    (h4 : ∀ u, a ≤ u → u < T → S u → ∀ β, 0 ≤ β → β ≤ 1 →
      placesAt r α c (u + 1) i = partWay (placesAt r α c u i) (aimsAt r α c u i) β →
      aimsAt r α c (u + 1) i = aimsAt r α c u i → S (u + 1)) : ∀ t, b ≤ t → t ≤ T → S t := by
  intro t bt tT
  obtain ⟨p, q, ap, pq, qb, -, hq⟩ := he.2 i
  have hq1 : S (q + 1) := by
    rcases robot_event hδ hr hn h2 (hS q).framed i with ⟨β, -, -, -, k⟩ | hk
    · exact h1 q (by omega) (by omega) (k.trans (completes_aims hq).symm)
    · exact h3 q (by omega) (by omega) hk
  refine carry (a := q + 1) (by omega) hq1 fun u hu hut hSu => ?_
  rcases robot_event hδ hr hn h2 (hS u).framed i with ⟨β, b0, b1, k, k'⟩ | hk
  · exact h4 u (by omega) (by omega) hSu β b0 b1 k k'
  · exact h3 u (by omega) (by omega) hk

/-- **Two good *Looks* are one too many.**  Even `n`; the leader `k` is outside its base at time `s`, and until `v` no good view
gives it a new target.  If another leader `l` has good views at `u`, four epochs after `s`, and at `v`, one epoch after `u`,
then the start is over by time `v`. -/
theorem one_return (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {k l : Fin w.1.n} (hlk : l ≠ k)
    {b₀ o h : ℝ} {s u v : ℕ} (hk : Leads (SevenReturns.at_ r α c s) b₀ k) (h0 : 0 < o) (ho : o ≤ 2 / 5)
    (hP : Past r α c b₀ o h k s)
    (hq : ∀ t, s ≤ t → t < v → aimAt r (t + 1) k ≠ aimAt r t k → ¬ Sees r α c t k)
    (hu : Sees r α c u l) (hv : LeadLooks r α c v l) (hv' : Sees r α c v l) (e1 : r.EpochsBetween 4 s u)
    (e2 : r.EpochsBetween 1 u v) (hO : ∀ t ≤ v, ¬ Over r α c t) : False := by
  obtain ⟨e, hS0⟩ := stay_start hδ hr hn h2 hF
  have hS : ∀ t, Stay r α c e t := fun t => stay_run hr hn h2 hS0 t (Nat.zero_le t)
  have hc : ∀ t, Cells (placesAt r α c t) e := fun t j => ((hS t).2 j).1
  have hne0 : ∀ {b : ℝ}, Base w.1.n b → b ≠ 0 := fun {b} hb h => by
    have hr5 : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
    have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
    rcases (base_even hodd).1 hb with rfl | rfl <;> rw [hh] at h <;> linarith
  have hb0 : b₀ ≠ 0 := hne0 hk.1
  have led : ∀ {b j t} t', Leads (placesAt r α c t) b j → Leads (placesAt r α c t') b j := fun {b j t} t' hl =>
    same_lead hn (hc t) (hc t') hl
  have inn : ∀ {f t} t', Inner w.1.n (placesAt r α c t f).1 → Inner w.1.n (placesAt r α c t' f).1 := fun {f t} t' hf =>
    same_inner hn (hc t) (hc t') hf
  have hk' : ∀ t, Leads (placesAt r α c t) b₀ k := fun t => led (t := s) t hk
  obtain ⟨T₀, E₀, T₁, E₁, T₂, E₂, T₃, E₃, h3u⟩ := e1
  obtain ⟨T₄, E₄, h4v⟩ := e2
  have l0 := E₀.1
  have l1 := E₁.1
  have l2 := E₂.1
  have l3 := E₃.1
  have l4 := E₄.1
  have h3u : T₃ ≤ u := h3u
  have h4v : T₄ ≤ v := h4v
  -- the leader `k` stays outside
  have out : ∀ t, s ≤ t → t ≤ v → 0 < offs b₀ (placesAt r α c t k).1 := fun t a a' =>
    lt_of_lt_of_le h0 (past_run hδ hr hn h2 (hS s) hk hb0 ho hP t a fun u' a1 a2 => hq u' a1 (by omega)).1.out
  have far : ∀ t, s ≤ t → t ≤ v → Far (placesAt r α c t) := fun t a a' =>
    ⟨b₀, k, hk' t, SevenStretch.outside_of_offs hb0 (out t a a')⟩
  have home_iff : ∀ t H, HomeAt w.1.n (Finset.univ.image (SevenReturns.at_ r α c t)) H ↔ HomeX (placesAt r α c t) H := by
    intro t H
    have := homeAt_iff (n := w.1.n) (x := placesAt r α c t) (H := H) (v := 0)
      (S := Finset.univ.image (SevenReturns.at_ r α c t)) fun p => by
        rw [Finset.mem_image]
        constructor
        · rintro ⟨j, -, rfl⟩; exact ⟨j, by rw [sub_zero]; rfl⟩
        · rintro ⟨j, rfl⟩; exact ⟨j, Finset.mem_univ _, by rw [sub_zero]; rfl⟩
    rwa [add_zero] at this
  have good : ∀ t, s ≤ t → t ≤ v → ∀ j, Sees r α c t j → ∃ H, HomeX (placesAt r α c t) H := fun t a a' j hj => by
    obtain ⟨H, hH⟩ := (SevenStretch.sees_iff_far (hk' t) (.inr (SevenStretch.outside_of_offs hb0 (out t a a')))).1 hj
    exact ⟨H, (home_iff t H).1 hH⟩
  -- a Look of `k` is a break, or it keeps the target
  have lookk : ∀ t, s ≤ t → t < v → Looking r α c t k → Brk (placesAt r α c t) b₀ k (aimsAt r α c (t + 1) k) := by
    rintro t a a' ⟨-, hy, -, Q, σ, z, hQ, hs, hT⟩
    rcases lead_next hn hb0 (far t a a'.le) hQ hs (hk' t) hT with ⟨H, hH, -⟩ | hB
    · have hsame : aimAt r (t + 1) k = aimAt r t k := by
        by_contra hne
        exact hq t a a' hne (.inl ⟨H, (home_iff t H).2 hH⟩)
      have : aimsAt r α c (t + 1) k = placesAt r α c t k := by
        rw [← hy]; unfold aimsAt shape; rw [hsame]
      exact ⟨by rw [this], .inl this⟩
    · exact hB
  -- first epoch: `k` only goes down
  have D0 : ∀ t, T₀ ≤ t → t ≤ v → (aimsAt r α c t k).2 ≤ (placesAt r α c t k).2 := by
    refine settle hδ hr hn h2 hS k E₀ (fun t _ _ h => by rw [h]) (fun t a a' h => ?_) fun t _ _ hD β b0 b1 h1 h3 => ?_
    · rw [h.1]; exact (lookk t a a' h).1
    · rw [h3, h1, part_snd]
      linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hD)]
  have dn : ∀ t, T₀ ≤ t → t < v → (placesAt r α c (t + 1) k).2 ≤ (placesAt r α c t k).2 := by
    intro t a a'
    rcases robot_event hδ hr hn h2 (hS t).framed k with ⟨β, b0, b1, h1, -⟩ | h
    · rw [h1, part_snd]
      linarith [mul_nonneg b0 (sub_nonneg.2 (D0 t a a'.le))]
    · rw [h.1]
  -- second epoch: the targets of followers
  have hq0 : ∀ _ : ℕ, 0 ≤ δ / α := fun t => (div_pos hδ (hS t).1).le
  have D1 : ∀ f, Inner w.1.n (placesAt r α c s f).1 → ∀ t, T₁ ≤ t → t ≤ v →
      Fo (placesAt r α c t) (aimsAt r α c t) k f := by
    intro f hf
    refine settle hδ hr hn h2 hS f E₁ (fun t _ _ h => .inl (by rw [h])) (fun t a a' h => ?_)
      fun t a a' hD β b0 b1 h1 h3 => ?_
    · obtain ⟨hx, -, -, Q, σ, z, hQ, hs, hT⟩ := h
      rw [hx]
      rcases foll_rule (far t (by omega) a'.le) hQ hs (inn t hf) with rfl | ⟨h', hW, rfl⟩
      · obtain ⟨-, d1, d2, -⟩ := Toward.vert (k := (placesAt r α c t f).2) (hq0 t) (by rwa [sub_self]) le_rfl
        exact .inl (le_antisymm d2 d1)
      · obtain ⟨-, d1, d2, -⟩ := hT.vert (hq0 t) (hW.2 f (inn t hf))
        exact .inr ⟨by rw [(hW.1 b₀ k (hk' t)).2]; exact d1, d2⟩
    · unfold Fo
      rw [h3, h1, part_snd]
      rcases hD with hD | ⟨hD, hD'⟩
      · left; rw [hD]; ring
      · right
        exact ⟨by linarith [dn t (by omega) a'], by linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hD')]⟩
  have fall : ∀ f, Inner w.1.n (placesAt r α c s f).1 → ∀ t, T₁ ≤ t → t < v →
      (placesAt r α c (t + 1) f).2 ≤ (placesAt r α c t f).2 := by
    intro f hf t a a'
    rcases robot_event hδ hr hn h2 (hS t).framed f with ⟨β, b0, b1, h1, -⟩ | h
    · have hle : (aimsAt r α c t f).2 ≤ (placesAt r α c t f).2 := (D1 f hf t a a'.le).elim le_of_eq And.right
      rw [h1, part_snd]
      linarith [mul_nonneg b0 (sub_nonneg.2 hle)]
    · rw [h.1]
  -- third epoch: the targets of leaders
  have D2 : ∀ b j, Leads (placesAt r α c s) b j → ∀ t, T₂ ≤ t → t ≤ v →
      Kd (placesAt r α c t) (aimsAt r α c t) b j ∨ (j ≠ k ∧ Hm (placesAt r α c t) (aimsAt r α c t) b j) := by
    intro b j hj
    have hb := hne0 hj.1
    refine settle hδ hr hn h2 hS j E₂ (fun t _ _ h => .inl (kd_rest h)) (fun t a a' h => ?_)
      fun t a a' hD β b0 b1 h1 h3 => ?_
    · by_cases hjk : j = k
      · subst hjk
        have ebb := wide_unique hn hj.1 hk.1 hj.2 hk.2
        rw [ebb, h.1]; exact .inl (lookk t (by omega) a' h).kd
      · obtain ⟨hx, -, -, Q, σ, z, hQ, hs, hT⟩ := h
        rw [hx]
        rcases lead_next hn hb (far t (by omega) a'.le) hQ hs (led t hj) hT with ⟨H, hH, rfl⟩ | hB
        · right
          obtain ⟨⟨a1, a2⟩, a3⟩ := hH.2.1 b j (led t hj)
          obtain ⟨⟨c1, c2⟩, c3, -⟩ := hT.home (hq0 t) a1 a3
          exact ⟨hjk, H, fun g hg => (hH.1 g hg).le, ⟨c1, c2, a2⟩, a3, c3⟩
        · exact .inl hB.kd
    · refine hD.imp (fun hD => kd_move hb b0 b1 h1 (fun g hg => ⟨inn _ hg, fall g (inn s hg) t (by omega) a'⟩) h3 hD)
        fun hD => ⟨hD.1, hm_move hb b0 b1 h1 (fun g hg => ⟨inn _ hg, fall g (inn s hg) t (by omega) a'⟩) h3 hD.2⟩
  -- fourth epoch: the followers rest
  have D3 : ∀ f, Inner w.1.n (placesAt r α c s f).1 → ∀ t, T₃ ≤ t → t ≤ v →
      (aimsAt r α c t f).2 = (placesAt r α c t f).2 := by
    intro f hf
    refine settle hδ hr hn h2 hS f E₃ (fun t _ _ h => by rw [h]) (fun t a a' h => ?_) fun t _ _ hD β b0 b1 h1 h3 => ?_
    · obtain ⟨hx, -, -, Q, σ, z, hQ, hs, hT⟩ := h
      rw [hx]
      have stay : z = ((placesAt r α c t f).1, 0) → (aimsAt r α c (t + 1) f).2 = (placesAt r α c t f).2 := by
        rintro rfl
        obtain ⟨-, d1, d2, -⟩ := Toward.vert (k := (placesAt r α c t f).2) (hq0 t) (by rwa [sub_self]) le_rfl
        exact le_antisymm d2 d1
      rcases foll_rule (far t (by omega) a'.le) hQ hs (inn t hf) with h | ⟨h', hW, h⟩
      · exact stay h
      · refine stay ?_
        have := wait_level hW (hk' t) (fun b j hj => (D2 b j (led s hj) t (by omega) a'.le).imp id And.right)
          (fun f hf => D1 f (inn s hf) t (by omega) a'.le) (fun hs => hO t a'.le (.inr (.inl hs))) f (inn t hf)
        rw [h, this, sub_self]
    · rw [h3, h1, part_snd, hD]; ring
  -- the two homecomings are on one row
  obtain ⟨ρ, hρ⟩ := good u (by omega) (by omega) l hu
  obtain ⟨ρ', hρ'⟩ := good v (by omega) le_rfl l hv'
  have lev : ∀ t, u ≤ t → t ≤ v → ∀ f, Inner w.1.n (placesAt r α c t f).1 → (placesAt r α c t f).2 = ρ := by
    intro t a a' f hf
    refine carry (S := fun t => (placesAt r α c t f).2 = ρ) a (hρ.1 f (inn u hf)) fun t' a1 a2 hh => ?_
    rcases robot_event hδ hr hn h2 (hS t').framed f with ⟨β, b0, b1, h1, -⟩ | h
    · show (placesAt r α c (t' + 1) f).2 = ρ
      rw [h1, part_snd, D3 f (inn s hf) t' (by omega) (by omega), hh]; ring
    · show (placesAt r α c (t' + 1) f).2 = ρ
      rw [h.1]; exact hh
  obtain ⟨f₀, hf₀⟩ := inner_ex hn (hc v)
  obtain rfl : ρ = ρ' := (lev v (by omega) le_rfl f₀ hf₀).symm.trans (hρ'.1 f₀ hf₀)
  -- the leader `k` at `u`
  obtain ⟨⟨-, o2⟩, o3⟩ := hρ.2.1 b₀ k (hk' u)
  have o1 := out u (by omega) (by omega)
  obtain ⟨⟨-, p2⟩, p3⟩ := hρ'.2.1 b₀ k (hk' v)
  obtain ⟨a, ha⟩ : ∃ a, a = offs b₀ (placesAt r α c u k).1 := ⟨_, rfl⟩
  rw [← ha] at o1 o2 o3
  have hPu : Past r α c b₀ a (ρ + a / 4) k u := by
    rcases D2 b₀ k hk u (by omega) (by omega) with ⟨d1, d⟩ | ⟨d, -⟩
    swap
    · exact absurd rfl d
    refine ⟨ha.le, o3.le, ?_, d1.trans o3.le⟩
    show a ≤ offs b₀ (aimsAt r α c u k).1
    rcases d with d | ⟨-, ⟨g, g1, g2⟩ | ⟨g1, -⟩ | ⟨g1, -⟩⟩
    · rw [d]; exact ha.le
    · linarith [hρ.1 g g1]
    · rw [ha]; exact g1
    · linarith
  have qv : ∀ s', s ≤ s' → ∀ t, t ≤ v → ∀ u', s' ≤ u' → u' < t → aimAt r (u' + 1) k ≠ aimAt r u' k → ¬ Sees r α c u' k :=
    fun s' a1 t a2 u' a3 a4 => hq u' (by omega) (by omega)
  have pst : ∀ t, u ≤ t → t ≤ v → Past r α c b₀ a (ρ + a / 4) k t := fun t a1 a2 =>
    (past_run hδ hr hn h2 (hS u) (hk' u) hb0 o2 hPu t a1 (qv u (by omega) t a2)).1
  have pa : offs b₀ (placesAt r α c v k).1 = a := by
    have q1 : a ≤ offs b₀ (placesAt r α c v k).1 := (pst v (by omega) le_rfl).out
    have q2 : (placesAt r α c v k).2 ≤ ρ + a / 4 := (pst v (by omega) le_rfl).low
    linarith
  rw [pa] at p3
  obtain ⟨p, q, up, pq, qT, hlp, hcq⟩ := E₄.2 k
  obtain ⟨q', qq, qq', hq1, hq2⟩ := rest_at hδ hr hn h2 hS hcq
  rcases o2.lt_or_eq with olt | oeq
  · -- `a < 2/5`: a Look of `k` moves it
    have hpq : p ≠ q := by
      rintro rfl
      have := hlp.1.symm.trans hcq.1
      cases this
    have hLp : Looking r α c p k := (unit_event hδ hr hn h2 (hS p).framed).2.2 k hlp
    have P1 := pst p up (by omega)
    have P2 := pst (p + 1) (by omega) (by omega)
    have hG : Gone r α c b₀ a (ρ + a / 4) k (p + 1) := by
      by_contra hno
      unfold Gone at hno
      push Not at hno
      obtain ⟨n1, n2⟩ := hno
      have op := out p (by omega) (by omega)
      have hns : ¬ Sees r α c p k := by
        intro hs
        obtain ⟨H, hH⟩ := good p (by omega) (by omega) k hs
        have hsame : aimAt r (p + 1) k = aimAt r p k := by
          by_contra hne
          exact hq p (by omega) (by omega) hne hs
        obtain ⟨-, hy, -, Q, σ, z, hQ, hz, hT⟩ := hLp
        have e3 : aimsAt r α c (p + 1) k = placesAt r α c p k := by
          rw [← hy]; unfold aimsAt shape; rw [hsame]
        obtain ⟨⟨a1, -⟩, a3⟩ := hH.2.1 b₀ k (hk' p)
        rw [(SevenOver.coming_dest hn (hc p) hH hQ hz).1 b₀ (hk' p), e3] at hT
        obtain ⟨-, -, -, c4⟩ := hT.home (hq0 p) a1 a3
        have hpos : 0 < δ / α := div_pos hδ (hS p).1
        rcases le_max_iff.1 c4 with c4 | c4 <;> linarith
      obtain ⟨z, hz⟩ := (run_event hr (fun x y h => (hS p).framed.inj hn (congrArg (fun q : P => q 0) h))).2 k hlp
      obtain ⟨-, g1, g2, g3⟩ := look_goes hδ hn h2 (hS p) (hk' p) hb0 hz hns
      have q1 := P1.out
      have q2 := P1.low
      have q3 := P2.aim_out
      have q4 : offs b₀ (SevenReturns.at_ r α c p k).1 = a := by
        rcases min_le_iff.1 (g1.trans n1) with g1 | g1 <;> linarith
      have hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (SevenReturns.at_ r α c p)) h := by
        rintro ⟨h', hW⟩
        have := (hW.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)) b₀ hk.1 (hk' p).2).1
        linarith
      exact g3 hW (by rw [q4]; exact olt.ne) (Prod.ext (offs_inj hb0 (by linarith)) (by linarith))
    have hGq := (past_run hδ hr hn h2 (hS (p + 1)) (hk' (p + 1)) hb0 o2 P2 q (by omega) (qv (p + 1) (by omega) q (by omega))).2
      olt hG
    rcases hGq with h1 | h1
    · have hP' : Past r α c b₀ (min (offs b₀ (aimsAt r α c q k).1) (2 / 5)) (ρ + a / 4) k q' := by
        refine ⟨?_, (pst q' (by omega) (by omega)).low, ?_, (pst q' (by omega) (by omega)).aim_low⟩
        · show _ ≤ offs b₀ (placesAt r α c q' k).1
          rw [hq1]; exact min_le_left _ _
        · show _ ≤ offs b₀ (aimsAt r α c q' k).1
          rw [hq2]; exact min_le_left _ _
      have h5 : min (offs b₀ (aimsAt r α c q k).1) (2 / 5) ≤ offs b₀ (placesAt r α c v k).1 :=
        (past_run hδ hr hn h2 (hS q') (hk' q') hb0 (min_le_right _ _) hP' v (by omega) (qv q' (by omega) v le_rfl)).1.out
      rw [pa] at h5
      exact absurd (lt_min h1 olt) (not_lt.2 h5)
    · have hP' : Past r α c b₀ a (aimsAt r α c q k).2 k q' := by
        refine ⟨(pst q' (by omega) (by omega)).out, ?_, (pst q' (by omega) (by omega)).aim_out, ?_⟩
        · show (placesAt r α c q' k).2 ≤ _
          rw [hq1]
        · show (aimsAt r α c q' k).2 ≤ _
          rw [hq2]
      have h5 : (placesAt r α c v k).2 ≤ (aimsAt r α c q k).2 :=
        (past_run hδ hr hn h2 (hS q') (hk' q') hb0 o2 hP' v (by omega) (qv q' (by omega) v le_rfl)).1.low
      have h1 : (aimsAt r α c q k).2 < ρ + a / 4 := h1
      linarith
  · -- `a = 2/5`: only a lower leader can move it, and that leader stays low
    have top : ∀ t, u ≤ t → t ≤ v → (placesAt r α c t k).2 ≤ ρ + 1 / 10 := fun t a1 a2 => by
      have : (placesAt r α c t k).2 ≤ ρ + a / 4 := (pst t a1 a2).low
      linarith
    have hInv : (∃ b j h', Leads (placesAt r α c v) b j ∧ h' < ρ + 1 / 10 ∧ Past r α c b (2 / 5) h' j v) ∨
        (aimsAt r α c v k).2 = ρ + 1 / 10 ∨
        ((aimsAt r α c v k).1 = (placesAt r α c v k).1 ∧ offs b₀ (placesAt r α c v k).1 ≠ 2 / 5) ∨
        (placesAt r α c v k).2 < ρ + 1 / 10 := by
      refine carry (S := fun t => (∃ b j h', Leads (placesAt r α c t) b j ∧ h' < ρ + 1 / 10 ∧ Past r α c b (2 / 5) h' j t) ∨
        (aimsAt r α c t k).2 = ρ + 1 / 10 ∨
        ((aimsAt r α c t k).1 = (placesAt r α c t k).1 ∧ offs b₀ (placesAt r α c t k).1 ≠ 2 / 5) ∨
        (placesAt r α c t k).2 < ρ + 1 / 10) (a := q') (by omega) ?_ fun t a1 a2 hI => ?_
      · rcases (top q' (by omega) (by omega)).lt_or_eq with h1 | h1
        · exact .inr (.inr (.inr h1))
        · exact .inr (.inl (by rw [hq2, ← hq1, h1]))
      by_cases hJ : ∃ b j h', Leads (placesAt r α c t) b j ∧ h' < ρ + 1 / 10 ∧ Past r α c b (2 / 5) h' j t
      · obtain ⟨b, j, h', hj, hlt, hPj⟩ := hJ
        refine .inl ⟨b, j, h', led _ hj, hlt, (past_succ hδ hr hn h2 (hS t) hj (hne0 hj.1) le_rfl hPj fun _ hs => ?_).1⟩
        obtain ⟨H, hH⟩ := good t (by omega) (by omega) j hs
        exact low_not_home hn (hc t) (lev t (by omega) (by omega)) hj hPj.out hPj.low hlt hH
      have hI := hI.resolve_left hJ
      rcases robot_event hδ hr hn h2 (hS t).framed k with ⟨β, b0, b1, h1, h3⟩ | hL
      · right
        rcases hI with hI | ⟨hI, hI'⟩ | hI
        · exact .inl (by rw [h3]; exact hI)
        · have h5 : (placesAt r α c (t + 1) k).1 = (placesAt r α c t k).1 := by rw [h1, part_fst, hI]; ring
          exact .inr (.inl ⟨by rw [h3, h5]; exact hI, by rw [h5]; exact hI'⟩)
        · exact .inr (.inr ((dn t (by omega) a2).trans_lt hI))
      have hB := lookk t (by omega) a2 hL
      obtain ⟨hx, -, hne, -⟩ := hL
      rcases (top t (by omega) (by omega)).lt_or_eq with hlt | heq
      · exact .inr (.inr (.inr (by rw [hx]; exact hlt)))
      rcases hB with ⟨z2, hz | ⟨-, -, b', j, hb', hj, hoj, hlt⟩ | ⟨hz, -⟩ | ⟨ho', hz⟩⟩
      · exact .inr (.inl (by rw [hz]; exact heq))
      · have hjk : j ≠ k := by
          rintro rfl
          exact hb' (wide_unique hn hj.1 hk.1 hj.2 (hk' t).2)
        refine .inl ⟨b', j, (placesAt r α c t j).2, led _ hj, by linarith, ?_, ?_, ?_, ?_⟩
        · show 2 / 5 ≤ offs b' (placesAt r α c (t + 1) j).1
          rw [hx]; exact hoj.ge
        · show (placesAt r α c (t + 1) j).2 ≤ _
          rw [hx]
        · show 2 / 5 ≤ offs b' (aimsAt r α c (t + 1) j).1
          rw [hne j hjk]
          rcases D2 b' j (led s hj) t (by omega) (by omega) with ⟨-, d | ⟨-, ⟨g, g1, g2⟩ | ⟨g1, -⟩ | ⟨g1, -⟩⟩⟩ |
            ⟨-, H, g1, -, g3, -⟩
          · rw [d]; exact hoj.ge
          · linarith [lev t (by omega) (by omega) g g1]
          · linarith
          · exact g1
          · obtain ⟨g, hg⟩ := inner_ex hn (hc t)
            linarith [lev t (by omega) (by omega) g hg, g1 g hg]
        · show (aimsAt r α c (t + 1) j).2 ≤ _
          rw [hne j hjk]
          rcases D2 b' j (led s hj) t (by omega) (by omega) with ⟨d, -⟩ | ⟨-, H, -, ⟨-, g2, -⟩, g3, g4⟩
          · exact d
          · linarith
      · exact .inr (.inl (by rw [hz]; exact heq))
      · exact .inr (.inr (.inl ⟨by rw [hx]; exact hz, by rw [hx]; exact ho'⟩))
    have ht : (placesAt r α c v k).2 = ρ + 1 / 10 := by linarith
    rcases hInv with ⟨b, j, h', hj, hlt, hPj⟩ | hI | ⟨-, hI⟩ | hI
    · exact low_not_home hn (hc v) hρ'.1 hj hPj.out hPj.low hlt hρ'
    · obtain ⟨l₁, l₂, -, two⟩ := SevenStartEnds.two_leaders hδ hr hn h2 hF
      obtain ⟨hvl, ⟨bl, hbl⟩, -⟩ := hv
      have hyl : aimsAt r α c v l = placesAt r α c v l := ((unit_event hδ hr hn h2 (hS v).framed).2.2 l hvl).2.1
      refine hO v le_rfl (.inr (.inr ⟨ρ, (home_iff v ρ).2 hρ',
        fun f hf => (D3 f (inn s hf) v (by omega) le_rfl).trans (hρ'.1 f hf), fun b j hj => ?_⟩))
      show (0 ≤ offs b (aimsAt r α c v j).1 ∧ offs b (aimsAt r α c v j).1 ≤ offs b (placesAt r α c v j).1) ∧
        (aimsAt r α c v j).2 = ρ + offs b (aimsAt r α c v j).1 / 4
      have hjl : j = l ∨ j = k := by
        rcases two v b j hj with h1 | h1 <;> rcases two v bl l hbl with h3 | h3 <;> rcases two v b₀ k (hk' v) with h5 | h5 <;>
          first
          | exact .inl (h1.trans h3.symm)
          | exact .inr (h1.trans h5.symm)
          | exact absurd (h3.trans h5.symm) hlk
      rcases hjl with hjl | hjl
      · obtain ⟨⟨a1, -⟩, a3⟩ := hρ'.2.1 b j hj
        rw [hjl] at a1 a3 ⊢
        rw [hyl]; exact ⟨⟨a1, le_rfl⟩, a3⟩
      · rw [hjl] at hj ⊢
        have ebb := wide_unique hn hj.1 hk.1 hj.2 (hk' v).2
        rw [ebb]
        have hy : offs b₀ (aimsAt r α c v k).1 = 2 / 5 := by
          rcases D2 b₀ k hk v (by omega) le_rfl with ⟨-, d | ⟨-, ⟨g, g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩⟩⟩ | ⟨d, -⟩
          · rw [d, pa, oeq]
          · linarith [hρ'.1 g g1]
          · linarith
          · linarith
          · exact absurd rfl d
        rw [hy, pa, hI, oeq]
        norm_num
    · exact hI (pa.trans oeq)
    · linarith

/-- **At most one slow return** of a leader in a stretch from `s` to `T` in which the other leader `k` is outside its base and
gets no target in a good view: four epochs between the two *Looks* are enough.  Even `n`. -/
theorem quiet_count (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {k l : Fin w.1.n} (hlk : l ≠ k)
    {b₀ o h : ℝ} {s T : ℕ} (hk : Leads (SevenReturns.at_ r α c s) b₀ k) (h0 : 0 < o) (ho : o ≤ 2 / 5)
    (hP : Past r α c b₀ o h k s)
    (hq : ∀ t, s ≤ t → t < T → aimAt r (t + 1) k ≠ aimAt r t k → ¬ Sees r α c t k) {E N : ℕ} (hE : 4 ≤ E) {a b : ℕ → ℕ}
    (hR : SevenSlowReturns.Slow r α c l E N a b) (hw : ∀ i < N, s ≤ a i ∧ b i ≤ T) : N ≤ 1 := by
  by_contra hN
  have i0 : 0 < N := by omega
  have i1 : 0 + 1 < N := by omega
  obtain ⟨-, -, -, g0, -⟩ := hR.1.1 0 i0
  obtain ⟨-, -, g1, g2, g3⟩ := hR.1.1 (0 + 1) i1
  exact one_return hδ hr hn h2 hodd hF hlk hk h0 ho hP (fun t a1 a2 => hq t a1 (a2.trans_le (hw _ i1).2)) g0 g1 g2
    (epochs_earlier (hw 0 i0).1 (epochs_fewer (hR.2 0 i0) hE))
    (epochs_earlier (hR.1.2 0 i1) (epochs_fewer (hR.2 _ i1) (by omega))) g3

/-- **Two slow returns cost a call of the other leader**: if the other leader `k` is outside its base when the `i`-th slow return
of `l` begins, then before the next one ends a good view gives `k` a new target.  Even `n`. -/
theorem called_between (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    {k l : Fin w.1.n} (hlk : l ≠ k) {E N : ℕ} (hE : 4 ≤ E) {a b : ℕ → ℕ} (hR : SevenSlowReturns.Slow r α c l E N a b) {i : ℕ}
    (hi : i + 1 < N) {b₀ o h : ℝ} (hk : Leads (SevenReturns.at_ r α c (a i)) b₀ k) (h0 : 0 < o) (ho : o ≤ 2 / 5)
    (hP : Past r α c b₀ o h k (a i)) :
    ∃ t, a i ≤ t ∧ t < b (i + 1) ∧ aimAt r (t + 1) k ≠ aimAt r t k ∧ Sees r α c t k := by
  by_contra hno
  have hi' : i < N := by omega
  obtain ⟨-, -, -, g0, -⟩ := hR.1.1 i hi'
  obtain ⟨-, -, g1, g2, g3⟩ := hR.1.1 (i + 1) hi
  exact one_return hδ hr hn h2 hodd hF hlk hk h0 ho hP (fun t a1 a2 a3 a4 => hno ⟨t, a1, a2, a3, a4⟩) g0 g1 g2
    (epochs_fewer (hR.2 i hi') hE) (epochs_earlier (hR.1.2 i hi) (epochs_fewer (hR.2 _ hi) (by omega))) g3

end runs

end SevenSpacedReturns

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
