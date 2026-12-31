module

public import MobilityMatters.Survey.Separation.Async.SevenSpacedReturns
public import MobilityMatters.Survey.Separation.Async.SevenMixed

@[expose] public section

/-!
# Seventh revision for `separation/async`: slow returns while some leader is outside, with any calls

Hub task 7197.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SpacedReturns` and `SlowReturns` are neither proved nor refuted here.**  `Async/SevenSpacedReturns.lean` (task 7188) bounds
the slow returns while *one fixed* leader is outside its base and no good view calls it.  Here the calls are counted: they
do not help.  As long as at every time *some* leader is outside, a leader has at most one slow return.

| source | Lean | status |
|---|---|---|
| ours, S3 repaired, on pp. 187-189 | `SevenSlowReturns.SpacedReturns`, `SevenSlowReturns.SlowReturns` | STATED ONLY, **OPEN** |
| ours: at most one slow return while some leader is outside, whatever calls the leaders get | `SevenCalls.far_count` | PROVED, a special case of `SlowReturns`; even `n` |
| ours: between the beginning of a slow return and the end of the next one, at some time no leader is outside | `SevenCalls.inside_between` | PROVED, even `n` |
| ours: four epochs with a leader outside, a good view, one more such epoch: then no view is good until the start is over | `SevenCalls.last_view` | PROVED, even `n`, `Hues` |
| ours: ... so at most one slow return in the whole rest of the start | `SevenCalls.last_count` | PROVED, even `n`, `Hues` |
| ours: after four epochs with a leader outside no follower moves | `SevenCalls.Even.quiet` | PROVED, even `n`, start not over |
| ours: one epoch after a homecoming the row is lost; a lost row stays lost | `SevenCalls.Even.lost`, `SevenCalls.Even.sunk_next` | PROVED, even `n`; the second with `Hues` |
| ours: a level row of two colours with a leader below it is not sound | `SevenCalls.flat_unsound` | PROVED, end bases |

**Hypotheses.**  No open statement is used: not `Span`, and not `FewReturns`, `PhiDrops`, `StartLength`, `StartEnds`.
"Outside" is the place of the leader (`SevenSpacedReturns.Far`), at every time of the stretch; the target may be anywhere.
`Hues`: whichever robot is left out, two other followers have different colours; two colours with two followers each are
enough (`hues_of`).  Even `n` and `Hues` are gaps of our proof, not restrictions of the paper.

## Why

1. A leader outside makes all views unsound, so a good view is a homecoming, and every move of a leader goes down, also the
   way home.  So the argument of task 7188 holds with calls: after four epochs no follower moves, and all homecomings are to
   one row `ρ`.
2. At such a homecoming the pending moves of the leaders are homecomings, or breaks that lead off the home line.  If there
   is no break among them, the state is `Homing`.  So some leader `j` has a pending break.
3. One epoch later `j` is strictly below the home line of `ρ` (`Low`).  Breaks go down and out, so it never gets back to the line:
   only a good view could raise it, and that would be a homecoming to `ρ`.
4. This state (`Sunk`) needs no leader outside any more.  If `j` is on its base column, it is below the row, and a level row
   of two colours is then sound for no `Ξ`: in a service `Ξ` would be the height of `j`, below the followers; in a final phase
   two colours have rows at least `1` apart.  So all gates are closed and the followers stay.

## Attack on the count: evidence, not a proof

Own C++ program with the literal rule, **doubles, tolerance `10⁻⁷`, not exact arithmetic**, about 26 CPU-minutes: beam search
scored by returns with a pause of `1`, `2`, `3` epochs, started at the first state of the runs on the rays of task 7162.

* **Control, now passed**: with a pause of one epoch it finds the `n/2 - 2` returns, `2` for `n = 8` and `3` for `n = 10`.  Before that
  it failed for `n = 10`: stops less than `0.01` from the ends of a move were left out, so the late rays were never met.  The
  search of task 7188 was not at hand, so the reason of its failure is not known.
* **With a pause of two epochs**: again `2` for `n = 8` and `3` for `n = 10`; of three epochs: `2` for `n = 8`.  The scheduler cuts the ways
  into small moves.  So a constant pause bounds nothing there; the pause must grow with `width / δ`, as in `SpacedReturns`.
* **Other starts**, pause two: level rows with a pending old break of a leader (`n = 6`, two and three colours, also pause three;
  `n = 8`), leaders low on their base columns as in task 7173 (`n = 6, 8`), random places (`n = 6`): no slow return.  The control does not
  cover these starts, so this says little.
* Not searched: whole stretches as pauses, `n > 10`, old targets of followers, the start of `SevenPhi.bad_run`.

## What is left (a flat list)

1. Even `n`: windows in which at some time no leader is outside.  By `Even.lost` a homecoming after four epochs outside can lead there
   only within one epoch, with the other leader still on its base column and its pending move straight down (by hand).  Then
   the first leader can begin a service from the row `ρ` for less than an epoch.  To show: if both halves have two colours, the
   half of the other leader keeps the row, and no later view is good.
2. Even `n`, both leaders inside or on their bases for whole stretches: good and bad views of one leader in turn.  The runs on
   the rays are of this kind; each return there uses up a ray of both leaders.
3. All followers of one colour, or all but one: `Hues` fails, and a level row is sound for leaders low on their columns.
4. Odd `n`: one leader, on the middle column.
5. The sum of the cases, for `SpacedReturns`.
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

namespace SevenCalls

open Settle (Cells same_lead same_inner inner_ex le_mix mix_le)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd Toward)
open SevenReturns (offs_mix offs_out offs_half offs_inj)
open SevenSpacedReturns (Far Side Kd Hm Fo kd_rest kd_move hm_move wait_level)

/-! ## The rules in places that are not sound -/

section grid

variable {n m : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ q β b ρ : ℝ} {i j : Fin n}
  {Q : GridView m} {s z : ℝ × ℝ}

/-- **A follower whose gate is closed** stays, or the break is complete and it goes to `1/10` below. -/
theorem closed_rule (hG : ¬ Gate n (palette col) Q (x i).1) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Inner n (x i).1) :
    s = ((x i).1, 0) ∨ ∃ h, WaitX x h ∧ s = ((x i).1, h - 1 / 10 - (x i).2) := by
  have hv := view_pts hQ
  rcases hs with ⟨-, H, -, ⟨-, h⟩ | ⟨h, -⟩⟩ | ⟨-, ⟨-, h, hW, ⟨-, hs⟩ | ⟨h', -⟩⟩ | ⟨-, ⟨-, hs⟩ | ⟨h', -⟩⟩⟩
  · exact .inl h
  · exact absurd hi h
  · exact .inr ⟨h + (x i).2, (waitAt_iff hv).1 hW, by rw [hs]; exact Prod.ext rfl (by simp only; ring)⟩
  · exact absurd hi h'
  · rcases hs with ⟨h, -⟩ | ⟨-, hs⟩
    · exact absurd h hG
    · exact .inl hs
  · exact absurd hi h'

/-- **The new target of a leader that breaks**: straight down, or sideways. -/
def Fall (x : Fin n → ℝ × ℝ) (b : ℝ) (i : Fin n) (z : ℝ × ℝ) : Prop :=
  z.2 ≤ (x i).2 ∧ (z.1 = (x i).1 ∨ (z.2 = (x i).2 ∧ Side x b i z))

theorem fall_of (hb : b ≠ 0) (hT : Toward q (x i) z s)
    (h : (s.1 = (x i).1 ∧ s.2 ≤ 0) ∨ (s.2 = 0 ∧ ∃ g, Inner n (x g).1 ∧ (x g).2 + 1 / 10 < (x i).2) ∨
      (s.2 = 0 ∧ offs b s.1 = 2 / 5)) : Fall x b i z := by
  obtain ⟨β, b0, b1, rfl, -⟩ := hT
  have b1' := sub_nonneg.2 b1
  have z2 : (partWay (x i) (s.1, s.2 + (x i).2) β).2 = (x i).2 + β * s.2 := by rw [part_snd]; ring
  have zo : offs b (partWay (x i) (s.1, s.2 + (x i).2) β).1 = offs b (x i).1 + β * (offs b s.1 - offs b (x i).1) := by
    rw [part_fst, offs_mix hb]
  rcases h with ⟨h, h'⟩ | ⟨h, hg⟩ | ⟨h, ho⟩
  · refine ⟨?_, .inl ?_⟩
    · rw [z2]; linarith [mul_nonneg b0 (neg_nonneg.2 h')]
    · rw [part_fst, h]; ring
  · have h3 : (partWay (x i) (s.1, s.2 + (x i).2) β).2 = (x i).2 := by rw [z2, h]; ring
    exact ⟨h3.le, .inr ⟨h3, .inl hg⟩⟩
  · have h3 : (partWay (x i) (s.1, s.2 + (x i).2) β).2 = (x i).2 := by rw [z2, h]; ring
    refine ⟨h3.le, .inr ⟨h3, .inr ?_⟩⟩
    rw [zo, ho]
    rcases le_total (offs b (x i).1) (2 / 5) with h4 | h4
    · have p1 := mul_nonneg b0 (sub_nonneg.2 h4)
      have p2 := mul_nonneg b1' (sub_nonneg.2 h4)
      exact .inl ⟨by linarith, by linarith⟩
    · have p1 := mul_nonneg b0 (sub_nonneg.2 h4)
      have p2 := mul_nonneg b1' (sub_nonneg.2 h4)
      exact .inr ⟨by linarith, by linarith⟩

/-- **A leader whose view is not sound for any own colour** goes home, or breaks.  Nothing is said about who is outside. -/
theorem blind_rule (hn : 5 ≤ n) (hb : b ≠ 0) (hno : ∀ a ∈ palette col, ¬ Sound n (palette col) (insert (((x i).1, 0), a) Q))
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hl : Leads x b i)
    (hT : Toward q (x i) z s) : (∃ H, HomeX x H ∧ s = (b, H - (x i).2)) ∨ Fall x b i z := by
  have hv := view_pts hQ
  rcases hs with ⟨-, H, hH, ⟨h, -⟩ | ⟨-, b', hb', hw', h⟩⟩ | ⟨-, ⟨-, h, -, ⟨h', -⟩ | ⟨-, hs⟩⟩ | ⟨-, ⟨h', -⟩ |
    ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd hl.2 (h b hl.1)
  · have e1 := wide_unique hn hb' hl.1 hw' hl.2
    rw [e1] at h
    exact .inl ⟨H + (x i).2, (homeAt_iff hv).1 hH, by rw [h]; exact Prod.ext rfl (by simp only; ring)⟩
  · exact absurd hl.2 (h' b hl.1)
  · exact .inr (fall_of hb hT (.inl ⟨by rw [hs], by rw [hs]⟩))
  · exact absurd hl.2 (h' b hl.1)
  have e1 := wide_unique hn hb' hl.1 hw' hl.2
  rw [e1] at hs
  rcases hs with ⟨⟨a, ha, hS⟩, -⟩ | ⟨-, v, ⟨⟨q, hq, hf, hv1⟩, -⟩, hB⟩
  · exact absurd hS (hno a ha)
  obtain ⟨q1, q2⟩ := tidy_inner hn hq hf
  obtain ⟨g, -, rfl⟩ := (hQ q).1 q1
  have hv1 : (x g).2 - (x i).2 = v := hv1
  refine .inr (fall_of hb hT ?_)
  rcases hB with ⟨a, ⟨-, l, hlQ, ⟨b'', hb'', hne, hw'', ho, h3, -⟩, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h5, rfl⟩⟩⟩ |
    ⟨a, ⟨-, rfl⟩ | ⟨h5, ⟨h6, rfl⟩ | ⟨-, rfl⟩⟩⟩
  · exact .inl ⟨rfl, h3.le⟩
  · exact .inl ⟨rfl, le_rfl⟩
  · exact .inr (.inl ⟨rfl, g, q2, by linarith [not_le.1 h5]⟩)
  · exact .inr (.inr ⟨rfl, offs_out hb _⟩)
  · exact .inr (.inl ⟨rfl, g, q2, by linarith [h6.2]⟩)
  · exact .inl ⟨rfl, by show v - 2 * _ - 2 ≤ (0 : ℝ); linarith [not_le.1 h5]⟩

/-! ## A level row with a leader below its home line -/

/-- The leader `j` is **below the home line** of the row `ρ`, with place and target: at least `o` outside its base, `0 ≤ o ≤ 2/5`,
and lower than the point of the home line there. -/
def Low (x y : Fin n → ℝ × ℝ) (b : ℝ) (j : Fin n) (ρ : ℝ) : Prop :=
  ∃ o h, (0 ≤ o ∧ o ≤ 2 / 5) ∧ h < ρ + o / 4 ∧ (o ≤ offs b (x j).1 ∧ (x j).2 ≤ h) ∧ o ≤ offs b (y j).1 ∧ (y j).2 ≤ h

/-- The leader `j` is on the home line of the row `ρ` and its pending move leads down or out, off the line. -/
def Pend (x y : Fin n → ℝ × ℝ) (b : ℝ) (j : Fin n) (ρ : ℝ) : Prop :=
  0 ≤ offs b (x j).1 ∧ (x j).2 = ρ + offs b (x j).1 / 4 ∧ (offs b (x j).1 ≤ offs b (y j).1 ∧ offs b (y j).1 ≤ 2 / 5) ∧
    (y j).2 ≤ (x j).2 ∧ (offs b (x j).1 < offs b (y j).1 ∨ (y j).2 < (x j).2)

/-- **The row is lost**: all followers rest on `ρ`, the pending moves of the leaders are breaks or homecomings, and the
leader `j` is below its home line. -/
structure Sunk (x y : Fin n → ℝ × ℝ) (ρ b : ℝ) (j : Fin n) : Prop where
  foll : ∀ f, Inner n (x f).1 → (x f).2 = ρ ∧ (y f).2 = ρ
  kinds : ∀ b' i, Leads x b' i → Kd x y b' i ∨ Hm x y b' i
  lead : Leads x b j
  low : Low x y b j ρ

/-- A leader below the home line of the row of the followers: no homecoming. -/
theorem Low.no_home (hn : 5 ≤ n) (hc : Cells x e) (hρ : ∀ f, Inner n (x f).1 → (x f).2 = ρ) (hl : Leads x b j)
    (h : Low x y b j ρ) (H : ℝ) : ¬ HomeX x H := by
  intro hH
  obtain ⟨f, hf⟩ := inner_ex hn hc
  have e1 := (hρ f hf).symm.trans (hH.1 f hf)
  obtain ⟨o, h', -, h1, ⟨h2, h3⟩, -⟩ := h
  have a := (hH.2.1 b j hl).2
  linarith

/-- A move keeps a leader below the home line. -/
theorem Low.move (hb : b ≠ 0) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hj : x' j = partWay (x j) (y j) β) (hy : y' j = y j)
    (h : Low x y b j ρ) : Low x' y' b j ρ := by
  obtain ⟨o, h', h0, h1, ⟨h2, h3⟩, h4, h5⟩ := h
  refine ⟨o, h', h0, h1, ⟨?_, ?_⟩, by rw [hy]; exact h4, by rw [hy]; exact h5⟩
  · rw [hj, part_fst, offs_mix hb]; exact le_mix b0 b1 h2 h4
  · rw [hj, part_snd]; exact mix_le b0 b1 h3 h5

/-- A break keeps a leader below the home line, if all followers are on the row. -/
theorem Low.look (hρ : ∀ f, Inner n (x f).1 → (x f).2 = ρ) (h : Low x y b j ρ) (hF : Fall x b j (y' j)) :
    Low x y' b j ρ := by
  obtain ⟨o, h', h0, h1, ⟨h2, h3⟩, -⟩ := h
  refine ⟨o, h', h0, h1, ⟨h2, h3⟩, ?_, hF.1.trans h3⟩
  rcases hF.2 with h | ⟨-, ⟨g, g1, g2⟩ | ⟨g1, -⟩ | ⟨g1, -⟩⟩
  · rw [h]; exact h2
  · rw [hρ g g1] at g2; linarith [h0.2]
  · exact h2.trans g1
  · exact h0.2.trans g1

/-- A move of a pending break leads below the home line, or it has not begun. -/
theorem Pend.move (hb : b ≠ 0) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hj : x' j = partWay (x j) (y j) β) (hy : y' j = y j)
    (h : Pend x y b j ρ) : Pend x' y' b j ρ ∨ Low x' y' b j ρ := by
  rcases b0.eq_or_lt with rfl | b0'
  · have : x' j = x j := by rw [hj]; unfold partWay; simp
    left; unfold Pend; rw [this, hy]; exact h
  right
  obtain ⟨h0, h1, ⟨h2, h3⟩, h4, h5⟩ := h
  have eo : offs b (x' j).1 = offs b (x j).1 + β * (offs b (y j).1 - offs b (x j).1) := by rw [hj, part_fst, offs_mix hb]
  have e2 : (x' j).2 = (x j).2 + β * ((y j).2 - (x j).2) := by rw [hj, part_snd]
  have p1 := mul_nonneg b0 (sub_nonneg.2 h2)
  have p2 := mul_nonneg b0 (sub_nonneg.2 h4)
  have p3 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h2)
  have p4 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h4)
  refine ⟨offs b (x' j).1, (x' j).2, ⟨by rw [eo]; linarith, by rw [eo]; linarith⟩, ?_, ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
  · rw [eo, e2]
    rcases h5 with h5 | h5
    · have := mul_pos b0' (sub_pos.2 h5); linarith
    · have := mul_pos b0' (sub_pos.2 h5); linarith
  · rw [hy, eo]; linarith
  · rw [hy, e2]; linarith

/-- A robot with a pending break does not rest. -/
theorem Pend.ne (h : Pend x y b j ρ) : y j ≠ x j := by
  intro e
  obtain ⟨-, -, -, -, h⟩ := h
  rw [e] at h
  rcases h with h | h <;> exact lt_irrefl _ h

/-- **A homecoming whose followers rest is `Homing`, or a leader has a pending break.** -/
theorem home_or_pend (hH : HomeX x ρ) (hy : ∀ f, Inner n (x f).1 → (y f).2 = (x f).2)
    (hL : ∀ b j, Leads x b j → Kd x y b j ∨ Hm x y b j) :
    Homing x y ∨ ∃ b j, Leads x b j ∧ Pend x y b j ρ := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hno, hP⟩ := hno
  refine hno ⟨ρ, ?_, fun f hf => (hy f hf).trans (hH.1 f hf), fun b j hj => ?_⟩
  · exact (homeAt_iff (v := 0) (SevenSpan.image_iff x)).2 (by rwa [add_zero])
  obtain ⟨⟨a1, a2⟩, a3⟩ := hH.2.1 b j hj
  have hP : ¬ Pend x y b j ρ := fun h => hP ⟨b, j, hj, h⟩
  rcases hL b j hj with ⟨h1, h⟩ | ⟨H, h1, ⟨h2, h3, -⟩, h4, h5⟩
  · rcases h with h | ⟨h, ⟨g, g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩⟩
    · rcases h1.lt_or_eq with h1' | h1'
      · exact absurd ⟨a1, a3, ⟨by rw [h], by rw [h]; exact a2⟩, h1, .inr h1'⟩ hP
      · exact ⟨⟨by rw [h]; exact a1, by rw [h]⟩, by rw [h1', h, a3]⟩
    · rw [hH.1 g g1] at g2; linarith
    · rcases g1.lt_or_eq with g1' | g1'
      · exact absurd ⟨a1, a3, ⟨g1, g2⟩, h1, .inl g1'⟩ hP
      · exact ⟨⟨by rw [← g1']; exact a1, g1'.ge⟩, by rw [h, ← g1', a3]⟩
    · have e1 : offs b (y j).1 = offs b (x j).1 := le_antisymm g2 (a2.trans g1)
      exact ⟨⟨by rw [e1]; exact a1, g2⟩, by rw [h, e1, a3]⟩
  · have e1 : H = ρ := by linarith
    exact ⟨⟨h2, h3⟩, by rw [h5, e1]⟩

/-! ## No sound view on a level row with a leader below it -/

/-- **A level row of two colours with a leader outside, or below the row on its base column, is not sound**, whatever the
colours of the other robots.  Heights are measured from `v`. -/
theorem flat_unsound (hn : 5 ≤ n) (hc : Cells x e) (hb : b ≠ 0) (hρ : ∀ f, Inner n (x f).1 → (x f).2 = ρ)
    (hl : Leads x b j) (hlow : Low x y b j ρ) {v : ℝ} {K : Finset (Fin m)} {hue : Fin n → Fin m} {g g' : Fin n}
    (hg : Inner n (x g).1) (hg' : Inner n (x g').1) (hK : ∀ i, hue i ∈ K) (hne : hue g ≠ hue g')
    {S : GridView m} (hS : ∀ q, q ∈ S ↔ ∃ i, q = (((x i).1, (x i).2 - v), hue i)) : ¬ Sound n K S := by
  intro hSd
  have mem : ∀ i, (((x i).1, (x i).2 - v), hue i) ∈ S := fun i => (hS _).2 ⟨i, rfl⟩
  obtain ⟨o, h, ⟨o1, -⟩, h1, ⟨h2, h3⟩, -⟩ := hlow
  have hout : ¬ 0 < offs b (x j).1 := fun h => (hSd.1 b hl.1 _ (mem j) hl.2).2 (SevenStretch.outside_of_offs hb h)
  have h0 : offs b (x j).1 = 0 := le_antisymm (not_lt.1 hout) (o1.trans h2)
  have hj2 : (x j).2 < ρ := by linarith
  have hjb : (x j).1 = b := SevenOver.offs_zero h0
  obtain ⟨hnear, Ξ, ⟨-, hf, hr⟩ | ⟨hf, -⟩⟩ := hSd
  · have hΞ : ρ - v ≤ Ξ := by
      have e1 : (x g).2 - v = ρ - v := by rw [hρ g hg]
      rcases hf _ (mem g) hg.foll with (h | h) | ⟨-, -, -, ⟨-, h⟩, -⟩
      · change (x g).2 - v = Ξ at h; linarith
      · change (x g).2 - v = Ξ - ((rk K (hue g) : ℝ) + 1 / 2) at h
        have : (0 : ℝ) ≤ rk K (hue g) := Nat.cast_nonneg _
        linarith
      · change (x g).2 - v < Ξ at h; linarith
    have hj : (x j).2 - v = Ξ := by
      rcases hr b hl.1 _ (mem j) hl.2 with h | ⟨q, hq, q1, q2, ⟨s, -, -, s1, s2⟩, -⟩
      · exact congrArg Prod.snd h
      · obtain ⟨f, rfl⟩ := (hS q).1 hq
        change (x j).1 - b = s * ((sigOf n K b Ξ _).1 - b) at s1
        change (x j).2 - v - Ξ = s * _ at s2
        have hfi : Inner n (x f).1 := (Settle.inner_or hn hc f).resolve_right fun ⟨b', hb'⟩ =>
          q1 b' hb'.1 (hnear b' hb'.1 _ (mem f) hb'.2).1
        have hoff := SevenMixed.sig_off (Ξ := Ξ) hl.1 ⟨(e f : ℕ), (e f).isLt, Settle.inner_at hn hc hfi⟩ q2 q1
          (rk_pos (hK f)) (rk_le K (hue f))
        rw [hjb, sub_self] at s1
        rcases mul_eq_zero.1 s1.symm with h | h
        · rw [h, zero_mul] at s2; linarith
        · exact absurd (sub_eq_zero.1 h) hoff
    linarith
  · have near : ∀ f, Inner n (x f).1 → |ρ - v - (Ξ - ((rk K (hue f) : ℝ) + 1 / 2))| ≤ 1 / 4 := fun f hf' => by
      have := (hf _ (mem f) hf'.foll).1
      change |(x f).2 - v - (Ξ - ((rk K (hue f) : ℝ) + 1 / 2))| ≤ 1 / 4 at this
      rwa [hρ f hf'] at this
    obtain ⟨a1, a2⟩ := abs_le.1 (near g hg)
    obtain ⟨d1, d2⟩ := abs_le.1 (near g' hg')
    rcases lt_or_gt_of_ne (fun e => hne (rk_inj (hK g) (hK g') e)) with hlt | hlt
    · have : (rk K (hue g) : ℝ) + 1 ≤ rk K (hue g') := by exact_mod_cast hlt
      linarith
    · have : (rk K (hue g') : ℝ) + 1 ≤ rk K (hue g) := by exact_mod_cast hlt
      linarith

/-- **Two hues remain**: whoever is left out, two of the other followers have different colours. -/
def Hues (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) : Prop :=
  ∀ i, ∃ g g', (g ≠ i ∧ g' ≠ i) ∧ (Inner n (x g).1 ∧ Inner n (x g').1) ∧ col g ≠ col g'

/-- Two colours with two followers each are enough. -/
theorem hues_of {g₁ g₂ h₁ h₂ : Fin n} (hg : g₁ ≠ g₂) (hh : h₁ ≠ h₂) (i1 : Inner n (x g₁).1) (i2 : Inner n (x g₂).1)
    (i3 : Inner n (x h₁).1) (i4 : Inner n (x h₂).1) (c1 : col g₁ = col g₂) (c2 : col h₁ = col h₂) (hne : col g₁ ≠ col h₁) :
    Hues x col := by
  intro i
  obtain ⟨g, a1, a2, a3⟩ : ∃ g, g ≠ i ∧ Inner n (x g).1 ∧ col g = col g₁ := by
    by_cases h : g₁ = i
    · exact ⟨g₂, fun h' => hg (h.trans h'.symm), i2, c1.symm⟩
    · exact ⟨g₁, h, i1, rfl⟩
  obtain ⟨g', d1, d2, d3⟩ : ∃ g, g ≠ i ∧ Inner n (x g).1 ∧ col g = col h₁ := by
    by_cases h : h₁ = i
    · exact ⟨h₂, fun h' => hh (h.trans h'.symm), i4, c2.symm⟩
    · exact ⟨h₁, h, i3, rfl⟩
  exact ⟨g, g', ⟨a1, d1⟩, ⟨a2, d2⟩, by rw [a3, d3]; exact hne⟩

/-- All robots in the view of robot `i`, which takes `a` for its own colour. -/
theorem view_all (hQ : Sight (lower (x i).2 x) col i Q) (a : Fin m) (q : (ℝ × ℝ) × Fin m) :
    q ∈ insert (((x i).1, 0), a) Q ↔ ∃ j, q = (((x j).1, (x j).2 - (x i).2), if j = i then a else col j) := by
  rw [Finset.mem_insert, hQ]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, by rw [ite_eq_left rfl, sub_self]⟩
    · exact ⟨j, by rw [ite_eq_right hj]; rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj; left; rw [ite_eq_left rfl, sub_self]
    · right; exact ⟨j, hj, by rw [ite_eq_right hj]; rfl⟩

/-- On a lost row no view is sound, for no own colour. -/
theorem Sunk.unsound (hn : 5 ≤ n) (hc : Cells x e) (hb : b ≠ 0) (h : Sunk x y ρ b j) (hh : Hues x col) (i : Fin n) (v : ℝ)
    {a : Fin m} (ha : a ∈ palette col) {S : GridView m}
    (hS : ∀ q, q ∈ S ↔ ∃ j, q = (((x j).1, (x j).2 - v), if j = i then a else col j)) : ¬ Sound n (palette col) S := by
  obtain ⟨g, g', ⟨h1, h1'⟩, ⟨h2, h2'⟩, h3⟩ := hh i
  refine flat_unsound (hue := fun j => if j = i then a else col j) hn hc hb (fun f hf => (h.foll f hf).1) h.lead h.low h2 h2'
    (fun k => ?_) ?_ hS
  · by_cases hk : k = i
    · simp only [hk, ite_true]; exact ha
    · simp only [hk, ite_false]; exact mem_palette col k
  · simp only [h1, h1', ite_false]; exact h3

/-- On a lost row the gate of every follower is closed. -/
theorem Sunk.closed (hn : 5 ≤ n) (hc : Cells x e) (hb : b ≠ 0) (h : Sunk x y ρ b j) (hh : Hues x col)
    (hQ : Sight (lower (x i).2 x) col i Q) : ¬ Gate n (palette col) Q (x i).1 := by
  rintro ⟨a, ha, f, hf, hS⟩
  obtain ⟨g, g', ⟨h1, h1'⟩, ⟨h2, h2'⟩, h3⟩ := hh i
  refine flat_unsound (v := (x i).2) (hue := fun j => if Inner n (x j).1 then (if j = i then a else col j) else
    f ((x j).1, (x j).2 - (x i).2)) hn hc hb (fun f hf => (h.foll f hf).1) h.lead h.low h2 h2' (fun k => ?_) ?_
    (fun q => ?_) hS
  · by_cases hk : Inner n (x k).1
    · by_cases hk' : k = i
      · simp only [hk', ite_true]
        split_ifs
        · exact ha
        · exact hf _
      · simp only [hk, hk', ite_true, ite_false]; exact mem_palette col k
    · simp only [hk, ite_false]; exact hf _
  · simp only [h1, h1', h2, h2', ite_true, ite_false]; exact h3
  · unfold Paint
    rw [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨k, rfl⟩ := (view_all hQ a p).1 hp
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, (view_all hQ a _).2 ⟨k, rfl⟩, rfl⟩

end grid

/-! ## The run -/

section runs

open SevenOver (Looking unit_event robot_event)
open SevenReturns (Stay stay_start stay_run)
open SevenSpacedReturns (carry foll_rule)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}

/-- The setting: an admitted run from a frame, even `n`, two colours, and the cells `e` of the robots. -/
structure Even (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) : Prop where
  pos : 0 < δ
  adm : EAdmitted (axesAt δ) w.1 r
  n5 : 5 ≤ w.1.n
  two : ∃ i j, w.1.col i ≠ w.1.col j
  even : ¬ Odd w.1.n
  stay : ∀ t, Stay r α c e t

theorem even_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) : ∃ e, Even r α c e := by
  obtain ⟨e, hS0⟩ := stay_start hδ hr hn h2 hF
  exact ⟨e, hδ, hr, hn, h2, hodd, fun t => stay_run hr hn h2 hS0 t (Nat.zero_le t)⟩

namespace Even

variable (D : Even r α c e)

include D

theorem cells (t : ℕ) : Cells (placesAt r α c t) e := fun j => ((D.stay t).2 j).1

theorem lead {b : ℝ} {j : Fin w.1.n} {t : ℕ} (t' : ℕ) (h : Leads (placesAt r α c t) b j) : Leads (placesAt r α c t') b j :=
  same_lead D.n5 (D.cells t) (D.cells t') h

theorem inner {f : Fin w.1.n} {t : ℕ} (t' : ℕ) (h : Inner w.1.n (placesAt r α c t f).1) :
    Inner w.1.n (placesAt r α c t' f).1 := same_inner D.n5 (D.cells t) (D.cells t') h

theorem ne0 {b : ℝ} (hb : Base w.1.n b) : b ≠ 0 := by
  have hr5 : (5 : ℝ) ≤ w.1.n := by exact_mod_cast D.n5
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  rcases (base_even D.even).1 hb with rfl | rfl <;> rw [hh] <;> intro h <;> linarith

theorem q0 (t : ℕ) : 0 ≤ δ / α := (div_pos D.pos (D.stay t).1).le

theorem event (t : ℕ) (i : Fin w.1.n) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ placesAt r α c (t + 1) i = partWay (placesAt r α c t i) (aimsAt r α c t i) β ∧
      aimsAt r α c (t + 1) i = aimsAt r α c t i) ∨ Looking r α c t i :=
  robot_event D.pos D.adm D.n5 D.two (D.stay t).framed i

omit D in
theorem home_iff (t : ℕ) (H : ℝ) :
    HomeAt w.1.n (Finset.univ.image (shape w.1.n α c (r.posAt t))) H ↔ HomeX (placesAt r α c t) H := by
  have := homeAt_iff (n := w.1.n) (H := H) (v := 0) (SevenSpan.image_iff (placesAt r α c t))
  rwa [add_zero] at this

omit D in
/-- With a leader outside, a good view is a homecoming. -/
theorem good {t : ℕ} (hf : Far (placesAt r α c t)) {i : Fin w.1.n} (h : Sees r α c t i) : ∃ H, HomeX (placesAt r α c t) H := by
  obtain ⟨b, k, hk, ho⟩ := hf
  rcases h with ⟨H, h⟩ | ⟨a, -, h⟩
  · exact ⟨H, (home_iff t H).1 h⟩
  · exact absurd h (SevenStretch.far_not_sound hk (.inr ho) a)

/-- With a leader outside, a leader goes home or breaks. -/
theorem far_look {t : ℕ} (hf : Far (placesAt r α c t)) {b : ℝ} {i : Fin w.1.n} (hl : Leads (placesAt r α c t) b i)
    (h : Looking r α c t i) :
    (∃ H, HomeX (placesAt r α c t) H ∧ (0 ≤ offs b (aimsAt r α c (t + 1) i).1 ∧
        offs b (aimsAt r α c (t + 1) i).1 ≤ offs b (placesAt r α c t i).1) ∧
        (aimsAt r α c (t + 1) i).2 = H + offs b (aimsAt r α c (t + 1) i).1 / 4) ∨
      Fall (placesAt r α c t) b i (aimsAt r α c (t + 1) i) := by
  obtain ⟨-, -, -, Q, σ, z, hQ, hs, hT⟩ := h
  obtain ⟨b', k, hk, ho⟩ := hf
  refine (blind_rule D.n5 (D.ne0 hl.1) (fun a _ hS => ?_) hQ hs hl hT).imp_left ?_
  · obtain ⟨p, hp, e1⟩ := SevenSpacedReturns.in_view hQ a k
    exact (hS.1 b' hk.1 _ hp (by rw [e1]; exact hk.2)).2 (by rw [e1]; exact ho)
  · rintro ⟨H, hH, rfl⟩
    obtain ⟨⟨a1, a2⟩, a3⟩ := hH.2.1 b i hl
    obtain ⟨c1, c3, -⟩ := hT.home (D.q0 t) a1 a3
    exact ⟨H, hH, c1, c3⟩

omit D in
/-- The destination "stay" gives the own height as target. -/
theorem stay_height {q : ℝ} (hq : 0 ≤ q) {a z s : ℝ × ℝ} (hT : Toward q a z s) (h : s = (a.1, 0)) : z.2 = a.2 := by
  subst h
  obtain ⟨-, d1, d2, -⟩ := Toward.vert (k := a.2) hq (by rwa [sub_self]) le_rfl
  exact le_antisymm d2 d1

/-- **Four epochs with a leader outside, and the followers rest**, whoever is called home in this time.  The pending moves of
the leaders are breaks and homecomings. -/
theorem quiet {s u v : ℕ} (hfar : ∀ t, s ≤ t → t ≤ v → Far (placesAt r α c t)) (E : r.EpochsBetween 4 s u)
    (hO : ∀ t ≤ v, ¬ Over r α c t) : ∀ t, u ≤ t → t ≤ v →
      (∀ f, Inner w.1.n (placesAt r α c t f).1 → (aimsAt r α c t f).2 = (placesAt r α c t f).2) ∧
      ∀ b j, Leads (placesAt r α c t) b j →
        Kd (placesAt r α c t) (aimsAt r α c t) b j ∨ Hm (placesAt r α c t) (aimsAt r α c t) b j := by
  intro t₀ ut₀ t₀v
  obtain ⟨T₀, E₀, T₁, E₁, T₂, E₂, T₃, E₃, h3u⟩ := E
  have l0 := E₀.1
  have l1 := E₁.1
  have l2 := E₂.1
  have l3 := E₃.1
  have h3u : T₃ ≤ u := h3u
  obtain ⟨b₀, k, hk, -⟩ := hfar s le_rfl (by omega)
  -- first epoch: leaders only go down
  have D0 : ∀ b j, Leads (placesAt r α c s) b j → ∀ t, T₀ ≤ t → t ≤ v → (aimsAt r α c t j).2 ≤ (placesAt r α c t j).2 := by
    intro b j hj
    refine SevenSpacedReturns.settle D.pos D.adm D.n5 D.two D.stay j E₀ (fun t _ _ h => by rw [h]) (fun t a a' h => ?_)
      fun t _ _ hD β b0 b1 h1 h3 => ?_
    · rw [h.1]
      rcases D.far_look (hfar t a a'.le) (D.lead t hj) h with ⟨H, hH, ⟨-, c2⟩, c3⟩ | hF
      · have := (hH.2.1 b j (D.lead t hj)).2; linarith
      · exact hF.1
    · rw [h3, h1, part_snd]
      linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hD)]
  have dn : ∀ t, T₀ ≤ t → t < v → (placesAt r α c (t + 1) k).2 ≤ (placesAt r α c t k).2 := by
    intro t a a'
    rcases D.event t k with ⟨β, b0, b1, h1, -⟩ | h
    · rw [h1, part_snd]
      linarith [mul_nonneg b0 (sub_nonneg.2 (D0 b₀ k hk t a a'.le))]
    · rw [h.1]
  -- second epoch: the targets of followers
  have D1 : ∀ f, Inner w.1.n (placesAt r α c s f).1 → ∀ t, T₁ ≤ t → t ≤ v →
      Fo (placesAt r α c t) (aimsAt r α c t) k f := by
    intro f hf
    refine SevenSpacedReturns.settle D.pos D.adm D.n5 D.two D.stay f E₁ (fun t _ _ h => .inl (by rw [h])) (fun t a a' h => ?_) fun t a a' hD β b0 b1 h1 h3 => ?_
    · obtain ⟨hx, -, -, Q, σ, z, hQ, hs, hT⟩ := h
      rw [hx]
      rcases foll_rule (hfar t (by omega) a'.le) hQ hs (D.inner t hf) with h | ⟨h', hW, rfl⟩
      · exact .inl (stay_height (D.q0 t) hT h)
      · obtain ⟨-, d1, d2, -⟩ := hT.vert (D.q0 t) (hW.2 f (D.inner t hf))
        exact .inr ⟨by rw [(hW.1 b₀ k (D.lead t hk)).2]; exact d1, d2⟩
    · unfold Fo
      rw [h3, h1, part_snd]
      rcases hD with hD | ⟨hD, hD'⟩
      · left; rw [hD]; ring
      · right
        exact ⟨by linarith [dn t (by omega) a'], by linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hD')]⟩
  have fall : ∀ f, Inner w.1.n (placesAt r α c s f).1 → ∀ t, T₁ ≤ t → t < v →
      (placesAt r α c (t + 1) f).2 ≤ (placesAt r α c t f).2 := by
    intro f hf t a a'
    rcases D.event t f with ⟨β, b0, b1, h1, -⟩ | h
    · have hle : (aimsAt r α c t f).2 ≤ (placesAt r α c t f).2 := (D1 f hf t a a'.le).elim le_of_eq And.right
      rw [h1, part_snd]
      linarith [mul_nonneg b0 (sub_nonneg.2 hle)]
    · rw [h.1]
  -- third epoch: the targets of leaders
  have D2 : ∀ b j, Leads (placesAt r α c s) b j → ∀ t, T₂ ≤ t → t ≤ v →
      Kd (placesAt r α c t) (aimsAt r α c t) b j ∨ Hm (placesAt r α c t) (aimsAt r α c t) b j := by
    intro b j hj
    have hb := D.ne0 hj.1
    refine SevenSpacedReturns.settle D.pos D.adm D.n5 D.two D.stay j E₂ (fun t _ _ h => .inl (kd_rest h)) (fun t a a' h => ?_) fun t a a' hD β b0 b1 h1 h3 => ?_
    · rw [h.1]
      rcases D.far_look (hfar t (by omega) a'.le) (D.lead t hj) h with ⟨H, hH, ⟨c1, c2⟩, c3⟩ | hF
      · obtain ⟨⟨-, a2⟩, a3⟩ := hH.2.1 b j (D.lead t hj)
        exact .inr ⟨H, fun g hg => (hH.1 g hg).le, ⟨c1, c2, a2⟩, a3, c3⟩
      · exact .inl hF
    · exact hD.imp (kd_move hb b0 b1 h1 (fun g hg => ⟨D.inner _ hg, fall g (D.inner s hg) t (by omega) a'⟩) h3)
        (hm_move hb b0 b1 h1 (fun g hg => ⟨D.inner _ hg, fall g (D.inner s hg) t (by omega) a'⟩) h3)
  -- fourth epoch: the followers rest
  have D3 : ∀ f, Inner w.1.n (placesAt r α c s f).1 → ∀ t, T₃ ≤ t → t ≤ v →
      (aimsAt r α c t f).2 = (placesAt r α c t f).2 := by
    intro f hf
    refine SevenSpacedReturns.settle D.pos D.adm D.n5 D.two D.stay f E₃ (fun t _ _ h => by rw [h]) (fun t a a' h => ?_) fun t _ _ hD β b0 b1 h1 h3 => ?_
    · obtain ⟨hx, -, -, Q, σ, z, hQ, hs, hT⟩ := h
      rw [hx]
      refine stay_height (D.q0 t) hT ?_
      rcases foll_rule (hfar t (by omega) a'.le) hQ hs (D.inner t hf) with h | ⟨h', hW, h⟩
      · exact h
      · have := wait_level hW (D.lead t hk) (fun b j hj => D2 b j (D.lead s hj) t (by omega) a'.le)
          (fun f hf => D1 f (D.inner s hf) t (by omega) a'.le) (fun hs => hO t a'.le (.inr (.inl hs))) f (D.inner t hf)
        rw [h, this, sub_self]
    · rw [h3, h1, part_snd, hD]; ring
  exact ⟨fun f hf => D3 f (D.inner s hf) t₀ (by omega) t₀v, fun b j hj => D2 b j (D.lead s hj) t₀ (by omega) t₀v⟩

/-- **One epoch after a homecoming with resting followers the row is lost.**  A leader is outside from `s` to `v`; at `u`, four
epochs after `s`, the places are a homecoming to `ρ`; `v` is one epoch after `u`; the start is not over. -/
theorem lost {s u v : ℕ} {ρ : ℝ} (hfar : ∀ t, s ≤ t → t ≤ v → Far (placesAt r α c t)) (E : r.EpochsBetween 4 s u)
    (hH : HomeX (placesAt r α c u) ρ) (E' : r.EpochsBetween 1 u v) (hO : ∀ t ≤ v, ¬ Over r α c t) :
    ∃ b j, Sunk (placesAt r α c v) (aimsAt r α c v) ρ b j := by
  obtain ⟨T, ET, hTv⟩ := E'
  have hTv : T ≤ v := hTv
  have hq := D.quiet hfar E hO
  have su : s ≤ u := by
    obtain ⟨T₀, E₀, T₁, E₁, T₂, E₂, T₃, E₃, h⟩ := E
    have := E₀.1; have := E₁.1; have := E₂.1; have := E₃.1
    have h : T₃ ≤ u := h
    omega
  have uT := ET.1
  obtain ⟨b, j, hj, hP⟩ := (home_or_pend hH (hq u le_rfl (by omega)).1 (hq u le_rfl (by omega)).2).resolve_left
    fun h => hO u (by omega) (.inr (.inr h))
  have hb := D.ne0 hj.1
  -- the followers stay on the row
  have lev : ∀ t, u ≤ t → t ≤ v → ∀ f, Inner w.1.n (placesAt r α c t f).1 → (placesAt r α c t f).2 = ρ := by
    intro t a a' f hf
    refine carry (S := fun t => (placesAt r α c t f).2 = ρ) a (hH.1 f (D.inner u hf)) fun t' a1 a2 hh => ?_
    rcases D.event t' f with ⟨β, b0, b1, h1, -⟩ | h
    · show (placesAt r α c (t' + 1) f).2 = ρ
      rw [h1, part_snd, (hq t' a1 (by omega)).1 f (D.inner t' hf), hh]; ring
    · show (placesAt r α c (t' + 1) f).2 = ρ
      rw [h.1]; exact hh
  -- the leader `j` goes below the line and stays there
  have low_next : ∀ t, u ≤ t → t < v → Low (placesAt r α c t) (aimsAt r α c t) b j ρ →
      Low (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) b j ρ := by
    intro t a a' h
    rcases D.event t j with ⟨β, b0, b1, h1, h3⟩ | hL
    · exact h.move hb b0 b1 h1 h3
    · rw [hL.1]
      refine h.look (lev t a a'.le) ((D.far_look (hfar t (by omega) a'.le) (D.lead t hj) hL).resolve_left ?_)
      rintro ⟨H, hH', -⟩
      exact h.no_home D.n5 (D.cells t) (lev t a a'.le) (D.lead t hj) H hH'
  have either : ∀ t, u ≤ t → t ≤ v → Pend (placesAt r α c t) (aimsAt r α c t) b j ρ ∨
      Low (placesAt r α c t) (aimsAt r α c t) b j ρ := fun t a a' => by
    refine carry (S := fun t => Pend (placesAt r α c t) (aimsAt r α c t) b j ρ ∨
      Low (placesAt r α c t) (aimsAt r α c t) b j ρ) a (.inl hP) fun t' a1 a2 hh => ?_
    rcases hh with hh | hh
    · rcases D.event t' j with ⟨β, b0, b1, h1, h3⟩ | hL
      · exact hh.move hb b0 b1 h1 h3
      · exact absurd hL.2.1 hh.ne
    · exact .inr (low_next t' a1 (by omega) hh)
  obtain ⟨p, q, up, pq, qT, hlp, -⟩ := ET.2 j
  have hLp : Looking r α c p j := (unit_event D.pos D.adm D.n5 D.two (D.stay p).framed).2.2 j hlp
  have hlow : Low (placesAt r α c p) (aimsAt r α c p) b j ρ :=
    (either p up (by omega)).resolve_left fun h => h.ne hLp.2.1
  refine ⟨b, j, fun f hf => ⟨lev v (by omega) le_rfl f hf, ?_⟩, (hq v (by omega) le_rfl).2, D.lead v hj, ?_⟩
  · exact ((hq v (by omega) le_rfl).1 f hf).trans (lev v (by omega) le_rfl f hf)
  · exact carry (S := fun t => Low (placesAt r α c t) (aimsAt r α c t) b j ρ) (by omega) hlow
      fun t a1 a2 h => low_next t (by omega) a2 h

/-- **A lost row stays lost, and no view is good**, whether a leader is outside or not, if two hues remain. -/
theorem sunk_next {t : ℕ} {ρ b : ℝ} {j : Fin w.1.n} (hh : Hues (placesAt r α c t) w.1.col) (hO : ¬ Over r α c t)
    (h : Sunk (placesAt r α c t) (aimsAt r α c t) ρ b j) :
    (∀ i, ¬ Sees r α c t i) ∧ Sunk (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) ρ b j := by
  have hb := D.ne0 h.lead.1
  have hc := D.cells t
  have noH : ∀ H, ¬ HomeX (placesAt r α c t) H :=
    h.low.no_home D.n5 hc (fun f hf => (h.foll f hf).1) h.lead
  refine ⟨fun i hi => ?_, ?_⟩
  · rcases hi with ⟨H, hi⟩ | ⟨a, ha, hi⟩
    · exact noH H ((home_iff t H).1 hi)
    · refine h.unsound D.n5 hc hb hh i 0 ha (fun q => ?_) hi
      rw [Finset.mem_image]
      constructor
      · rintro ⟨k, -, rfl⟩; exact ⟨k, by rw [sub_zero]; rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨k, Finset.mem_univ _, by rw [sub_zero]; rfl⟩
  -- a leader that looks breaks
  have brk : ∀ b' i, Leads (placesAt r α c t) b' i → Looking r α c t i →
      Fall (placesAt r α c t) b' i (aimsAt r α c (t + 1) i) := by
    rintro b' i hi ⟨-, -, -, Q, σ, z, hQ, hs, hT⟩
    refine (blind_rule D.n5 (D.ne0 hi.1) (fun a ha => ?_) hQ hs hi hT).resolve_left fun ⟨H, hH, _⟩ => noH H hH
    exact h.unsound D.n5 hc hb hh i _ ha (view_all hQ a)
  have foll : ∀ f, Inner w.1.n (placesAt r α c (t + 1) f).1 →
      (placesAt r α c (t + 1) f).2 = ρ ∧ (aimsAt r α c (t + 1) f).2 = ρ := by
    intro f hf
    have hf := D.inner t hf
    obtain ⟨f1, f2⟩ := h.foll f hf
    rcases D.event t f with ⟨β, -, -, h1, h3⟩ | ⟨hx, -, -, Q, σ, z, hQ, hs, hT⟩
    · exact ⟨by rw [h1, part_snd, f1, f2]; ring, by rw [h3]; exact f2⟩
    · refine ⟨by rw [hx]; exact f1, (stay_height (D.q0 t) hT ?_).trans f1⟩
      rcases closed_rule (h.closed D.n5 hc hb hh hQ) hQ hs hf with h' | ⟨h', hW, hz⟩
      · exact h'
      · have := wait_level hW h.lead h.kinds (fun g hg => .inl ((h.foll g hg).2.trans (h.foll g hg).1.symm))
          (fun hs => hO (.inr (.inl hs))) f hf
        rw [hz, this, sub_self]
  refine ⟨foll, fun b' i hi => ?_, D.lead _ h.lead, ?_⟩
  · have hi := D.lead t hi
    rcases D.event t i with ⟨β, b0, b1, h1, h3⟩ | hL
    · have hg : ∀ g, Inner w.1.n (placesAt r α c t g).1 → (placesAt r α c (t + 1) g).2 ≤ (placesAt r α c t g).2 :=
        fun g hg => by rw [(foll g (D.inner _ hg)).1, (h.foll g hg).1]
      exact (h.kinds b' i hi).imp (kd_move (D.ne0 hi.1) b0 b1 h1 (fun g hg' => ⟨D.inner _ hg', hg g hg'⟩) h3)
        (hm_move (D.ne0 hi.1) b0 b1 h1 (fun g hg' => ⟨D.inner _ hg', hg g (D.inner _ hg')⟩) h3)
    · rw [hL.1]; exact .inl (brk b' i hi hL)
  · rcases D.event t j with ⟨β, b0, b1, h1, h3⟩ | hL
    · exact h.low.move hb b0 b1 h1 h3
    · rw [hL.1]; exact h.low.look (fun f hf => (h.foll f hf).1) (brk b j h.lead hL)

/-- **From a lost row on no view of any robot is good until the start is over.** -/
theorem sunk_run {v : ℕ} {ρ b : ℝ} {j : Fin w.1.n} (hh : Hues (placesAt r α c 0) w.1.col)
    (h : Sunk (placesAt r α c v) (aimsAt r α c v) ρ b j) {t : ℕ} (hvt : v ≤ t) (hO : ∀ t' ≤ t, ¬ Over r α c t')
    (i : Fin w.1.n) : ¬ Sees r α c t i := by
  have hh' : ∀ t, Hues (placesAt r α c t) w.1.col := fun t i => by
    obtain ⟨g, g', h1, ⟨h2, h3⟩, h4⟩ := hh i
    exact ⟨g, g', h1, ⟨D.inner t h2, D.inner t h3⟩, h4⟩
  have : Sunk (placesAt r α c t) (aimsAt r α c t) ρ b j :=
    carry (S := fun t => Sunk (placesAt r α c t) (aimsAt r α c t) ρ b j) hvt h fun t' _ a2 h' =>
      (D.sunk_next (hh' t') (hO t' a2.le) h').2
  exact (D.sunk_next (hh' t) (hO t le_rfl) this).1 i

/-- **Two good views are one too many while somebody is outside**: from `s` to `v` at every time some leader is outside its
base, not always the same one, and good views may call any leader. -/
theorem far_return {s u v : ℕ} (hfar : ∀ t, s ≤ t → t ≤ v → Far (placesAt r α c t)) (E : r.EpochsBetween 4 s u)
    (E' : r.EpochsBetween 1 u v) (hO : ∀ t ≤ v, ¬ Over r α c t) {i i' : Fin w.1.n} (hu : Sees r α c u i)
    (hv : Sees r α c v i') : False := by
  have uv : u ≤ v := by
    obtain ⟨T, ET, h⟩ := E'
    have := ET.1
    have h : T ≤ v := h
    omega
  have su : s ≤ u := by
    obtain ⟨T₀, E₀, T₁, E₁, T₂, E₂, T₃, E₃, h⟩ := E
    have := E₀.1; have := E₁.1; have := E₂.1; have := E₃.1
    have h : T₃ ≤ u := h
    omega
  obtain ⟨ρ, hρ⟩ := good (hfar u su uv) hu
  obtain ⟨b, j, hS⟩ := D.lost hfar E hρ E' hO
  obtain ⟨H, hH⟩ := good (hfar v (by omega) le_rfl) hv
  exact hS.low.no_home D.n5 (D.cells v) (fun f hf => (hS.foll f hf).1) hS.lead H hH

end Even

/-! ## The count -/

/-- **At most one slow return while somebody is outside**, whatever calls the leaders get.  Even `n`; at every time from `s` to
`T` some leader is outside its base. -/
theorem far_count (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s T : ℕ}
    (hfar : ∀ t, s ≤ t → t ≤ T → Far (placesAt r α c t)) {l : Fin w.1.n} {E N : ℕ} (hE : 4 ≤ E) {a b : ℕ → ℕ}
    (hR : SevenSlowReturns.Slow r α c l E N a b) (hw : ∀ i < N, s ≤ a i ∧ b i ≤ T) : N ≤ 1 := by
  obtain ⟨e, D⟩ := even_of hδ hr hn h2 hodd hF
  by_contra hN
  have i0 : 0 < N := by omega
  have i1 : 0 + 1 < N := by omega
  obtain ⟨-, -, -, g0, -⟩ := hR.1.1 0 i0
  obtain ⟨-, -, -, g2, g3⟩ := hR.1.1 (0 + 1) i1
  exact D.far_return (fun t a1 a2 => hfar t a1 (a2.trans (hw _ i1).2)) (epochs_earlier (hw 0 i0).1 (epochs_fewer (hR.2 0 i0) hE))
    (epochs_earlier (hR.1.2 0 i1) (epochs_fewer (hR.2 _ i1) (by omega))) g3 g0 g2

/-- **Two slow returns need a time with no leader outside.**  Between the beginning of a slow return and the end of the next one
there is a time at which no leader is outside its base.  Even `n`, no condition on calls. -/
theorem inside_between (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {l : Fin w.1.n} {E N : ℕ} (hE : 4 ≤ E)
    {a b : ℕ → ℕ} (hR : SevenSlowReturns.Slow r α c l E N a b) {i : ℕ} (hi : i + 1 < N) :
    ∃ t, a i ≤ t ∧ t ≤ b (i + 1) ∧ ∀ β k, Leads (placesAt r α c t) β k → ¬ Outside β (placesAt r α c t k).1 := by
  obtain ⟨e, D⟩ := even_of hδ hr hn h2 hodd hF
  by_contra hno
  have hi' : i < N := by omega
  obtain ⟨-, -, -, g0, -⟩ := hR.1.1 i hi'
  obtain ⟨-, -, -, g2, g3⟩ := hR.1.1 (i + 1) hi
  refine D.far_return (fun t a1 a2 => ?_) (epochs_fewer (hR.2 i hi') hE)
    (epochs_earlier (hR.1.2 i hi) (epochs_fewer (hR.2 _ hi) (by omega))) g3 g0 g2
  by_contra hf
  exact hno ⟨t, a1, a2, fun β k hk ho => hf ⟨β, k, hk, ho⟩⟩

/-- **The last good view.**  Even `n`, two hues remain; some leader is outside at every time from `s` to `v`; at `u`, four epochs
after `s`, a leader has a good view; `v` is one epoch later.  Then from `v` on **no** view is good until the start is over. -/
theorem last_view (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hh : Hues (placesAt r α c 0) w.1.col)
    {s u v : ℕ} (hfar : ∀ t, s ≤ t → t ≤ v → Far (placesAt r α c t)) (E : r.EpochsBetween 4 s u) (su : s ≤ u) (uv : u ≤ v)
    (E' : r.EpochsBetween 1 u v) {i : Fin w.1.n} (hu : Sees r α c u i) {t : ℕ} (hvt : v ≤ t)
    (hO : ∀ t' ≤ t, ¬ Over r α c t') (i' : Fin w.1.n) : ¬ Sees r α c t i' := by
  obtain ⟨e, D⟩ := even_of hδ hr hn h2 hodd hF
  obtain ⟨ρ, hρ⟩ := Even.good (hfar u su uv) hu
  obtain ⟨b, j, hS⟩ := D.lost hfar E hρ E' fun t' h => hO t' (h.trans hvt)
  exact D.sunk_run hh hS hvt hO i'

/-- **At most one slow return after such a time `s`, in the whole rest of the start**, whoever is outside later and whatever calls
the leaders get. -/
theorem last_count (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hh : Hues (placesAt r α c 0) w.1.col)
    {s u v : ℕ} (hfar : ∀ t, s ≤ t → t ≤ v → Far (placesAt r α c t)) (E : r.EpochsBetween 4 s u) (su : s ≤ u) (uv : u ≤ v)
    (E' : r.EpochsBetween 1 u v) {i : Fin w.1.n} (hu : Sees r α c u i) {l : Fin w.1.n} {E₀ N : ℕ} (hE : 4 ≤ E₀)
    {a b : ℕ → ℕ} (hR : SevenSlowReturns.Slow r α c l E₀ N a b) (hw : ∀ i < N, s ≤ a i) : N ≤ 1 := by
  by_contra hN
  have i0 : 0 < N := by omega
  have i1 : 0 + 1 < N := by omega
  obtain ⟨-, -, -, g0, -⟩ := hR.1.1 0 i0
  obtain ⟨-, -, -, g2, g3⟩ := hR.1.1 (0 + 1) i1
  rcases le_total v (b (0 + 1)) with h | h
  · exact last_view hδ hr hn h2 hodd hF hh hfar E su uv E' hu h g3 l g2
  · obtain ⟨e, D⟩ := even_of hδ hr hn h2 hodd hF
    exact D.far_return (fun t a1 a2 => hfar t a1 (a2.trans h)) (epochs_earlier (hw 0 i0) (epochs_fewer (hR.2 0 i0) hE))
      (epochs_earlier (hR.1.2 0 i1) (epochs_fewer (hR.2 _ i1) (by omega))) g3 g0 g2

end runs

end SevenCalls

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
