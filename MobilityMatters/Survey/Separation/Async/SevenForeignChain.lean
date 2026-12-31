module

public import MobilityMatters.Survey.Separation.Async.SevenForeignRanks

@[expose] public section

/-!
# Seventh revision for `separation/async`: a chain of foreign ranks needs signals of leaders off their base columns.  Even `n ≥ 8`

Hub task 7307, which continues 7272 (`Async/SevenForeignRanks.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of
Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on pp. 187-188, LAST
SIGNAL on p. 188.  **The program is our own seventh revision, "our revised program"** (`Async/RevisedSeven.lean`, task 7113), never the printed
one: nothing here says that the paper is right or wrong.  The paper has no statement of this form; all statements below are ours.  No survey
row is booked.

**Proved.**  Item (1) of the task asks for a quantity that falls along a chain of foreign ranks.  We found one that is CONSTANT instead: the
level `Ξ` that is read.  As long as only last signals move followers, all last signals read the same `Ξ` (`one_level`), whatever their ranks
are, and then a chain of foreign ranks is shorter than `29` epochs (`own_after_last`).  So a foreign rank has, in the `29` epochs before it,
a signal of a leader off its base column (`needs_signal`).  No signal has to be held for this.
**`LateWindow` is NEITHER PROVED NOR REFUTED; it stays OPEN.**  It follows from the open `LateStill` alone.

| source | Lean (`SevenForeignChain.`) | status |
|---|---|---|
| ours: among any followers all but two are mute | `mute_card`, `mute_half`, `two_more` | PROVED (one state; `Team`, even `n`; the last two need `n ≥ 8`) |
| ours: two mute followers on one level twice did not move | `pair_num` (numbers), `pair_level` | PROVED (CONDITIONAL: `Field`; no new targets between; what is pending comes from last signals) |
| ours: two last signals in a row read one level | `next_level` | PROVED (CONDITIONAL: `Field`, `AllHeld`, one epoch) |
| ours, item (1) of the task: last signals only read one level | `one_level` | PROVED (CONDITIONAL: `Field`, `AllHeld`, `OnlyLast`, one epoch) |
| ours: before a foreign rank one follower reads, always foreign, and all others rest | `one_reader`, `frozen` | PROVED (CONDITIONAL: `Field`, `OnlyLast`, all last signals under `Ξ`) |
| ours: a frozen stretch sends a leader off its base column | `not_frozen` | PROVED (CONDITIONAL: `Field`, a frozen stretch as in its hypotheses) |
| ours, item (1): a chain with last signals only is shorter than `29` epochs | `own_after_last` | PROVED (CONDITIONAL: `Field`, `OnlyLast`) |
| ours, item (3) in part: a foreign rank needs a signal of a leader off its base column in the `29` epochs before it | `needs_signal` | PROVED (CONDITIONAL: `Field`); it does not say that this signal was let go |
| ours: with held signals each foreign rank has another one and a held signal in the `37` epochs before it | `chain_step` | PROVED (CONDITIONAL: `Field`, `AllHeld`) |
| ours, item (2) in part: `LateWindow` from `LateStill` | `lateWindow_of_still` | PROVED (CONDITIONAL: `LateStill`, open); an implication between open statements |
| ours: `LateStill`, `LateWindow` and `LateOwn` say the same | `lateStill_iff_window`, `lateStill_iff_own` | PROVED (CONDITIONAL: `LateHeld`, open); equivalences of open statements |

**The hypotheses.**  `Field` (`SevenHeldSignals.lean`): even `n ≥ 8`, two leaders near their bases and not outside, no waiting state, no
homecoming, every view of a leader a service or a final phase; `field_of` gives it in every stretch of the open statements.  `AllHeld`
(`SevenHeldService.lean`): every signal is right and is held until it is obeyed.  `OnlyLast` (here): every *Look* that moves a follower finds
all leaders on their base columns; then `AllHeld` holds, since there is no other signal (`OnlyLast.held`).  `LateHeld`
(`SevenHeldSignals.lean`): from `C` epochs on all signals are right and held.  `LateStill` (`SevenHeldService.lean`): from `C` epochs on only last
signals move followers after a last signal.  `LateOwn` (`SevenStillSignals.lean`): from `C` epochs on all ranks are own ranks.
`LateWindow` (`SevenForeignRanks.lean`): late there is one window of `37` epochs without a foreign rank.  The last four are open.

## Why

The level of a follower is its height plus its rank plus `1/2`; on its row under `Ξ` it has the level `Ξ`.

1. **The level that is read is constant.**  At most two followers call a leader, so besides the readers of two last signals in a row two more
   followers are mute (`two_more`), and both are exactly on the level at both times.  Nobody gets a new target between.  If one of the two rests,
   nothing is to show.  Otherwise both are on their way from last signals.  The later one of these two read the other one exactly, at a level
   between the start and the target of the other.  With its own rank it goes towards this level and not beyond it; with a foreign rank its
   place and target are `3/4` or more away from it, while the other one has at most `1/2` to go.  So they do not move on together (`pair_num`).
2. **A foreign rank at the end freezes the stretch.**  A follower with place and target within `1/4` of `Ξ` stays there (`near_stays`).  So the
   foreign reader `i` at the end was never near `Ξ`, all its earlier ranks were foreign (`foreign_at`), and nobody else read, since `i` would
   have been near `Ξ` (`one_reader`).  Everybody else rests after its next *Look* (`frozen`).
3. **The leaders do not wait for this.**  No view is a final phase, since `i` and a mute follower are `3/4` apart.  The half without `i` has no last
   signal, so after `24` epochs it is in one service `X` (`SevenSeenService.Sys.ends`).  At the end its leader is on its base column, so its followers
   are on `X` or on their rows.  On `X`: the leader has looked twice and is off its base column.  On their rows: `Ξ = X`, and `i` is neither on
   `X` nor on its row.  So the other leader sees a service under `X` only from the signal point of `i`, and it stays there
   (`not_frozen`).  In both cases a leader is off its base column, and no last signal is given.

**What this is worth.**  A chain of foreign ranks that goes on for ever has signals of leaders off their base columns again and again, less than
`29` epochs before each foreign rank.  It does not exclude such chains.

## What is left (a flat list)

1. `LateWindow`, now the same as `LateStill` under `LateHeld`: exclude that a leader off its base column gives a signal late after a last signal,
   again and again.  We expect the hard case (not proved) to be a service that starts while followers are still on
   their way from last signals.
2. Item (3) in full: which signal was let go before a foreign rank.  `needs_signal` gives a signal of a leader off its base column; it may be held.
3. `LateHeld`, which follows from `LateRight` and `LateRank` (`SevenLateClear.lateHeld_of_rank`).
4. The number `29` is what the proof gives; it is not claimed to be least.

## Search: evidence, not a proof

Run and posted before the proof: the program of task 7272 (exact arithmetic) with new counts, about 10 CPU-minutes.

* **Change of `Ξ`** between two last signals with no other signal between: none in all runs, the first epoch included.
* **After a foreign rank** the next last signal had the same reader and was foreign again, 413 times of 413.  No other signal was seen after a
  last signal.  All foreign ranks were in the first epoch.
* **Idle starts** (time 0 of a run), last signals and foreign ones: `(n, colours) = (8, 2)`: 70157, 130; `(8, 3)`: 38754, 20; `(8, 4)`: 16431, 4;
  `(10, 2)`: 56978, 27; `(8, 2)` with a leader away from its base column: 68521, 0.
* **Planted old targets** (no run from a frame is claimed for them), all `(8, 2)`: 70558, 272; deep targets 71092, 518; one robot alone in its
  colour 64818, 464.
* Control: for `n = 6` the program finds the homecoming of task 7160.

**Limits**: random walks, epochs 0 to about 13, `n = 8` and `10`, at most four colours.  An absence is no proof.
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

namespace SevenForeignChain

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same Moves)
open SevenSeenInside (seenBy)
open SevenSeenService
open SevenLateSignals (last_look half_three)
open SevenLastThenSignal (last_such)
open SevenHeldSignals (Field LateHeld field_of sigA_ne)
open SevenHeldService (AllHeld LateStill way_on still foll_at abs_at event_clear below_ge half_or inner_of)
open SevenLateClear (LastReads OwnRank)
open SevenStillSignals (lv LateOwn)
open SevenOwnRank (same_far)
open SevenEarlySignals (LetGo letGo_iff)
open SevenForeignRanks (la Mute CallsAt mid goes_out on_ray on_base reads own_from_window LateWindow lateOwn_iff_window lateWindow_of_own)

/-! ## Numbers -/

section numbers

/-- `y` is between `x` and `z`. -/
def Btw (x y z : ℝ) : Prop := (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x)

/-- **Two followers, in numbers.**  The first one goes from `p` towards `a`, at most `1/2` in all, and passes `x`, then `A`, then `B`.  The
second one starts at `p'` when the first one is at `x`, and passes `A` and then `B` on its way to `a'`.  Either `a'` is between `p'` and
`x`, or `p'` and `a'` are both `3/4` or more away from `x`, on one side.  Then `A = B`. -/
theorem pair_num {p x a A B p' a' : ℝ} (h1 : Btw p x a) (h2 : Btw x A a) (h3 : Btw A B a) (h4 : Btw p' A a') (h5 : Btw A B a')
    (hl : |a - p| ≤ 1 / 2) (h : Btw p' a' x ∨ (x + 3 / 4 ≤ p' ∧ x + 3 / 4 ≤ a') ∨ (p' ≤ x - 3 / 4 ∧ a' ≤ x - 3 / 4)) : A = B := by
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  unfold Btw at *
  by_contra hne
  rcases lt_or_gt_of_ne hne with hAB | hAB <;> rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases h3 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> first
      | linarith
      | (rcases h4 with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rcases h5 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
          rcases h with (⟨f1, f2⟩ | ⟨f1, f2⟩) | ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> linarith)

/-- A point between two points of an interval is in the interval. -/
theorem Btw.abs {x y z X d : ℝ} (h : Btw x y z) (hx : |x - X| ≤ d) (hz : |z - X| ≤ d) : |y - X| ≤ d := by
  rw [abs_le] at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hx.1, hx.2, hz.1, hz.2]

end numbers

/-! ## Mute followers -/

section mute

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ}

/-- **At most two followers call a leader**, even `n`: among any followers all but two are mute. -/
theorem mute_card (h : Team x col e) (hn : ¬ Odd n) {S : Finset (Fin n)} (hS : ∀ g ∈ S, Foll n (x g).1) :
    S.card ≤ (S.filter fun g => Mute col x g).card + 2 := by
  have one : ∀ {b}, Base n b → (S.filter fun g => CallsAt col x g b).card ≤ 1 := by
    intro b hb
    refine Finset.card_le_one.2 fun j hj j' hj' => ?_
    obtain ⟨j1, p, p1, p2, p3⟩ := Finset.mem_filter.1 hj
    obtain ⟨j1', p', q1, q2, q3⟩ := Finset.mem_filter.1 hj'
    obtain rfl := h.lead_one p1 q1
    exact same_far h hn hb (hS j j1) (hS j' j1') (le_antisymm (p3 j' (hS j' j1') (q2.trans p2.symm)) (q3 j (hS j j1) (p2.trans q2.symm)))
  have c1 := one ((base_even hn).2 (.inl rfl))
  have c2 := one ((base_even hn).2 (.inr rfl))
  have sub : S.filter (fun g => ¬ Mute col x g) ⊆ (S.filter fun g => CallsAt col x g (half n)) ∪ S.filter fun g => CallsAt col x g (-half n) := by
    intro g hg
    obtain ⟨g1, g2⟩ := Finset.mem_filter.1 hg
    have : ∃ b, CallsAt col x g b := by
      by_contra hc
      push Not at hc
      exact g2 ⟨hS g g1, hc⟩
    obtain ⟨b, hb⟩ := this
    obtain ⟨p, hp, -⟩ := id hb
    rcases (base_even hn).1 hp.1 with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨g1, hb⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨g1, hb⟩)
  have c3 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have c4 := Finset.card_filter_add_card_filter_not (s := S) (fun g => Mute col x g)
  omega

/-- **Each half has a mute follower**, even `n ≥ 8`. -/
theorem mute_half (h : Team x col e) (hn : ¬ Odd n) (h8 : 8 ≤ n) (hb : Base n b) : ∃ q ∈ halfOf x b, Mute col x q := by
  have c := mute_card h hn (S := halfOf x b) fun g hg => (mem_half.1 hg).1
  have c' := half_three h hn h8 hb
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < ((halfOf x b).filter fun g => Mute col x g).card by omega)
  exact ⟨q, (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2⟩

/-- **Two followers are mute besides any two robots**, even `n ≥ 8`. -/
theorem two_more (h : Team x col e) (hn : ¬ Odd n) (h8 : 8 ≤ n) (i j : Fin n) : ∃ q q', q ≠ q' ∧ (Mute col x q ∧ q ≠ i ∧ q ≠ j) ∧
    Mute col x q' ∧ q' ≠ i ∧ q' ≠ j := by
  have b1 : Base n (half n) := (base_even hn).2 (.inl rfl)
  have b2 : Base n (-half n) := (base_even hn).2 (.inr rfl)
  have hpos : 0 < half n := by
    have : (8 : ℝ) ≤ n := by exact_mod_cast h8
    unfold half; linarith
  have dis : Disjoint (halfOf x (half n)) (halfOf x (-half n)) := by
    refine Finset.disjoint_left.2 fun g hg hg' => ?_
    obtain ⟨f1, f2⟩ := mem_half.1 hg
    linarith [own_unique b1 b2 (h.onCol f1) f2 (mem_half.1 hg').2]
  have c := mute_card h hn (S := halfOf x (half n) ∪ halfOf x (-half n)) fun g hg =>
    (Finset.mem_union.1 hg).elim (fun hg => (mem_half.1 hg).1) fun hg => (mem_half.1 hg).1
  rw [Finset.card_union_of_disjoint dis] at c
  have c1 := half_three h hn h8 b1
  have c2 := half_three h hn h8 b2
  obtain ⟨M, hM⟩ : ∃ M, M = (halfOf x (half n) ∪ halfOf x (-half n)).filter fun g => Mute col x g := ⟨_, rfl⟩
  rw [← hM] at c
  have c3 := Finset.pred_card_le_card_erase (s := M) (a := i)
  have c4 := Finset.pred_card_le_card_erase (s := M.erase i) (a := j)
  obtain ⟨q, hq, q', hq', hne⟩ := Finset.one_lt_card.1 (show 1 < ((M.erase i).erase j).card by omega)
  have out : ∀ q ∈ (M.erase i).erase j, Mute col x q ∧ q ≠ i ∧ q ≠ j := fun q hq => by
    obtain ⟨a1, a2⟩ := Finset.mem_erase.1 hq
    obtain ⟨a3, a4⟩ := Finset.mem_erase.1 a2
    rw [hM] at a4
    exact ⟨(Finset.mem_filter.1 a4).2, a3, a1⟩
  exact ⟨q, q', hne, out q hq, out q' hq'⟩

end mute

/-! ## What a last signal reads, in levels -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' Ξ Ξ' : ℝ} {l l' i j g : Fin w.1.n} {s m a a₁ a₂ u t T k k' : ℕ}

/-- **The last signal of `i` at the time `u` is read under `Ξ` with the rank `k`**: `LastReads`; every mute follower except `i` is exactly
on the level `Ξ`; and with its own rank a mute reader does not go beyond `Ξ`. -/
structure Under (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (u : ℕ) (i : Fin w.1.n) (Ξ : ℝ) (k : ℕ) : Prop where
  reads : LastReads w.1.col (plc r α c u) i (tgt r α c (u + 1) i) Ξ k
  mute : ∀ q, q ≠ i → Mute w.1.col (plc r α c u) q → lv r α c u q = Ξ
  own : k = rk (palette w.1.col) (w.1.col i) → Mute w.1.col (plc r α c u) i →
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ la r α c (u + 1) i = lv r α c u i + β * (Ξ - lv r α c u i)

/-- The rank of the colour of `g`, as a real number. -/
def ra (w : SepWorld) (g : Fin w.1.n) : ℝ := (rk (palette w.1.col) (w.1.col g) : ℕ)

/-- **The level `y` of `i` belongs to a foreign rank under `Ξ`**: it is within `1/4` of `Ξ + (own rank - k)`, with a rank `k` that is not
the own one. -/
def Band (w : SepWorld) (i : Fin w.1.n) (Ξ y : ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≠ rk (palette w.1.col) (w.1.col i) ∧ |y - (Ξ + (ra w i - k))| ≤ 1 / 4

/-- A foreign rank is at least `3/4` away from the level that is read. -/
theorem far_side {R k : ℕ} (h : k ≠ R) : (∀ y : ℝ, |y - (Ξ + ((R : ℝ) - k))| ≤ 1 / 4 → Ξ + 3 / 4 ≤ y) ∨
    ∀ y : ℝ, |y - (Ξ + ((R : ℝ) - k))| ≤ 1 / 4 → y ≤ Ξ - 3 / 4 := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left; intro y hy
    have : (k : ℝ) + 1 ≤ R := by exact_mod_cast h
    linarith [(abs_le.1 hy).1]
  · right; intro y hy
    have : (R : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith [(abs_le.1 hy).2]

theorem Band.far {y : ℝ} (h : Band w i Ξ y) : 3 / 4 ≤ |y - Ξ| := by
  obtain ⟨k, -, hk, hy⟩ := h
  rcases far_side (Ξ := Ξ) hk with h | h
  · exact le_trans (by linarith [h y hy]) (le_abs_self _)
  · exact le_trans (by linarith [h y hy]) (neg_le_abs _)

namespace Under

variable (U : Under r α c u i Ξ k)

include U

theorem near (hg : Foll w.1.n (plc r α c u g).1) (hgi : g ≠ i) : |lv r α c u g - Ξ| ≤ 1 / 4 := by
  have := U.reads.near g hg hgi
  rw [row_at] at this
  unfold lv
  convert this using 2; ring

theorem band : |lv r α c u i - (Ξ + (ra w i - k))| ≤ 1 / 4 ∧ |la r α c (u + 1) i - (Ξ + (ra w i - k))| ≤ 1 / 4 := by
  have h1 := U.reads.own
  have h2 := U.reads.aim
  unfold row at h1 h2
  unfold lv la below ra
  constructor
  · convert h1 using 2; ring
  · convert h2 using 2; ring

theorem not_own (h : ¬ OwnRank r α c u i) : k ≠ rk (palette w.1.col) (w.1.col i) := fun hk => h ⟨Ξ, hk ▸ U.reads⟩

theorem is_own (h : k = rk (palette w.1.col) (w.1.col i)) : |lv r α c u i - Ξ| ≤ 1 / 4 ∧ |la r α c (u + 1) i - Ξ| ≤ 1 / 4 := by
  have := U.band
  unfold ra at this
  rw [h, sub_self, add_zero] at this
  exact this

theorem foreign (h : k ≠ rk (palette w.1.col) (w.1.col i)) : Band w i Ξ (lv r α c u i) := ⟨k, U.reads.k1, h, U.band.1⟩

end Under

theorem under (F : Field r α c e b b' l l' s T) (h1 : s ≤ u) (h2 : u ≤ T) (L : LastSignal r α c u i) : ∃ Ξ k, Under r α c u i Ξ k := by
  obtain ⟨Ξ, k, R, h3, h4⟩ := reads F h1 h2 L
  exact ⟨Ξ, k, R, h3, h4⟩

/-! ## Ways of followers, in levels -/

section way

variable (D : Duo r α c e b b' l l')

include D

/-- Without a *Look* a follower goes on to its target. -/
theorem way_lv (h : u ≤ t) (hn : ∀ k, u ≤ k → k < t → ¬ r.Looks k g) :
    la r α c t g = la r α c u g ∧ Btw (lv r α c u g) (lv r α c t g) (la r α c u g) := by
  obtain ⟨h1, β, b0, b1, h2⟩ := way_on D h hn
  refine ⟨by unfold la; rw [h1], ?_⟩
  have : lv r α c t g = lv r α c u g + β * (la r α c u g - lv r α c u g) := by
    unfold lv la; rw [h2]; unfold partWay; simp only; ring
  unfold Btw
  rw [this]; exact mid b0 b1

/-- After a *Look* at the time `x`, and before the next one. -/
theorem after_look {x : ℕ} (hl : r.Looks x g) (h : x < t) (hn : ∀ k, x < k → k < t → ¬ r.Looks k g) :
    la r α c t g = la r α c (x + 1) g ∧ Btw (lv r α c x g) (lv r α c t g) (la r α c (x + 1) g) := by
  obtain ⟨h1, h2⟩ := way_lv D (g := g) (show x + 1 ≤ t from h) fun k k1 k2 => hn k (by omega) k2
  refine ⟨h1, ?_⟩
  have : lv r α c (x + 1) g = lv r α c x g := by unfold lv; rw [(D.look hl).2.1]
  rwa [this] at h2

/-- While no *Look* moves it, a follower goes on to its target or rests on its way. -/
theorem glide_lv (h : u ≤ t) (hn : ∀ k, u ≤ k → k < t → ¬ Moves r α c k g) : Btw (lv r α c u g) (lv r α c t g) (la r α c u g) := by
  have key : Btw (lv r α c u g) (lv r α c t g) (la r α c u g) ∧ (la r α c t g = la r α c u g ∨ la r α c t g = lv r α c t g) := by
    induction t, h using Nat.le_induction with
    | base => exact ⟨by unfold Btw; rcases le_total (lv r α c u g) (la r α c u g) with h | h
                        · exact .inl ⟨le_rfl, h⟩
                        · exact .inr ⟨h, le_rfl⟩, .inl rfl⟩
    | succ t h ih =>
      obtain ⟨i1, i2⟩ := ih fun k k1 k2 => hn k k1 (by omega)
      by_cases hl : r.Looks t g
      · have e1 : lv r α c (t + 1) g = lv r α c t g := by unfold lv; rw [(D.look hl).2.1]
        rw [e1]
        refine ⟨i1, .inr ?_⟩
        have : tgt r α c (t + 1) g = plc r α c t g := by
          by_contra hx; exact hn t h (by omega) ⟨hl, hx⟩
        unfold la lv; rw [this]
      · obtain ⟨e1, e2⟩ := way_lv D (g := g) (Nat.le_succ t) fun k k1 k2 => by
          obtain rfl : k = t := by omega
          exact hl
        rcases i2 with i2 | i2
        · rw [i2] at e1 e2
          refine ⟨?_, .inl e1⟩
          unfold Btw at i1 e2 ⊢
          rcases i1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases e2 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> first
            | exact .inl ⟨by linarith, by linarith⟩
            | exact .inr ⟨by linarith, by linarith⟩
        · have e3 : lv r α c (t + 1) g = lv r α c t g := by
            rw [i2] at e2; unfold Btw at e2
            rcases e2 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> linarith
          rw [e3, e1]
          exact ⟨i1, .inr i2⟩
  exact key.1

end way

/-- **What can be pending at a last signal**: the follower rests, or it is on its way from an earlier last signal. -/
def Pend (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s u : ℕ) (g : Fin w.1.n) : Prop :=
  tgt r α c u g = plc r α c u g ∨ ∃ x, s ≤ x ∧ x < u ∧ LastSignal r α c x g ∧ ∀ j, x < j → j < u → ¬ r.Looks j g

/-! ## The level that is read -/

section level

variable (F : Field r α c e b b' l l' s T)

include F

/-- The later reader of two mute followers read the other one exactly. -/
theorem pair_later {q q' : Fin w.1.n} {x x' : ℕ} (hqq : q ≠ q') (h1 : u ≤ t) (h2 : t ≤ T) (M : Mute w.1.col (plc r α c u) q)
    (M' : Mute w.1.col (plc r α c u) q') (x1 : s ≤ x) (x2 : x < x') (x3 : x' < u) (L : LastSignal r α c x q)
    (L' : LastSignal r α c x' q') (hn : ∀ j, x < j → j < u → ¬ r.Looks j q) (hn' : ∀ j, x' < j → j < u → ¬ r.Looks j q')
    (N : ∀ k, u ≤ k → k < t → ¬ Moves r α c k q) (N' : ∀ k, u ≤ k → k < t → ¬ Moves r α c k q')
    (e1 : lv r α c u q = lv r α c u q') (e2 : lv r α c t q = lv r α c t q') : lv r α c u q = lv r α c t q := by
  have D := F.duo
  have hu := F.team (show s ≤ u by omega) (by omega)
  have hx' := F.team (show s ≤ x' by omega) (by omega)
  obtain ⟨Y, k, U⟩ := under F x1 (by omega) L
  obtain ⟨Y', k', U'⟩ := under F (show s ≤ x' by omega) (by omega) L'
  have e3 := U'.mute q hqq (M.at hu hx')
  obtain ⟨p1, p2⟩ := after_look D L.2.1.1 x2 fun k k1 k2 => hn k k1 (by omega)
  obtain ⟨p3, p4⟩ := way_lv D (g := q) x3.le fun k k1 k2 => hn k (by omega) k2
  obtain ⟨p5, p6⟩ := after_look D L'.2.1.1 x3 hn'
  have p7 := glide_lv D h1 N
  have p8 := glide_lv D h1 N'
  rw [p1] at p4
  rw [p3, p1] at p7
  rw [p5, ← e1, ← e2] at p8
  rw [← e1] at p6
  rw [e3] at p2 p4
  refine pair_num p2 p4 p7 p6 p8 ?_ ?_
  · have a1 := abs_le.1 U.band.1
    have a2 := abs_le.1 U.band.2
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · by_cases hk : k' = rk (palette w.1.col) (w.1.col q')
    · left
      obtain ⟨β, b0, b1, h⟩ := U'.own hk (M'.at hu hx')
      rw [h]; exact mid b0 b1
    · right
      have h := U'.band
      unfold ra at h
      rcases far_side (Ξ := Y') hk with f | f
      · exact .inl ⟨f _ h.1, f _ h.2⟩
      · exact .inr ⟨f _ h.1, f _ h.2⟩

/-- **Two mute followers that are on one level at a time `u`, and again on one level at a later time `t`, did not move** in between, if
they got no new target. -/
theorem pair_level {q q' : Fin w.1.n} (hqq : q ≠ q') (h1 : u ≤ t) (h2 : t ≤ T) (M : Mute w.1.col (plc r α c u) q)
    (M' : Mute w.1.col (plc r α c u) q') (P : Pend r α c s u q) (P' : Pend r α c s u q')
    (N : ∀ k, u ≤ k → k < t → ¬ Moves r α c k q) (N' : ∀ k, u ≤ k → k < t → ¬ Moves r α c k q')
    (e1 : lv r α c u q = lv r α c u q') (e2 : lv r α c t q = lv r α c t q') : lv r α c u q = lv r α c t q := by
  have D := F.duo
  rcases P with P | ⟨x, x1, x2, x3, x4⟩
  · unfold lv; rw [(still D h1 P N).1]
  rcases P' with P' | ⟨y, y1, y2, y3, y4⟩
  · rw [e1, e2]; unfold lv; rw [(still D h1 P' N').1]
  rcases lt_trichotomy x y with h | h | h
  · exact pair_later F hqq h1 h2 M M' x1 h y2 x3 y3 x4 y4 N N' e1 e2
  · subst h; exact absurd (looks_same x3.2.1.1 y3.2.1.1) hqq
  · rw [e1, e2]
    exact pair_later F hqq.symm h1 h2 M' M y1 h x2 y3 x3 y4 x4 N' N e1.symm e2.symm

variable (H : AllHeld r α c s T)

include H

/-- **Two last signals in a row read the same level**, whatever the ranks are. -/
theorem next_level (E : r.Epoch s m) (h1 : m ≤ u) (h2 : u < t) (h3 : t ≤ T) (L : LastSignal r α c u i)
    (hno : ∀ k g, u < k → k < t → Foll w.1.n (plc r α c k g).1 → ¬ Moves r α c k g) (U : Under r α c u i Ξ k)
    (U' : Under r α c t j Ξ' k') : Ξ = Ξ' := by
  have sm := E.1
  have hu := F.team (show s ≤ u by omega) (by omega)
  have ht := F.team (show s ≤ t by omega) h3
  obtain ⟨q, q', hqq, ⟨M, q1, q2⟩, M', q1', q2'⟩ := two_more hu F.duo.even F.n8 i j
  have no : ∀ {q}, q ≠ i → Mute w.1.col (plc r α c u) q → ∀ k, u ≤ k → k < t → ¬ Moves r α c k q := fun {q} hq M k k1 k2 hM => by
    rcases k1.eq_or_lt with rfl | k1
    · exact hq (looks_same hM.1 L.2.1.1)
    · exact hno k q k1 k2 (foll_at F (show s ≤ u by omega) (by omega) (by omega) (by omega) M.1) hM
  have pe : ∀ {q}, Mute w.1.col (plc r α c u) q → Pend r α c s u q := fun M =>
    event_clear F H E h1 (by omega) (.inr ⟨i, L⟩) M.1
  have := pair_level F hqq h2.le h3 M M' (pe M) (pe M') (no q1 M) (no q1' M') ((U.mute q q1 M).trans (U.mute q' q1' M').symm)
    ((U'.mute q q2 (M.at hu ht)).trans (U'.mute q' q2' (M'.at hu ht)).symm)
  rw [← U.mute q q1 M, this, U'.mute q q2 (M.at hu ht)]

end level

/-- **From `a` to `u` only last signals are obeyed**: every *Look* that moves a follower finds all leaders on their base columns. -/
def OnlyLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a u : ℕ) : Prop :=
  ∀ k g, a ≤ k → k < u → Foll w.1.n (plc r α c k g).1 → Moves r α c k g → LastSignal r α c k g

theorem OnlyLast.mono {a' u' : ℕ} (O : OnlyLast r α c a u) (h1 : a ≤ a') (h2 : u' ≤ u) : OnlyLast r α c a' u' :=
  fun k g k1 k2 => O k g (h1.trans k1) (k2.trans_le h2)

/-- **All last signals of a stretch with last signals only read one level**, one epoch after the start. -/
theorem one_level (F : Field r α c e b b' l l' s T) (H : AllHeld r α c s T) (E : r.Epoch s m) (h1 : m ≤ u) (h2 : u ≤ t) (h3 : t ≤ T)
    (O : OnlyLast r α c u t) (L : LastSignal r α c u i) (L' : LastSignal r α c t j) (U : Under r α c u i Ξ k)
    (U' : Under r α c t j Ξ' k') : Ξ = Ξ' := by
  have sm := E.1
  induction t using Nat.strong_induction_on generalizing j Ξ' k' with
  | _ t ih =>
    rcases h2.eq_or_lt with rfl | h2
    · obtain rfl := looks_same L.2.1.1 L'.2.1.1
      obtain ⟨q, -, -, ⟨M, q1, -⟩, -⟩ := two_more (F.team (show s ≤ u by omega) h3) F.duo.even F.n8 i i
      rw [← U.mute q q1 M, U'.mute q q1 M]
    · obtain ⟨v, v1, v2, ⟨g, hg⟩, v4⟩ := last_such (P := fun k => ∃ g, LastSignal r α c k g) ⟨u, le_rfl, h2, i, L⟩
      obtain ⟨Y, kv, V⟩ := under F (show s ≤ v by omega) (by omega) hg
      rw [ih v v2 v1 (by omega) (O.mono le_rfl v2.le) hg V]
      exact next_level F H E (by omega) v2 h3 hg (fun k f k1 k2 hf hM => v4 k k1 k2 ⟨f, O k f (by omega) k2 hf hM⟩) V U'

/-! ## A stretch with last signals only, before a foreign rank -/

/-- With last signals only all signals are right and held: there are none. -/
theorem OnlyLast.held (O : OnlyLast r α c s T) : AllHeld r α c s T := fun t f h1 h2 hf hM ⟨β, p, hp, hne⟩ =>
  absurd ((O t f h1 h2 hf hM).2.2 β p hp) hne

/-- `i` has place and target in one band of a foreign rank under `Ξ`. -/
def InBand (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (i : Fin w.1.n) (Ξ : ℝ) (t : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≠ rk (palette w.1.col) (w.1.col i) ∧ |lv r α c t i - (Ξ + (ra w i - k))| ≤ 1 / 4 ∧
    |la r α c t i - (Ξ + (ra w i - k))| ≤ 1 / 4

section frozen

variable (F : Field r α c e b b' l l' s u) (O : OnlyLast r α c s u)
  (hU : ∀ x j, s ≤ x → x ≤ u → LastSignal r α c x j → ∃ k, Under r α c x j Ξ k)

include F O hU

/-- A follower near the level, place and target, stays near it. -/
theorem near_stays (h1 : s ≤ a) (hg : Foll w.1.n (plc r α c a g).1) (hp : |lv r α c a g - Ξ| ≤ 1 / 4) (hz : |la r α c a g - Ξ| ≤ 1 / 4) :
    ∀ t, a ≤ t → t ≤ u → |lv r α c t g - Ξ| ≤ 1 / 4 ∧ |la r α c t g - Ξ| ≤ 1 / 4 := by
  have D := F.duo
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => ⟨hp, hz⟩
  | succ t ht ih =>
    intro h2
    obtain ⟨i1, i2⟩ := ih (by omega)
    by_cases hl : r.Looks t g
    · have e1 : lv r α c (t + 1) g = lv r α c t g := by unfold lv; rw [(D.look hl).2.1]
      refine ⟨by rw [e1]; exact i1, ?_⟩
      by_cases hM : Moves r α c t g
      · have L := O t g (by omega) (by omega) (foll_at F h1 (by omega) (by omega) (by omega) hg) hM
        obtain ⟨k, U⟩ := hU t g (by omega) (by omega) L
        by_cases hk : k = rk (palette w.1.col) (w.1.col g)
        · exact (U.is_own hk).2
        · linarith [(U.foreign hk).far]
      · have : tgt r α c (t + 1) g = plc r α c t g := by by_contra hx; exact hM ⟨hl, hx⟩
        unfold la; rw [this]; exact i1
    · obtain ⟨e1, e2⟩ := way_lv D (g := g) (Nat.le_succ t) fun k k1 k2 => by
        obtain rfl : k = t := by omega
        exact hl
      exact ⟨e2.abs i1 i2, by rw [e1]; exact i2⟩

/-- **A foreign rank at the end makes all ranks of this follower foreign.** -/
theorem foreign_at (hi : Foll w.1.n (plc r α c u i).1) (hB : 3 / 4 ≤ |lv r α c u i - Ξ|) {x : ℕ} (h1 : s ≤ x) (h2 : x ≤ u)
    (U : Under r α c x i Ξ k) (hl : r.Looks x i) : k ≠ rk (palette w.1.col) (w.1.col i) := fun hk => by
  have h := (U.is_own hk).1
  have := (near_stays F O hU h1 (foll_at F (by omega) le_rfl h1 h2 hi) h (by unfold la; rw [(F.duo.look hl).1]; exact h) u h2 le_rfl).1
  linarith

/-- **A follower in a band of a foreign rank stays in such bands.** -/
theorem band_stays (h1 : s ≤ a) (hi : Foll w.1.n (plc r α c a i).1) (hB : InBand r α c i Ξ a) :
    ∀ t, a ≤ t → t ≤ u → InBand r α c i Ξ t := by
  have D := F.duo
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => hB
  | succ t ht ih =>
    intro h2
    obtain ⟨k, k1, k2, i1, i2⟩ := ih (by omega)
    by_cases hl : r.Looks t i
    · have e1 : lv r α c (t + 1) i = lv r α c t i := by unfold lv; rw [(D.look hl).2.1]
      by_cases hM : Moves r α c t i
      · have L := O t i (by omega) (by omega) (foll_at F h1 (by omega) (by omega) (by omega) hi) hM
        obtain ⟨k', U⟩ := hU t i (by omega) (by omega) L
        refine ⟨k', U.reads.k1, fun hk => ?_, by rw [e1]; exact U.band.1, U.band.2⟩
        have := Band.far (w := w) ⟨k, k1, k2, i1⟩
        linarith [(U.is_own hk).1]
      · have : tgt r α c (t + 1) i = plc r α c t i := by by_contra hx; exact hM ⟨hl, hx⟩
        exact ⟨k, k1, k2, by rw [e1]; exact i1, by unfold la; rw [this]; exact i1⟩
    · obtain ⟨e1, e2⟩ := way_lv D (g := i) (Nat.le_succ t) fun k k1 k2 => by
        obtain rfl : k = t := by omega
        exact hl
      exact ⟨k, k1, k2, e2.abs i1 i2, by rw [e1]; exact i2⟩

/-- **Only one follower reads**: one epoch after the start all last signals are obeyed by the reader of the foreign rank at the end. -/
theorem one_reader (E : r.Epoch s m) (hi : Foll w.1.n (plc r α c u i).1) (hB : 3 / 4 ≤ |lv r α c u i - Ξ|) {x : ℕ} (h1 : m ≤ x)
    (h2 : x ≤ u) (L : LastSignal r α c x j) : j = i := by
  have sm := E.1
  have D := F.duo
  by_contra hne
  have hix := foll_at F (show s ≤ u by omega) le_rfl (show s ≤ x by omega) h2 hi
  obtain ⟨k, U⟩ := hU x j (by omega) h2 L
  have n1 := U.near hix (Ne.symm hne)
  have fin : |la r α c x i - Ξ| ≤ 1 / 4 → False := fun h => by
    linarith [(near_stays F O hU (show s ≤ x by omega) hix n1 h u h2 le_rfl).1]
  rcases event_clear F O.held E h1 h2 (.inr ⟨j, L⟩) hix with h | ⟨y, y1, y2, y3, y4⟩
  · exact fin (by unfold la; rw [h]; exact n1)
  · obtain ⟨k', V⟩ := hU y i y1 (by omega) y3
    obtain ⟨p1, p2⟩ := after_look D y3.2.1.1 y2 y4
    have hk := foreign_at F O hU hi hB y1 (by omega) V y3.2.1.1
    have hb := V.band
    unfold ra at hb
    have n1 := abs_le.1 n1
    rcases far_side (Ξ := Ξ) hk with f | f <;> rcases p2 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> linarith [f _ hb.1, f _ hb.2]

/-- **The frozen stretch**: two epochs after the start everybody but the reader rests, and the reader is in the bands of foreign ranks. -/
theorem frozen (E : r.Epoch s m) (E' : r.Epoch m a) (hu : a ≤ u) (hB : 3 / 4 ≤ |lv r α c u i - Ξ|) (L : LastSignal r α c u i) :
    (∀ g, Foll w.1.n (plc r α c u g).1 → g ≠ i → ∀ t, a ≤ t → t ≤ u → lv r α c t g = lv r α c u g) ∧
      ∀ t, a ≤ t → t ≤ u → InBand r α c i Ξ t := by
  have sm := E.1
  have ma := E'.1
  have D := F.duo
  have one : ∀ {x j}, m ≤ x → x ≤ u → LastSignal r α c x j → j = i := fun h1 h2 L' => one_reader F O hU E L.1 hB h1 h2 L'
  constructor
  · intro g hg hgi t t1 t2
    obtain ⟨y, y1, y2, hy⟩ := Sys.look_in E' g
    have no : ∀ k, y ≤ k → k < u → ¬ Moves r α c k g := fun k k1 k2 hM =>
      hgi (one (by omega) k2.le (O k g (by omega) k2 (foll_at F (by omega) le_rfl (by omega) k2.le hg) hM))
    have e0 : tgt r α c (y + 1) g = plc r α c (y + 1) g := by
      rw [(D.look hy).2.1]; by_contra hx; exact no y le_rfl (by omega) ⟨hy, hx⟩
    have e1 := (still D (show y + 1 ≤ t by omega) e0 fun k k1 k2 => no k (by omega) (by omega)).1
    have e2 := (still D (show y + 1 ≤ u by omega) e0 fun k k1 k2 => no k (by omega) (by omega)).1
    unfold lv; rw [e1, e2]
  · obtain ⟨y, y1, y2, hy⟩ := Sys.look_in E' i
    have hf : ∀ t, s ≤ t → t ≤ u → Foll w.1.n (plc r α c t i).1 := fun t t1 t2 => foll_at F (by omega) le_rfl t1 t2 L.1
    have ey := (D.look hy).2.1
    have st : InBand r α c i Ξ (y + 1) := by
      by_cases hM : Moves r α c y i
      · obtain ⟨k, U⟩ := hU y i (by omega) (by omega) (O y i (by omega) (by omega) (hf y (by omega) (by omega)) hM)
        exact ⟨k, U.reads.k1, foreign_at F O hU L.1 hB (by omega) (by omega) U hy, by unfold lv; rw [ey]; exact U.band.1, U.band.2⟩
      · have e0 : tgt r α c (y + 1) i = plc r α c (y + 1) i := by rw [ey]; by_contra hx; exact hM ⟨hy, hx⟩
        have hex : ∃ x, y + 1 ≤ x ∧ x ≤ u ∧ LastSignal r α c x i := ⟨u, by omega, le_rfl, L⟩
        obtain ⟨x1, x2, hx⟩ := Nat.find_spec hex
        have mn := fun k => Nat.find_min (H := hex) (m := k)
        obtain ⟨x, ex⟩ : ∃ x, x = Nat.find hex := ⟨_, rfl⟩
        rw [← ex] at x1 x2 hx mn
        have e1 := (still D x1 e0 fun k k1 k2 hM => mn k k2 ⟨k1, by omega, O k i (by omega) (by omega) (hf k (by omega) (by omega)) hM⟩).1
        obtain ⟨k, U⟩ := hU x i (by omega) x2 hx
        have hb := U.band.1
        have e2 : lv r α c x i = lv r α c (y + 1) i := by unfold lv; rw [e1]
        rw [e2] at hb
        exact ⟨k, U.reads.k1, foreign_at F O hU L.1 hB (by omega) x2 U hx.2.1.1, hb, by unfold la; rw [e0]; exact hb⟩
    exact fun t t1 t2 => band_stays F O hU (show s ≤ y + 1 by omega) (hf _ (by omega) (by omega)) st t (by omega) t2

end frozen

/-! ## The leaders during a frozen stretch -/

/-- **A frozen stretch sends a leader off its base column.**  The reader `i` is in the half of `b'`; every other follower has the level it
has at the end; `i` is in the bands of foreign ranks.  After `24 + 2` epochs a leader is off its base column, so no last signal is given. -/
theorem not_frozen (F : Field r α c e b b' l l' s u) (E : r.EpochsBetween 24 s m) (E₁ : r.Epoch m a₁) (E₂ : r.Epoch a₁ a₂) (hu : a₂ ≤ u)
    (L : LastSignal r α c u i) (U : Under r α c u i Ξ k) (hi : Own b' (plc r α c u i).1)
    (one : ∀ t j, s ≤ t → t < u → LastSignal r α c t j → j = i)
    (rest : ∀ g, Foll w.1.n (plc r α c u g).1 → g ≠ i → ∀ t, s ≤ t → t ≤ u → lv r α c t g = lv r α c u g)
    (band : ∀ t, s ≤ t → t ≤ u → Band w i Ξ (lv r α c t i)) : False := by
  have D := F.duo
  have a0 := epochs_le E
  have a1 := E₁.1
  have a2 := E₂.1
  have hsT : s ≤ u := by omega
  have h₀ := F.team le_rfl hsT
  have hT := F.team hsT le_rfl
  have fo : ∀ {g t}, Foll w.1.n (plc r α c u g).1 → s ≤ t → t ≤ u → Foll w.1.n (plc r α c t g).1 := fun hg t1 t2 =>
    foll_at F hsT le_rfl t1 t2 hg
  have hib : ¬ Own b (plc r α c u i).1 := fun h => D.ne (own_unique (D.lead u).1 (D.lead' u).1 (hT.onCol L.1) h hi)
  obtain ⟨q, hq, Mq⟩ := mute_half hT D.even F.n8 (D.lead u).1
  have hqb := mem_half.1 hq
  have hqi : q ≠ i := fun h => hib (h ▸ hqb.2)
  have eq := U.mute q hqi Mq
  -- nobody sees a final phase
  have nofin : ∀ t, s ≤ t → t ≤ u → ∀ β p, Leads (plc r α c t) β p → ¬ SeesFinal r α c t p := by
    rintro t t1 t2 β p hp ⟨a, -, X, hF⟩
    have h := F.team t1 t2
    have near : ∀ f, Foll w.1.n (plc r α c u f).1 → |lv r α c t f - X| ≤ 1 / 4 := fun f hf => by
      have := SevenSeenInside.final_near hF (inner_of F t1 t2 (fo hf t1 t2)) fun e' => h.not_foll hp (e' ▸ fo hf t1 t2)
      unfold SevenSeenInside.lev at this
      unfold lv below
      rwa [← add_assoc]
    have c1 := abs_le.1 (near i L.1)
    have c2 := abs_le.1 (near q hqb.1)
    rw [rest q hqb.1 hqi t t1 t2, eq] at c2
    have := (band t t1 t2).far
    rcases le_abs.1 this with h | h <;> linarith
  -- what a leader reads
  have reads' : ∀ t β p, s ≤ t → t < u → Leads (plc r α c t) β p → r.Looks t p → ∃ a Y,
      InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Y := fun t β p t1 t2 hp hl =>
    (F.view t t1 t2 β p hp hl).resolve_right (nofin t t1 t2.le β p hp)
  have B : SevenLastThenSignal.Unlifted r α c e b b' l l' s u := by
    refine ⟨D, F.n8, F.near, F.quiet, fun t t1 t2 hl => F.view t t1 t2 b l (D.lead t) hl, fun t t1 t2 g ho hL => ?_⟩
    obtain rfl := one t g t1 t2 hL
    rw [abs_at F hsT le_rfl t1 t2.le L.1] at ho
    exact hib ho
  have S := (B.half hsT).sys le_rfl le_rfl fun t t1 t2 hl => by
    obtain ⟨a, Y, hI⟩ := reads' t b l t1 t2 (D.lead t) hl
    have h := F.team t1 t2.le
    obtain ⟨S, O⟩ := lead_look h (D.lead t) (D.look hl).2.2 hI (nofin t t1 t2.le b l (D.lead t))
    have := view_of h₀ h (D.lead t) S O fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at this
    exact ⟨Y, this⟩
  obtain ⟨X, I⟩ := S.ends (show m ≤ u by omega) E
  have eX : ∀ t p β, m ≤ t → t < u → Leads (plc r α c t) β p → ∀ a Y,
      InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Y → Y = X := fun t p β t1 t2 hp a Y hI => by
    have h := F.team (show s ≤ t by omega) t2.le
    obtain ⟨S', O⟩ := serve_of h hp hI
    obtain ⟨V1, g, hg, σ, -, s0, s1, -, -, e1, -⟩ := view_of h₀ h (D.lead t) S' O fun _ _ => rfl
    exact (I t t1 t2.le).reading S.geo V1 ⟨g, hg, σ, s0, s1, e1⟩
  have hA : ∀ g ∈ halfOf (plc r α c s) b, sigA w.1.col (plc r α c s) b g ≠ 0 := fun g hg =>
    sigA_ne h₀ (D.lead s).1 (mem_half.1 hg).1 (mem_half.1 hg).2
  have hρ : ∀ g ∈ halfOf (plc r α c s) b, 0 < below w.1.col g := fun g _ => by linarith [below_ge w.1.col g]
  have base := on_base (I u (by omega) le_rfl) hA (sub_eq_zero.2 (L.2.2 b l (D.lead u)))
  have hqs : q ∈ halfOf (plc r α c s) b := (same_half (b := b) h₀ hT).2 hqb
  rcases base q hqs with hqX | hqX
  · -- the half is on the level: its leader is off its base column
    have hX : ∀ g ∈ halfOf (plc r α c s) b, (plc r α c u g).2 = X := fun g hg => by
      refine (base g hg).resolve_right fun hr => ?_
      obtain ⟨g1, g2⟩ := (same_half (b := b) h₀ hT).1 hg
      have n1 := abs_le.1 (U.near g1 fun h => hib (h ▸ g2))
      rw [← eq] at n1
      unfold lv at n1
      rw [hr, hqX] at n1
      linarith [below_ge w.1.col q, n1.1]
    have flat : ∀ t, m ≤ t → t ≤ u → ∀ g ∈ halfOf (plc r α c s) b, (plc r α c t g).2 = X := fun t t1 t2 g hg => by
      obtain ⟨g1, g2⟩ := (same_half (b := b) h₀ hT).1 hg
      have := rest g g1 (fun h => hib (h ▸ g2)) t (by omega) t2
      unfold lv at this
      linarith [hX g hg]
    have ray := fun t (t1 : m ≤ t) (t2 : t ≤ u) => on_ray (I t t1 t2) hρ hA (flat t t1 t2)
    have aim : ∀ t, m ≤ t → t ≤ u → (plc r α c t l).1 ≠ b → (tgt r α c t l).1 ≠ b := by
      intro t t1 t2 hne h0
      obtain ⟨A, σ, σ', hA', s0, s1, e1, e2⟩ := ray t t1 t2
      rw [h0, sub_self] at e2
      have : σ' = 0 := (mul_eq_zero.1 e2.symm).resolve_right hA'
      have : σ = 0 := by linarith
      rw [this, zero_mul] at e1
      exact hne (by linarith)
    have off : ∀ v, m ≤ v → v < u → r.Looks v l → (tgt r α c (v + 1) l).1 ≠ b := fun v v1 v2 hv => by
      obtain ⟨-, x2, hT'⟩ := D.look hv
      by_cases hx : (plc r α c v l).1 = b
      · have h := F.team (show s ≤ v by omega) v2.le
        obtain ⟨a, Y, hI⟩ := reads' v b l (by omega) v2 (D.lead v) hv
        obtain rfl := eX v l b v1 v2 (D.lead v) a Y hI
        exact goes_out h (D.lead v) D.step_pos hT' hI hx fun f hf ho => flat v v1 v2.le f ((same_half (b := b) h₀ h).2 ⟨hf, ho⟩)
      · exact aim (v + 1) (by omega) (by omega) (by rw [x2]; exact hx)
    obtain ⟨y, y1, y2, hy⟩ := Sys.look_in E₁ l
    obtain ⟨z, z1, z2, hz⟩ := Sys.look_in E₂ l
    obtain ⟨v, v1, v2, hv, v4⟩ := last_look (k := u) ⟨z, z1, by omega, hz⟩
    obtain ⟨v', w1, w2, hv', w4⟩ := last_look (k := v) ⟨y, y1, by omega, hy⟩
    have p1 : (plc r α c v l).1 ≠ b := by
      rw [← (D.look hv).1, (way_on D (show v' + 1 ≤ v by omega) fun k k1 k2 => w4 k (by omega) k2).1]
      exact off v' w1 (by omega) hv'
    obtain ⟨-, β, b0, b1, e3⟩ := way_on D (show v + 1 ≤ u by omega) fun k k1 k2 => v4 k (by omega) k2
    obtain ⟨A, σ, σ', hA', s0, s1, e1, e2⟩ := ray (v + 1) (by omega) (by omega)
    have h0 := L.2.2 b l (D.lead u)
    rw [e3] at h0
    unfold partWay at h0
    simp only at h0
    have h3 : (σ + β * (σ' - σ)) * A = 0 := by linear_combination h0 - (1 - β) * e1 - β * e2
    have h3 := (mul_eq_zero.1 h3).resolve_right hA'
    have : σ = 0 := by linarith [mul_nonneg b0 (sub_nonneg.2 s1)]
    rw [this, zero_mul, (D.look hv).2.1] at e1
    exact p1 (by linarith)
  · -- the level is the one that is read: the other leader waits for `i`
    have hΞ : Ξ = X := by rw [← eq]; unfold lv; rw [hqX]; ring
    subst hΞ
    obtain ⟨z, z1, z2, hz⟩ := Sys.look_in E₁ l'
    obtain ⟨v, v1, v2, hv, v4⟩ := last_look (k := u) ⟨z, z1, by omega, hz⟩
    have h := F.team (show s ≤ v by omega) v2.le
    obtain ⟨a, Y, hI⟩ := reads' v b' l' (by omega) v2 (D.lead' v) hv
    obtain rfl := eX v l' b' v1 v2 (D.lead' v) a Y hI
    obtain ⟨S', O'⟩ := lead_look h (D.lead' v) (D.look hv).2.2 hI (nofin v (by omega) v2.le b' l' (D.lead' v))
    have V := view_of h h (D.lead' v) S' O' fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at V
    have hiv : i ∈ halfOf (plc r α c v) b' := mem_half.2 ⟨fo L.1 (by omega) v2.le, by
      rw [abs_at F hsT le_rfl (show s ≤ v by omega) v2.le L.1]; exact hi⟩
    have G := geo_of h D.even (by have := F.n8; omega) (D.lead' v).1
    obtain ⟨V1, g, hg, σ, σ', s0, s1, s0', s1', o1, o2, -, c2, -⟩ := V
    obtain ⟨k', k1, k2, hb⟩ := band v (by omega) v2.le
    have hb := abs_le.1 hb
    have k1 : (1 : ℝ) ≤ k' := by exact_mod_cast k1
    have norow : (plc r α c v i).2 ≠ Y - below w.1.col i := fun hr => by
      have := (band v (by omega) v2.le).far
      unfold lv at this
      rw [hr, sub_add_cancel, sub_self, abs_zero] at this
      linarith
    have on1 : On (sigA w.1.col (plc r α c v) b' i) (sigD w.1.col (plc r α c v) b' i) Y 1 ((plc r α c v l').1 - b') (plc r α c v l').2 := by
      rcases V1 i hiv with h | h | h
      · have h : (plc r α c v i).2 = Y := h
        unfold lv below ra at hb
        rw [h] at hb
        linarith [hb.2]
      · exact absurd h norow
      · exact h.2.2
    obtain ⟨es, rfl⟩ := G.ray hiv hg one_pos s0 on1 o1
    have e' : σ' = 1 := by
      by_contra hne
      exact norow (c2 (by rw [← es]; exact lt_of_le_of_ne s1' hne))
    subst e'
    obtain ⟨-, β, b0, b1, e3⟩ := way_on D (show v + 1 ≤ u by omega) fun k k1 k2 => v4 k (by omega) k2
    have h0 := L.2.2 b' l' (D.lead' u)
    rw [e3, (D.look hv).2.1] at h0
    unfold partWay at h0
    simp only at h0
    have := sigA_ne h (D.lead' v).1 (mem_half.1 hiv).1 (mem_half.1 hiv).2
    apply this
    have x1 := on1.1
    have x2 := o2.1
    linear_combination h0 - (1 - β) * x1 - β * x2

/-! ## No long chain of last signals -/

/-- **Last signals alone end a chain of foreign ranks**, even `n ≥ 8`: if in the `29` epochs before a last signal every *Look* that moves
a follower finds all leaders on their base columns, this last signal is read under the own rank.  Nothing is assumed on ranks. -/
theorem own_after_last (F : Field r α c e b b' l l' s u) (O : OnlyLast r α c s u) (E : r.EpochsBetween 29 s u)
    (L : LastSignal r α c u i) : OwnRank r α c u i := by
  by_contra hno
  obtain ⟨m₀, E₀, E⟩ := Sys.split_epoch E
  obtain ⟨m₁, E₁, E⟩ := Sys.split_epoch E.1
  obtain ⟨m₂, E₂, E⟩ := Sys.split_epoch E.1
  obtain ⟨m₃, E₃, E⟩ := epochs_add 24 (b := 2) E.1
  obtain ⟨m₄, E₄, E⟩ := Sys.split_epoch E
  obtain ⟨m₅, E₅, -, hu⟩ := Sys.split_epoch E.1
  have a0 := E₀.1
  have a1 := E₁.1
  have a2 := E₂.1
  have a3 := epochs_le E₃
  have a4 := E₄.1
  have a5 := E₅.1
  obtain ⟨Ξ, k, U⟩ := under F (show s ≤ u by omega) le_rfl L
  have hB := (U.foreign (U.not_own hno)).far
  have hU : ∀ x j, m₀ ≤ x → x ≤ u → LastSignal r α c x j → ∃ k, Under r α c x j Ξ k := fun x j x1 x2 L' => by
    obtain ⟨Y, k', V⟩ := under F (show s ≤ x by omega) x2 L'
    obtain rfl := one_level F O.held E₀ x1 x2 le_rfl (O.mono (by omega) le_rfl) L' L V U
    exact ⟨k', V⟩
  have F' := F.mono (show s ≤ m₀ by omega) le_rfl
  have O' := O.mono (show s ≤ m₀ by omega) le_rfl
  obtain ⟨rest, band⟩ := frozen F' O' hU E₁ E₂ (by omega) hB L
  have one : ∀ t j, m₂ ≤ t → t < u → LastSignal r α c t j → j = i := fun t j t1 t2 L' =>
    one_reader F' O' hU E₁ L.1 hB (by omega) t2.le L'
  have band' : ∀ t, m₂ ≤ t → t ≤ u → Band w i Ξ (lv r α c t i) := fun t t1 t2 => by
    obtain ⟨k, k1, k2, k3, -⟩ := band t t1 t2
    exact ⟨k, k1, k2, k3⟩
  have F'' := F.mono (show s ≤ m₂ by omega) le_rfl
  rcases half_or F (t := u) (plc r α c u i).1 with ho | ho
  · exact not_frozen F''.symm E₃ E₄ E₅ hu L U ho one rest band'
  · exact not_frozen F'' E₃ E₄ E₅ hu L U ho one rest band'

/-- **What comes before a foreign rank**, `Field` only: in any window of `29` epochs before it a follower obeyed a signal of a leader that was
off its base column, so no last signal. -/
theorem needs_signal (F : Field r α c e b b' l l' s u) (E : r.EpochsBetween 29 s u) (L : LastSignal r α c u i)
    (hF : ¬ OwnRank r α c u i) : ∃ v f, s ≤ v ∧ v < u ∧ Foll w.1.n (plc r α c v f).1 ∧ Moves r α c v f ∧
      ∃ β p, Leads (plc r α c v) β p ∧ (plc r α c v p).1 ≠ β := by
  by_contra hcon
  push Not at hcon
  exact hF (own_after_last F (fun k g k1 k2 hf hM => ⟨hf, hM, hcon k g k1 k2 hf hM⟩) E L)

/-- **One step of a chain**: with held signals a foreign rank has, in the `37` epochs before it, another foreign rank
(`SevenForeignRanks.no_first_foreign`) and a right signal, which is held until it is obeyed.  (That a leader is off its base column at an
obeyed signal is `needs_signal`; it is not part of this statement.) -/
theorem chain_step (F : Field r α c e b b' l l' s u) (H : AllHeld r α c s u) (E : r.EpochsBetween 37 s u) (L : LastSignal r α c u i)
    (hF : ¬ OwnRank r α c u i) : (∃ v g, s ≤ v ∧ v < u ∧ LastSignal r α c v g ∧ ¬ OwnRank r α c v g) ∧
      ∃ v f β p Y, s ≤ v ∧ v < u ∧ Leads (plc r α c v) β p ∧ Own β (plc r α c v f).1 ∧ SevenHeldSignals.Gives r α c β p v f Y ∧
        SevenHeldSignals.HeldUntil r α c β p f Y v u := by
  constructor
  · by_contra hcon
    push Not at hcon
    exact hF (SevenForeignRanks.no_first_foreign F H hcon E L)
  · obtain ⟨v, f, v1, v2, hf, hM, hoff⟩ := needs_signal F (epochs_fewer E (by omega)) L hF
    obtain ⟨β, p, Y, h1, h2, h3, h4⟩ := H v f v1 v2 hf hM hoff
    exact ⟨v, f, β, p, Y, v1, v2, h1, h2, h3, h4⟩

end runs

/-! ## Runs from a frame -/

section late

/-- **`LateWindow` from `LateStill`** (open), without `LateHeld`. -/
theorem lateWindow_of_still (hS : LateStill) : LateWindow := by
  obtain ⟨C₁, hS⟩ := hS
  refine fun C => ⟨C₁ + (37 + (29 + 37)), fun δ hδ w hn ho h2 r hr α c hF s m m' T hE hE' hm hyp => ?_⟩
  obtain ⟨a, E₁, E⟩ := epochs_add C₁ hE'
  obtain ⟨a₁, E₂, E⟩ := epochs_add 37 E
  obtain ⟨a₂, E₃, E₄⟩ := epochs_add 29 E
  have x0 := epochs_le hE
  have x1 := epochs_le E₁
  have x2 := epochs_le E₂
  have x3 := epochs_le E₃
  have x4 := epochs_le E₄
  by_cases hno : ∃ t g, a ≤ t ∧ t < a₁ ∧ LastSignal r α c t g
  · obtain ⟨t, g, t1, t2, Lt⟩ := hno
    obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho h2 hF hyp.1 hyp.2
    refine ⟨a₂, m', by omega, E₄, le_rfl, fun u f u1 u2 L => ?_⟩
    refine own_after_last (F.mono (show s ≤ a₁ by omega) (show u ≤ T by omega)) (fun k j k1 k2 hf hM => ⟨hf, hM, ?_⟩)
      (epochs_later E₃ u1) L
    exact hS δ hδ w hn ho h2 r hr α c hF m a T E₁ (by omega)
      ⟨fun l t h => hyp.1 l t (by omega), fun t h => hyp.2 t (by omega)⟩ t k g j t1 (by omega) (by omega) Lt hf hM
  · exact ⟨a, a₁, x1, E₂, by omega, fun u g u1 u2 L => absurd ⟨u, g, u1, u2, L⟩ hno⟩

/-- **Under `LateHeld` the open statements `LateStill` and `LateWindow` say the same.** -/
theorem lateStill_iff_window (hH : LateHeld) : LateStill ↔ LateWindow :=
  ⟨lateWindow_of_still, fun hW => SevenStillSignals.lateStill_of hH ((lateOwn_iff_window hH).2 hW)⟩

/-- **Under `LateHeld` the open statements `LateStill` and `LateOwn` say the same.** -/
theorem lateStill_iff_own (hH : LateHeld) : LateStill ↔ LateOwn := (lateStill_iff_window hH).trans (lateOwn_iff_window hH).symm

end late

end SevenForeignChain

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
