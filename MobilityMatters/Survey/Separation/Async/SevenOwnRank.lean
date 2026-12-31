module

public import MobilityMatters.Survey.Separation.Async.SevenLateClear

@[expose] public section

/-!
# Seventh revision for `separation/async`: which rank does the closest follower read in a late last signal?  Even `n ≥ 8`

Hub task 7261, which continues 7248 (`Async/SevenLateClear.lean`, item 1 of its list).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the
final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`,
task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`LateRank` is neither proved nor refuted; it stays OPEN**, also for two colours, and so does the weaker `LateLow` (item 2 of the
task).  Proved is that less than `LateRank` is enough for `LateHeld`, that many signals are held without any statement about ranks,
and that a reading with the own rank is not followed by a greater one until a signal or another last signal moves the reader.

| source | Lean | status |
|---|---|---|
| ours: from `C` epochs on, every signal given while a leader is off its base column is right | `SevenLateSignals.LateRight` | **OPEN**, STATED ONLY there; a hypothesis here |
| ours: from `C` epochs on, the closest follower of a half reads its own rank in a last signal | `SevenLateClear.LateRank` | **OPEN**, STATED ONLY there |
| ours, item (2): some level and rank that fit its reading have a rank not greater than its own | `SevenOwnRank.LateLow` | **OPEN**, STATED ONLY; a hypothesis here |
| ours: some level and rank that fit its reading have a rank less than `rank g + rank f`, for every other follower `f` of the half | `SevenOwnRank.LateNear` | **OPEN**, STATED ONLY; a hypothesis here |
| ours: `LateRank` gives `LateLow`, and `LateLow` gives `LateNear` | `SevenOwnRank.lateLow_of_rank`, `SevenOwnRank.lateNear_of_low` | PROVED |
| p. 188, LAST SIGNAL: the rank read is that of a colour | `SevenOwnRank.last_reads_le` | PROVED, one *Look* (CONDITIONAL: `n` even, no waiting view, no homecoming, all leaders on their base columns) |
| ours: a right signal is held if the ranks read by the closest follower are less than `rank g + rank f` | `SevenOwnRank.held_if` | PROVED (CONDITIONAL: `Field`, `AllRight`, `Gives`, two epochs before) |
| ours: it is held if `rank g + rank f` is more than the number of colours | `SevenOwnRank.held_of_ranks` | PROVED (CONDITIONAL: the same; nothing on ranks read) |
| ours: the same late in a stretch | `SevenOwnRank.lateHeld_ranks` | PROVED (CONDITIONAL: `LateRight`, open) |
| ours: for two colours it is held unless both ranks are 1 | `SevenOwnRank.lateHeld_two` | PROVED (CONDITIONAL: `LateRight`, open) |
| ours: `LateHeld` | `SevenOwnRank.lateHeld_of_near`, `SevenOwnRank.lateHeld_of_low` | PROVED (CONDITIONAL: `LateRight` and `LateNear`, or `LateRight` and `LateLow`; all open) |
| p. 188, LAST SIGNAL: how many followers stand on the level read | `SevenOwnRank.level_reads` | PROVED, one *Look* (CONDITIONAL: as `last_reads_le`, and `n ≥ 8`, both leaders present) |
| ours: last signals and signals do not raise the level | `SevenOwnRank.Under.keep` | PROVED (CONDITIONAL: `Field`, one epoch before) |
| ours: after a reading with the own rank no greater one, until a signal or another last signal moves the reader | `SevenOwnRank.no_greater` | PROVED (CONDITIONAL: `Field`, one epoch before; any follower, any number of colours, nothing on signals) |
| ours: the same in a run from a frame | `SevenOwnRank.no_greater_run` | PROVED (CONDITIONAL: an admitted run from a frame, `n ≥ 8` even, two colours or more, `Seen`, `Inside`; the first reading is `LevelReads` with the own rank, which is more than `OwnRank`, so it does not follow from `LateRank`) |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `SevenHeldSignals.Field`: even `n ≥ 8`, two colours, both leaders near their bases and not outside, no waiting state and no
  homecoming, every view of a leader a service or a final phase.  `SevenHeldSignals.field_of` proves it from `Seen` and `Inside`.
* `AllRight`: every signal that moves a follower while a leader is off its base column is right.  `LateRight` gives it.
* `SevenHeldSignals.Gives`: the follower obeys at this time a right signal, read under `Ξ`.
* `ReadsBelow`, `LevelReads`: necessary conditions of a reading, not the reading itself.  A robot does not know its colour, so more
  than one level and rank may fit; `no_greater` speaks of every pair that fits.

## Why

`rank g` is the rank of the true colour of `g`; the row of rank `k` under `Ξ` is `k + 1/2` below `Ξ`.

1. **Only a much too great rank does harm** (`far_below`, `held_if`).  Let the closest follower `g` read the rank `k` under `Ξ₀`, and
   let `f` get a right signal later under `Ξ`, while `g` is on its row with a lower target.  `g` is within `1/4` of the row of rank `k`,
   so `Ξ ≥ Ξ₀ - k + rank g - 1/4`.  Place and target of `f` are at most `Ξ₀ - rank f + 1/4` at first.  If `f` obeys a last signal itself,
   it sees `g` near its true row and takes a rank of at least 1, so it goes to `Ξ₀ - k + rank g - 3/4` at most.  If `k < rank g + rank f`,
   the first bound is not greater than the second.  So `f` is `1/2` or more below `Ξ`, and a signal is let go only at `1/3` or less.
2. **The number of colours bounds `k`** (`held_of_ranks`).  For two colours only `rank g = rank f = 1`, `k = 2` is left.
3. **The level** (`two_high`, `level_reads`).  A follower off its row calls a leader of its own colour: from below the leader of its
   half, from above the other one.  In each half at most one follower can do the first, and at most one the second (`Caller`).  A
   follower that does the first excludes a `Caller` in the other half.  So of the other followers two are no `Caller` and on or above
   their rows.
4. **It is not raised** (`Under.keep`).  Let one of any two followers that are no `Caller` be at `Λ` or below, place and target.  By 3
   every last signal is read at `Λ` or less.  Who reads its own rank and is no `Caller` goes to its row at most.  Who reads a smaller
   rank was `3/4` above the level already, and then all others are at `Λ` or below.
5. **After an own reading** under `Ξ` this holds with `Λ = Ξ + 1/4` (`under_start`).  Two pending rises above `Ξ + 1/4` would both come
   from foreign readings, and the later reader would have seen the two robots less than `1/4` apart, not `1/2` or more.
   A greater rank read later needs a level of `Ξ + 1/2`.

## What is left (a flat list)

1. `LateNear`, or `LateLow`.  By `no_greater` the last move of `g` before a greater rank is read came from a signal, or from a last signal
   with a foreign rank, or is older than the stretch considered.  For the closest follower after a right signal, by hand: `g` rests on its
   row under some `X`, and all others have to leave `X` and their rows under `X` on moves that were pending when `g` got its signal.
   Excluding this for all of them goes back to earlier signals that were let go; this was not closed.  Two colours: only the case of 2.
2. `LateRank` itself needs also that no smaller rank is read.  Nothing is proved here about smaller ranks.
3. `SevenApartTwo.Lone` (task 7254: the reader is alone in its colour and takes the other rank).  By hand, no Lean statement: `LateRank`
   excludes it for closest followers only, `LateLow` only for closest readers of rank 1.  `no_greater` holds for every follower: a reader
   of rank 1 that has read its own rank is not `Lone` until a signal moves it.  A `Lone` reader of rank 2 stays open.

## Search: evidence, not a proof

Run before the proof: the program of task 7254 (exact arithmetic, integer vectors over a cyclotomic basis, no tolerance) with counters
for foreign ranks by direction and an adversary that looks for stops on the pending ways that make a foreign reading possible.  13 runs,
11 CPU-minutes, `(n, colours) = (8, 2), (8, 3), (8, 4), (10, 2), (10, 3)`.  588053 last signals after the first epoch.
A foreign rank was read in a last signal 1298 times, always in the first epoch.  133 of these are in runs from **idle** starts,
which are the time 0 of a run, so some epochs are needed in `LateRank`.  The others are from planted old targets, among them starts
built backwards from the wanted state; it is not shown that a run reaches those.  Control: for `n = 6` the program finds the
homecoming of task 7160.  Not counted above: foreign readings after which the reader stays, 96040 in the first epoch, 44 in the second, none later.
**Limits**: sampled; stops at special heights only; after the second epoch the adversary found no possible stop at all, so the zeros
there are weak evidence.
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

namespace SevenOwnRank

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same Moves)
open SevenSeenService
open SevenLateSignals (RightSignal LateRight)
open SevenHeldSignals
open SevenLateClear

/-! ## One *Look*: the final phase that a follower reads -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {ρ : ℝ} {z : ℝ × ℝ}

/-- **A last signal, in the words of the rule**: the follower `i` takes the colour `k` for its own, reads the final phase under
`Ξ` (`Reading`, legitimate) in its view `Q`, and answers by `Reply`; `z` is its new target. -/
theorem own_look (h : Team x col e) (hn : ¬ Odd n) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) (hz : z ≠ x i) (hon : ∀ β p, Leads x β p → (x p).1 = β) :
    ∃ (Q : GridView m) (k : Fin m) (Ξ β : ℝ) (t : ℝ × ℝ), Sight (lower (x i).2 x) col i Q ∧ k ∈ palette col ∧
      Reading n (palette col) (insert (((x i).1, 0), k) Q) Ξ ∧ Legit n (palette col) (insert (((x i).1, 0), k) Q) Ξ ∧
      Reply n (palette col) (insert (((x i).1, 0), k) Q) (x i).1 k Ξ t ∧ t ≠ ((x i).1, 0) ∧ 0 ≤ β ∧ β ≤ 1 ∧
      z.2 = (x i).2 + β * t.2 := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz', -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [hz', h]; exact SevenSpan.way_self (x i) β)
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, q, hq, hn, Ξ, k, ⟨hs1, k1, k2, ho, -, -⟩, -, -, -⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, k, hk, Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
    have e1 := hon b l ⟨hb, wide_of_near hn⟩
    obtain ⟨s, a, d, hs, ha, -, -, -, F⟩ := sig_form hb (h.onCol hi) ho hi k1 k2
    have e2 : (x l).1 = b + s * a := congrArg Prod.fst (hs1.trans (F Ξ))
    rcases hs with rfl | rfl <;> linarith
  · exact absurd ht stay
  · exact absurd ht stay
  swap
  · exact absurd ht stay
  have hL : Legit n (palette col) (insert (((x i).1, 0), k) Q) Ξ := by
    by_contra hL
    exact stay ((hRep.resolve_right fun h => h.1 ⟨hn, hL⟩).2)
  exact ⟨Q, k, Ξ, β, t, hQ, hk, hR, hL, hRep, stay, b0, b1, by rw [hz']; unfold partWay; simp only; ring⟩

/-- `SevenLateClear.last_reads`, and the rank read is that of a colour: it is at most the number of colours. -/
theorem last_reads_le (h : Team x col e) (hn : ¬ Odd n) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) (hz : z ≠ x i) (hon : ∀ β p, Leads x β p → (x p).1 = β) :
    ∃ Ξ k, LastReads col x i z Ξ k ∧ k ≤ (palette col).card := by
  obtain ⟨Q, k, Ξ, β, t, hQ, hk, hR, -, hRep, stay, b0, b1, ez⟩ := own_look h hn hW hH hi hT hz hon
  have hu : ∀ b, Base n b → ¬ Wide (x i).1 b := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have mem : ∀ {g}, g ≠ i → (((x g).1, (x g).2 - (x i).2), col g) ∈ insert ((((x i).1, 0) : ℝ × ℝ), k) Q := fun {g} hg =>
    Finset.mem_insert_of_mem (hQ.mem hg)
  have hoff := (hR.1.1.2.1 _ (Finset.mem_insert_self _ _) hi).1
  have up : ∀ j : ℕ, row (Ξ + (x i).2) j = row Ξ j + (x i).2 := fun j => by unfold row; ring
  obtain ⟨R, hRd⟩ : ∃ R, R = row Ξ (rk (palette col) k) := ⟨_, rfl⟩
  have ho := abs_le.1 hoff
  unfold off at ho
  simp only [← hRd] at ho
  have goal : ∀ θ : ℝ, -(1 / 4) ≤ θ → θ ≤ 1 / 4 → t.2 = R + θ → (θ < 0 → ∀ β p, Leads x β p →
      (x p).2 = Ξ + (x i).2 ∨ ∃ j : ℕ, 1 ≤ j ∧ (x p).2 = row (Ξ + (x i).2) j) →
      ∃ Ξ k, LastReads col x i z Ξ k ∧ k ≤ (palette col).card := by
    intro θ t1 t2 ht hset
    have b1' := sub_nonneg.2 b1
    refine ⟨Ξ + (x i).2, rk (palette col) k, ⟨rk_pos hk, fun g hg hgi => ?_, ?_, ?_, fun h1 h2 => hset ?_⟩, rk_le _ _⟩
    · have h1 := (hR.1.1.2.1 _ (mem hgi) hg).1
      unfold off at h1
      unfold rowOf
      rw [up]
      simp only at h1
      convert h1 using 2; ring
    · rw [up, ← hRd, abs_le]; constructor <;> linarith [ho.1, ho.2]
    · rw [up, ← hRd, ez, ht, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left t1 b0, mul_le_mul_of_nonneg_left t2 b0,
        mul_nonneg b1' (sub_nonneg.2 ho.1), mul_nonneg b1' (sub_nonneg.2 ho.2)]
    · rw [up, ← hRd] at h1 h2
      rw [ez, ht] at h1
      by_contra hcon
      nlinarith [mul_nonneg b0 (not_lt.1 hcon), mul_nonneg b1' (show 0 ≤ -R by linarith)]
  unfold Reply at hRep
  rw [← hRd] at hRep
  rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨-, ⟨hSt, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
  · exact absurd ht stay
  · refine goal (-(1 / 4)) le_rfl (by norm_num) (by rw [ht]; ring) fun _ β' p hp => ?_
    have hpi : p ≠ i := fun e' => hu β' hp.1 (e' ▸ hp.2)
    rcases (hSt.1 β' hp.1 _ (mem hpi) (h.lead_near hp)).2 with h1 | ⟨j, j1, -, h1⟩
    · exact .inl (by simp only at h1; linarith)
    · exact .inr ⟨j, j1, by rw [up]; simp only at h1; linarith⟩
  · exact goal (1 / 4) (by norm_num) le_rfl (by rw [ht]) fun h => absurd h (by norm_num)
  · exact absurd ht stay
  · exact goal 0 (by norm_num) (by norm_num) (by rw [ht, add_zero]) fun h => absurd h (lt_irrefl _)

end look

/-! ## Which ranks do harm -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' Ξ : ℝ} {l l' f g : Fin w.1.n} {s T : ℕ}

/-- **The follower `g` reads in the last signal at the time `u` a rank less than `j`**, by some reading of what it does. -/
def ReadsBelow (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (u : ℕ) (g : Fin w.1.n) (j : ℕ) : Prop :=
  ∃ Ξ k, LastReads w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ k ∧ k < j

/-- The rank of the colour of a robot. -/
def rank (w : SepWorld) (g : Fin w.1.n) : ℕ := rk (palette w.1.col) (w.1.col g)

theorem ReadsBelow.mono {u j j' : ℕ} (h : j ≤ j') (R : ReadsBelow r α c u g j) : ReadsBelow r α c u g j' := by
  obtain ⟨Ξ, k, R, hk⟩ := R
  exact ⟨Ξ, k, R, hk.trans_le h⟩

theorem below_of_own {u : ℕ} (R : OwnRank r α c u g) : ReadsBelow r α c u g (rank w g + 1) := by
  obtain ⟨Ξ, R⟩ := R
  exact ⟨Ξ, _, R, Nat.lt_succ_self _⟩

theorem rank_pos (g : Fin w.1.n) : 1 ≤ rank w g := rk_pos (mem_palette _ _)

/-- Every signal that moves a follower while a leader is off its base column is right. -/
def AllRight (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∀ t f, s ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
    (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ RightSignal r α c b l t f

/-- Every last signal is read under a rank of a colour. -/
theorem below_card (F : Field r α c e b b' l l' s T) {u : ℕ} (h1 : s ≤ u) (h2 : u ≤ T) (hL : LastSignal r α c u g) :
    ReadsBelow r α c u g ((palette w.1.col).card + 1) := by
  obtain ⟨-, -, hT⟩ := F.duo.look hL.2.1.1
  obtain ⟨q1, q2⟩ := F.quiet u h1 h2
  obtain ⟨Ξ, k, R, hk⟩ := last_reads_le (F.team h1 h2) F.duo.even q1 q2 hL.1 hT hL.2.1.2 hL.2.2
  exact ⟨Ξ, k, R, Nat.lt_succ_of_le hk⟩

/-- **A *Look* of a follower**, if all signals are right: it stays, or it obeys a last signal, or its leader gives it a right
signal. -/
theorem look_of (F : Field r α c e b b' l l' s T) (hR : AllRight r α c s T) {k : ℕ} (h1 : s ≤ k) (h2 : k < T)
    (hl : r.Looks k f) (hf : Foll w.1.n (plc r α c k f).1) (ho : Own b (plc r α c k f).1) :
    (tgt r α c (k + 1) f).2 = (plc r α c k f).2 ∨ LastSignal r α c k f ∨ ∃ Ξ, Gives r α c b l k f Ξ := by
  have D := F.duo
  by_cases hM : tgt r α c (k + 1) f = plc r α c k f
  · exact .inl (by rw [hM])
  right
  by_cases hoff : ∃ β p, Leads (plc r α c k) β p ∧ (plc r α c k p).1 ≠ β
  swap
  · push Not at hoff
    exact .inl ⟨hf, ⟨hl, hM⟩, hoff⟩
  right
  have h := F.team h1 h2.le
  obtain ⟨b₁, l₁, hl₁, ho₁, R⟩ := hR k f h1 h2 hf ⟨hl, hM⟩ hoff
  obtain rfl := own_unique (D.lead k).1 hl₁.1 (h.onCol hf) ho ho₁
  obtain rfl := h.lead_one (D.lead k) hl₁
  exact F.gives_of h1 h2 hf ⟨hl, hM⟩ hoff R

/-- **The called follower is far below.**  `g` obeys at the time `u` a last signal under `Ξ₀` and takes `k` for its rank; until the
time `t` it does not look again.  If `k` is less than the sum of the true ranks of `g` and `f`, then place and target of `f` stay
`k - rank g + 3/4` or more below `Ξ₀`. -/
theorem far_below (F : Field r α c e b b' l l' s T) (hR : AllRight r α c s T) {m u t k : ℕ} {Ξ₀ : ℝ} (E : r.Epoch s m)
    (h1 : m ≤ u) (h2 : u ≤ t) (h3 : t ≤ T) (hL : LastSignal r α c u g)
    (R : LastReads w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ₀ k) (hk : k < rank w g + rank w f)
    (hn : ∀ j, u < j → j < t → ¬ r.Looks j g) (hf : Foll w.1.n (plc r α c u f).1) (ho : Own b (plc r α c u f).1) (hfg : f ≠ g) :
    (plc r α c t f).2 ≤ Ξ₀ - k + rank w g - 3 / 4 ∧ (tgt r α c t f).2 ≤ Ξ₀ - k + rank w g - 3 / 4 := by
  have D := F.duo
  have hs := E.1
  have hu := F.team (show s ≤ u by omega) (show u ≤ T by omega)
  have hk' : (k : ℝ) + 1 ≤ rank w g + rank w f := by exact_mod_cast hk
  induction t, h2 using Nat.le_induction with
  | base =>
    have a1 := (abs_le.1 (R.near f hf hfg)).2
    have a3 := F.up E h1 h3 hf
    unfold rowOf row at a1
    unfold rank at *
    constructor <;> linarith
  | succ t h2 ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun k a1 a2 => hn k a1 (by omega)
    have ht := F.team (show s ≤ t by omega) (show t ≤ T by omega)
    have hft := (hu.same_foll ht).2 hf
    by_cases hl : r.Looks t f
    · rw [(D.look hl).2.1]
      refine ⟨i1, ?_⟩
      rcases look_of F hR (by omega) (by omega) hl hft (by rw [hu.same_abs ht hf]; exact ho) with h | h | ⟨Ξ, h⟩
      · rw [h]; exact i1
      · have hut : u < t := lt_of_le_of_ne h2 fun e' => hfg (looks_same hl (e' ▸ hL.2.1.1))
        obtain ⟨Ξ', j, R'⟩ := reads_at F (by omega) (by omega) h
        have c1 := (abs_le.1 (R'.near g ((hu.same_foll ht).2 hL.1) (Ne.symm hfg))).1
        have c3 := (abs_le.1 R'.aim).2
        have hj : (1 : ℝ) ≤ j := by exact_mod_cast R'.k1
        have c4 := glide_le D (i := g) (show u + 1 ≤ t from hut) fun k a1 a2 => hn k (by omega) (by omega)
        rw [(D.look hL.2.1.1).2.1] at c4
        have c5 := (abs_le.1 R.own).2
        have c6 := (abs_le.1 R.aim).2
        have c7 : (plc r α c t g).2 ≤ row Ξ₀ k + 1 / 4 := c4.trans (max_le (by linarith) (by linarith))
        unfold rowOf row at c1
        unfold row at c3 c7
        unfold rank
        linarith
      · exact h.le.trans i1
    · obtain ⟨β, b0, b1, x1, x2⟩ := (D.one t f).resolve_right fun hx => hl hx.1
      rw [x1, x2]
      refine ⟨?_, i2⟩
      unfold partWay
      simp only
      nlinarith [mul_le_mul_of_nonneg_left i2 b0, mul_le_mul_of_nonneg_left i1 (sub_nonneg.2 b1)]

/-- **While its leader gives `f` a signal**, `f` does not rise as long as the leader is at the signal point. -/
theorem falls (F : Field r α c e b b' l l' s T) (hR : AllRight r α c s T) {t N : ℕ} (h1 : s ≤ t) (h2 : N ≤ T)
    (Gv : Gives r α c b l t f Ξ) (atS : ∀ k, t ≤ k → k < N → plc r α c k l = signalFor w.1.col (plc r α c t) b Ξ f) :
    ∀ k, t + 1 ≤ k → k ≤ N → (plc r α c k f).2 ≤ (plc r α c t f).2 ∧ (tgt r α c k f).2 ≤ (plc r α c t f).2 := by
  have D := F.duo
  intro k k1
  induction k, k1 using Nat.le_induction with
  | base => exact fun _ => ⟨by rw [(D.look Gv.look).2.1], Gv.le⟩
  | succ k k1 ih =>
    intro k2
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hk := F.team (show s ≤ k by omega) (show k ≤ T by omega)
    have ht := F.team h1 (show t ≤ T by omega)
    by_cases hl : r.Looks k f
    · rw [(D.look hl).2.1]
      refine ⟨i1, ?_⟩
      rcases look_of F hR (by omega) (by omega) hl ((ht.same_foll hk).2 Gv.foll)
        (by rw [ht.same_abs hk Gv.foll]; exact Gv.reads.own) with h | h | ⟨Ξ', h⟩
      · rw [h]; exact i1
      · exact absurd (by rw [← atS k (by omega) (by omega)]; exact h.2.2 b l (D.lead k))
          (signal_off F h1 (show t ≤ T by omega) Gv.foll Gv.reads.own)
      · exact h.le.trans i1
    · obtain ⟨β, b0, b1, x1, x2⟩ := (D.one k f).resolve_right fun hx => hl hx.1
      rw [x1, x2]
      refine ⟨?_, i2⟩
      unfold partWay
      simp only
      nlinarith [mul_le_mul_of_nonneg_left i2 b0, mul_le_mul_of_nonneg_left i1 (sub_nonneg.2 b1)]

/-- **A right signal is held unless the rank read before was too great.**  If the closest follower `g` of the half reads in its last
signals only ranks less than `rank g + rank f`, then the signal for `f` is held until `f` is on its row. -/
theorem held_if (F : Field r α c e b b' l l' s T) (hR : AllRight r α c s T) {m m₁ t : ℕ} (E₀ : r.Epoch s m) (E : r.Epoch m m₁)
    (h1 : m₁ ≤ t) (h2 : t < T) (Gv : Gives r α c b l t f Ξ)
    (hK : ∀ g u, m ≤ u → u < t → g ≠ f → Nearest r α c b t g → LastSignal r α c u g →
      ReadsBelow r α c u g (rank w g + rank w f)) : HeldUntil r α c b l f Ξ t T := by
  have D := F.duo
  have hs := E₀.1
  have hs' := E.1
  rcases F.held_or_last hs E h1 h2 (fun t f a1 => hR t f (by omega)) Gv with h | hO
  · exact h
  have hfo := Gv.reads.own
  obtain ⟨g, u, u1, u2, hL, u3, ⟨g1, g2⟩, g3, g4, g5, g6⟩ := hO
  have hgf : g ≠ f := fun e' => by subst e'; exact lt_irrefl _ g3
  have ht := F.team (show s ≤ t by omega) h2.le
  have hu := F.team (show s ≤ u by omega) (show u ≤ T by omega)
  obtain ⟨Ξ₀, k, R, hk⟩ := hK g u u1 u2 hgf ⟨g2, g4⟩ hL
  have lo := (far_below F hR E₀ u1 u2.le h2.le hL R hk u3 ((ht.same_foll hu).2 Gv.foll)
    (by rw [ht.same_abs hu Gv.foll]; exact hfo) hgf.symm).1
  -- `g` is within `1/4` of the row that it took for its own
  have t2 := le_glide D (i := g) (show u + 1 ≤ t from u2) fun k a1 a2 => u3 k (by omega) a2
  rw [(D.look hL.2.1.1).2.1, g5] at t2
  have t3 : row Ξ₀ k - 1 / 4 ≤ rowOf w.1.col Ξ g :=
    (le_min (by linarith [(abs_le.1 R.own).1]) (by linarith [(abs_le.1 R.aim).1])).trans t2
  have far : (plc r α c t f).2 ≤ Ξ - 1 / 2 := by
    unfold rowOf row at t3
    unfold rank at lo
    linarith
  by_contra hH
  unfold HeldUntil at hH
  push Not at hH
  -- the first time at which the signal is let go
  have sp := Nat.find_spec hH
  have mn := fun k => Nat.find_min (H := hH) (m := k)
  obtain ⟨N, hN⟩ : ∃ N, N = Nat.find hH := ⟨_, rfl⟩
  rw [← hN] at sp mn
  obtain ⟨a1, a2, a3, a4⟩ := sp
  obtain ⟨j, Y, j1, j2, -, -, y2, y3, -⟩ := F.lets_go (by omega) a1 a2 Gv a3 a4
  have atS : ∀ k, t ≤ k → k < N → plc r α c k l = signalFor w.1.col (plc r α c t) b Ξ f := fun k k1 k2 => by
    by_contra hne
    exact mn k k2 ⟨k1, by omega, hne, fun v v1 v2 => a4 v v1 (by omega)⟩
  linarith [(falls F hR (show s ≤ t by omega) a2 Gv atS j j1 j2.le).1]

/-- **By the ranks alone**: if `rank g + rank f` is more than the number of colours, `g` the closest follower of the half, then a
right signal for `f` is held. -/
theorem held_of_ranks (F : Field r α c e b b' l l' s T) (hR : AllRight r α c s T) {m m₁ t : ℕ} (E₀ : r.Epoch s m)
    (E : r.Epoch m m₁) (h1 : m₁ ≤ t) (h2 : t < T) (Gv : Gives r α c b l t f Ξ)
    (hK : ∀ g, g ≠ f → Nearest r α c b t g → (palette w.1.col).card < rank w g + rank w f) : HeldUntil r α c b l f Ξ t T :=
  held_if F hR E₀ E h1 h2 Gv fun g _ u1 u2 hg hN hL =>
    (below_card F (E₀.1.trans u1) (u2.trans h2).le hL).mono (hK g hg hN)

end runs

/-! ## One *Look* again: how many followers stand on the level that is read -/

section level

variable {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {ρ Ξ : ℝ} {z : ℝ × ℝ}

/-- **The level of the height `v` for the robot `j`**: the `Ξ` under which `v` is the row of its colour. -/
def lv (col : Fin n → Fin m) (j : Fin n) (v : ℝ) : ℝ := v + (rk (palette col) (col j) + 1 / 2)

/-- **`j` can call the leader of the other half**: it has the colour of this leader, and no follower of this colour is closer to it. -/
def Caller (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (j : Fin n) : Prop :=
  ∃ b p, Leads x b p ∧ ¬ Own b (x j).1 ∧ col j = col p ∧
    ∀ j', Foll n (x j').1 → col j' = col j → |(x j).1 - b| ≤ |(x j').1 - b|

/-- `j` calls the leader of its own half, in a view without the robot `i`. -/
def Below (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i j : Fin n) (b : ℝ) : Prop :=
  Own b (x j).1 ∧ (∃ p, Leads x b p ∧ col j = col p) ∧
    ∀ j', Foll n (x j').1 → j' ≠ i → col j' = col j → |(x j).1 - b| ≤ |(x j').1 - b|

/-- **What a last signal of `i` says about the level `Ξ`**, read with the rank `k`: `LastReads`; at least two other followers that
call no leader of the other half are on or above their rows; and if `k` is the own rank and `j` calls no leader of the other half,
then `j` is not above its row, and `i` gets no target above its row. -/
structure LevelReads (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (z : ℝ × ℝ) (Ξ : ℝ) (k : ℕ) : Prop where
  reads : LastReads col x i z Ξ k
  two : ∃ j j', j ≠ j' ∧ (j ≠ i ∧ Foll n (x j).1 ∧ ¬ Caller col x j ∧ Ξ ≤ lv col j (x j).2) ∧
    (j' ≠ i ∧ Foll n (x j').1 ∧ ¬ Caller col x j' ∧ Ξ ≤ lv col j' (x j').2)
  top : k = rk (palette col) (col i) → ∀ j, Foll n (x j).1 → ¬ Caller col x j → lv col j (x j).2 ≤ Ξ
  aim : k = rk (palette col) (col i) → ¬ Caller col x i → lv col i z.2 ≤ Ξ

theorem Caller.at (h : Team x col e) (h' : Team x' col e) {j : Fin n} (hj : Foll n (x j).1) (hC : Caller col x j) :
    Caller col x' j := by
  obtain ⟨b, p, h1, h2, h3, h4⟩ := hC
  refine ⟨b, p, (h.same_lead h').2 h1, by rwa [h.same_abs h' hj], h3, fun j' f1 f2 => ?_⟩
  have f1' := (h.same_foll h').1 f1
  rw [h.same_abs h' hj, h.same_abs h' f1']
  exact h4 j' f1' f2

/-- A follower is between the two bases. -/
theorem between (h : Team x col e) (hn : ¬ Odd n) {j : Fin n} (hj : Foll n (x j).1) :
    -half n < (x j).1 ∧ (x j).1 < half n := by
  have h1 := h.foll_iff.1 hj
  rw [h.abs_foll hj]
  rw [base_even hn] at h1
  push Not at h1
  obtain ⟨h1, h2⟩ := h1
  have a1 : (0 : ℝ) ≤ ((e j : ℕ) : ℝ) := Nat.cast_nonneg _
  have a2 : ((e j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (e j).isLt
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  constructor
  · exact lt_of_le_of_ne (by linarith) (Ne.symm h2)
  · exact lt_of_le_of_ne (by rw [hh]; linarith) h1

/-- Two followers at the same distance from a base are the same. -/
theorem same_far (h : Team x col e) (hn : ¬ Odd n) {b : ℝ} (hb : Base n b) {j j' : Fin n} (hj : Foll n (x j).1)
    (hj' : Foll n (x j').1) (he : |(x j).1 - b| = |(x j').1 - b|) : j = j' := by
  obtain ⟨a1, a2⟩ := between h hn hj
  obtain ⟨c1, c2⟩ := between h hn hj'
  refine h.foll_inj hj hj' ?_
  rcases (base_even hn).1 hb with rfl | rfl
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at he; linarith
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at he; linarith

/-- The followers of a half are closer to its base than those of the other half. -/
theorem own_closer (h : Team x col e) (hn : ¬ Odd n) {b : ℝ} (hb : Base n b) {j j' : Fin n} (hj : Foll n (x j).1)
    (hj' : Foll n (x j').1) (ho : Own b (x j).1) (ho' : ¬ Own b (x j').1) : |(x j).1 - b| < |(x j').1 - b| := by
  obtain ⟨a1, a2⟩ := between h hn hj
  obtain ⟨c1, c2⟩ := between h hn hj'
  have hh : 0 < half n := by linarith
  unfold Own at ho ho'
  rcases (base_even hn).1 hb with rfl | rfl
  · have b1 : 0 ≤ (x j).1 := by by_contra hc; nlinarith
    have b2 : (x j').1 < 0 := by by_contra hc; exact ho' (mul_nonneg (not_lt.1 hc) hh.le)
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  · have b1 : (x j).1 ≤ 0 := by by_contra hc; nlinarith
    have b2 : 0 < (x j').1 := by by_contra hc; exact ho' (by nlinarith)
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith

/-- Of three or more robots, of which at most one is bad, two are not bad. -/
theorem two_left {S : Finset (Fin n)} (h3 : 3 ≤ S.card) {P : Fin n → Prop} (h : ∀ j ∈ S, ∀ j' ∈ S, P j → P j' → j = j') :
    ∃ j ∈ S, ∃ j' ∈ S, j ≠ j' ∧ ¬ P j ∧ ¬ P j' := by
  by_cases hP : ∃ a ∈ S, P a
  · obtain ⟨a, ha, hPa⟩ := hP
    have : 1 < (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨j, hj, j', hj', hne⟩ := Finset.one_lt_card.1 this
    obtain ⟨j1, j2⟩ := Finset.mem_erase.1 hj
    obtain ⟨k1, k2⟩ := Finset.mem_erase.1 hj'
    exact ⟨j, j2, j', k2, hne, fun hc => j1 (h j j2 a ha hc hPa), fun hc => k1 (h j' k2 a ha hc hPa)⟩
  · push Not at hP
    obtain ⟨j, hj, j', hj', hne⟩ := Finset.one_lt_card.1 (show 1 < S.card by omega)
    exact ⟨j, hj, j', hj', hne, hP j hj, hP j' hj'⟩

/-- **Two followers on or above the level**, if everyone below it calls the leader of its own half. -/
theorem two_high (h : Team x col e) (hn : ¬ Odd n) (h8 : 8 ≤ n) (hi : Foll n (x i).1) {L : Fin n → Prop}
    (hL : ∀ j, Foll n (x j).1 → j ≠ i → L j → ∃ b, Base n b ∧ Below col x i j b) :
    ∃ j j', j ≠ j' ∧ (j ≠ i ∧ Foll n (x j).1 ∧ ¬ Caller col x j ∧ ¬ L j) ∧
      (j' ≠ i ∧ Foll n (x j').1 ∧ ¬ Caller col x j' ∧ ¬ L j') := by
  -- one low robot in a half at most, and then no caller in the other half
  have low1 : ∀ {b}, Base n b → ∀ {j j'}, Foll n (x j).1 → Foll n (x j').1 → j ≠ i → j' ≠ i → Below col x i j b →
      Below col x i j' b → j = j' := by
    intro b hb j j' hj hj' hji hji' ⟨_, ⟨p, p1, p2⟩, p3⟩ ⟨_, ⟨q, q1, q2⟩, q3⟩
    obtain rfl := h.lead_one p1 q1
    exact same_far h hn hb hj hj' (le_antisymm (p3 j' hj' hji' (q2.trans p2.symm)) (q3 j hj hji (p2.trans q2.symm)))
  have nocall : ∀ {b}, Base n b → ∀ {j j'}, Foll n (x j).1 → Foll n (x j').1 → Below col x i j b → ¬ Own b (x j').1 →
      ¬ Caller col x j' := by
    intro b hb j j' hj hj' ⟨p0, ⟨p, p1, p2⟩, _⟩ ho ⟨b₁, q, q1, q0, q2, q3⟩
    obtain rfl := not_own_one hb q1.1 ho q0
    obtain rfl := h.lead_one p1 q1
    exact absurd (q3 j hj (p2.trans q2.symm)) (not_le.2 (own_closer h hn hb hj hj' p0 ho))
  have call1 : ∀ {b}, Base n b → ∀ {j j'}, Foll n (x j).1 → Foll n (x j').1 → ¬ Own b (x j).1 → ¬ Own b (x j').1 →
      Caller col x j → Caller col x j' → j = j' := by
    intro b hb j j' hj hj' ho ho' ⟨b₁, q, q1, q0, q2, q3⟩ ⟨b₂, p, p1, p0, p2, p3⟩
    obtain rfl := not_own_one hb q1.1 ho q0
    obtain rfl := not_own_one hb p1.1 ho' p0
    obtain rfl := h.lead_one p1 q1
    exact same_far h hn hb hj hj' (le_antisymm (q3 j' hj' (p2.trans q2.symm)) (p3 j hj (q2.trans p2.symm)))
  -- the bases: `i` is not in the half of `β`
  obtain ⟨β, β', hβ, hβ', hi', hβi, hall⟩ : ∃ β β', Base n β ∧ Base n β' ∧ ¬ Own β (x i).1 ∧ Own β' (x i).1 ∧
      ∀ j, Foll n (x j).1 → (Own β (x j).1 → ¬ Own β' (x j).1) ∧ (Own β' (x j).1 → ¬ Own β (x j).1) := by
    have hne : half n ≠ -half n := by
      obtain ⟨a1, a2⟩ := between h hn hi
      intro hc; linarith
    have b1 : Base n (half n) := (base_even hn).2 (.inl rfl)
    have b2 : Base n (-half n) := (base_even hn).2 (.inr rfl)
    have ex : ∀ j, Foll n (x j).1 → ¬ (Own (half n) (x j).1 ∧ Own (-half n) (x j).1) := fun j hj hc =>
      hne (own_unique b1 b2 (h.onCol hj) hc.1 hc.2)
    by_cases hc : Own (half n) (x i).1
    · exact ⟨-half n, half n, b2, b1, fun h => ex i hi ⟨hc, h⟩, hc, fun j hj =>
        ⟨fun h1 h2 => ex j hj ⟨h2, h1⟩, fun h1 h2 => ex j hj ⟨h1, h2⟩⟩⟩
    · exact ⟨half n, -half n, b1, b2, hc, by_contra fun hc' => hne (not_own_one b1 b2 hc hc'), fun j hj =>
        ⟨fun h1 h2 => ex j hj ⟨h1, h2⟩, fun h1 h2 => ex j hj ⟨h2, h1⟩⟩⟩
  have c3 := SevenLateSignals.half_three h hn h8 hβ
  have c3' := SevenLateSignals.half_three h hn h8 hβ'
  have where_low : ∀ {b}, Base n b → ∀ {j}, Foll n (x j).1 → j ≠ i → Own b (x j).1 → L j → Below col x i j b := by
    intro b hb j hj hji ho hl
    obtain ⟨b₁, hb₁, hB⟩ := hL j hj hji hl
    obtain rfl := own_unique hb hb₁ (h.onCol hj) ho hB.1
    exact hB
  have hiS : ∀ {j}, Own β (x j).1 → j ≠ i := fun ho he => hi' (he ▸ ho)
  by_cases hB : ∃ j, Foll n (x j).1 ∧ j ≠ i ∧ Below col x i j β
  · obtain ⟨a, a1, -, a3⟩ := hB
    by_cases hB' : ∃ j, Foll n (x j).1 ∧ j ≠ i ∧ Below col x i j β'
    · -- low robots in both halves: there are no callers
      obtain ⟨a', a1', -, a3'⟩ := hB'
      obtain ⟨j, hj, j', hj', hne, p1, p2⟩ := two_left c3 (P := L) fun j hj j' hj' l1 l2 => by
        obtain ⟨f1, f2⟩ := mem_half.1 hj
        obtain ⟨g1, g2⟩ := mem_half.1 hj'
        exact low1 hβ f1 g1 (hiS f2) (hiS g2) (where_low hβ f1 (hiS f2) f2 l1) (where_low hβ g1 (hiS g2) g2 l2)
      obtain ⟨f1, f2⟩ := mem_half.1 hj
      obtain ⟨g1, g2⟩ := mem_half.1 hj'
      exact ⟨j, j', hne, ⟨hiS f2, f1, nocall hβ' a1' f1 a3' ((hall j f1).1 f2), p1⟩,
        ⟨hiS g2, g1, nocall hβ' a1' g1 a3' ((hall j' g1).1 g2), p2⟩⟩
    · -- a low robot only in the half of `β`: the half of `i` has neither callers nor low robots
      push Not at hB'
      obtain ⟨j, hj, j', hj', hne, p1, p2⟩ := two_left c3' (P := fun j => j = i) fun j _ j' _ l1 l2 => l1.trans l2.symm
      obtain ⟨f1, f2⟩ := mem_half.1 hj
      obtain ⟨g1, g2⟩ := mem_half.1 hj'
      exact ⟨j, j', hne, ⟨p1, f1, nocall hβ a1 f1 a3 ((hall j f1).2 f2), fun hl => hB' j f1 p1 (where_low hβ' f1 p1 f2 hl)⟩,
        ⟨p2, g1, nocall hβ a1 g1 a3 ((hall j' g1).2 g2), fun hl => hB' j' g1 p2 (where_low hβ' g1 p2 g2 hl)⟩⟩
  · push Not at hB
    obtain ⟨j, hj, j', hj', hne, p1, p2⟩ := two_left c3 (P := Caller col x) fun j hj j' hj' l1 l2 => by
      obtain ⟨f1, f2⟩ := mem_half.1 hj
      obtain ⟨g1, g2⟩ := mem_half.1 hj'
      exact call1 hβ' f1 g1 ((hall j f1).1 f2) ((hall j' g1).1 g2) l1 l2
    obtain ⟨f1, f2⟩ := mem_half.1 hj
    obtain ⟨g1, g2⟩ := mem_half.1 hj'
    exact ⟨j, j', hne, ⟨hiS f2, f1, p1, fun hl => hB j f1 (hiS f2) (where_low hβ f1 (hiS f2) f2 hl)⟩,
      ⟨hiS g2, g1, p2, fun hl => hB j' g1 (hiS g2) (where_low hβ g1 (hiS g2) g2 hl)⟩⟩

/-- **Every last signal is read as `LevelReads` says**, even `n ≥ 8`, for some level and some rank of a colour. -/
theorem level_reads (h : Team x col e) (hn : ¬ Odd n) (h8 : 8 ≤ n) (hld : ∀ b, Base n b → ∃ p, Leads x b p)
    (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) (hz : z ≠ x i) (hon : ∀ β p, Leads x β p → (x p).1 = β) :
    ∃ Ξ k, LevelReads col x i z Ξ k ∧ k ≤ (palette col).card := by
  obtain ⟨Q, k, Ξ, β, t, hQ, hk, hR, hLg, hRep, stay, b0, b1, ez⟩ := own_look h hn hW hH hi hT hz hon
  have hu : ∀ b, Base n b → ¬ Wide (x i).1 b := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  obtain ⟨v, hv⟩ : ∃ v, v = (x i).2 := ⟨_, rfl⟩
  have mem : ∀ {g}, g ≠ i → (((x g).1, (x g).2 - v), col g) ∈ insert ((((x i).1, 0) : ℝ × ℝ), k) Q := fun {g} hg => by
    rw [hv]; exact Finset.mem_insert_of_mem (hQ.mem hg)
  have self : ((((x i).1, 0) : ℝ × ℝ), k) ∈ insert ((((x i).1, 0) : ℝ × ℝ), k) Q := Finset.mem_insert_self _ _
  have offg : ∀ g, off (palette col) Ξ (((x g).1, (x g).2 - v), col g) = lv col g (x g).2 - (Ξ + v) := fun g => by
    unfold off row lv; simp only; ring
  have offi : off (palette col) Ξ ((((x i).1, 0) : ℝ × ℝ), k) = -row Ξ (rk (palette col) k) := by unfold off; simp only; ring
  -- who is off its row calls a leader of its colour
  have call : ∀ g, Foll n (x g).1 → g ≠ i → lv col g (x g).2 - (Ξ + v) ≠ 0 → ∃ b, Base n b ∧ (∃ p, Leads x b p ∧ col g = col p) ∧
      Closest n (insert ((((x i).1, 0) : ℝ × ℝ), k) Q) (((x g).1, (x g).2 - v), col g) b ∧
      ((lv col g (x g).2 - (Ξ + v) < 0 ∧ Own b (x g).1) ∨ (0 < lv col g (x g).2 - (Ξ + v) ∧ ¬ Own b (x g).1)) := by
    intro g hg hgi hne
    obtain ⟨b, hC⟩ := (hR.1.1.2.1 _ (mem hgi) hg).2 (by rw [offg]; exact hne)
    obtain ⟨p, hp⟩ := hld b hC.1
    have hpi : p ≠ i := fun e' => hu b hp.1 (e' ▸ hp.2)
    refine ⟨b, hC.1, ⟨p, hp, (hLg _ (mem hgi) hg b hC _ (mem hpi) (h.lead_near hp)).symm⟩, hC.2.1, ?_⟩
    have := hC.2.2
    rwa [offg] at this
  have ho := (hR.1.1.2.1 _ self hi).1
  rw [offi, abs_neg] at ho
  have near : ∀ g, Foll n (x g).1 → g ≠ i → |lv col g (x g).2 - (Ξ + v)| ≤ 1 / 4 := fun g hg hgi => by
    have := (hR.1.1.2.1 _ (mem hgi) hg).1
    rwa [offg] at this
  -- the own colour
  have calls_i : rk (palette col) k = rk (palette col) (col i) → k = col i := fun h =>
    by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact absurd h (rk_lt (mem_palette col i) h').ne
      · exact absurd h (rk_lt hk h').ne'
  have notup : rk (palette col) k = rk (palette col) (col i) → ¬ Caller col x i → row Ξ (rk (palette col) k) ≥ 0 := by
    intro hke hC
    have hke := calls_i hke
    by_contra hlt
    obtain ⟨b, hB⟩ := (hR.1.1.2.1 _ self hi).2 (by rw [offi]; intro h0; linarith)
    obtain ⟨p, hp⟩ := hld b hB.1
    have hpi : p ≠ i := fun e' => hu b hp.1 (e' ▸ hp.2)
    have hcp := hLg _ self hi b hB _ (mem hpi) (h.lead_near hp)
    have hno : ¬ Own b (x i).1 := by
      rcases hB.2.2 with h1 | h1
      · rw [offi] at h1; exfalso; linarith [h1.1]
      · exact h1.2
    refine hC ⟨b, p, hp, hno, (hke.symm.trans hcp.symm), fun j' f1 f2 => ?_⟩
    by_cases hj : j' = i
    · rw [hj]
    · exact hB.2.1 _ (mem hj) f1 (f2.trans hke.symm)
  have base : ∀ θ : ℝ, -(1 / 4) ≤ θ → θ ≤ 1 / 4 → t.2 = row Ξ (rk (palette col) k) + θ → (θ < 0 → ∀ β p, Leads x β p →
      (x p).2 = Ξ + v ∨ ∃ j : ℕ, 1 ≤ j ∧ (x p).2 = row (Ξ + v) j) → LastReads col x i z (Ξ + v) (rk (palette col) k) := by
    intro θ t1 t2 ht hset
    have b1' := sub_nonneg.2 b1
    have up : ∀ j : ℕ, row (Ξ + v) j = row Ξ j + v := fun j => by unfold row; ring
    have ho := abs_le.1 ho
    refine ⟨rk_pos hk, fun g hg hgi => ?_, ?_, ?_, fun h1 h2 => hset ?_⟩
    · have := near g hg hgi
      unfold lv at this
      unfold rowOf row
      convert this using 2; ring
    · rw [up, ← hv, abs_le]; constructor <;> linarith [ho.1, ho.2]
    · rw [up, ez, ht, ← hv, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left t1 b0, mul_le_mul_of_nonneg_left t2 b0,
        mul_nonneg b1' (sub_nonneg.2 ho.1), mul_nonneg b1' (sub_nonneg.2 ho.2)]
    · rw [up] at h1 h2
      rw [ez, ht] at h1
      by_contra hcon
      nlinarith [mul_nonneg b0 (not_lt.1 hcon), mul_nonneg b1' (show 0 ≤ -row Ξ (rk (palette col) k) by linarith)]
  -- the answer of `i`
  have ans : LastReads col x i z (Ξ + v) (rk (palette col) k) ∧
      (rk (palette col) k = rk (palette col) (col i) → ¬ Caller col x i → t.2 ≤ row Ξ (rk (palette col) k)) := by
    have hRep := id hRep
    unfold Reply at hRep
    rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨⟨⟨b, hN⟩, -⟩, ⟨hSt, ⟨-, ht⟩ | ⟨hno, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
    · exact absurd ht stay
    · refine ⟨base (-(1 / 4)) le_rfl (by norm_num) (by rw [ht]; ring) fun _ β' p hp => ?_, fun _ _ => by rw [ht]; simp only; linarith⟩
      have hpi : p ≠ i := fun e' => hu β' hp.1 (e' ▸ hp.2)
      rcases (hSt.1 β' hp.1 _ (mem hpi) (h.lead_near hp)).2 with h1 | ⟨j, j1, -, h1⟩
      · exact .inl (by simp only at h1; linarith)
      · refine .inr ⟨j, j1, ?_⟩
        simp only at h1
        unfold row at h1 ⊢
        linarith
    · refine ⟨base (1 / 4) (by norm_num) le_rfl (by rw [ht]) fun h => absurd h (by norm_num), fun hke hC => ?_⟩
      have hke := calls_i hke
      exfalso
      obtain ⟨l₀, hl₀, l1, l2, -⟩ := hN.2.2
      have hnO : ¬ Own b (x i).1 := fun hO => hno ⟨b, hN, hO⟩
      obtain ⟨p, hp⟩ := hld b hN.1
      have hp' : col p = k := by
        rcases Finset.mem_insert.1 hl₀ with rfl | hq
        · simp only at l1
          exact absurd (l1 ▸ hi) (fun hf => hf b hN.1 (by unfold Near; simp))
        · obtain ⟨p', -, rfl⟩ := (hQ _).1 hq
          simp only at l2
          have hw : Leads x b p' := ⟨hN.1, wide_of_near (by unfold Near; rw [show (x p').1 = b from l1]; simp)⟩
          rw [h.lead_one hp hw]; exact l2
      refine hC ⟨b, p, hp, hnO, hke.symm.trans hp'.symm, fun j' f1 f2 => ?_⟩
      by_cases hj : j' = i
      · rw [hj]
      · exact hN.2.1 _ (mem hj) f1 (f2.trans hke.symm)
    · exact absurd ht stay
    · exact ⟨base 0 (by norm_num) (by norm_num) (by rw [ht, add_zero]) fun h => absurd h (lt_irrefl _), fun _ _ => by rw [ht]⟩
  refine ⟨Ξ + v, rk (palette col) k, ⟨ans.1, ?_, fun hke j hj hC => ?_, fun hke hC => ?_⟩, rk_le _ _⟩
  · obtain ⟨j, j', hne, ⟨p1, p2, p3, p4⟩, q1, q2, q3, q4⟩ := two_high h hn h8 hi (L := fun j => lv col j (x j).2 < Ξ + v)
      fun j hj hji hl => by
        obtain ⟨b, hb, hp, hc, h1 | h1⟩ := call j hj hji (by intro h0; linarith)
        · exact ⟨b, hb, h1.2, hp, fun j' f1 f2 f3 => hc _ (mem f2) f1 f3⟩
        · exfalso; linarith [h1.1]
    exact ⟨j, j', hne, ⟨p1, p2, p3, not_lt.1 p4⟩, q1, q2, q3, not_lt.1 q4⟩
  · by_cases hji : j = i
    · subst hji
      have := notup hke hC
      unfold lv; rw [← hke]; unfold row at this; linarith
    · by_contra hlt
      obtain ⟨b, hb, ⟨p, p1, p2⟩, hc, h1 | h1⟩ := call j hj hji (by intro h0; linarith)
      · linarith [h1.1]
      · refine hC ⟨b, p, p1, h1.2, p2, fun j' f1 f2 => ?_⟩
        by_cases hj' : j' = i
        · rw [hj'] at f2 ⊢
          exact hc _ self hi ((calls_i hke).trans f2)
        · exact hc _ (mem hj') f1 f2
  · have a1 := notup hke hC
    have a2 := ans.2 hke hC
    have a3 : z.2 ≤ v + row Ξ (rk (palette col) k) := by
      rw [ez, ← hv]
      nlinarith [mul_le_mul_of_nonneg_left a2 b0, mul_nonneg (sub_nonneg.2 b1) a1]
    unfold lv; rw [← hke]; unfold row at a3; linarith

end level

/-! ## Last signals do not raise the level -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' Ξ Λ : ℝ} {l l' f g : Fin w.1.n} {s T : ℕ}

/-- The level of the higher one of place and target of `j` at the time `t`. -/
def high (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (j : Fin w.1.n) : ℝ :=
  lv w.1.col j (max (plc r α c t j).2 (tgt r α c t j).2)

/-- **Of two followers that call no leader of the other half, one is at `Λ` or below**, with place and target. -/
def Under (r : SepERun (axesAt δ) program w.1 w.junk) (α c Λ : ℝ) (t : ℕ) : Prop :=
  ∀ j j', j ≠ j' → Foll w.1.n (plc r α c t j).1 → Foll w.1.n (plc r α c t j').1 → ¬ Caller w.1.col (plc r α c t) j →
    ¬ Caller w.1.col (plc r α c t) j' → high r α c t j ≤ Λ ∨ high r α c t j' ≤ Λ

theorem lv_mono {n m : ℕ} {col : Fin n → Fin m} {j : Fin n} {v v' : ℝ} : lv col j v ≤ lv col j v' ↔ v ≤ v' := by
  unfold lv; constructor <;> intro h <;> linarith

theorem high_le {t : ℕ} {j : Fin w.1.n} : high r α c t j ≤ Λ ↔
    lv w.1.col j (plc r α c t j).2 ≤ Λ ∧ lv w.1.col j (tgt r α c t j).2 ≤ Λ := by
  unfold high lv
  constructor
  · intro h
    constructor
    · linarith [le_max_left (plc r α c t j).2 (tgt r α c t j).2]
    · linarith [le_max_right (plc r α c t j).2 (tgt r α c t j).2]
  · intro ⟨h1, h2⟩
    have : max (plc r α c t j).2 (tgt r α c t j).2 ≤ Λ - (rk (palette w.1.col) (w.1.col j) + 1 / 2) :=
      max_le (by linarith) (by linarith)
    linarith

/-- A last signal in a run, with the level. -/
theorem levels_at (F : Field r α c e b b' l l' s T) {u : ℕ} (h1 : s ≤ u) (h2 : u ≤ T) (hL : LastSignal r α c u g) :
    ∃ Ξ k, LevelReads w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ k ∧ k ≤ (palette w.1.col).card := by
  obtain ⟨-, -, hT⟩ := F.duo.look hL.2.1.1
  obtain ⟨q1, q2⟩ := F.quiet u h1 h2
  refine level_reads (F.team h1 h2) F.duo.even F.n8 (fun β hβ => ?_) q1 q2 hL.1 hT hL.2.1.2 hL.2.2
  have hb := (F.duo.lead u).1
  have hb' := (F.duo.lead' u).1
  have hne := F.duo.ne
  rw [base_even F.duo.even] at hb hb' hβ
  by_cases h : β = b
  · exact ⟨l, h ▸ F.duo.lead u⟩
  · have : β = b' := by
      rcases hb with hb | hb <;> rcases hb' with hb' | hb' <;> rcases hβ with hβ | hβ <;>
        first | exact absurd (hb.trans hb'.symm) hne | exact absurd (hβ.trans hb.symm) h | exact hβ.trans hb'.symm
    exact ⟨l', this ▸ F.duo.lead' u⟩

/-- **A *Look* of a follower**, no hypothesis on signals: it gets a target at its place or below, or it obeys a last signal. -/
theorem look_low (F : Field r α c e b b' l l' s T) {k : ℕ} (h1 : s ≤ k) (h2 : k < T) (hl : r.Looks k f)
    (hf : Foll w.1.n (plc r α c k f).1) : (tgt r α c (k + 1) f).2 ≤ (plc r α c k f).2 ∨ LastSignal r α c k f := by
  by_cases hM : tgt r α c (k + 1) f = plc r α c k f
  · exact .inl (by rw [hM])
  by_cases hoff : ∃ β p, Leads (plc r α c k) β p ∧ (plc r α c k p).1 ≠ β
  · have := F.n8
    obtain ⟨q1, q2⟩ := F.quiet k h1 h2.le
    obtain ⟨-, -, -, -, -, -, z2⟩ := SevenLateSignals.gate_both (F.team h1 h2.le) (by omega) F.duo.even q1 q2 hf
      (F.duo.look hl).2.2 hM hoff
    exact .inl z2
  · push Not at hoff
    exact .inr ⟨hf, ⟨hl, hM⟩, hoff⟩

/-- Without a *Look* place and target do not get higher. -/
theorem high_way (D : Duo r α c e b b' l l') {t : ℕ} {j : Fin w.1.n} (hl : ¬ r.Looks t j) :
    high r α c (t + 1) j ≤ high r α c t j := by
  obtain ⟨β, b0, b1, x1, x2⟩ := (D.one t j).resolve_right fun hx => hl hx.1
  obtain ⟨h1, h2⟩ := high_le.1 (le_refl (high r α c t j))
  refine high_le.2 ⟨?_, by rw [x2]; exact h2⟩
  rw [x1]
  unfold partWay lv at *
  simp only
  nlinarith [mul_le_mul_of_nonneg_left h2 b0, mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 b1)]

/-- **A last signal is read at a level of `Λ` or less**, if `Under` holds. -/
theorem Under.level {t : ℕ} (U : Under r α c Λ t) {k : ℕ} {z : ℝ × ℝ} (R : LevelReads w.1.col (plc r α c t) g z Ξ k) : Ξ ≤ Λ := by
  obtain ⟨j, j', hne, ⟨-, p2, p3, p4⟩, -, q2, q3, q4⟩ := R.two
  rcases U j j' hne p2 q2 p3 q3 with h | h
  · exact p4.trans (high_le.1 h).1
  · exact q4.trans (high_le.1 h).1

/-- **`Under` is kept by every event**, from one epoch after the start on. -/
theorem Under.keep (F : Field r α c e b b' l l' s T) {m t : ℕ} (E : r.Epoch s m) (h1 : m ≤ t) (h2 : t < T)
    (U : Under r α c Λ t) : Under r α c Λ (t + 1) := by
  have D := F.duo
  have hs := E.1
  have ht := F.team (show s ≤ t by omega) h2.le
  have ht' := F.team (show s ≤ t + 1 by omega) h2
  -- the case in which `j` looks
  have key : ∀ j j', j ≠ j' → Foll w.1.n (plc r α c t j).1 → Foll w.1.n (plc r α c t j').1 → ¬ Caller w.1.col (plc r α c t) j →
      ¬ Caller w.1.col (plc r α c t) j' → r.Looks t j → high r α c (t + 1) j ≤ Λ ∨ high r α c (t + 1) j' ≤ Λ := by
    intro j j' hne f1 f2 c1 c2 hl
    have hl' : ¬ r.Looks t j' := fun h => hne (looks_same hl h)
    have way := high_way D hl'
    have hp := (D.look hl).2.1
    rcases U j j' hne f1 f2 c1 c2 with h | h
    swap
    · exact .inr (way.trans h)
    obtain ⟨p1, -⟩ := high_le.1 h
    rcases look_low F (by omega) h2 hl f1 with hlow | hL
    · exact .inl (high_le.2 ⟨by rw [hp]; exact p1, (lv_mono.2 hlow).trans p1⟩)
    obtain ⟨Ξ, k, R, -⟩ := levels_at F (by omega) h2.le hL
    have hΞ := U.level R
    have aim := (abs_le.1 R.reads.aim).2
    have own := (abs_le.1 R.reads.own).1
    rcases Nat.lt_trichotomy k (rk (palette w.1.col) (w.1.col j)) with hk | hk | hk
    · -- the rank read is too small: `j` is far above the level, and `j'` is near it
      right
      have hk : (k : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast hk
      have n1 := (abs_le.1 (R.reads.near j' f2 hne.symm)).2
      have n2 := F.up E h1 h2.le f2
      refine way.trans (high_le.2 ?_)
      unfold rowOf row at n1
      unfold row at own
      unfold lv at *
      constructor <;> linarith
    · left
      exact high_le.2 ⟨by rw [hp]; exact p1, (R.aim hk c1).trans hΞ⟩
    · left
      have hk : (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 ≤ k := by exact_mod_cast hk
      refine high_le.2 ⟨by rw [hp]; exact p1, ?_⟩
      unfold row at aim
      unfold lv
      linarith
  intro j j' hne f1 f2 c1 c2
  have f1' := (ht.same_foll ht').1 f1
  have f2' := (ht.same_foll ht').1 f2
  have c1' : ¬ Caller w.1.col (plc r α c t) j := fun hc => c1 (hc.at ht ht' f1')
  have c2' : ¬ Caller w.1.col (plc r α c t) j' := fun hc => c2 (hc.at ht ht' f2')
  by_cases hl : r.Looks t j
  · exact key j j' hne f1' f2' c1' c2' hl
  by_cases hl' : r.Looks t j'
  · exact (key j' j hne.symm f2' f1' c2' c1' hl').symm
  rcases U j j' hne f1' f2' c1' c2' with h | h
  · exact .inl ((high_way D hl).trans h)
  · exact .inr ((high_way D hl').trans h)

/-- **A pending rise of more than `1/4`** of a follower that calls no leader of the other half comes from a last signal that was read
with a foreign rank, and since then the follower only rose. -/
theorem rise_from (F : Field r α c e b b' l l' s T) {m t : ℕ} (E : r.Epoch s m) (h1 : m ≤ t) (h2 : t ≤ T) {j : Fin w.1.n}
    (hj : Foll w.1.n (plc r α c t j).1) (hC : ¬ Caller w.1.col (plc r α c t) j)
    (hr : (plc r α c t j).2 + 1 / 4 < (tgt r α c t j).2) :
    ∃ v Ξ k, s ≤ v ∧ v < t ∧ r.Looks v j ∧ LevelReads w.1.col (plc r α c v) j (tgt r α c (v + 1) j) Ξ k ∧
      k ≠ rk (palette w.1.col) (w.1.col j) ∧ ∀ q, v ≤ q → q ≤ t →
        (tgt r α c t j).2 - 1 / 2 ≤ (plc r α c q j).2 ∧ (plc r α c q j).2 ≤ (plc r α c t j).2 := by
  have D := F.duo
  have hs := E.1
  have ht := F.team (show s ≤ t by omega) h2
  obtain ⟨v₀, o1, o2, o3⟩ := Sys.look_in E j
  obtain ⟨v, a1, a2, a3, a4⟩ := SevenLateSignals.last_look (k := t) ⟨v₀, o1, by omega, o3⟩
  have hv := F.team (show s ≤ v by omega) (show v ≤ T by omega)
  have hjv := (ht.same_foll hv).2 hj
  obtain ⟨-, hp, hT⟩ := D.look a3
  obtain ⟨tl, β, b0, b1, hβ⟩ := glide D (i := j) (show v + 1 ≤ t from a2) fun k d1 d2 => a4 k (by omega) d2
  rw [tl] at hr ⊢
  rw [hp] at hβ
  have up : (plc r α c v j).2 < (tgt r α c (v + 1) j).2 := by
    by_contra hc
    nlinarith [mul_nonneg b0 (sub_nonneg.2 (not_lt.1 hc)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 (not_lt.1 hc))]
  obtain ⟨q1, q2⟩ := F.quiet v a1 (by omega)
  have hhalf := rise_half hv q1 q2 hjv hT
  rcases look_low F a1 (by omega) a3 hjv with h | hL
  · exact absurd h (not_le.2 up)
  obtain ⟨Ξ, k, R, -⟩ := levels_at F a1 (by omega) hL
  have low : (plc r α c v j).2 ≤ (plc r α c t j).2 := by rw [hβ]; nlinarith [mul_nonneg b0 (sub_nonneg.2 up.le)]
  refine ⟨v, Ξ, k, a1, a2, a3, R, fun hk => ?_, fun q d1 d2 => ?_⟩
  · have e1 := R.aim hk fun hc => hC (hc.at hv ht hjv)
    have e2 := (abs_le.1 R.reads.own).1
    rw [hk] at e2
    unfold lv at e1
    unfold row at e2
    linarith
  · rcases d1.eq_or_lt with rfl | d1
    · exact ⟨by linarith, low⟩
    have g1 := le_glide D (i := j) (show v + 1 ≤ q from d1) fun k d3 d4 => a4 k (by omega) (by omega)
    rw [hp, min_eq_left up.le] at g1
    refine ⟨by linarith, ?_⟩
    obtain ⟨tq, -⟩ := glide D (i := j) (show v + 1 ≤ q from d1) fun k d3 d4 => a4 k (by omega) (by omega)
    obtain ⟨-, γ, c0, c1, hγ⟩ := glide D (i := j) d2 fun k d3 d4 => a4 k (by omega) d4
    rw [tq] at hγ
    have top := glide_le D (i := j) (show v + 1 ≤ q from d1) fun k d3 d4 => a4 k (by omega) (by omega)
    rw [hp, max_eq_right up.le] at top
    nlinarith [mul_nonneg c0 (sub_nonneg.2 top)]

/-- **After a reading with the own rank** under `Ξ`, `Under` holds with `Ξ + 1/4`. -/
theorem under_start (F : Field r α c e b b' l l' s T) {m u k : ℕ} (E : r.Epoch s m) (h1 : m ≤ u) (h2 : u < T)
    (R : LevelReads w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ k)
    (hk : k = rk (palette w.1.col) (w.1.col g)) : Under r α c (Ξ + 1 / 4) u := by
  have D := F.duo
  have hs := E.1
  intro j j' hne f1 f2 c1 c2
  by_contra hcon
  push Not at hcon
  -- both have a pending rise
  have rise : ∀ {y}, Foll w.1.n (plc r α c u y).1 → ¬ Caller w.1.col (plc r α c u) y → Ξ + 1 / 4 < high r α c u y →
      lv w.1.col y (plc r α c u y).2 ≤ Ξ ∧ Ξ + 1 / 4 < lv w.1.col y (tgt r α c u y).2 := by
    intro y fy cy hy
    have a1 := R.top hk y fy cy
    refine ⟨a1, ?_⟩
    by_contra hc
    exact absurd (high_le.2 ⟨by linarith, not_lt.1 hc⟩) (not_le.2 hy)
  -- the later one of the two *Looks* saw both of them close together
  have key : ∀ {y y'}, y ≠ y' → ∀ {v v' Ξ₂ k₂}, Foll w.1.n (plc r α c u y).1 → s ≤ v' → v ≤ v' → v' < u →
      lv w.1.col y (plc r α c u y).2 ≤ Ξ → lv w.1.col y' (plc r α c u y').2 ≤ Ξ → Ξ + 1 / 4 < lv w.1.col y (tgt r α c u y).2 →
      Ξ + 1 / 4 < lv w.1.col y' (tgt r α c u y').2 →
      LevelReads w.1.col (plc r α c v') y' (tgt r α c (v' + 1) y') Ξ₂ k₂ → k₂ ≠ rk (palette w.1.col) (w.1.col y') →
      (∀ q, v ≤ q → q ≤ u → (tgt r α c u y).2 - 1 / 2 ≤ (plc r α c q y).2 ∧ (plc r α c q y).2 ≤ (plc r α c u y).2) →
      (∀ q, v' ≤ q → q ≤ u → (tgt r α c u y').2 - 1 / 2 ≤ (plc r α c q y').2 ∧ (plc r α c q y').2 ≤ (plc r α c u y').2) →
      False := by
    intro y y' hy v v' Ξ₂ k₂ fy hv' hvv hvu p1 p2 p3 p4 R₂ hk₂ q1 q2
    obtain ⟨d1, d2⟩ := q1 v' hvv hvu.le
    obtain ⟨d3, d4⟩ := q2 v' le_rfl hvu.le
    have hv := F.team hv' (show v' ≤ T by omega)
    have hu := F.team (show s ≤ u by omega) h2.le
    have n1 := abs_le.1 (R₂.reads.near y ((hu.same_foll hv).2 fy) hy)
    have n2 := abs_le.1 R₂.reads.own
    unfold rowOf row at n1
    unfold row at n2
    unfold lv at p1 p2 p3 p4
    rcases lt_or_gt_of_ne hk₂ with hlt | hlt
    · have hlt : (k₂ : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col y') := by exact_mod_cast hlt
      linarith [n1.1, n1.2, n2.1, n2.2]
    · have hlt : (rk (palette w.1.col) (w.1.col y') : ℝ) + 1 ≤ k₂ := by exact_mod_cast hlt
      linarith [n1.1, n1.2, n2.1, n2.2]
  obtain ⟨p1, p2⟩ := rise f1 c1 hcon.1
  obtain ⟨p1', p2'⟩ := rise f2 c2 hcon.2
  obtain ⟨v, Ξ₁, k₁, a1, a2, a3, R₁, a4, a5⟩ := rise_from F E h1 h2.le f1 c1 (by unfold lv at p1 p2; linarith)
  obtain ⟨v', Ξ₂, k₂, b1, b2, b3, R₂, b4, b5⟩ := rise_from F E h1 h2.le f2 c2 (by unfold lv at p1' p2'; linarith)
  rcases Nat.le_total v v' with h | h
  · exact key hne f1 b1 h b2 p1 p1' p2 p2' R₂ b4 a5 b5
  · exact key hne.symm f2 a1 h a2 p1' p1 p2' p2 R₁ a4 b5 a5

/-- **After a reading with the own rank no greater rank is read, until a signal comes.**  Any follower `g`, any number of colours,
no hypothesis on signals: `g` reads its own rank in a last signal at the time `v`, later it obeys a last signal at the time `u`, and
no *Look* of `g` in between moves it.  Then the rank read at the time `u` is not greater than the own one. -/
theorem no_greater (F : Field r α c e b b' l l' s T) {m v u k k' : ℕ} {Ξ' : ℝ} (E : r.Epoch s m) (h1 : m ≤ v) (h2 : v < u)
    (h3 : u < T) (hL : LastSignal r α c v g) (R : LevelReads w.1.col (plc r α c v) g (tgt r α c (v + 1) g) Ξ k)
    (hk : k = rank w g) (hn : ∀ q, v < q → q < u → ¬ Moves r α c q g)
    (R' : LevelReads w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ' k') : k' ≤ rank w g := by
  have D := F.duo
  have hs := E.1
  have U : ∀ q, v ≤ q → q ≤ u → Under r α c (Ξ + 1 / 4) q := by
    intro q q1
    induction q, q1 using Nat.le_induction with
    | base => exact fun _ => under_start F E h1 (by omega) R hk
    | succ q q1 ih => exact fun q2 => (ih (by omega)).keep F E (by omega) (by omega)
  have hΞ := (U u h2.le le_rfl).level R'
  -- `g` stays near its row under `Ξ`
  have stay : ∀ q, v + 1 ≤ q → q ≤ u → row Ξ k - 1 / 4 ≤ (plc r α c q g).2 ∧ row Ξ k - 1 / 4 ≤ (tgt r α c q g).2 := by
    intro q q1
    induction q, q1 using Nat.le_induction with
    | base =>
      intro _
      rw [(D.look hL.2.1.1).2.1]
      constructor
      · linarith [(abs_le.1 R.reads.own).1]
      · linarith [(abs_le.1 R.reads.aim).1]
    | succ q q1 ih =>
      intro q2
      obtain ⟨i1, i2⟩ := ih (by omega)
      by_cases hl : r.Looks q g
      · have : tgt r α c (q + 1) g = plc r α c q g := by
          by_contra hM
          exact hn q (by omega) (by omega) ⟨hl, hM⟩
        rw [(D.look hl).2.1, this]
        exact ⟨i1, i1⟩
      · obtain ⟨β, b0, b1, x1, x2⟩ := (D.one q g).resolve_right fun hx => hl hx.1
        rw [x1, x2]
        refine ⟨?_, i2⟩
        unfold partWay
        simp only
        nlinarith [mul_le_mul_of_nonneg_left i2 b0, mul_le_mul_of_nonneg_left i1 (sub_nonneg.2 b1)]
  by_contra hlt
  have hlt : (rank w g : ℝ) + 1 ≤ k' := by exact_mod_cast not_le.1 hlt
  have a1 := (stay u h2 le_rfl).1
  have a2 := (abs_le.1 R'.reads.own).2
  rw [hk] at a1
  unfold row at a1 a2
  linarith

/-! ## Late in a stretch -/

/-- **Late last signals are not read too low**, even `n ≥ 8`: STATED, OPEN.  From `C` epochs on, the closest follower `g` of a half
reads in every last signal a rank less than `rank g + rank f`, for every other follower `f` of the half. -/
def LateNear : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ u g b l, m ≤ u → u < T → Leads (plc r α c u) b l → Nearest r α c b u g → LastSignal r α c u g →
    ∀ f, f ≠ g → Foll w.1.n (plc r α c u f).1 → Own b (plc r α c u f).1 → ReadsBelow r α c u g (rank w g + rank w f)

/-- **Late last signals are read with the own rank or a smaller one**, even `n ≥ 8`: STATED, OPEN.  This is item (2) of the task. -/
def LateLow : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ u g b l, m ≤ u → u < T → Leads (plc r α c u) b l → Nearest r α c b u g → LastSignal r α c u g →
    ReadsBelow r α c u g (rank w g + 1)

/-- `LateRank` gives `LateLow`. -/
theorem lateLow_of_rank (h : LateRank) : LateLow := by
  obtain ⟨C, h⟩ := h
  exact ⟨C, fun δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp u g b l a1 a2 a3 a4 a5 =>
    below_of_own (h δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp u g b l a1 a2 a3 a4 a5)⟩

/-- `LateLow` gives `LateNear`. -/
theorem lateNear_of_low (h : LateLow) : LateNear := by
  obtain ⟨C, h⟩ := h
  exact ⟨C, fun δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp u g b l a1 a2 a3 a4 a5 f _ _ _ =>
    (h δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp u g b l a1 a2 a3 a4 a5).mono (Nat.add_le_add_left (rank_pos f) _)⟩

/-- **Late in a stretch a signal is right, and it is held if the ranks read before allow it**: from `LateRight`.  The hypothesis
`hK` is asked only of last signals of the closest follower `g` in the last two epochs. -/
theorem right_held (hR : LateRight) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m m₁ m₂ T, r.EpochsBetween C s m → r.Epoch m m₁ →
    r.Epoch m₁ m₂ → m₂ ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ t f, m₂ ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
      ∃ b l Ξ, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ Gives r α c b l t f Ξ ∧
        ((∀ g u, m₁ ≤ u → u < t → g ≠ f → Nearest r α c b t g → LastSignal r α c u g →
          ReadsBelow r α c u g (rank w g + rank w f)) → HeldUntil r α c b l f Ξ t T) := by
  obtain ⟨C, h1⟩ := hR
  refine ⟨C, fun δ hδ w hn ho hc r hr α c hF s m m₁ m₂ T hE E₁ E₂ hmT hyp t f a1 a2 hf hM hoff => ?_⟩
  have := epochs_le hE
  have d1 := E₁.1
  have d2 := E₂.1
  have hR' := h1 δ hδ w hn ho hc r hr α c hF s m T hE (by omega) hyp
  obtain ⟨b, l, hl, hfo, R⟩ := hR' t f (by omega) a2 hf hM hoff
  obtain ⟨e, β, β', p, p', F⟩ := field_of hδ hr hn ho hc hF hyp.1 hyp.2
  have F := F.mono (show s ≤ m by omega) (le_refl T)
  obtain ⟨Ξ, Gv⟩ := F.gives_of (by omega) a2 hf hM hoff R
  have h := F.team (show m ≤ t by omega) a2.le
  refine ⟨b, l, Ξ, hl, hfo, Gv, fun hK => ?_⟩
  by_cases hfo' : Own β (plc r α c t f).1
  · obtain rfl := own_unique (F.duo.lead t).1 hl.1 (h.onCol hf) hfo' hfo
    obtain rfl := h.lead_one (F.duo.lead t) hl
    exact held_if F hR' E₁ E₂ a1 a2 Gv hK
  · have hfo'' : Own β' (plc r α c t f).1 := by
      by_contra hno
      exact F.duo.ne (not_own_one (F.duo.lead t).1 (F.duo.lead' t).1 hfo' hno)
    obtain rfl := own_unique (F.duo.lead' t).1 hl.1 (h.onCol hf) hfo'' hfo
    obtain rfl := h.lead_one (F.duo.lead' t) hl
    exact held_if F.symm hR' E₁ E₂ a1 a2 Gv hK

/-- **Late signals are held if the two ranks are great**, by `LateRight` alone: from `C` epochs on, a signal for `f` is right, and it
is held if `rank g + rank f` is more than the number of colours, for the closest follower `g ≠ f` of the half.  For two colours only
`rank g = rank f = 1` is left. -/
theorem lateHeld_ranks (hR : LateRight) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
      ∃ b l Ξ, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ Gives r α c b l t f Ξ ∧
        ((∀ g, g ≠ f → Nearest r α c b t g → (palette w.1.col).card < rank w g + rank w f) →
          HeldUntil r α c b l f Ξ t T) := by
  obtain ⟨C, h⟩ := right_held hR
  refine ⟨C + 2, fun δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp t f a1 a2 hf hM hoff => ?_⟩
  obtain ⟨n₀, E₃, E₄⟩ := epochs_add C hE
  obtain ⟨n₁, D₁, E₄, -⟩ := Sys.split_epoch E₄
  obtain ⟨n₂, D₂, E₄, -⟩ := Sys.split_epoch E₄
  have := epochs_le E₄
  have := epochs_le E₃
  have d1 := D₁.1
  have d2 := D₂.1
  obtain ⟨b, l, Ξ, hl, hfo, Gv, hH⟩ :=
    h δ hδ w hn ho hc r hr α c hF s n₀ n₁ n₂ T E₃ D₁ D₂ (by omega) hyp t f (by omega) a2 hf hM hoff
  refine ⟨b, l, Ξ, hl, hfo, Gv, fun hK => hH fun g u u1 u2 hg hN hL => ?_⟩
  obtain ⟨e, β, β', p, p', F⟩ := field_of hδ hr hn ho hc hF hyp.1 hyp.2
  exact (below_card F (by omega) (by omega) hL).mono (hK g hg hN)

/-- **`LateHeld` from the weaker statement**: `LateRight` and `LateNear` give `LateHeld`. -/
theorem lateHeld_of_near (hR : LateRight) (hK : LateNear) : LateHeld := by
  obtain ⟨C, h⟩ := right_held hR
  obtain ⟨C', hK⟩ := hK
  refine ⟨C + C' + 2, fun δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp t f a1 a2 hf hM hoff => ?_⟩
  obtain ⟨n₀, E₃, E₄⟩ := epochs_add (C + C') hE
  obtain ⟨n₁, D₁, E₄, -⟩ := Sys.split_epoch E₄
  obtain ⟨n₂, D₂, E₄, -⟩ := Sys.split_epoch E₄
  obtain ⟨p₁, P₁, P₁'⟩ := epochs_add C' (show r.EpochsBetween (C' + C) s n₀ by rwa [Nat.add_comm])
  have := epochs_le E₄
  have := epochs_le P₁
  have := epochs_le P₁'
  have d1 := D₁.1
  have d2 := D₂.1
  obtain ⟨p₂, P₂, P₂'⟩ := epochs_add C E₃
  have E₃' : r.EpochsBetween C s n₀ := epochs_later P₂ (epochs_le P₂')
  obtain ⟨b, l, Ξ, hl, hfo, Gv, hH⟩ :=
    h δ hδ w hn ho hc r hr α c hF s n₀ n₁ n₂ T E₃' D₁ D₂ (by omega) hyp t f (by omega) a2 hf hM hoff
  refine ⟨b, l, Ξ, hl, hfo, Gv, hH fun g u u1 u2 hg hN hL => ?_⟩
  obtain ⟨e, β, β', p, p', F⟩ := field_of hδ hr hn ho hc hF hyp.1 hyp.2
  have ht := F.team (show s ≤ t by omega) a2.le
  have hu := F.team (show s ≤ u by omega) (show u ≤ T by omega)
  have hgt := (hu.same_foll ht).2 hL.1
  exact hK δ hδ w hn ho hc r hr α c hF s p₁ T P₁ (by omega) hyp u g b l (by omega) (by omega) ((ht.same_lead hu).2 hl)
    (hN.at ht hu hgt) hL f hg.symm ((ht.same_foll hu).2 hf) (by rw [ht.same_abs hu hf]; exact hfo)

/-- The same from `LateLow`: item (2) of the task. -/
theorem lateHeld_of_low (hR : LateRight) (hK : LateLow) : LateHeld := lateHeld_of_near hR (lateNear_of_low hK)

/-- **Two colours**: a late signal for `f` is held unless both `f` and the closest follower of its half have the first colour; by
`LateRight` alone. -/
theorem lateHeld_two (hR : LateRight) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card ≤ 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
      ∃ b l Ξ, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ Gives r α c b l t f Ξ ∧
        (HeldUntil r α c b l f Ξ t T ∨ rank w f = 1 ∧ ∃ g, g ≠ f ∧ Nearest r α c b t g ∧ rank w g = 1) := by
  obtain ⟨C, h⟩ := lateHeld_ranks hR
  refine ⟨C, fun δ hδ w hn ho hc h2 r hr α c hF s m T hE hmT hyp t f a1 a2 hf hM hoff => ?_⟩
  obtain ⟨b, l, Ξ, hl, hfo, Gv, hH⟩ := h δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp t f a1 a2 hf hM hoff
  refine ⟨b, l, Ξ, hl, hfo, Gv, ?_⟩
  by_cases hx : ∀ g, g ≠ f → Nearest r α c b t g → (palette w.1.col).card < rank w g + rank w f
  · exact .inl (hH hx)
  · push Not at hx
    obtain ⟨g, g1, g2, g3⟩ := hx
    have := rank_pos g
    have := rank_pos f
    exact .inr ⟨by omega, g, g1, g2, by omega⟩

/-- `no_greater` in a run from a frame, with only good views and the leaders inside: from one epoch after the start of the stretch
on, a follower that reads its own rank in a last signal reads no greater one until a signal or another last signal moves it. -/
theorem no_greater_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) {m v u : ℕ} (E : r.Epoch s m)
    (h1 : m ≤ v) (hvu : v < u) (h3 : u < T) (hL : LastSignal r α c v g)
    (R : ∃ Ξ, LevelReads w.1.col (plc r α c v) g (tgt r α c (v + 1) g) Ξ (rank w g))
    (hn' : ∀ q, v < q → q < u → ¬ Moves r α c q g) (hL' : LastSignal r α c u g) : ReadsBelow r α c u g (rank w g + 1) := by
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho h2 hF hS hI
  have := E.1
  obtain ⟨Ξ, R⟩ := R
  obtain ⟨Ξ', k', R', -⟩ := levels_at F (by omega) h3.le hL'
  exact ⟨Ξ', k', R'.reads, Nat.lt_succ_of_le (no_greater F E h1 hvu h3 hL R rfl hn' R')⟩

end runs

end SevenOwnRank

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
