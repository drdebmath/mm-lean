module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCallLeft

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `CallLeftOpen`, no follower pending and the target of `l'` outside its base

Hub task 8079, after 8060 (`SevenLastHomeOutCallLeft.lean`), 8041 (`SevenLastHomeOutCallAfter.lean`) and 7939 (`SevenLastHomeOutAjar.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory
in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: of item (1) of the task the half with the target of `l'` outside is closed, for all colourings; the half with the target straight below its end is open, and items (2), (3) and (4) are not touched.

The words of 8060 are used.  `StuckOld` (7904): a leader looks and reads a service on `H` while some robot has an *old target* (a target that is not its place); both leaders are exactly at their ends `(b, H)`, `(b', H)`, and every follower is on `H` or on its own row under `H`.  A robot is *pending* if it has an old target.
The leaders are `Apart` if they share a colour that no follower has.  A place is *outside* if it is beyond the base of its leader; the *home line* on `Z` goes from `(b, Z)` to `2/5` outside at `Z + 1/10`.

## Results

1. **`callOpen_ends`: from a `StuckOld` in which no follower is pending and the target of `l'` is outside, the start is over within `callOpenEpochs` epochs, whatever the colours are.**  In 8060 this needed that two colours are left without any one follower (`CallLeftHues`); this condition is gone.
2. **`CallOpenOut.ends`: a condition on one state in which followers may be pending.**  `l'` is outside, place and target, and does not aim further inside than it is or than `2/5`; one follower `k` rests at a height `Z`; and the other leader is `CallOpenFar`: at least `1` above `Z`, or more than `2/5` outside, or below `Z`, or both leaders are at `2/5` or further outside.
   Then the start is over in time.  Nothing is asked of the other followers.
3. **`callOpenLeft_of`: a smaller residual.**  `CallOpenLeft` is `CallLeftOpen` of 8060 (a field, so it is contained in it) without the states of result 1, for `l'` and for `l`; what is taken out is settled by `callOpen_ends`.  **`over_or_homeCallOpen`** is the reduction of case B to it.
4. **`CallOpenLeft.ready`: the residual with `l'` pending, spelt out.**  It is `CallReady`; and
   * no follower is pending, the leaders are not `Apart`, all followers of the half of `l'` are on their rows, and the target of `l'` is straight below its end; or
   * a follower is pending; and the leaders are `Apart`, or a follower aims above `H + 1/4`, or a follower of the half of `l'` is on its row, or one of this half is pending (as in 8060).

## Why

* **Until `l'` leaves**, the state is in order but for its target (`CallLeftWait` of 8060), and a follower `k` of the half of `l'` stays at least `1` under `H`.  If `l'` leaves during a final phase, two followers of different colours are near different rows, and `CallLeftOut.ends` of 8060 applies.
  If it leaves during a service, `k` rests on its row `Z`, at most `H - 3/2`, and `l` is on the ray of a signal, at least at `H - 1/3`.
* **When `l'` is outside**, nobody has a good view and a follower that looks stays.  So `k` rests on `Z`, and a homecoming could only be one to `Z`.
* **The break keeps `l` off the home line on `Z`** (`callOpen_break`, `CallOpenOut.next`).  High over `Z` and less than `2/5` outside `l` only goes level.  From exactly `2/5` it goes down only to another leader at `2/5`; then both leaders stay at `2/5` or beyond, and a homecoming would be a complete break, which an open run does not have.
  Further outside it goes down in its column, and level to `2/5` only when it is `2` below `k`.
* **So there is never a homecoming**, `l'` never has a good view, and `blind_over` of `SevenLastHomeAlone.lean` ends the start.  It does not matter that `l` may have called a follower that crosses `Z` on its way down; this was the case left open in 8060.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`); *Eight* is `n8 : 8 ≤ n`; *Now* is `ht : t ≤ T`; *Low* is `hB : Low r α c B l l'` with `hN : B + 6 * colours + 9 + 2 * (δ / α) ≤ N * (δ / α)` and
`hJ : B + 8 * colours + 10 ≤ J * (δ / α)`.  *Stuck* is `h : StuckOld` at `t`; *Follower* is `hk` (`k` is a follower), *Own half* is `ok` (`k` is of the half of `l'`), *Two* is `hue : Hues` (followers of two colours).  `hE` gives epochs from the time named to `T`; "contradiction" means that the start is over by `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| `callOpen_break` | `hn : 5 ≤ n`, `hl : Leads`, `hb : b ≠ 0`, `hT : Turn` (a look of the leader `i`), `hH`, `hWt`, `hS` (no homecoming, no complete break, no good view), `hg` (`g` is a follower) | PROVED: the destination of the break, with its conditions |
| `callOpen_ge`, `callOpen_gt`, `callOpen_lt` | the bound at both ends of a way, `b0`, `b1` (a part of the way) | PROVED: the bound on the way |
| `CallOpenOut.no_home` | `S : CallOpenOut` at `t`, Open, Now, Follower | PROVED: no homecoming |
| `CallOpenOut.next` | `S : CallOpenOut` at `t`, Open, Now, Follower | PROVED: the same at `t + 1` |
| **`CallOpenOut.ends`** | `S : CallOpenOut` at `s`, Open, Low, Follower, `hE` (`J + (N + 2 + 1) + 1`) | PROVED: contradiction |
| `callOpen_leaves` | `S : CallLeftWait` at `t`, Open, Low, Follower, Own half, Two, `z` (the target of `l'` is outside), `nl` (nobody looks at `t`), `h2` (its target stays), `a0`, `a1`, `h3` (it goes a part of its way), `hE` from `t + 1` (`J + (N + 2 + 1) + 1`) | PROVED: contradiction |
| `callOpen_wait_ends` | `S : CallLeftWait` at `s`, Open, Low, Follower, Own half, Two, `z` at `s`, `hE` (`1 + (J + (N + 2 + 1) + 1)`) | PROVED: contradiction |
| **`callOpen_ends`** | Open, Eight, Low, Stuck, `S : CallOpenShut` at `t` (no follower is pending, the target of `l'` is outside), `hE` (`callOpenEpochs`) | PROVED: contradiction |
| `CallOpenLeft.symm` | `h : CallOpenLeft` | PROVED: the same with the two leaders exchanged |
| **`callOpenLeft_of`** | Open, Eight, Low, Stuck, `hE` (`callOpenEpochs`) | PROVED: `CallOpenLeft` at `t` |
| **`CallOpenLeft.ready`** | `h : CallOpenLeft`, Open, Eight, Now, `hz` (the target of `l'` is not its end) | PROVED: result 4 |
| **`over_or_homeCallOpen`** | Duo, Eight, `hF : IsFrame` at the start, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step in `[s, t)`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (a target is off its base column), `hE₁` (`fullEpochs` from `t` to `T₁`), `hE₂` (`callOpenEpochs` from `T₁` to `T`) | PROVED: over by `T`, or `HomeCallOpen` up to `T₁` for one of the two leaders |
| `CallOpenFar`, `CallOpenOut`, `CallOpenShut`, `callOpenEpochs`, `CallOpenLeft`, `HomeCallOpen` | | DEFINED |

The table is complete.  No search and no simulation was run for this file; everything above is a proof.

**Not covered here.**

* **Item (1), no follower pending, the target of `l'` straight below its end, leaders not `Apart`, all followers of the half of `l'` on their rows**: open.  `l'` can pass the row of its own colour while all followers are near their rows, and then there may be a good view of a final phase.
* **Item (2), `CallReady` with a pending follower**: open in each of these cases, also if the target of `l'` is outside: the leaders are `Apart`; a follower aims above `H + 1/4`; a follower of the half of `l'` is on its row; a follower of the half of `l'` is pending (the last one is closed only by `callLeft_level` of 8060: this half holds `H` and is within `1/4` of it, no follower aims above `H + 1/4`, the leaders are not `Apart`).
  `CallOpenOut.ends` allows pending followers, but it starts when `l'` has left; that such a state comes from a `StuckOld` with a pending follower is not proved.
* **Item (3), a `StuckOld` with a pending follower and both leaders at rest**: it is wholly in `CallOpenLeft`; it is neither excluded nor given by a run, and what follows it is open.
* **Item (4)**: none of the open cases is shown to be reached, and none is excluded; no admitted run that is never over is given.  It is also not shown that an admitted run reaches a state that is taken out here; so containment is proved, and strictness for states of admitted runs is not.
* **Whether `CallReady` occurs at or after a first last step of case B** is open, as in 8060; so it is not shown that `HomeCallOpen` is strictly smaller than `HomeCallLeft`.
* **`Dip`**: a leader looks below `H` and reads a final phase beside its half that holds `H` with one colour.  **Leaders that are `Apart` in a `Level` state** outside `StuckOld`.
* **`HalfServed`** and its parts `HalfAway` and `HalfStuck`, and **`Rejoin`**: other tasks, not touched.
* **`Meets`** outside the cases of 7904 (too few followers at rest on `H`; the other leader `l` inside, above `H`, going down or outside), as listed in 7932; **`Back`** with no follower at rest on `H`; **`Ended`**; **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
* So the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeOutCallOpen

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutCalled (trio_ex)
open SevenLastHomeOutHalfway (Apart)
open SevenLastHomeOutStale (sig_eq sig_facts)
open SevenLastHomeOutSwing (own_not end_not_below)
open SevenLastHomeOutSoon (StuckOld fullEpochs no_rift)
open SevenLastHomeOutStuckLast (CallReady stuck_symm)
open SevenLastHomeOutSkewed (order_next foll_ne)
open SevenLastHomeOutAjar (climbMoves)
open SevenLastHomeOutCallLeft

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i g : Fin n} {b ρ : ℝ} {z : ℝ × ℝ}

/-- **A bad look of a leader `i`, with the conditions of the break rule**, for any follower `g`: from exactly `2/5` outside it stays at `2/5` or beyond, and it changes its height only if another leader is at `2/5` too;
from elsewhere it goes level, and then it is `2` below `g` or less than `2/5` outside; or it goes straight down, and then it is not both less than `2/5` outside and more than `3/4` above `g`. -/
theorem callOpen_break (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i)
    (hg : Inner n (x g).1) :
    ∃ (t : ℝ × ℝ) (β : ℝ), 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) t β ∧
      ((offs b (x i).1 = 2 / 5 ∧ 2 / 5 ≤ offs b t.1 ∧ (t.2 = (x i).2 ∨ ∃ b' j, b' ≠ b ∧ Leads x b' j ∧ offs b' (x j).1 = 2 / 5)) ∨
        (t.2 = (x i).2 ∧ ((x i).2 + 2 ≤ (x g).2 ∨ offs b (x i).1 < 2 / 5)) ∨
        (offs b (x i).1 ≠ 2 / 5 ∧ t.1 = (x i).1 ∧ ¬ (offs b (x i).1 < 2 / 5 ∧ (x g).2 + 3 / 4 < (x i).2))) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, hs⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hWt
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hu b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, ⟨-, hlow⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x i).2) hS'
    rwa [back] at h
  have hgi : g ≠ i := fun h => hg b' hb' (h ▸ hw')
  have hw : w ≤ (x g).2 - (x i).2 := hlow _ (inner_tidy (hQ.mem hgi) hg) hg.foll
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have half : offs b' (b' + outward σ b' (x i).1 / 2) = 1 / 2 := SevenReturns.offs_half hb
  refine ⟨(t.1, t.2 + (x i).2), β, b0, b1, hz, ?_⟩
  rcases hB with ⟨h, ⟨-, q, hq, ⟨b'', h1, h2, h3, h4, -, -⟩, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩ | ⟨h, ⟨h5, rfl⟩ | ⟨-, ⟨h6, rfl⟩ | ⟨h6, rfl⟩⟩⟩
  · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact .inl ⟨h, h.ge, .inr ⟨b'', j, h2, ⟨h1, h3⟩, h4⟩⟩
  · exact .inl ⟨h, h.ge, .inl (zero_add _)⟩
  · exact .inl ⟨h, by show 2 / 5 ≤ offs b' _; rw [half]; norm_num, .inl (zero_add _)⟩
  · exact .inr (.inl ⟨zero_add _, .inl (by linarith)⟩)
  · exact .inr (.inl ⟨zero_add _, .inr h6.1⟩)
  · exact .inr (.inr ⟨h, rfl, fun k => h6 ⟨k.1, by linarith [k.2]⟩⟩)

/-- A part of a way stays above a bound. -/
theorem callOpen_ge {a p q β : ℝ} (h : a ≤ p) (h' : a ≤ q) (b0 : 0 ≤ β) (b1 : β ≤ 1) : a ≤ p + β * (q - p) := by
  nlinarith [mul_nonneg b0 (sub_nonneg.2 h'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)]

theorem callOpen_gt {a p q β : ℝ} (h : a < p) (h' : a < q) (b0 : 0 ≤ β) (b1 : β ≤ 1) : a < p + β * (q - p) := by
  have h1 := callOpen_ge (min_le_left p q) (min_le_right p q) b0 b1
  exact (lt_min h h').trans_le h1

theorem callOpen_lt {a p q β : ℝ} (h : p < a) (h' : q < a) (b0 : 0 ≤ β) (b1 : β ≤ 1) : p + β * (q - p) < a := by
  have := callOpen_gt (neg_lt_neg h) (neg_lt_neg h') b0 b1
  linarith

end look

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f k : Fin w.1.n}
  {s t T T₁ N J : ℕ} {H Z B : ℝ}

/-! ## 1. `l'` outside, and the other leader off the home line -/

/-- **Where the other leader `l` is, place and target**: at least `1` above `Z`; or more than `2/5` outside; or below `Z`; or both leaders are at `2/5` or further outside. -/
def CallOpenFar (b b' Z : ℝ) (p q p' q' : ℝ × ℝ) : Prop :=
  (Z + 1 ≤ p.2 ∧ Z + 1 ≤ q.2) ∨ (2 / 5 < offs b p.1 ∧ 2 / 5 < offs b q.1) ∨ (p.2 < Z ∧ q.2 < Z) ∨
    ((2 / 5 ≤ offs b p.1 ∧ 2 / 5 ≤ offs b q.1) ∧ 2 / 5 ≤ offs b' p'.1 ∧ 2 / 5 ≤ offs b' q'.1)

/-- **`l'` is outside, place and target, and does not aim further inside than it is or than `2/5`; the follower `k` rests on `Z`; the other leader is `CallOpenFar`.**  Nothing is asked of the other followers. -/
structure CallOpenOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (Z : ℝ) (k : Fin w.1.n) (t : ℕ) : Prop where
  out : 0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1
  mono : min (2 / 5) (offs b' (plc r α c t l').1) ≤ offs b' (tgt r α c t l').1
  rest : (plc r α c t k).2 = Z ∧ (tgt r α c t k).2 = Z
  far : CallOpenFar b b' Z (plc r α c t l) (tgt r α c t l) (plc r α c t l') (tgt r α c t l')

/-- **It is no homecoming.** -/
theorem CallOpenOut.no_home (S : CallOpenOut r α c b b' l l' Z k t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hk : Fo r α c k) : ¬ ∃ X, HomeX (plc r α c t) X := by
  have D := O.duo
  rintro ⟨X, hf, hl, -⟩
  obtain rfl : Z = X := S.rest.1.symm.trans (hf k (D.inner t hk))
  obtain ⟨⟨a1, a2⟩, a3⟩ := hl b l (D.lead t)
  obtain ⟨⟨c1, c2⟩, c3⟩ := hl b' l' (D.lead' t)
  rcases S.far with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, h', -⟩
  · linarith
  · linarith
  · linarith
  · refine O.no_wait ht ⟨Z + 1 / 10, fun β p hp => ?_, fun f hi => by rw [hf f hi]; linarith⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨le_antisymm a2 h, by linarith⟩
    · exact ⟨le_antisymm c2 h', by linarith⟩

/-- **One event keeps it.** -/
theorem CallOpenOut.next (S : CallOpenOut r α c b b' l l' Z k t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hk : Fo r α c k) : CallOpenOut r α c b b' l l' Z k (t + 1) := by
  have D := O.duo
  have hH := S.no_home O ht hk
  obtain ⟨i1, i2⟩ := S.out
  have dark : ∀ p, ¬ Snd w.1.col (plc r α c t) p := SevenMixed.out_not_snd (D.lead' t) i1 D.b0'
  have m' : min (2 / 5) (offs b' (plc r α c (t + 1) l').1) ≤ offs b' (tgt r α c (t + 1) l').1 := by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2]
      rcases le_or_gt (2 / 5) (offs b' (tgt r α c t l').1) with h | h
      · exact (min_le_left _ _).trans h
      · have h1 : offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c t l').1 := (min_le_iff.1 S.mono).resolve_left (not_le.2 h)
        refine (min_le_right _ _).trans ?_
        rw [e1]; show offs b' (_ + β * (_ - _)) ≤ _
        rw [offs_mix D.b0']
        nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
    · rw [e1]; exact (D.bad_mono hl ⟨hH, dark l'⟩).1
  have both : 2 / 5 ≤ offs b' (plc r α c t l').1 → 2 / 5 ≤ offs b' (tgt r α c t l').1 → 2 / 5 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1 := fun h h' => by
    have h1 : 2 / 5 ≤ offs b' (plc r α c (t + 1) l').1 := by
      rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; show 2 / 5 ≤ offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']; exact callOpen_ge h h' b0 b1
      · rw [e1]; exact h
    exact ⟨h1, by rwa [min_eq_left h1] at m'⟩
  refine ⟨?_, m', ?_, ?_⟩
  · have h1 : 0 < offs b' (plc r α c (t + 1) l').1 := by
      rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; show 0 < offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']; exact callOpen_gt i1 i2 b0 b1
      · rw [e1]; exact i1
    exact ⟨h1, (lt_min (by norm_num) h1).trans_le m'⟩
  · obtain ⟨r1, r2⟩ := S.rest
    rcases D.one t k with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · refine ⟨?_, by rw [e2]; exact r2⟩
      rw [e1]; show (plc r α c t k).2 + β * ((tgt r α c t k).2 - (plc r α c t k).2) = Z
      rw [r1, r2]; ring
    · exact ⟨by rw [e1]; exact r1, by rw [SevenLastInsideOld.out_still O ht (D.inner t hk) hT (D.lead' t) i1]; exact r1⟩
  · rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · have p1 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by
        rw [e1]; exact offs_mix D.b0 _ _ _
      have p2 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + β * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
      unfold CallOpenFar
      rw [e2, p1, p2]
      rcases S.far with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨⟨h, h'⟩, k1, k2⟩
      · exact .inl ⟨callOpen_ge h h' b0 b1, h'⟩
      · exact .inr (.inl ⟨callOpen_gt h h' b0 b1, h'⟩)
      · exact .inr (.inr (.inl ⟨callOpen_lt h h' b0 b1, h'⟩))
      · exact .inr (.inr (.inr ⟨⟨callOpen_ge h h' b0 b1, h'⟩, both k1 k2⟩))
    · -- `l` looks: a bad look
      obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨hH, dark l⟩
      obtain ⟨g, β, b0, b1, ez, hG⟩ := callOpen_break D.n5 (D.lead t) D.b0 hT hH (O.no_wait ht) (dark l) (D.inner t hk)
      have z1 : offs b (tgt r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b g.1 - offs b (plc r α c t l).1) := by
        rw [ez]; exact offs_mix D.b0 _ _ _
      have z2 : (tgt r α c (t + 1) l).2 = (plc r α c t l).2 + β * (g.2 - (plc r α c t l).2) := by rw [ez]; rfl
      have level : g.2 = (plc r α c t l).2 → (tgt r α c (t + 1) l).2 = (plc r α c t l).2 := fun h => by rw [z2, h]; ring
      have down : g.1 = (plc r α c t l).1 → offs b (tgt r α c (t + 1) l).1 = offs b (plc r α c t l).1 := fun h => by rw [z1, h]; ring
      rw [S.rest.1] at hG
      have pl : plc r α c (t + 1) l = plc r α c t l := by rw [e1]
      unfold CallOpenFar
      rw [pl]
      rcases S.far with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, k1, k2⟩
      · rcases hG with ⟨a1, a2, a3 | ⟨β', j, a3, a4, a5⟩⟩ | ⟨a1, -⟩ | ⟨a1, a2, a3⟩
        · exact .inl ⟨h, by rw [level a3]; exact h⟩
        · -- the other leader is at `2/5` too
          have k1 : offs b' (plc r α c t l').1 = 2 / 5 := by
            rcases D.third a4 with ⟨h1, -⟩ | ⟨rfl, rfl⟩
            · exact absurd h1 a3
            · exact a5
          have k2 := S.mono
          rw [k1, min_self] at k2
          exact .inr (.inr (.inr ⟨⟨a1.ge, by rwa [a1, min_self] at m1⟩, both k1.ge k2⟩))
        · exact .inl ⟨h, by rw [level a1]; exact h⟩
        · have h1 : 2 / 5 < offs b (plc r α c t l).1 := lt_of_le_of_ne (not_lt.1 fun k => a3 ⟨k, by linarith⟩) (Ne.symm a1)
          exact .inr (.inl ⟨h1, by rw [down a2]; exact h1⟩)
      · rcases hG with ⟨a1, -⟩ | ⟨a1, a2⟩ | ⟨-, a2, -⟩
        · exact absurd a1 h.ne'
        · have h1 := a2.resolve_right (not_lt.2 h.le)
          exact .inr (.inr (.inl ⟨by linarith, by rw [level a1]; linarith⟩))
        · exact .inr (.inl ⟨h, by rw [down a2]; exact h⟩)
      · exact .inr (.inr (.inl ⟨h, m2.trans_lt h⟩))
      · exact .inr (.inr (.inr ⟨⟨h, by rwa [min_eq_left h] at m1⟩, both k1 k2⟩))

/-- **From such a state the start is over in time.** -/
theorem CallOpenOut.ends (S : CallOpenOut r α c b b' l l' Z k s) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hk : Fo r α c k) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False := by
  have D := O.duo
  have run : ∀ τ, s ≤ τ → τ ≤ T → CallOpenOut r α c b b' l l' Z k τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega) hk
  exact SevenLastHomeAlone.blind_over (g := k) (y := Z) O hB hN hJ hk (fun τ a1 a2 => (run τ a1 a2).no_home O a2 hk)
    (fun τ a1 a2 _ => SevenMixed.out_not_snd (D.lead' τ) (run τ a1 a2).out.1 D.b0' l') (fun τ a1 a2 => (run τ a1 a2).rest) hE

/-! ## 2. The first move of `l'` to a target outside, whatever the colours are -/

/-- **`l'` leaves its end to a target outside, in a state that is in order else, beside a follower `k` of its half that is under `H`**: the start is over in time.  `callLeft_hues` gives the followers of two colours. -/
theorem callOpen_leaves (S : CallLeftWait r α c b' e l' H k t) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hk : Fo r α c k) (ok : Own b' (plc r α c 0 k).1) (hue : Hues r α c) (z : 0 < offs b' (tgt r α c t l').1)
    (nl : ∀ i, ¬ r.Looks t i) (h2 : tgt r α c (t + 1) l' = tgt r α c t l') {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (h3 : plc r α c (t + 1) l' = partWay (b', H) (tgt r α c t l') a)
    (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) (t + 1) T) : False := by
  have D := O.duo
  have o : offs b' (plc r α c (t + 1) l').1 = a * offs b' (tgt r α c t l').1 := by
    rw [h3]; show offs b' (b' + a * (_ - b')) = _
    rw [offs_mix D.b0', offs_base D.b0']; ring
  have out : 0 < offs b' (plc r α c (t + 1) l').1 ∧ 0 < offs b' (tgt r α c (t + 1) l').1 := by
    rw [h2, o]; exact ⟨mul_pos a0 z, z⟩
  have go : ∀ i, ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i := fun i =>
    (D.one t i).resolve_right fun h => nl i h.1
  rcases S.old.order.1 with ⟨Sv, -⟩ | F
  · -- the service: `k` rests on its row, and `l` is on the ray of a signal
    obtain ⟨rk, pk⟩ := (callLeft_called S.old D Sv hk).resolve_right fun h => own_not D hk (by rw [← D.column t hk]; exact h.1) ok
    have pk := pk.resolve_left fun h => by have := S.under; linarith
    have low := rowOf_le w.1.col H k
    have ll : Function.update (tgt r α c t) l' (b', H) l = tgt r α c t l := Function.update_of_ne (SevenLastHomeOutSkewed.lead_ne D) _ _
    obtain ⟨f, hf, ho, u, u', u0, u1, u0', u1', e1, e2, -, -⟩ := Sv.lead b l (D.lead t)
    rw [ll] at e2
    have hf0 : Fo r α c f := D.inner 0 (SevenLooseHalt.inner_of S.old.team hf)
    obtain ⟨-, d2, d3, -⟩ := sig_facts (H := H) D (f := f) (b := b) ⟨hf0, by rwa [D.column t hf0] at ho⟩
    rw [sig_eq D hf0] at e1 e2
    have high : ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 → rowOf w.1.col H k + 1 ≤ (onWay b H (signalFor w.1.col (plc r α c 0) b H f) v).2 := fun {v} v0 v1 => by
      show _ ≤ H + v * (_ - H)
      nlinarith [mul_nonneg (sub_nonneg.2 v1) (sub_nonneg.2 d2.le)]
    have p1 := high u0 u1
    have p2 := high u0' u1'
    rw [← e1] at p1
    rw [← e2] at p2
    obtain ⟨β, b0, b1, q1, q2⟩ := go l
    obtain ⟨γ, -, -, g1, g2⟩ := go k
    refine CallOpenOut.ends (Z := rowOf w.1.col H k) (k := k) ⟨out, ?_, ?_, .inl ?_⟩ O hB hN hJ hk hE
    · refine (min_le_right _ _).trans ?_
      rw [h2, o]; nlinarith
    · rw [g2, g1, rk]
      exact ⟨by show (plc r α c t k).2 + γ * ((plc r α c t k).2 - (plc r α c t k).2) = _; rw [sub_self, mul_zero, add_zero]; exact pk, pk⟩
    · rw [q2, q1]
      exact ⟨callOpen_ge p1 p2 b0 b1, p2⟩
  · -- the final phase: all followers are near their rows
    obtain ⟨p, q, hp, hq, ne⟩ := hue
    have near : ∀ {f}, Fo r α c f → |gap w.1.col (plc r α c (t + 1)) H f| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c (t + 1)) H f| ≤ 1 / 4 := fun {f} hf => by
      obtain ⟨-, g1, g2⟩ := F.foll f (D.inner t hf).foll
      have g2 : |gap w.1.col (tgt r α c t) H f| ≤ 1 / 4 := by
        unfold gap at g2 ⊢
        rwa [Function.update_of_ne (foll_ne D hf).2] at g2
      obtain ⟨β, b0, b1, e1, e2⟩ := go f
      exact ⟨callLeft_gap g1 g2 b0 b1 e1, by unfold gap; rw [e2]; exact g2⟩
    exact CallLeftOut.ends ⟨out, near hp, near hq⟩ O hB hN hp hq ne (epochs_fewer hE (by omega))

/-- **`l'` at its end with its target outside, in a state that is in order else, beside a follower `k` of its half that is under `H`: over in time.**  `CallLeftWait.ends` of 8060 without its condition on the colours. -/
theorem callOpen_wait_ends (S : CallLeftWait r α c b' e l' H k s) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hk : Fo r α c k) (ok : Own b' (plc r α c 0 k).1) (hue : Hues r α c) (z : 0 < offs b' (tgt r α c s l').1)
    (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
  have run : ∀ τ, s ≤ τ → τ ≤ v → CallLeftWait r α c b' e l' H k τ ∧ tgt r α c τ l' = tgt r α c s l' := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, rfl⟩
    | succ τ hτ ih =>
      intro hv
      obtain ⟨i1, i2⟩ := ih (by omega)
      have ne : tgt r α c τ l' ≠ (b', H) := fun h => end_not_below D.b0' (h ▸ i1.old.aim)
      rcases order_next D i1.old.place ne i1.old.team i1.old.order with ⟨h1, h2, h3, h4⟩ | ⟨nl, h2, a, a0, a1, h3⟩
      · refine ⟨⟨⟨h1, by rw [h2]; exact i1.old.aim, h3, h4⟩, ?_⟩, h2.trans i2⟩
        have a1 := i1.under
        have a2 := i1.aim D hk
        rcases D.one τ k with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
        · rw [e1]; show (plc r α c τ k).2 + β * ((tgt r α c τ k).2 - (plc r α c τ k).2) ≤ _
          nlinarith [mul_nonneg b0 (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a1)]
        · rw [e1]; exact a1
      · exact (callOpen_leaves i1 O hB hN hJ hk ok hue (by rw [i2]; exact z) nl h2 a0 a1 h3 (epochs_earlier (by omega) hE)).elim
  obtain ⟨k1, k2⟩ := run v v1 le_rfl
  have h := S.old.aim
  rw [← k2, ← (k2.trans v4.symm), v4, ← v3, k1.old.place] at h
  exact end_not_below D.b0' h

/-! ## 3. The states that are taken out -/

/-- **What is taken out of `CallLeftOpen`, for a leader `l'` with an old target**: no follower has an old target, and the target of `l'` is outside its base.  Nothing is asked of the colours. -/
structure CallOpenShut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop where
  rest : ∀ f, Fo r α c f → tgt r α c t f = plc r α c t f
  out : 0 < offs b' (tgt r α c t l').1

/-- The epochs that suffice. -/
def callOpenEpochs (J N S m : ℕ) : ℕ := callLeftEpochs J N S m + (1 + (J + (N + 2 + 1) + 1))

/-- **From a `StuckOld` with the target of `l'` outside and no old target of a follower the start is over in time**, whatever the colours are. -/
theorem callOpen_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H t) (S : CallOpenShut r α c b' l' t)
    (hE : r.EpochsBetween (callOpenEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) t T) : False := by
  have D := O.duo
  unfold callOpenEpochs at hE
  have hz : tgt r α c t l' ≠ (b', H) := fun k => by
    have := S.out
    rw [k, offs_base D.b0'] at this
    exact lt_irrefl _ this
  obtain ⟨g, _, _, C⟩ := trio_ex D n8
  have hg := C.foll.1
  have og := C.own.1
  rcases h.rows g hg with k | k
  · exact callLeft_ends O n8 hB hN hJ h (callLeft_top_shut O n8 h hz S.rest hg og k) (epochs_fewer hE (Nat.le_add_right _ _))
  · refine callOpen_wait_ends ⟨callLeft_old O h hz S.rest, ?_⟩ O hB hN hJ hg og (callLeft_hues O h) S.out (epochs_fewer hE (Nat.le_add_left _ _))
    rw [k]; linarith [rowOf_le w.1.col H g]

/-! ## 4. The residual -/

/-- **What is left of `CallLeftOpen`**: neither leader is `CallOpenShut`. -/
structure CallOpenLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  left : CallLeftOpen r α c b b' l l' H t
  not_right : ¬ CallOpenShut r α c b' l' t
  not_left : ¬ CallOpenShut r α c b l t

theorem CallOpenLeft.symm (h : CallOpenLeft r α c b b' l l' H t) : CallOpenLeft r α c b' b l' l H t := ⟨h.left.symm, h.not_left, h.not_right⟩

/-- **From every `StuckOld` the start is over in time, or the state itself is `CallOpenLeft`.** -/
theorem callOpenLeft_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H t)
    (hE : r.EpochsBetween (callOpenEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) t T) : CallOpenLeft r α c b b' l l' H t :=
  ⟨callLeftOpen_of O n8 hB hN hJ h (epochs_fewer hE (Nat.le_add_right _ _)), fun S => callOpen_ends O n8 hB hN hJ h S hE,
    fun S => callOpen_ends O.symm n8 hB.symm hN hJ (stuck_symm h) S hE⟩

/-- **The residual with an old target of `l'`, spelt out**: it is `CallReady`, and
* no follower has an old target, the leaders are not `Apart`, all followers of the half of `l'` are on their rows, and the target of `l'` is straight below its end; or
* some follower has an old target; and the leaders are `Apart`, or a follower aims above `H + 1/4`, or one of the half of `l'` is on its row, or one of the half of `l'` has an old target. -/
theorem CallOpenLeft.ready (h : CallOpenLeft r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (hz : tgt r α c t l' ≠ (b', H)) :
    CallReady r α c b b' l l' H t ∧
      (((∀ f, Fo r α c f → tgt r α c t f = plc r α c t f) ∧ ¬ Apart r α c l l' ∧ (∀ g, Fo r α c g → Own b' (plc r α c 0 g).1 → (plc r α c t g).2 = rowOf w.1.col H g) ∧
          (tgt r α c t l').1 = b' ∧ (tgt r α c t l').2 < H) ∨
        ((∃ f, Fo r α c f ∧ tgt r α c t f ≠ plc r α c t f) ∧ (Apart r α c l l' ∨ (∃ f, Fo r α c f ∧ H + 1 / 4 < (tgt r α c t f).2) ∨
          (∃ g, Fo r α c g ∧ Own b' (plc r α c 0 g).1 ∧ (plc r α c t g).2 = rowOf w.1.col H g) ∨ ∃ g, Fo r α c g ∧ Own b' (plc r α c 0 g).1 ∧ tgt r α c t g ≠ plc r α c t g))) := by
  have D := O.duo
  obtain ⟨R, h1 | h1⟩ := h.left.ready O n8 ht hz
  · refine ⟨R, .inl ⟨h1.1, h1.2.1, h1.2.2.1, ?_⟩⟩
    have low := R.low
    have z0 : offs b' (tgt r α c t l').1 = 0 := le_antisymm (not_lt.1 fun k => h.not_right ⟨h1.1, k⟩) low.1
    exact ⟨offs_inj D.b0' (z0.trans (offs_base D.b0').symm), low.lt z0⟩
  · exact ⟨R, .inr h1⟩

/-- **The residual for case B**: `HomeCallLeft` of 8060, and every `StuckOld` up to `T₁` is `CallOpenLeft`. -/
structure HomeCallOpen (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ : ℕ) : Prop where
  before : HomeCallLeft r α c b b' l l' t T₁
  left : ∀ σ ≤ T₁, ∀ H, StuckOld r α c b b' l l' H σ → CallOpenLeft r α c b b' l l' H σ

/-- **Case B, both leaders home at a first last step, a target off its base column: over in time, or `HomeCallOpen`** for one of the two leaders. -/
theorem over_or_homeCallOpen (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (callOpenEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCallOpen r α c b b' l l' t T₁ ∨ HomeCallOpen r α c b' b l' l t T₁ := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_homeCallLeft D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, fun σ hσ H k => callOpenLeft_of O n8 hB hN hJ k (epochs_earlier hσ hE₂)⟩)
  · exact .inr (.inr ⟨h, fun σ hσ H k => callOpenLeft_of O.symm n8 hB.symm hN hJ k (epochs_earlier hσ hE₂)⟩)

end time

end SevenLastHomeOutCallOpen

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
