module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCuts

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Cuts` is cut to `CutsEnd`

Hub task 7915, after 7901 (`SevenLastHomeOutCuts.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (2) of the task is closed in full, items (1) and (3) are open.  `CutsEnd` is not shown to end, nor shown to be impossible, also with
exactly two colours.

## Results

1. **`leaving_over`** (item 2): `l'` is exactly at its end `(b', H)` with an old target outside, less than `3/4` below `H` and not above it, and everything else is in order for `H`: the start is over in time, if the followers have two colours or more.
   `SevenLastHomeOutCuts.leaving_ends` needed that no follower is the only one that differs in colour; here one may be.
2. **`high_ends`**, the new tool: `l'` is outside and more than `3/4` above one follower that rests, with its target, and `l` does not go in: over in time.  **Nothing is asked of the other followers**, nor of the colours.
3. **`CutsEnd`**, a condition on one state: `Cuts` (a field, so the containment holds by definition), and `fit` for all colours: if `l'` is exactly at its end with its target outside, a pending target of a follower does not fit the service either.
   In `Cuts` this was asked only if no follower is the only one that differs in colour.  `cutsEnd_of`: `Cuts` is over in time, or `CutsEnd` at the same time.
4. **`rising_cutsEnd`, `rising_two_cutsEnd`**: from `Rising`, over in time, or a `Reunion`, a `Plunge` or `CutsEnd`; with exactly two colours only `CutsEnd`.
5. **The residual** (`over_or_homeEnds`): `over_or_homeCuts` with `CutsEnd` in place of `Cuts`.  It is contained in the old one (`HomeEnds.cut`).

**What is smaller.**  The states taken out are those of `Cuts` in which only the old outside target of `l'` does not fit, and one follower is the only one that differs in colour.  No run that reaches one of them is given.

## Why

* **Up to the leave.**  While `l'` stays at `(b', H)` the rest runs as a state in order for `H`.  `l'` gives no signal there, so at most one follower is under way, called by `l`; in a final phase the followers off their rows have one colour.  So of two followers of
  different colours one rests, on `H` or on its own row, which is `3/2` or more below `H` (`settled_of`).
* **On `H`**: `out_ends` of `SevenLastHomeOutCuts.lean`.
* **On its row, at the height `y`** (`High`).  While `l'` is outside no view is good and no follower gets a new target, so this follower rests for ever, and a homecoming could only be one to `y`.  `l'` would have to come to its home line for `y`, which ends `1/10`
  above `y`, at most `2/5` outside.  But more than `3/4` above the lowest follower a leader less than `2/5` outside does not go down: it goes out to `1/2`.  Further out than `2/5` it goes down beside the line, and from below `y` it never comes up.  Only at exactly `2/5` can it
  go down to the other leader, which then is at exactly `2/5` too; from then on both are `2/5` or more outside, so a homecoming would be a complete break (`WaitX`), and there the start is over.
* The follower that is alone with its colour may cross the height `y` of all the others while it goes to its row; this is the case that `Leaving.uneven` could not treat.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is `n8 : 8 ≤ n`.  *Low* is
`hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Hues* is `hu : Hues` (two followers differ in colour).  *Epochs* is `hE`, the number of epochs that is named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeEnds`** | Duo, Eight, `hF : IsFrame`, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders exactly on their base columns at `t`), `off` (the target of a leader is off its base column), Epochs | PROVED: over in time, or `HomeEnds` for one of the two leaders; `homeEndsEpochs` |
| `HomeEnds.cut`; `OutEnds.cut`; `EndLeaves.cut` | the residual | PROVED: contained in `HomeCuts`; `OutCuts`; `CutLeaves` |
| `outEnds_of` | `h : OutCuts` up to `T₁`, Open (no `ht`), Low, Epochs from `T₁` | PROVED: `OutEnds`; `1 + goneEpochs` |
| `endLeaves_of` | `h : CutLeaves` up to `T₁`, Open (no `ht`), Low, Epochs from `T₁` | PROVED: `EndLeaves`; `1 + goneEpochs` |
| **`rising_two_cutsEnd`** | Open (no `ht`), Eight, `h2` (exactly two colours), Low, `h : Rising` at `s`, Epochs | PROVED: `CutsEnd` at some `u`; `risingEndEpochs` |
| **`rising_cutsEnd`** | Open (no `ht`), Eight, Low, `h : Rising` at `s`, Epochs | PROVED: `Reunion`, `Plunge` or `CutsEnd` at some `u`; `risingEndEpochs` |
| `CutsEnd.old` | `h : CutsEnd`, Duo, `p`, `o` (`l'` is exactly at its end with its target outside) | PROVED: a follower is under way |
| **`cutsEnd_of`** | `h : Cuts` at `t`, Open (no `ht`), Hues, Low, Epochs | PROVED: `CutsEnd` at `t`; `1 + goneEpochs` |
| `course_level` | `k : Course`, Duo, `p`, `o` as above | PROVED: the target is at the height `H` |
| **`leaving_over`** | `S : Leaving` at `s`, Open (no `ht`), Hues, `P0` (the old target is outside and not above `H`), `P1` (it is less than `3/4` below `H`), Low, Epochs | PROVED: contradiction, so over in time; `1 + goneEpochs` |
| `leaving_next` | `S : Leaving`, Duo, Hues, `P0` | PROVED, one event |
| `settled_of` | `S : Leaving`, Duo, Hues | PROVED, one state |
| `row_under` | none | PROVED: numbers |
| **`high_ends`** | Open (no `ht`), Low, `o : Outward` (`l` does not go in), `p`, `z` (`l'` is outside and more than `3/4` above `y`, with its place and its target), `hg`, `gy` (the follower `g` rests at `y`), Epochs | PROVED: contradiction, so over in time; `J + (N + 2 + 1) + 1` |
| `High.ends` | `S : High` at `s`, Open (no `ht`), `hg`, Low, Epochs | PROVED: contradiction; `J + (N + 2 + 1) + 1` |
| `High.next` | `S : High`, Open, `hg` | PROVED, one event |
| `High.no_home` | `S : High`, Open, `hg` | PROVED, one state |
| `High.blind` | `S : High`, Duo | PROVED, one state |
| `Outward.move` | `h : Outward`, `hb : b ≠ 0`, `b0`, `b1`, `e1`, `e2` (`l` moves the part `β` of its way and keeps its target) | PROVED, one event |
| `Outward`, `High`, `Settled`, `CutsEnd`, `EndLeaves`, `OutEnds`, `HomeEnds`, `risingEndEpochs`, `homeEndsEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Proofs that are repeated.**  `leaving_next` and the frame of `leaving_over` repeat `Leaving.next` and `leaving_ends` of `SevenLastHomeOutCuts.lean`, which is accepted and was not changed; section 5 is its section 7 with the new state.

**Not covered here.**

* **`CutsEnd`**: what follows it, and whether it occurs after `Rising`.  Neither a state nor a run with it is given, nor a proof that there is none.  So item (1) (exactly two colours) and item (3) (more colours) of the task are open.  In `CutsEnd` there are left:
  `l'` strictly inside, whatever its target; `l'` at its end with an old target inside, or straight down (while its half does not hold `H`); `l'` at its end with an old target outside, and an old target of a follower that does not fit; `l'` at rest at its end, and an old target
  of a follower that does not fit.  If the half of `l` is not `Mixed`, the look may still be one of `l'` with a follower more than `1/4` below `H`; nothing new is proved for this half.
* `leaving_over` for a target of `l'` that is `3/4` or more below `H`, and for followers of one colour.  Neither occurs in `Cuts` after `Rising` (`course_level`; `Rising.hues`).
* **`Plunge`**: what follows it, and whether it occurs; its own task.
* **`Reunion`**: taken over from `SevenLastHomeOutHalf.lean`; its own task (7905).
* **`Inside`**: `Arrived` with the place or the target of `l` strictly inside, taken over as it is; its own task.
* **A false start** (`SomeFalse`), of either leader, taken over as it is; and `Falsely`, with the leaders `Apart` and the half of `l` not `Mixed`.
* **`OldFoll`**, an old target of a follower, taken over as it is; its own task.
* Whether `OutEnds` occurs at a first last step.
* **The target of `l'` strictly inside at `t`**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; its own task.  If the targets of both leaders are off their base columns, `HomeEnds` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns).
* **`n = 6`**, odd teams, case A2.1.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutCutsEnd

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenNoSink (looks_same)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLooseReturn (LastRise)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (Falsely goneEpochs)
open SevenLastHomeOutCalled (AllAt SomeFalse OldFoll)
open SevenLastHomeOutFalse (Mixed)
open SevenLastHomeOutHalfway (Apart)
open SevenLastHomeOutArrived (Rising Inside breaks_at)
open SevenLastHomeOutHalf (Reunion)
open SevenLastHomeOutLift (rank_ne)
open SevenLastHomeOutRegained (look_order no_signal_home signal_one)
open SevenLastHomeOutCuts

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f i j p : Fin w.1.n}
  {s t u v σ τ T T₁ N J : ℕ} {H B X β y : ℝ} {P : ℝ × ℝ}

/-! ## 1. `l'` outside and more than `3/4` above a follower that rests -/

/-- **`l` does not go in**: if it is outside, its target is as far outside as it, or `2/5` or more. -/
def Outward (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  0 < offs b (plc r α c t l).1 → min (2 / 5) (offs b (plc r α c t l).1) ≤ offs b (tgt r α c t l).1

/-- **`l'` is outside, `g` rests at the height `y`, and no homecoming to `y` can come**: `l'` is more than `3/4` above `y`; or more than `2/5` outside; or below `y`; or both leaders are `2/5` or more outside; each time with the target. -/
structure High (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' y : ℝ) (l l' g : Fin w.1.n) (t : ℕ) : Prop where
  out : 0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1
  rest : (plc r α c t g).2 = y ∧ (tgt r α c t g).2 = y
  other : Outward r α c b l t
  kind : (y + 3 / 4 < (plc r α c t l').2 ∧ y + 3 / 4 < (tgt r α c t l').2) ∨ (2 / 5 < offs b' (plc r α c t l').1 ∧ 2 / 5 < offs b' (tgt r α c t l').1) ∨
    ((plc r α c t l').2 < y ∧ (tgt r α c t l').2 < y) ∨
    ((2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1) ∧ 2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c t l).1)

/-- No homecoming in such a state. -/
theorem High.no_home (S : High r α c b b' y l l' g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : Fo r α c g) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', hH⟩
  have D := O.duo
  obtain rfl : y = H' := S.rest.1.symm.trans (hH.1 g (D.inner t hg))
  obtain ⟨⟨a1, a2⟩, a3⟩ := hH.2.1 b' l' (D.lead' t)
  rcases S.kind with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, h', -⟩
  · linarith
  · linarith
  · linarith
  · obtain ⟨⟨c1, c2⟩, c3⟩ := hH.2.1 b l (D.lead t)
    have o' := le_antisymm a2 h
    have o := le_antisymm c2 h'
    refine O.no_wait ht ⟨y + 1 / 10, fun β q hq => ?_, fun f hf => ?_⟩
    · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨o, by rw [c3, o]; norm_num⟩
      · exact ⟨o', by rw [a3, o']; norm_num⟩
    · rw [hH.1 f hf]; linarith

theorem High.blind (S : High r α c b b' y l l' g t) (D : Duo r α c e b b' l l') (p : Fin w.1.n) : ¬ Snd w.1.col (plc r α c t) p :=
  SevenMixed.out_not_snd (D.lead' t) S.out.1 D.b0' p

/-- `Outward` lasts through a move. -/
theorem Outward.move (h : Outward r α c b l t) (hb : b ≠ 0) (b0 : 0 ≤ β) (b1 : β ≤ 1) (e1 : plc r α c (t + 1) l = partWay (plc r α c t l) (tgt r α c t l) β)
    (e2 : tgt r α c (t + 1) l = tgt r α c t l) : Outward r α c b l (t + 1) := by
  have k : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix hb _ _ _
  intro h0
  rw [e2]
  rcases le_or_gt (2 / 5) (offs b (tgt r α c t l).1) with h1 | h1
  · exact (min_le_left _ _).trans h1
  refine (min_le_right _ _).trans ?_
  have h2 : offs b (plc r α c t l).1 ≤ offs b (tgt r α c t l).1 := by
    by_contra h2
    have h2 := not_le.1 h2
    rcases le_or_gt (offs b (plc r α c t l).1) 0 with h3 | h3
    · have := mul_nonneg b0 (sub_nonneg.2 h2.le)
      linarith
    · have := h h3
      rcases min_choice (2 / 5 : ℝ) (offs b (plc r α c t l).1) with h4 | h4 <;> rw [h4] at this <;> linarith
  rw [k]
  nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h2)]

/-- **`High` lasts.** -/
theorem High.next (S : High r α c b b' y l l' g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : Fo r α c g) : High r α c b b' y l l' g (t + 1) := by
  have D := O.duo
  have nh := S.no_home O ht hg
  obtain ⟨o1, o2⟩ := S.out
  -- the follower that rests
  have hrest : (plc r α c (t + 1) g).2 = y ∧ (tgt r α c (t + 1) g).2 = y := by
    obtain ⟨h1, h2⟩ := S.rest
    rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · rw [e2, e1]
      exact ⟨by show (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) = y; rw [h1, h2]; ring, h2⟩
    · rw [e1, SevenLastInsideOld.out_still O ht (D.inner t hg) hT (D.lead' t) o1]; exact ⟨h1, h1⟩
  -- the leader `l`
  have hother : Outward r α c b l (t + 1) := by
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · exact S.other.move D.b0 b0 b1 e1 e2
    · intro _; rw [e1]; exact (D.symm.bad_mono hl ⟨nh, S.blind D l⟩).1
  have far : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1 → 2 / 5 ≤ offs b (plc r α c (t + 1) l).1 ∧ 2 / 5 ≤ offs b (tgt r α c (t + 1) l).1 := fun h1 h2 => by
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]
      refine ⟨?_, h2⟩
      show 2 / 5 ≤ offs b (_ + β * (_ - _))
      rw [offs_mix D.b0]; nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
    · rw [e1]; exact ⟨h1, (le_min le_rfl h1).trans (D.symm.bad_mono hl ⟨nh, S.blind D l⟩).1⟩
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · -- `l'` moves
    have k1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    have k2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    refine ⟨⟨by rw [k1]; exact SevenGoodForever.lt_mix b0 b1 o1 o2, by rw [e2]; exact o2⟩, hrest, hother, ?_⟩
    rw [e2, k1, k2]
    rcases S.kind with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
    · exact .inl ⟨SevenGoodForever.lt_mix b0 b1 h1 h2, h2⟩
    · exact .inr (.inl ⟨SevenGoodForever.lt_mix b0 b1 h1 h2, h2⟩)
    · exact .inr (.inr (.inl ⟨SevenLastBadInside.mix_lt b0 b1 h1 h2, h2⟩))
    · exact .inr (.inr (.inr ⟨⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)], h2⟩, far h3 h4⟩))
  · -- `l'` looks
    obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨nh, S.blind D l'⟩
    refine ⟨by rw [e1]; exact ⟨o1, (lt_min (by norm_num) o1).trans_le m1⟩, hrest, hother, ?_⟩
    obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, q1, q2, -⟩ := breaks_at O ht hl nh (S.blind D l')
    have Wy : W ≤ y := (hW g (D.inner t hg)).trans S.rest.1.le
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    rw [e1] at far ⊢
    rcases S.kind with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, h3, h4⟩
    · have level : h₁ = (plc r α c t l').2 → (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := fun k => by rw [q2, k]; ring
      rcases hA with ⟨⟨a1, a2⟩, a3 | ⟨β', q, hq, a4, a5, -, -⟩⟩ | ⟨-, -, a3⟩ | ⟨a1, -, -⟩ | ⟨-, -, a3⟩ | ⟨⟨a1, a2⟩, -, a3, -⟩
      · exact .inl ⟨h, by rw [level a3]; exact h⟩
      · -- down to the other leader, which is at `2/5`
        rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        swap
        · exact absurd rfl a4
        have f2 : 2 / 5 ≤ offs β' (tgt r α c t q).1 := by
          have := S.other (by rw [a5]; norm_num)
          rwa [a5, min_self] at this
        exact .inr (.inr (.inr ⟨⟨a1.ge, by rw [q1, a2, a1]; norm_num⟩, far a5.ge f2⟩))
      · exact .inl ⟨h, by rw [level a3]; exact h⟩
      · linarith
      · exact .inl ⟨h, by rw [level a3]; exact h⟩
      · have a4 : 2 / 5 < offs b' (plc r α c t l').1 := by
          by_contra a4
          exact a2 ⟨lt_of_le_of_ne (not_lt.1 a4) a1, by linarith⟩
        exact .inr (.inl ⟨a4, by rw [q1, a3]; linarith⟩)
    · rcases hA with ⟨⟨a1, -⟩, -⟩ | ⟨a1, -⟩ | ⟨a1, -, -⟩ | ⟨⟨a1, -⟩, -⟩ | ⟨-, -, a3, -⟩
      · linarith
      · linarith
      · exact .inr (.inr (.inl ⟨by linarith, by linarith⟩))
      · linarith
      · exact .inr (.inl ⟨h, by rw [q1, a3]; linarith⟩)
    · exact .inr (.inr (.inl ⟨h, m2.trans_lt h⟩))
    · exact .inr (.inr (.inr ⟨⟨h, (le_min le_rfl h).trans m1⟩, far h3 h4⟩))

/-- **From `High` the start is over in time.** -/
theorem High.ends (S : High r α c b b' y l l' g s) (O : Opn r α c e b b' l l' T) (hg : Fo r α c g) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False := by
  have run : ∀ t, s ≤ t → t ≤ T → High r α c b b' y l l' g t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) hg
  exact SevenLastHomeAlone.blind_over (g := g) (y := y) (v := s) O hB hN hJ hg (fun τ a1 a2 => (run τ a1 a2).no_home O a2 hg) (fun τ a1 a2 _ => (run τ a1 a2).blind O.duo l')
    (fun τ a1 a2 => (run τ a1 a2).rest) hE

/-- **`l'` outside and more than `3/4` above a follower that rests**, place and target, while `l` does not go in: over in time.  Nothing is asked of the other followers. -/
theorem high_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (o : Outward r α c b l s) (p : 0 < offs b' (plc r α c s l').1 ∧ y + 3 / 4 < (plc r α c s l').2) (z : 0 < offs b' (tgt r α c s l').1 ∧ y + 3 / 4 < (tgt r α c s l').2)
    (hg : Fo r α c g) (gy : (plc r α c s g).2 = y ∧ (tgt r α c s g).2 = y) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False :=
  High.ends ⟨⟨p.1, z.1⟩, gy, o, .inl ⟨p.2, z.2⟩⟩ O hg hB hN hJ hE

/-! ## 2. `l'` at its end with its target outside, everything else in order: any colours -/

/-- **A follower rests on `H`, or on its row under `H`.** -/
def Settled (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) : Prop :=
  ∃ g, Fo r α c g ∧ (tgt r α c t g).2 = (plc r α c t g).2 ∧ ((plc r α c t g).2 = H ∨ (plc r α c t g).2 = rowOf w.1.col H g)

/-- **In a `Leaving` state a follower is `Settled`**, if the followers have two colours; one of them may be the only one that differs. -/
theorem settled_of (S : Leaving r α c b' H e l' P t) (D : Duo r α c e b b' l l') (hu : Hues r α c) : Settled r α c H t := by
  have tm := S.team
  have fo : ∀ {f}, Fo r α c f → Foll w.1.n (plc r α c t f).1 := fun hf => (D.inner t hf).foll
  have nl : ∀ {f}, Fo r α c f → f ≠ l' := fun hf => ne_of tm (fo hf) (D.lead' t)
  obtain ⟨f, f', hf, hf', hc⟩ := hu
  rcases S.order.1 with ⟨Sv, -⟩ | F
  · -- a service: at most one follower is under way
    have key : ∀ {f}, Fo r α c f → (tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f)) ∨
        (Own b (plc r α c t f).1 ∧ plc r α c t l = signalFor w.1.col (plc r α c t) b H f) := fun {f} hf => by
      rcases (Sv.foll f (fo hf)).2 with h | ⟨-, -, -, β, p, hp, ho, hs, -⟩
      · rw [Function.update_of_ne (nl hf)] at h; exact .inl h
      · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr ⟨ho, hs⟩
        · exact absurd hs (no_signal_home tm D.even hp.1 S.place (fo hf) ho)
    rcases key hf with h | h
    · exact ⟨f, hf, by rw [h.1], h.2⟩
    rcases key hf' with h' | h'
    · exact ⟨f', hf', by rw [h'.1], h'.2⟩
    exact absurd (congrArg w.1.col (signal_one tm (D.lead t).1 (fo hf) h.1 (fo hf') h'.1 h.2 h'.2)) hc
  · -- a final phase: the followers off their rows have one colour
    have eg : ∀ {f}, Fo r α c f → gap w.1.col (Function.update (tgt r α c t) l' (b', H)) H f = (tgt r α c t f).2 - rowOf w.1.col H f := fun hf => by
      unfold gap; rw [Function.update_of_ne (nl hf)]
    have main : ∀ {f}, Fo r α c f → ¬ (gap w.1.col (plc r α c t) H f ≠ 0 ∨ gap w.1.col (Function.update (tgt r α c t) l' (b', H)) H f ≠ 0) → Settled r α c H t := fun {f} hf h => by
      push Not at h
      obtain ⟨h1, h2⟩ := h
      rw [eg hf] at h2
      unfold gap at h1
      exact ⟨f, hf, by linarith, .inr (by linarith)⟩
    by_cases h : gap w.1.col (plc r α c t) H f ≠ 0 ∨ gap w.1.col (Function.update (tgt r α c t) l' (b', H)) H f ≠ 0
    · exact main hf' fun h' => hc ((F.order f (fo hf) h).1 f' (fo hf') h').symm
    · exact main hf h

/-- **One event**: `l'` stays at its end and the rest stays in order; or `l'` is outside, a follower is `Settled`, and `l` is not outside. -/
theorem leaving_next (S : Leaving r α c b' H e l' P t) (D : Duo r α c e b b' l l') (hu : Hues r α c) (P0 : 0 < offs b' P.1 ∧ P.2 ≤ H) :
    Leaving r α c b' H e l' P (t + 1) ∨ ((0 < offs b' (plc r α c (t + 1) l').1 ∧ P.2 ≤ (plc r α c (t + 1) l').2 ∧ (plc r α c (t + 1) l').2 ≤ H) ∧ tgt r α c (t + 1) l' = P ∧
      offs b (plc r α c (t + 1) l).1 ≤ 0 ∧ Settled r α c H (t + 1)) := by
  have tm := S.team
  by_cases hk : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hk
    obtain ⟨e0, e1, hT⟩ := D.look hi
    have il : i ≠ l' := by
      rintro rfl
      rw [S.aim, S.place] at e0
      have := P0.1
      rw [e0, offs_base D.b0'] at this
      exact lt_irrefl _ this
    have keep : ∀ k, k ≠ i → tgt r α c (t + 1) k = tgt r α c t k := fun k hk => by
      rcases D.one t k with ⟨β, -, -, -, h2⟩ | h'
      · exact h2
      · exact absurd (looks_same h'.1 hi) hk
    refine .inl ⟨by rw [e1]; exact S.place, by rw [keep l' il.symm]; exact S.aim, by rw [e1]; exact tm, ?_⟩
    have := look_order tm S.order hT (by rw [Function.update_of_ne il]; exact e0)
    rw [e1]
    convert this using 1
    funext k
    by_cases k1 : k = l'
    · subst k1; rw [Function.update_self, Function.update_of_ne il.symm, Function.update_self]
    · rw [Function.update_of_ne k1]
      by_cases k2 : k = i
      · subst k2; rw [Function.update_self]
      · rw [Function.update_of_ne k2, Function.update_of_ne k1, keep k k2]
  · push Not at hk
    have mv : ∀ k, ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ plc r α c (t + 1) k = partWay (plc r α c t k) (tgt r α c t k) s ∧ tgt r α c (t + 1) k = tgt r α c t k := fun k =>
      (D.one t k).resolve_right fun h => hk k h.1
    choose a a0 a1 ep et using mv
    obtain ⟨st, so⟩ := Service.inOrder_stop tm S.order (s := a) fun k => ⟨a0 k, a1 k⟩
    by_cases h0 : a l' = 0
    · left
      have pl : plc r α c (t + 1) l' = (b', H) := by
        rw [ep l', h0, S.place]
        exact Prod.ext (by show b' + 0 * (_ - b') = b'; ring) (by show H + 0 * (_ - H) = H; ring)
      have eX : (fun k => partWay (plc r α c t k) (Function.update (tgt r α c t) l' (b', H) k) (a k)) = plc r α c (t + 1) := by
        funext k
        by_cases k1 : k = l'
        · subst k1; rw [Function.update_self, S.place, mix_self, pl]
        · rw [Function.update_of_ne k1, ← ep k]
      rw [eX] at st so
      exact ⟨pl, by rw [et l']; exact S.aim, st, by rw [show tgt r α c (t + 1) = tgt r α c t from funext et]; exact so⟩
    · right
      have ap := lt_of_le_of_ne (a0 l') (Ne.symm h0)
      have ll : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (by rw [h]; exact (D.lead' t).2))
      have ey : (plc r α c (t + 1) l').2 = H + a l' * (P.2 - H) := by rw [ep l', S.aim, S.place]; rfl
      have q := mul_nonneg (a0 l') (sub_nonneg.2 P0.2)
      have q' := mul_nonneg (sub_nonneg.2 (a1 l')) (sub_nonneg.2 P0.2)
      refine ⟨⟨?_, by rw [ey]; linarith, by rw [ey]; linarith⟩, by rw [et l', S.aim], ?_, ?_⟩
      · rw [ep l', S.aim, S.place]
        show 0 < offs b' (b' + a l' * (P.1 - b'))
        rw [offs_mix D.b0', offs_base D.b0', zero_add, sub_zero]
        exact mul_pos ap P0.1
      · -- `l` alone is where the order puts it
        have el : partWay (plc r α c t l) (Function.update (tgt r α c t) l' (b', H) l) (a l) = plc r α c (t + 1) l := by rw [Function.update_of_ne ll, ← ep l]
        have := SevenLastLeft.order_in st so (l := l) (b := b) ⟨(D.lead t).1, by beta_reduce; rw [el]; exact (D.lead (t + 1)).2⟩ D.b0
        beta_reduce at this
        rwa [el] at this
      · obtain ⟨g, hg, h1, h2⟩ := settled_of S D hu
        have e1 : (plc r α c (t + 1) g).2 = (plc r α c t g).2 := by
          rw [ep g]; show (plc r α c t g).2 + a g * ((tgt r α c t g).2 - (plc r α c t g).2) = _; rw [h1]; ring
        exact ⟨g, hg, by rw [et g, h1, e1], by rw [e1]; exact h2⟩

/-- A row under `H` is `3/2` or more below `H`. -/
theorem row_under (H : ℝ) (g : Fin w.1.n) : rowOf w.1.col H g ≤ H - 3 / 2 := by
  have h : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  unfold rowOf row; linarith

/-- **`l'` exactly at its end with an old target outside, everything else in order for `H`: over in time**, any colours of the followers but one colour for all; one follower may be the only one that differs.  The target of `l'` is less than `3/4` below `H`. -/
theorem leaving_over (S : Leaving r α c b' H e l' P s) (O : Opn r α c e b b' l l' T) (hu : Hues r α c) (P0 : 0 < offs b' P.1 ∧ P.2 ≤ H) (P1 : H - 3 / 4 < P.2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  obtain ⟨x, x1, x2, -, x3, -⟩ := SevenLooseCut.next_look D E l'
  have all : ∀ t, s ≤ t → Leaving r α c b' H e l' P t ∨ ∃ τ, τ ≤ t ∧ ((0 < offs b' (plc r α c τ l').1 ∧ P.2 ≤ (plc r α c τ l').2 ∧ (plc r α c τ l').2 ≤ H) ∧ tgt r α c τ l' = P ∧
      offs b (plc r α c τ l).1 ≤ 0 ∧ Settled r α c H τ) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact .inl S
    | succ t ht ih =>
      rcases ih with h1 | ⟨τ, h1, h2⟩
      · exact (leaving_next h1 D hu P0).imp id fun h => ⟨t + 1, le_rfl, h⟩
      · exact .inr ⟨τ, by omega, h2⟩
  rcases all x x1 with h | ⟨τ, h1, ⟨h2, h3, h4⟩, h5, h6, g, hg, h7, h8⟩
  · have := h.place
    rw [x3, S.aim] at this
    have h0 := P0.1
    rw [this, offs_base D.b0'] at h0
    exact lt_irrefl _ h0
  have E' := epochs_earlier (by omega : τ ≤ u) hE
  rcases h8 with h8 | h8
  · exact out_ends O hB hN hJ ⟨h2, h4⟩ (by rw [h5]; exact P0) hg ⟨h8, h7.trans h8⟩ E'
  · have k := row_under (w := w) H g
    exact high_ends O hB hN hJ (fun h => absurd h (not_lt.2 h6)) ⟨h2, by linarith⟩ (by rw [h5]; exact ⟨P0.1, by linarith⟩) hg ⟨h8, h7.trans h8⟩
      (epochs_fewer E' (by unfold goneEpochs; omega))

/-! ## 3. The cut of `Cuts` -/

/-- On its course from `(b', H)` the target of `l'` can be outside only at the height `H`. -/
theorem course_level (k : Course r α c b' l' H t) (D : Duo r α c e b b' l l') (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1) : (tgt r α c t l').2 = H := by
  rcases k with ⟨f, hf, x, y, -, ⟨y0, -⟩, -, ey⟩ | k
  · rw [ey] at o
    exact absurd (ray_in D hf y0).1 (not_le.2 o)
  · rcases k.one with h | h
    · rw [h, p, offs_base D.b0'] at o; exact absurd o (lt_irrefl _)
    · rw [h, p]

/-- **The residual of `Cuts`, a condition on one state**: `Cuts`; and if `l'` is exactly at its end with its target outside, a pending target of a follower does not fit the service either.  `Cuts.fit` says so only if no follower is the only one that differs in colour. -/
structure CutsEnd (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  cuts : Cuts r α c b b' l l' H t
  fit : plc r α c t l' = (b', H) → 0 < offs b' (tgt r α c t l').1 → ¬ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', H)) H

/-- **`Cuts` is over in time, or it is `CutsEnd`** at the same time. -/
theorem cutsEnd_of (h : Cuts r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) t T) : CutsEnd r α c b b' l l' H t := by
  have D := O.duo
  refine ⟨h, fun p o V => ?_⟩
  have q := course_level h.course D p o
  exact leaving_over ⟨p, rfl, SevenLastMono.team_in D (by rw [h.spoilt.rest.1, offs_base D.b0]) (h.course.place D).1, V⟩ O hu ⟨o, q.le⟩ (by linarith) hB hN hJ hE

/-- **In `CutsEnd` with the target of `l'` outside, a follower is under way**, whatever the colours. -/
theorem CutsEnd.old (h : CutsEnd r α c b b' l l' H t) (D : Duo r α c e b b' l l') (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1) : ∃ j, Fo r α c j ∧ tgt r α c t j ≠ plc r α c t j := by
  by_contra hc
  push Not at hc
  have : Function.update (tgt r α c t) l' (b', H) = plc r α c t := funext fun j => by
    by_cases jl : j = l'
    · subst jl; rw [Function.update_self, p]
    rw [Function.update_of_ne jl]
    by_cases jo : j = l
    · subst jo; rw [h.cuts.spoilt.rest.2, h.cuts.spoilt.rest.1]
    refine hc j fun β hβ hw => ?_
    rcases D.third (t := 0) ⟨hβ, hw⟩ with ⟨-, k⟩ | ⟨-, k⟩
    exacts [jo k, jl k]
  exact h.fit p o (this ▸ h.cuts.spoilt.serv)

/-! ## 4. From `Rising` -/

/-- The epochs of `rising_cutsEnd`. -/
@[irreducible] def risingEndEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := risingCutsEpochs n κ ρ B J N S + (1 + goneEpochs J N)

/-- **From `Rising`: over in time, or a `Reunion`, or `Plunge`, or `CutsEnd`.** -/
theorem rising_cutsEnd (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (risingEndEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ ((∃ X, Reunion r α c b b' l l' X u) ∨ Plunge r α c b b' l l' H u ∨ CutsEnd r α c b b' l l' H u) := by
  unfold risingEndEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h0 := epochs_le hE₂
  obtain ⟨u, h1, h2, h3⟩ := rising_cuts (O.mono h0) n8 hB hN hJ h hE₁
  exact ⟨u, h1, h2.trans h0, h3.imp id (Or.imp id fun h3 => cutsEnd_of h3 O h.hues hB hN hJ (epochs_earlier h2 hE₂))⟩

/-- **With exactly two colours only `CutsEnd` is left.** -/
theorem rising_two_cutsEnd (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (risingEndEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ CutsEnd r α c b b' l l' H u := by
  unfold risingEndEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h0 := epochs_le hE₂
  obtain ⟨u, k1, k2, k3⟩ := rising_two_cuts (O.mono h0) n8 h2 hB hN hJ h hE₁
  exact ⟨u, k1, k2.trans h0, cutsEnd_of k3 O h.hues hB hN hJ (epochs_earlier k2 hE₂)⟩

/-! ## 5. The residual of case B with both leaders home -/

/-- **`CutLeaves` with `CutsEnd` in place of `Cuts`.** -/
def EndLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧
    (Inside r α c b b' l l' H τ ∨ (Hues r α c ∧ ((∃ X, Reunion r α c b b' l l' X τ) ∨ Plunge r α c b b' l l' H τ ∨ CutsEnd r α c b b' l l' H τ)))

/-- `EndLeaves` is contained in `CutLeaves`. -/
theorem EndLeaves.cut (h : EndLeaves r α c b b' l l' H s T) : CutLeaves r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun ⟨h4, h5⟩ => ⟨h4, h5.imp id (Or.imp id CutsEnd.cuts)⟩⟩

/-- `CutLeaves` up to `T₁`, and `1 + goneEpochs` more: `EndLeaves`. -/
theorem endLeaves_of (h : CutLeaves r α c b b' l l' H s T₁) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) T₁ T) : EndLeaves r α c b b' l l' H s T := by
  have h0 := epochs_le hE
  rcases h with ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3⟩
  · exact .inl ⟨τ, a1, a2.trans h0, a3⟩
  · exact .inr ⟨τ, a1, a2.trans h0, a3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id (Or.imp id fun k => cutsEnd_of k O hu hB hN hJ (epochs_earlier a2 hE))⟩⟩

/-- **`OutCuts` with `EndLeaves` in place of `CutLeaves`.** -/
structure OutEnds (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ EndLeaves r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      (Falsely r α c b b' l l' σ T ∧ Apart r α c l l' ∧ ¬ Mixed r α c b))

/-- `OutEnds` is contained in `OutCuts`. -/
theorem OutEnds.cut (h : OutEnds r α c b b' l l' X t T) : OutCuts r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3.cut⟩⟩, k'⟩) id⟩

/-- `OutCuts` up to `T₁`, and `1 + goneEpochs` more: `OutEnds`. -/
theorem outEnds_of (h : OutCuts r α c b b' l l' X t T₁) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) T₁ T) : OutEnds r α c b b' l l' X t T := by
  have h0 := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans h0⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, k⟩, k'⟩ | ⟨⟨H, h5, h6, τ, h7, h8, h9⟩, k2⟩
  · exact .inl ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, endLeaves_of a3 O hB hN hJ hE⟩⟩, k'⟩
  · exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans h0, h9⟩, k2⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutEnds`, or `InLess` as it is. -/
def HomeEnds (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutEnds r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeEnds` is contained in `HomeCuts`.** -/
theorem HomeEnds.cut (h : HomeEnds r α c b b' l l' t T) : HomeCuts r α c b b' l l' t T :=
  h.imp fun _ h => ⟨h.1, h.2.imp OutEnds.cut id⟩

/-- The epochs of `over_or_homeEnds`. -/
def homeEndsEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := homeCutsEpochs n κ ρ B J N S + (1 + goneEpochs J N)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeEnds` for one of the leaders.  This is `over_or_homeCuts` with `CutsEnd` in place of `Cuts`. -/
theorem over_or_homeEnds (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (homeEndsEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeEnds r α c b b' l l' t T ∨ HomeEnds r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeEndsEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_homeCuts D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outEnds_of h O hB hN hJ hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outEnds_of h O.symm hB.symm hN hJ hE₂) id⟩)

end time
end SevenLastHomeOutCutsEnd
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
