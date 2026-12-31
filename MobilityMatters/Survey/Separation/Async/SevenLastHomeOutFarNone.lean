module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutStaleStart
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFarNever

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: where the old targets of a `FarStart` come from

Hub task 8070, after 8049 (`SevenLastHomeOutFarNever.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result, a necessary condition for item (1)**: no item of the task is done in full.  It is still open whether a `FarStart` occurs in an open run.

An *old target* is one from a look before the present state.  A run is *open* up to `T` if the start is not over at any time up to `T`; "over in time" means that a run is not open for the given number of epochs.  In a **false start** (`FalseStart`) all followers are on `H`, both leaders are at their ends `(b, H)`,
`(b', H)`, and `l'` looks and has a good view, but `l` still has an old target straight below.  `FarStart` (7990) is a false start with an old target of a follower off `H`; `FarStartOld` (8033) is `NextStalledFar` (8013) written out; `FarNeverLeft` (8049) is what 8049 leaves of it.

## Results

1. **A far old target comes from a signal** (`farNone_below`).  At any time of an open run, if the target of a follower `f` is more than `1/2` below its place, then `f` obeyed a signal at some `v` before (`FarNoneSignal`): its own leader was strictly inside, exactly at a signal point, and the other followers of this half were on `Ξ` or on
their rows.  The target is still the one of that look.
2. **The leader that gave it has looked its way out before the false start**, and not before the signal if its target at the signal was still inside (`farNone_return`, `FarNoneExit`).  Both leaders are at their ends at a false start.  So this leader had, before, a look from strictly inside to a target that is not inside.  At this look it had a good view, or it was more than `3/4` above the lowest follower, or at least `2 κ + 2` below
all followers.
3. **Every false start has this history** (`farNone_trace`).  If no leader has made such a look before, all old targets are within `1/2` of `H` (`farNone_half`).
4. **One state** (`farNone_range`): at a false start all old targets are between `H - (κ + 1/2)` and `H + 1/2`.
5. **Residuals.**  `FarStartOld` is over in time or `FarNoneLeft` at this very time (`farNone_left_of`): `FarNeverLeft`, the range in 4, and the history in 3.  The states of `FarNeverLeft` that this takes out do not occur in an open run.  And **any** false start, without the conditions `there` and `here` of `FarStartOld`, is over in time or
`FarNoneFalse` (`farNone_false_of`): a `FarStart`, two colours of followers, none of the pins of 8033 and 8049, the range and the history.
6. **`FarStartOld` and `FarStart`** (`farNone_old_iff`): `FarStartOld` is `FarStart` with the two conditions `there` and `here`.  This is the name `FarStart`, not yet the name `NextStalledFar`.

## Why

* In an open run a follower that looks stays, or obeys a signal, or reads a final phase with both leaders on their base columns.  In a final phase it is within `1/4` of the row that it takes, and the target is within `1/4` of this row; so the target is within `1/2` of the place.  A move on the way down only shortens the distance.
* A leader leaves the inside only by a look: moves are straight.  In a break from inside, going straight down stays inside; only the level ways are left, and each has its condition on the heights.

## Status

PROVED: proved here in full, from the accepted files.  DEFINED: a definition.

*Open* is `O : Opn … T` (an admitted run, `n ≥ 5` even, at least two colours, a frame at the start, not over up to `T`).  *Follower* is `hf` (`f` is a follower).  *False* is `F : FalseStart` at `s`; *Now* is `ht : t ≤ T` or `hs : s ≤ T`.  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `M` over a robot), `hN`, `hJ`
(lower bounds for `N`, `J`).  *Lead* is `hp` (`p` is the leader of the base `β`).  `hE` gives the number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`farNone_trace`**, item (1), a necessary condition | False, Open, Now | PROVED: `FarNoneTrace` at `s` |
| **`farNone_half`** | False, Open, Now, `no` (no leader has a `FarNoneExit` before `s`), Follower | PROVED: the target is within `1/2` of `H` |
| **`farNone_range`** | False, Open, Now, Follower | PROVED: the target is between `H - (κ + 1/2)` and `H + 1/2` |
| **`farNone_left_of`** | `h : FarStartOld` at `s`, Open, Eight, Low, `hE` | PROVED: `FarNoneLeft` at `s`; `farStartEpochs` |
| **`farNone_false_of`** | False, Open, Eight, Low, `hE` | PROVED: `FarNoneFalse` at `s`; `farNoneEpochs` |
| `farNone_old_iff`, item (3) in part | none | PROVED: `FarStartOld` in terms of `FarStart` |
| `farNone_below` | Open, Follower, `t ≤ T`, the target is more than `1/2` below the place | PROVED: an obeyed signal before |
| `farNone_look` | Open, Now, Follower, `hl` (it looks) | PROVED: at most `1/2`, or an obeyed signal |
| `farNone_return` | Open, Follower, Lead, `hv` (inside at `v`), `hs` (not inside at `s`), `v ≤ s ≤ T` | PROVED: a `FarNoneExit` before `s`; not before `v`, if the target at `v` was inside |
| `farNone_pending` | Open, Follower, Lead, `h0` (at `v` not both: inside, with a target not inside) | PROVED: if so at a later `t ≤ T`, a `FarNoneExit` between |
| `farNone_exit_look` | Open, Now, Follower, Lead, `hl` (`p` looks), `h1` (inside), `h2` (the new target is not inside) | PROVED: `FarNoneExit` |
| `FarNoneSignal`, `FarNoneExit`, `FarNoneTrace`, `FarNoneLeft`, `FarNoneFalse`, `farNoneEpochs` | | DEFINED |

No theorem is only stated.  All of this is proof; no simulation, no search and no other computation was run for this file.

**Not covered here**, neither proved nor refuted:

* **Item (1)**: no admitted run with a `FarStart` is given, and it is not proved that there is none, with or without a first last step of case B before it.  The history in 3 is necessary, not sufficient.  By hand no run was found at `n = 8`; the sketch, a count of the wrong signals that one leader can give, is in the notes of task 8070 and is
  not a proof.
* **Old targets within `1/2` of `H`**: they can come from a final phase, and nothing is said about how the followers of two colours could all come to `H` after it.
* **Item (2)**: `FarNeverLeft` is not over in time by this file.  The range and the history take out only states that no open run reaches.
* **Item (3)**: `FarStartOld = NextStalledFar` is not a theorem of the library.  `SevenLastHomeOutNextStalled.lean` beside `SevenLastHomeOutFarStart.lean` gives an import closure of 253 files, over the limit of 250 of this task.  `FarNoneLeft` is not joined with `NextStalledHome` or `HomeNext`.
* **`Stalled` with the target of `l` strictly inside**: nothing is done here.
* **Strictness**: it is not shown that a run reaches one of the states that 8033 and 8049 take out.
* What 8013 leaves beside `NextStalledFar` is taken over: `Spoilt` and `Lifts`, `Stain` and `Lift`, `MeetsLeft`, `Back` with a `Misread`, and `InLess` (the target of `l'` strictly inside).
* **A leader off its base column at the first last step**, and case C (both targets on the base columns); **`n = 6`**; odd teams; case A2.1.
* The numbers of epochs are not sharp.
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

namespace SevenLastHomeOutFarNone

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix)
open SevenLastHomeOutLess (Fo Hues Two FalseStart)
open SevenLastHomeOutFalse (Sent servedEpochs)
open SevenLastHomeOutStaleStart (FarStart far_of_false)
open SevenLastHomeOutSomeFalse (startEpochs)
open SevenLastHomeOutFarStart (FarStartPinned FarStartOld farStartEpochs farStart_pinned_ends)
open SevenLastHomeOutFarNever (FarNeverPinned FarNeverLeft farNever_rise farNever_pinned_ends farNever_left_of)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f p : Fin w.1.n}
  {s t v T N J : ℕ} {H M β : ℝ}

/-! ## 1. Where an old target far below comes from -/

/-- **`f` obeys a signal at `v`**: it looks; its own leader `p`, with the base `β`, is strictly inside, exactly at the signal point for the column of `f` and some rank `k` under some `Ξ`; the other followers of this half are on `Ξ` or on their rows; and `f` goes down, at most to the row of rank `k`.
That `k` is the rank of `f` is not said. -/
def FarNoneSignal (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (v : ℕ) (f : Fin w.1.n) (β : ℝ) (p : Fin w.1.n) : Prop :=
  r.Looks v f ∧ Leads (plc r α c v) β p ∧ Own β (plc r α c v f).1 ∧ offs β (plc r α c v p).1 < 0 ∧ ∃ Ξ k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧
    plc r α c v p = sig w.1.n (palette w.1.col).card β Ξ (plc r α c v f).1 k ∧
    (∀ g, Foll w.1.n (plc r α c v g).1 → Own β (plc r α c v g).1 → g ≠ f → (plc r α c v g).2 = Ξ ∨ (plc r α c v g).2 = rowOf w.1.col Ξ g) ∧
    (plc r α c v f).2 ≤ Ξ ∧ row Ξ k ≤ (tgt r α c (v + 1) f).2 ∧ (tgt r α c (v + 1) f).2 ≤ (plc r α c v f).2

/-- **One look of a follower in an open run**: its target is at most `1/2` from its place, or it obeys a signal. -/
theorem farNone_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hf : Fo r α c f) (hl : r.Looks t f) :
    |(tgt r α c (t + 1) f).2 - (plc r α c t f).2| ≤ 1 / 2 ∨ ∃ β p, FarNoneSignal r α c t f β p := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi := D.inner t hf
  have stay : tgt r α c (t + 1) f = plc r α c t f → |(tgt r α c (t + 1) f).2 - (plc r α c t f).2| ≤ 1 / 2 := fun h => by rw [h, sub_self, abs_zero]; norm_num
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H, hH⟩ := hH
    obtain ⟨Q, σ, β, z, -, hQ, hs, -, -, hz, -⟩ := hT
    have hA := SevenSpan.pts_iff hQ
    rcases hs with ⟨-, H', -, ⟨-, hz'⟩ | ⟨hu, -⟩⟩ | ⟨no, -⟩
    · exact .inl (stay (by rw [hz, hz']; exact SevenSpan.way_self _ β))
    · exact absurd hi hu
    · exact absurd ⟨H - (plc r α c t f).2, (SevenOver.homeAt_iff hA).2 (by rwa [sub_add_cancel])⟩ no
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (stay (SevenLastInsideOld.out_still O ht hi hT (D.lead t) z))
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (stay (SevenLastInsideOld.out_still O ht hi hT (D.lead' t) z'))
  have tm := SevenLastMono.team_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi.foll hT with h | h | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, good, g1, g2, g3⟩
  · exact .inl (stay h)
  · rcases SevenLastFalls.look_read tm D.even hi.foll hT h with h | ⟨a, X, V, γ, v, g0, g1, ez, hs, -⟩
    · exact .inl (stay h)
    left
    have h1 := abs_le.1 V.own.1
    have h2 := abs_le.1 hs
    rw [ez, add_sub_cancel_left, abs_le]
    constructor <;> nlinarith
  · right
    have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi.foll) own hi.foll k1 k2).1
    rw [← hs] at sg
    exact ⟨β, p, hl, hp, own, sg, Ξ, k, k1, k2, hs, good, g1, g2, g3⟩

/-- **A target more than `1/2` below the place is the one of an obeyed signal**, at every time of an open run; `f` was then not lower than now, and has not looked since to another target. -/
theorem farNone_below (O : Opn r α c e b b' l l' T) (hf : Fo r α c f) : ∀ t ≤ T, (tgt r α c t f).2 < (plc r α c t f).2 - 1 / 2 →
    ∃ v < t, ∃ β p, FarNoneSignal r α c v f β p ∧ tgt r α c t f = tgt r α c (v + 1) f ∧ (plc r α c t f).2 ≤ (plc r α c v f).2 := by
  have D := O.duo
  intro t
  induction t with
  | zero => intro _ h; rw [O.idle] at h; linarith
  | succ t ih =>
    intro ht h
    rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have k : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + γ * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [e1]; rfl
      rw [e2, k] at h
      have le : (tgt r α c t f).2 ≤ (plc r α c t f).2 := by
        by_contra lt
        nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 (not_le.1 lt).le)]
      have down : (plc r α c (t + 1) f).2 ≤ (plc r α c t f).2 := by rw [k]; nlinarith [mul_nonneg b0 (sub_nonneg.2 le)]
      obtain ⟨v, v1, β, p, S, h1, h2⟩ := ih (by omega) (by rw [← k] at h; linarith)
      exact ⟨v, by omega, β, p, S, e2.trans h1, down.trans h2⟩
    · rw [e1] at h
      rcases farNone_look O (by omega) hf hl with k | ⟨β, p, S⟩
      · linarith [(abs_le.1 k).1]
      · exact ⟨t, by omega, β, p, S, rfl, by rw [e1]⟩

/-! ## 2. How the leader came out again -/

/-- **`p` leaves the inside by its look at `u`**: its place is strictly inside its base `β`, the new target is not, and either it has a good view, or, with `W` the least height of a follower, it is more than `3/4` above `W`, or at least `2 κ + 2` below `W`. -/
def FarNoneExit (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (u : ℕ) (β : ℝ) (p : Fin w.1.n) : Prop :=
  r.Looks u p ∧ offs β (plc r α c u p).1 < 0 ∧ 0 ≤ offs β (tgt r α c (u + 1) p).1 ∧
    (Snd w.1.col (plc r α c u) p ∨ ∃ W, ((∃ g, Inner w.1.n (plc r α c u g).1 ∧ (plc r α c u g).2 = W) ∧ ∀ g, Inner w.1.n (plc r α c u g).1 → W ≤ (plc r α c u g).2) ∧
      (W + 3 / 4 < (plc r α c u p).2 ∨ (plc r α c u p).2 ≤ W - 2 * (palette w.1.col).card - 2))

/-- **A look from inside to a target that is not inside is an exit** as described: from inside, a break that goes straight down stays inside. -/
theorem farNone_exit_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hf : Fo r α c f) (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (h1 : offs β (plc r α c t p).1 < 0)
    (h2 : 0 ≤ offs β (tgt r α c (t + 1) p).1) : FarNoneExit r α c t β p := by
  have D := O.duo
  refine ⟨hl, h1, h2, ?_⟩
  by_cases hS : Snd w.1.col (plc r α c t) p
  · exact .inl hS
  right
  have hb : β ≠ 0 := by rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> [exact D.b0; exact D.b0']
  obtain ⟨g, hg, low⟩ := (Finset.univ.filter fun g => Inner w.1.n (plc r α c t g).1).exists_min_image (fun g => (plc r α c t g).2) ⟨f, by simpa using D.inner t hf⟩
  have hg : Inner w.1.n (plc r α c t g).1 := by simpa using hg
  have low : ∀ j, Inner w.1.n (plc r α c t j).1 → (plc r α c t g).2 ≤ (plc r α c t j).2 := fun j hj => low j (by simpa using hj)
  refine ⟨_, ⟨⟨g, hg, rfl⟩, low⟩, ?_⟩
  obtain ⟨o₁, h₁, γ, -, -, B, ho, -, -⟩ := SevenLastHomeOutArrived.breaks_look D.n5 hp hb (D.look hl).2.2 (fun ⟨H, hH⟩ => absurd (hH.2.1 β p hp).1.1 (not_le.2 h1)) (O.no_wait ht) hS ⟨g, hg, rfl⟩ low
  rcases B with ⟨⟨k, -⟩, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨⟨-, k⟩, -⟩ | ⟨-, -, k, -⟩
  · linarith
  · linarith
  · exact .inr k
  · exact .inl k
  · rw [k, sub_self, mul_zero, add_zero] at ho
    linarith

/-- **A leader inside with a target that is not inside has looked its way out**, at or after `v`, if this was not yet so at `v`. -/
theorem farNone_pending (O : Opn r α c e b b' l l' T) (hf : Fo r α c f) (hp : ∀ t, Leads (plc r α c t) β p) (h0 : ¬ (offs β (plc r α c v p).1 < 0 ∧ 0 ≤ offs β (tgt r α c v p).1)) :
    ∀ t, v ≤ t → t ≤ T → offs β (plc r α c t p).1 < 0 → 0 ≤ offs β (tgt r α c t p).1 → ∃ u, v ≤ u ∧ u < t ∧ FarNoneExit r α c u β p := by
  have D := O.duo
  have hb : β ≠ 0 := by rcases D.third (hp 0) with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> [exact D.b0; exact D.b0']
  intro t hv
  induction t, hv using Nat.le_induction with
  | base => exact fun _ h1 h2 => (h0 ⟨h1, h2⟩).elim
  | succ t hv ih =>
    intro ht h1 h2
    rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2] at h2
      have k : offs β (plc r α c (t + 1) p).1 = offs β (plc r α c t p).1 + γ * (offs β (tgt r α c t p).1 - offs β (plc r α c t p).1) := by rw [e1]; exact offs_mix hb _ _ _
      have h3 : offs β (plc r α c t p).1 < 0 := by
        by_contra no
        rw [k] at h1
        nlinarith [mul_nonneg b0 h2, mul_nonneg (sub_nonneg.2 b1) (not_lt.1 no)]
      obtain ⟨u, u1, u2, E⟩ := ih (by omega) h3 h2
      exact ⟨u, u1, by omega, E⟩
    · rw [e1] at h1
      exact ⟨t, hv, by omega, farNone_exit_look O (by omega) hf (hp t) hl h1 h2⟩

/-- **A leader that is inside at `v` and not inside at `s` has looked its way out before `s`**; and not before `v`, if its target at `v` was still inside. -/
theorem farNone_return (O : Opn r α c e b b' l l' T) (hf : Fo r α c f) (hp : ∀ t, Leads (plc r α c t) β p) (hv : offs β (plc r α c v p).1 < 0) (hs : 0 ≤ offs β (plc r α c s p).1)
    (vs : v ≤ s) (sT : s ≤ T) : ∃ u < s, FarNoneExit r α c u β p ∧ (offs β (tgt r α c v p).1 < 0 → v ≤ u) := by
  have D := O.duo
  have hb : β ≠ 0 := by rcases D.third (hp 0) with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> [exact D.b0; exact D.b0']
  have start : ¬ (offs β (plc r α c 0 p).1 < 0 ∧ 0 ≤ offs β (tgt r α c 0 p).1) := by rw [O.idle]; exact fun h => absurd h.2 (not_le.2 h.1)
  have get : ∀ t, v ≤ t → t ≤ T → offs β (plc r α c t p).1 < 0 → 0 ≤ offs β (tgt r α c t p).1 → ∃ u < t, FarNoneExit r α c u β p ∧ (offs β (tgt r α c v p).1 < 0 → v ≤ u) := fun t h1 h2 h3 h4 => by
    by_cases k : offs β (tgt r α c v p).1 < 0
    · obtain ⟨u, u1, u2, E⟩ := farNone_pending O hf hp (fun h => absurd h.2 (not_le.2 k)) t h1 h2 h3 h4
      exact ⟨u, u2, E, fun _ => u1⟩
    · obtain ⟨u, -, u2, E⟩ := farNone_pending O hf hp start t (Nat.zero_le _) h2 h3 h4
      exact ⟨u, u2, E, fun h => absurd h k⟩
  have key : ∀ t, v ≤ t → t ≤ T → offs β (plc r α c t p).1 < 0 ∨ ∃ u < t, FarNoneExit r α c u β p ∧ (offs β (tgt r α c v p).1 < 0 → v ≤ u) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl hv
    | succ t ht ih =>
      intro tT
      rcases ih (by omega) with h | ⟨u, u1, h⟩
      swap
      · exact .inr ⟨u, by omega, h⟩
      by_contra no
      push Not at no
      obtain ⟨n1, n2⟩ := no
      rcases D.one t p with ⟨γ, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · have k : offs β (plc r α c (t + 1) p).1 = offs β (plc r α c t p).1 + γ * (offs β (tgt r α c t p).1 - offs β (plc r α c t p).1) := by rw [e1]; exact offs_mix hb _ _ _
        rcases lt_or_ge (offs β (tgt r α c t p).1) 0 with q | q
        · rw [k] at n1
          rcases eq_or_lt_of_le b0 with rfl | b0
          · linarith
          · nlinarith [mul_pos b0 (neg_pos.2 q), mul_nonneg (sub_nonneg.2 b1) (neg_pos.2 h).le]
        · obtain ⟨u, u1, E, h'⟩ := get t ht (by omega) h q
          obtain ⟨m1, m2⟩ := n2 u (by omega) E
          exact absurd (h' m1) (not_le.2 m2)
      · rw [e1] at n1; linarith
  exact (key s vs sT).resolve_left (not_lt.2 hs)

/-! ## 3. False starts -/

/-- **The history of a false start at `s`**: every follower `f` with an old target more than `1/2` below `H` obeyed a signal at some `v < s`, this target is the one of that look, and the leader `p` that gave it has looked its way out of the inside at some `u < s`; `u` is not before `v` if the target of `p` at `v` was still inside (otherwise `u` may be before `v`). -/
def FarNoneTrace (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (s : ℕ) : Prop :=
  ∀ f, Fo r α c f → (tgt r α c s f).2 < H - 1 / 2 → ∃ v < s, ∃ β p, FarNoneSignal r α c v f β p ∧ tgt r α c s f = tgt r α c (v + 1) f ∧ H ≤ (plc r α c v f).2 ∧
    ∃ u < s, FarNoneExit r α c u β p ∧ (offs β (tgt r α c v p).1 < 0 → v ≤ u)

/-- **Every false start of an open run has this history.** -/
theorem farNone_trace (F : FalseStart r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (hs : s ≤ T) : FarNoneTrace r α c H s := by
  have D := O.duo
  intro f hf h
  obtain ⟨-, pH, p1, p1', -, -⟩ := F
  have pf : (plc r α c s f).2 = H := pH f (D.inner s hf)
  obtain ⟨v, vs, β, p, S, h1, h2⟩ := farNone_below O hf s hs (by rw [pf]; exact h)
  have base : (∀ t, Leads (plc r α c t) β p) ∧ 0 ≤ offs β (plc r α c s p).1 := by
    rcases D.third S.2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨D.lead, by rw [p1]; exact (offs_base D.b0).ge⟩
    · exact ⟨D.lead', by rw [p1']; exact (offs_base D.b0').ge⟩
  exact ⟨v, vs, β, p, S, h1, by rw [← pf]; exact h2, farNone_return O hf base.1 S.2.2.2.1 base.2 vs.le hs⟩

/-- **At a false start every old target of a follower is within `1/2` of `H`, if no leader has looked its way out of the inside before**; so this holds if no leader was ever strictly inside at one of its own looks. -/
theorem farNone_half (F : FalseStart r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (hs : s ≤ T) (no : ∀ u < s, ∀ β p, Leads (plc r α c u) β p → ¬ FarNoneExit r α c u β p)
    (hf : Fo r α c f) : |(tgt r α c s f).2 - H| ≤ 1 / 2 := by
  have D := O.duo
  have pf : (plc r α c s f).2 = H := F.2.1 f (D.inner s hf)
  have up := farNever_rise O hf s hs
  rw [abs_le]
  refine ⟨?_, by linarith⟩
  by_contra k
  obtain ⟨v, -, β, p, S, -, -, u, us, E, -⟩ := farNone_trace F O hs f hf (by linarith)
  refine no u us β p ?_ E
  rcases D.third S.2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact D.lead u
  · exact D.lead' u

/-- **A condition on one state that every false start of an open run meets**: no old target of a follower is more than `κ + 1/2` below `H` or more than `1/2` above it. -/
theorem farNone_range (F : FalseStart r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (hs : s ≤ T) (hf : Fo r α c f) :
    H - ((palette w.1.col).card + 1 / 2) ≤ (tgt r α c s f).2 ∧ (tgt r α c s f).2 ≤ H + 1 / 2 := by
  have pf : (plc r α c s f).2 = H := F.2.1 f (O.duo.inner s hf)
  refine ⟨?_, by have := farNever_rise O hf s hs; rwa [pf] at this⟩
  rcases lt_or_ge (tgt r α c s f).2 (H - 1 / 2) with h | h
  · obtain ⟨v, -, β, p, ⟨-, -, -, -, Ξ, k, -, k2, -, -, g1, g2, -⟩, h1, h2, -⟩ := farNone_trace F O hs f hf h
    have k2 : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
    unfold row at g2
    rw [h1]; linarith
  · have : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    linarith

/-- **`FarStartOld` is `FarStart` with the two conditions on the followers that are not `Near`** (these are the fields `there` and `here` of `NextStalledFar`, which cannot be imported here within the limit). -/
theorem farNone_old_iff : FarStartOld r α c b b' l l' H t ↔ FarStart r α c b b' l l' H t ∧
    (Hues r α c → ∃ f, Fo r α c f ∧ ¬ SevenLastHomeOutLess.Near r α c H t f ∧ ¬ Sent r α c b' H t f) ∧
    (Hues r α c → ∃ f, Fo r α c f ∧ ¬ SevenLastHomeOutLess.Near r α c H t f ∧ ¬ Sent r α c b H t f) :=
  ⟨fun h => ⟨h.far, h.there, h.here⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **What is left of `FarStartOld`**: `FarNeverLeft`, with all old targets in the range of `farNone_range` (these two fields are conditions on one state), and the history of the targets far below. -/
structure FarNoneLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  left : FarNeverLeft r α c b b' l l' H t
  range : ∀ f, Fo r α c f → H - ((palette w.1.col).card + 1 / 2) ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ H + 1 / 2
  trace : FarNoneTrace r α c H t

/-- **`FarStartOld` is over in time, or it is `FarNoneLeft` at this very time.** -/
theorem farNone_left_of (h : FarStartOld r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c M l l')
    (hN : M + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : M + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (farStartEpochs w.1.n J N (SevenStartEnds.size δ w.1)) s T) : FarNoneLeft r α c b b' l l' H s :=
  ⟨farNever_left_of h O n8 hB hN hJ hE, fun _ hf => farNone_range h.far.1 O (epochs_le hE) hf, farNone_trace h.far.1 O (epochs_le hE)⟩

/-- **What is left of any false start**, whatever its history: a `FarStart`, two colours of followers, none of the pins of 8033 and 8049, all old targets in the range, and the history of its targets far below. -/
structure FarNoneFalse (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  far : FarStart r α c b b' l l' H t
  hues : Hues r α c
  loose : ¬ FarStartPinned r α c b H t
  least : ¬ FarNeverPinned r α c b H t
  range : ∀ f, Fo r α c f → H - ((palette w.1.col).card + 1 / 2) ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ H + 1 / 2
  trace : FarNoneTrace r α c H t

/-- The epochs of `farNone_false_of`. -/
def farNoneEpochs (n J N S : ℕ) : ℕ := startEpochs J N S + farStartEpochs n J N S

/-- **Any false start is over in time, or it is `FarNoneFalse` at this very time.** -/
theorem farNone_false_of (F : FalseStart r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c M l l')
    (hN : M + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : M + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (farNoneEpochs w.1.n J N (SevenStartEnds.size δ w.1)) s T) : FarNoneFalse r α c b b' l l' H s := by
  unfold farNoneEpochs at hE
  have h1 := epochs_fewer hE (Nat.le_add_right _ _)
  have h2 := epochs_fewer hE (Nat.le_add_left _ _)
  unfold farStartEpochs at h2
  have h3 := epochs_fewer h2 (Nat.le_add_left _ _)
  refine ⟨far_of_false O n8 hB hN hJ F h1, ?_, fun k => farStart_pinned_ends F k O hB hN hJ h3, fun k => farNever_pinned_ends F k O hB hN hJ h3,
    fun _ hf => farNone_range F O (epochs_le hE) hf, farNone_trace F O (epochs_le hE)⟩
  by_contra hu
  exact SevenLastHomeOutJarred.jarred_hue_ends O n8 hB hN hJ hu (epochs_fewer h2 (Nat.le_add_right _ _))

end SevenLastHomeOutFarNone

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
