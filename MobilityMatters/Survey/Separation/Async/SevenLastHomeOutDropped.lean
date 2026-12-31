module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutSkewed

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `Dropped` is over in time

Hub task 7941, after 7924 (`SevenLastHomeOutSkewed.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Items (1) and (2) of the task in full**: from every `Dropped` state the start is over in time, wherever `l'` is and wherever it heads.

**`Dropped`** (7924), a condition on one state: `l` rests exactly at `(b, H)` and looks; its followers rest on `H`; a follower `f` of the half of `l'` is exactly on its own row under `H` with an old target strictly below this row; and all else is in order for a
service on `H`, but perhaps the old target of `l'`, and then `l'` is exactly at `(b', H)` and this target is not inside.  An *old target* is one from a look before the present state.  A leader is *outside* if it is off its base column on the side away from the
followers, *inside* if it is off on the other side.

## Results

1. **`dropped_ends`**: if there is a `Dropped` state at `s`, the start is over within `heldEpochs J N` epochs from `s` (stated as: not over up to `T` and so many epochs from `s` to `T` is a contradiction).  No case is left: `l'` inside or heading inside is
   covered too.  At the `Dropped` state itself the start is not over (`dropped_not_over`), so this is not a statement about states that are over already.
2. **`falsely_ends`**: a leader that drops off a homecoming with a false start after it (`Falsely` of `SevenLastHomeOutBack.lean`) is over in time.
3. **The residual of case B with both leaders home** (`over_or_homeMet`): over in time, or `HomeMet`, which is `HomeDropped` without its case `Dropped`.  Left are `Called` at the first look of `l'` at a homecoming after a last step, and `InLess`.  `HomeMet`
   implies `HomeDropped` at the same times (`HomeMet.homeDropped`).

## Why

* **`f` leaves its row within one epoch.**  Its target is not its place, so it cannot look before it has moved.  Until then all but the old targets stays in order (`Aged`); or `l'` leaves `(b', H)` first on its old target, outside, above or below (`Bides`).  In
  `Bides` a good view of a leader is a final view for `H` with all followers on their rows, so nothing new begins (`Bides.good_view`).
* **Once `f` is below its row, place and target, it stays below it.**  A call only lowers it, and a reading as the colour of the leaders ends near their row under the level read, which is strictly below the row of `f` (`Slack.low_look`).
* **Then `l` has no good view any more** (`Slack.sunk_blind`), whatever `l'` does.  In a service on `X` one of two resting followers of the half of `l` gives `X = H`, since `l` is not lower than `H - 1/3`; but `f` is below its row under `H`.  In a final view for
  `X` only the colour of a leader can call, and only `l` itself is seen with an open colour; so the half of `l` is not above its rows and `f` is not below its row, which gives `X = H` and `f` on its row.
* **A leader that is blind for so long ends the start** (`SevenLastHomeAlone.blind_over`, used for `l`): a follower of its half rests all the time, and there is no homecoming.
* What is kept for `l` and its half all the time is `Slack`: the leader on a `Lane` for one follower `f₁`, the other followers of its half at rest on `H` or on their rows, `f` not above its row.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is
`n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s`
on before `t`).  *Home* is `home`, `home'` (both leaders on their base columns at `t`), *Read* is `R : Reads` at `t`.  *Stand* is `K : Stand` (what is fixed since the `Lift`: the leaders share a colour no follower has, the half of `l` has one colour, that of
`g`, and some follower has another).  *Other* is `hf : InHalf r α c b' f` (`f` is a follower of the half of `l'`).  *Calm* is `hH` (no homecoming now).  `hE` is the number of epochs, given in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeMet`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeMet` for one of the two leaders; `allMetEpochs` |
| **`over_or_outMet`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutMet`; `allMetEpochs` |
| **`OutMet.outDropped`**; **`HomeMet.homeDropped`** | `h`, the smaller residual | PROVED: the residual of 7924 |
| `met_of_called` | Open (no `ht`), Eight, Low, `h : OutCalled` up to `T₁`, `hE` from `T₁` | PROVED: `OutMet`; `fallEpochs` |
| **`falsely_ends`** | Open (no `ht`), Eight, Low, `h : Falsely` at `σ`, `hE` | PROVED: a contradiction, so over in time; `fallEpochs` |
| **`dropped_ends`** | `h : Dropped` at `s`, Open (no `ht`), Low, `hE` | PROVED: a contradiction, so over in time; `heldEpochs` |
| **`dropped_not_over`** | `h : Dropped`, Duo | PROVED, one state |
| `aged_of_dropped` | `h : Dropped`, Duo | PROVED: Stand and `Aged`, one state |
| `Aged.ends` | `S : Aged` at `s`, Open (no `ht`), Stand, Other, Low, `hE` | PROVED: a contradiction; `heldEpochs` |
| `Aged.next` | `S : Aged`, Open, Stand, Other | PROVED: `Aged`; or `Slack` with `f` below its row; or `Bides` with `l'` as `Above` or `Under` says; one event |
| `Aged.slack` | `S : Aged`, Duo, Stand, Other | PROVED: `Slack`, and `Bides` if `l'` is at `(b', H)` with a target not inside; one state |
| `half_of_order` | Duo, Stand, `tm : Team`, `od : InOrder` for targets `y`, `yl`, `yj` (`y` is the target for `l` and its half), `hi` (`l` is not lower than `H - 1/3`) | PROVED, one state |
| `ray_disc` | Duo, `hf` (`f` is in the half of `l`), `s0`, `s1` (`0 ≤ s ≤ 1`) | PROVED: numbers |
| `Bides.other_next` | `S : Bides` at `t`, Open, Stand, Other, `S' : Bides` at `t + 1`, `A` (`Above` or `Under` at `t`) | PROVED: `Above` or `Under`; one event |
| **`Bides.next`** | `S : Bides`, Open, Stand, Other, `q` (at a good look `l'` is not at the height `H`, or all followers are on their rows) | PROVED: `Slack`, and `Bides` or `f` below its row; one event |
| **`Bides.good_view`** | `S : Bides`, Duo, Stand, Other, `q` (as above, now), `hp` (`p` is a leader), `hS` (its view is good) | PROVED, one state |
| `Bides.no_home` | `S : Bides`, Duo, Stand, Other | PROVED: no homecoming, one state |
| `above_good` | `A : Above`, Duo, `hS` (a good view) | PROVED: `l'` is not at the height `H`, one state |
| **`Slack.sunk_ends`** | `S : Slack` at `s`, Open (no `ht`), Stand, Other, `h : Sunk` (`f` is below its row, place and target), Low, `hE` | PROVED: a contradiction; `J + (N + 2 + 1) + 1` |
| `Slack.sunk_next` | `S : Slack`, Open, Stand, Other, `h : Sunk` | PROVED: `Slack` and `Sunk`, one event |
| **`Slack.sunk_blind`** | `S : Slack`, Duo, Stand, Other, `h : Sunk` | PROVED: no good view of `l`, one state |
| `Slack.sunk_no_home` | `S : Slack`, Duo, Stand, `hf` (`f` is a follower), `h : Sunk` | PROVED: no homecoming, one state |
| `Slack.step` | `S : Slack`, Open, Stand, Other, `hH` (no homecoming if a robot looks), `good` (what a good look of `l` gives) | PROVED: `Slack`, one event |
| `Slack.lead_bad` | `S : Slack`, Open, `hf` (`f` is a follower), Calm, `hl`, `hS` (a bad look of `l`) | PROVED, one look |
| `Slack.low_look` | `S : Slack`, Open, Stand, Other, Calm, `hl` (`f` looks) | PROVED, one look |
| `Slack.look` | `S : Slack`, Open, Stand, Other, Calm, `hi`, `fi`, `hl` (the follower `i ≠ f` looks), `q` (`i` is in the half of `l`, or `l'` is not inside) | PROVED, one look |
| `Slack.still` | as `Slack.look`, `i1 : i ≠ f₁`, `h` (`i` is on `H` or on its row) | PROVED: it stays, one look |
| **`Slack.view`** | `S : Slack`, Duo, Stand, Other, `hp` (`p` is a leader), `hS` (its view is good), `q` (`p` is `l`, or `f` is on its row) | PROVED: the level is `H` and `f` is on its row, one state |
| `final_sign` | Duo, `A : Apart`, `tm : Team`, `hp` (`p` is a leader), `hF` (its view is final for `X`), `hj` (`j` is a follower) | PROVED, one state |
| `Slack.high_half` | `S : Slack`, Stand, `hj`, `h` (`j ≠ f₁` is in the half of `l`) | PROVED, one state |
| `row_top` | Stand, `hf` (`f` is a follower) | PROVED: numbers |
| `half_ne` | Duo, `hj`, `hf` (robots of the two halves) | PROVED |
| `disc_high` | `h : Disc` | PROVED: numbers |
| `Slack`, `Bides`, `Aged`, `OutMet`, `HomeMet`, `fallEpochs`, `allMetEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **`Called`**, with an old target of a follower or of `l`: the only case left in `OutMet`, taken over from `SevenLastHomeOutBack.lean` as it is; it is its own task.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeMet` is stated for one only.
* **Item (3) of the task**: no admitted run that reaches `Dropped` is given, nor a proof that there is none.  So `dropped_ends` might be about states that do not occur.  The same holds for `Halfway` and `Lift` at a first last step.
* That `HomeMet` is strictly smaller than `HomeDropped` is not proved; for this a run that reaches `Dropped` would be needed.
* **A leader off its base column at `t`**, and case C of the reduction (both targets on the base columns).
* **`n = 6`**, odd teams, case A2.1.
* The numbers of epochs are not sharp.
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

namespace SevenLastHomeOutDropped

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy mem_seenBy)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutBack (OutCalled Falsely)
open SevenLastHomeOutHalfway
open SevenLastHomeOutLift
open SevenLastHomeOutRegained
open SevenLastHomeOutStale
open SevenLastHomeOutSkewed (Dropped OutDropped HomeDropped Sunk dropAllEpochs falsely_or_dropped lead_ne)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g i j p f f₁ : Fin w.1.n}
  {s t σ T T₁ N J : ℕ} {H B X Z β : ℝ} {y : Fin w.1.n → ℝ × ℝ} {a : Fin w.1.m} {P sg : ℝ × ℝ}

/-! ## 1. The state while `f` is not above its row -/

/-- **What is kept for `l` and its half**, whatever `l'` does: `l` is on a `Lane` for the follower `f₁` of its half, not lower than `H - 1/3` as long as it is not outside; the other followers of its half rest on `H` or on their rows under `H`;
and the follower `f` is not above its row under `H`, place and target. -/
structure Slack (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l f₁ f : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  lane : Lane b H (signalFor w.1.col (plc r α c 0) b H f₁) (plc r α c t l) (tgt r α c t l)
  out : 0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1
  high : 0 < offs b (plc r α c t l).1 ∨ (H - 1 / 3 ≤ (plc r α c t l).2 ∧ H - 1 / 3 ≤ (tgt r α c t l).2)
  half : InHalf r α c b f₁
  rest : ∀ j, InHalf r α c b j → j ≠ f₁ → tgt r α c t j = plc r α c t j ∧ ((plc r α c t j).2 = H ∨ (plc r α c t j).2 = rowOf w.1.col H j)
  low : (plc r α c t f).2 ≤ rowOf w.1.col H f ∧ (tgt r α c t f).2 ≤ rowOf w.1.col H f

theorem half_ne (D : Duo r α c e b b' l l') (hj : InHalf r α c b j) (hf : InHalf r α c b' f) : j ≠ f := fun h =>
  D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e f, (e f).2, Settle.inner_at D.n5 (D.cells 0) hf.1⟩ (h ▸ hj.2) hf.2)

theorem disc_high (h : Disc b H sg P) : H - 1 / 3 ≤ P.2 := by nlinarith [h.1, sq_nonneg (offs b P.1)]

/-- **Who is off its row in a final view of the leader `p`**, while the leaders are `Apart`: below it only in the half of `p`, above it only in the other half. -/
theorem final_sign (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X)
    (hj : Fo r α c j) : |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 ∧
      ((gap w.1.col (plc r α c t) X j ≤ 0 ∧ Own β (plc r α c t j).1) ∨ (0 ≤ gap w.1.col (plc r α c t) X j ∧ ¬ Own β (plc r α c t j).1)) := by
  have fj := (D.inner t hj).foll
  have jp : j ≠ p := ne_of tm fj hp
  refine ⟨(hF.1 _ (mem_seenBy (a := a) (col := w.1.col) (x := plc r α c t) jp) fj).1, ?_⟩
  by_cases h0 : gap w.1.col (plc r α c t) X j = 0
  · by_cases ho : Own β (plc r α c t j).1
    · exact .inl ⟨h0.le, ho⟩
    · exact .inr ⟨h0.ge, ho⟩
  obtain ⟨β', q, hq, hc, -, hd⟩ := SevenSeenInside.final_off hF (D.inner t hj) jp fun h => h0 (by rw [← SevenSeenOver.lev_gap, h, sub_self])
  have lg := SevenSeenOver.lev_gap (col := w.1.col) (x := plc r α c t) (i := j) (Ξ := X)
  by_cases qp : q = p
  · subst qp
    obtain rfl : β' = β := wide_unique D.n5 hq.1 hp.1 hq.2 hp.2
    exact hd.imp (fun h => ⟨by linarith [h.1], h.2⟩) fun h => ⟨by linarith [h.1], h.2⟩
  · rw [ite_eq_right qp] at hc
    exact absurd (hc.symm.trans (lead_col D A hq)) (A.2 j hj)

/-- **A good view has the level `H`, and `f` is exactly on its row**: for each good view of `l`; and for `l'` if `f` is on its row. -/
theorem Slack.view (S : Slack r α c b l f₁ f H t) (D : Duo r α c e b b' l l') (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p)
    (q : p = l ∨ (plc r α c t f).2 = rowOf w.1.col H f) :
    (plc r α c t f).2 = rowOf w.1.col H f ∧ ∃ a, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) H ∨ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) H := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have fo : ∀ {j}, Fo r α c j → Foll w.1.n (plc r α c t j).1 := fun hj => (D.inner t hj).foll
  have hl := (S.high.resolve_left (not_lt.2 z)).1
  obtain ⟨G, mG, G1, -⟩ := other K f₁ f₁
  obtain ⟨G', mG', G1', GG⟩ := other K f₁ G
  have low := S.low.1
  have nob : ∀ {j}, InHalf r α c b j → ¬ Own b' (plc r α c t j).1 := fun hj h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (fo hj.1)) (own_at D hj) h)
  have nof : ¬ Own b (plc r α c t f).1 := fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (fo hf.1)) h (own_at D hf))
  obtain ⟨a, -, -, X, hI | hF⟩ := hS
  · obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
    have fX : rowOf w.1.col X f ≤ (plc r α c t f).2 := by
      rcases (Sv.foll f (fo hf.1)).2 with ⟨-, h | h⟩ | ⟨h, -⟩
      · linarith [rowOf_le w.1.col X f]
      · exact h.ge
      · exact h
    have lX : (plc r α c t l).2 ≤ X := by
      obtain ⟨k, hk, ho, s, -, s0, s1, -, -, ex, -⟩ := Sv.lead b l (D.lead t)
      have hk' : Fo r α c k := D.inner 0 (inner_of tm hk)
      have sf := (sig_facts (H := X) D ⟨hk', by rw [← D.column t hk']; exact ho⟩).2.1
      rw [ex, sig_eq D hk']
      show X + s * (_ - X) ≤ X
      nlinarith
    have key : ∃ j, InHalf r α c b j ∧ j ≠ f₁ ∧ ((plc r α c t j).2 = X ∨ (plc r α c t j).2 = rowOf w.1.col X j) := by
      have sg : ∀ {j}, InHalf r α c b j → ((plc r α c t j).2 = X ∨ (plc r α c t j).2 = rowOf w.1.col X j) ∨ plc r α c t l = signalFor w.1.col (plc r α c t) b X j := fun {j} hj => by
        rcases (Sv.foll j (fo hj.1)).2 with ⟨-, h⟩ | ⟨-, -, -, β₁, q₁, h1, h2, h3, -⟩
        · exact .inl h
        rcases D.third h1 with ⟨e1, e2⟩ | ⟨e1, -⟩
        · rw [e1, e2] at h3; exact .inr h3
        · rw [e1] at h2; exact absurd h2 (nob hj)
      rcases sg mG with h | h
      · exact ⟨G, mG, G1, h⟩
      rcases sg mG' with h' | h'
      · exact ⟨G', mG', G1', h'⟩
      exact absurd (signal_one tm (D.lead t).1 (fo mG'.1) (own_at D mG') (fo mG.1) (own_at D mG) h' h) GG
    obtain ⟨j, hj, j1, h⟩ := key
    have rj := rk_one j
    have XH : X = H := by
      rcases h with h | h <;> rcases (S.rest j hj j1).2 with k | k
      · exact h.symm.trans k
      · exfalso; unfold rowOf row at k; linarith
      · exfalso; unfold rowOf row at h fX low; linarith
      · unfold rowOf row at h k; linarith
    subst XH
    exact ⟨le_antisymm low fX, a, .inl hI⟩
  · obtain ⟨s1, s2⟩ := final_sign D K.apart tm hp hF mG.1
    obtain ⟨t1, t2⟩ := final_sign D K.apart tm hp hF hf.1
    obtain ⟨s3, s4⟩ := abs_le.1 s1
    obtain ⟨t3, t4⟩ := abs_le.1 t1
    have rG := rk_one G
    have hG := (S.rest G mG G1).2
    have XH : X = H ∧ (plc r α c t f).2 = rowOf w.1.col H f := by
      rcases D.third hp with ⟨eb, ep⟩ | ⟨eb, ep⟩ <;> rw [eb] at s2 t2
      · have g0 := (s2.resolve_right fun h => h.2 (own_at D mG)).1
        have f0 := (t2.resolve_left fun h => nof h.2).1
        unfold gap rowOf row at g0 f0
        unfold rowOf row at hG low ⊢
        have : X = H := by rcases hG with h | h <;> linarith
        exact ⟨this, by rw [this] at f0; linarith⟩
      · have fr := q.resolve_left fun h => lead_ne D (h.symm.trans ep)
        have g0 := (s2.resolve_left fun h => nob mG h.2).1
        have f0 := (t2.resolve_right fun h => h.2 (own_at D hf)).1
        refine ⟨?_, fr⟩
        unfold gap rowOf row at g0 f0 s4 t3
        unfold rowOf row at hG fr
        rcases hG with h | h <;> linarith
    obtain ⟨rfl, h⟩ := XH
    exact ⟨h, a, .inr hF⟩

/-- **One look of a follower `i ≠ f`**: it stays; or it takes the colour of the leaders for its own, near their row under `H`; or it is `f₁` and is called by `l`. -/
theorem Slack.look (S : Slack r α c b l f₁ f H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f) (hH : ¬ ∃ H, HomeX (plc r α c t) H)
    (hi : Fo r α c i) (fi : i ≠ f) (q : InHalf r α c b i ∨ 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t i) : tgt r α c (t + 1) i = plc r α c t i ∨
      (|(plc r α c t i).2 - row H (rk (palette w.1.col) (w.1.col l))| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - row H (rk (palette w.1.col) (w.1.col l))| ≤ 1 / 4) ∨
      (i = f₁ ∧ rowOf w.1.col H f₁ ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ (plc r α c t l).2 < H) := by
  have D := O.duo
  obtain ⟨-, e1, hT⟩ := D.look hl
  have hi' := D.inner t hi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have fo : ∀ {f}, Fo r α c f → Foll w.1.n (plc r α c t f).1 := fun hf => (D.inner t hf).foll
  have mk : (tgt r α c (t + 1) i).2 = (plc r α c t i).2 → tgt r α c (t + 1) i = plc r α c t i := fun h => Prod.ext (by rw [tgt_line D hi, e1]) h
  obtain ⟨G, mG, G1, G2⟩ := other K f₁ i
  have rG := rk_one G
  have hG := (S.rest G mG G1).2
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with k | k | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, good, top, h1, h2⟩
  · exact .inl k
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT k with k | ⟨a, X, V, γ, s, g0, g1, ez, hs, hs0⟩
    · exact .inl k
    have ex : ∀ {f}, f ≠ i → Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f := fun {f} fi hf => by
      by_contra hn
      obtain ⟨β, p, hp, hpc, -⟩ := (V.others f fi (fo hf)).2 (sub_ne_zero.2 hn)
      exact K.apart.2 f hf (hpc.symm.trans (lead_col D K.apart hp))
    have XH : X = H := by
      have h1 := ex G2 mG.1
      have h2 := ex (Ne.symm fi) hf.1
      have h3 := S.low.1
      unfold rowOf row at h1 h2 h3 hG
      rcases hG with h | h <;> linarith
    subst XH
    by_cases al : a = w.1.col l
    · right; left
      have own1 := V.own.1
      rw [al] at own1 ez
      exact ⟨own1, by rw [ez]; exact near_mix own1 (by rw [add_sub_cancel_left]; exact hs) g0 g1⟩
    · left
      have ow : (plc r α c t i).2 = row X (rk (palette w.1.col) a) := by
        by_contra h2
        obtain ⟨β, p, hp, hpc, -⟩ := V.own.2 (sub_ne_zero.2 h2)
        exact al (hpc.symm.trans (lead_col D K.apart hp))
      have s0 : s = 0 := by
        by_contra hn
        obtain ⟨β, p, hp, hpc, -⟩ := hs0 hn
        exact al (hpc.symm.trans (lead_col D K.apart hp))
      exact mk (by rw [ez, s0, ← ow]; ring)
  · have sg := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2
    rw [← hs] at sg
    rcases D.third hp with ⟨eb, ep⟩ | ⟨eb, ep⟩ <;> rw [eb, ep] at sg
    swap
    · rcases q with q | q
      · rw [eb] at own
        exact absurd (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hi'.foll) (own_at D q) own) D.ne
      · exact absurd q (not_le.2 sg.1)
    rw [eb] at own good
    rw [eb, ep] at hs
    have disc := S.lane.disc sg.1
    have XH : Ξ = H := by
      have h3 := disc.1
      have h4 : -(1 / 3) ≤ H - (plc r α c t l).2 ∧ H - (plc r α c t l).2 ≤ 1 / 3 := by constructor <;> nlinarith [sq_nonneg (offs b (plc r α c t l).1)]
      rcases good G (fo mG.1) (own_at D mG) G2 with k | k <;> rcases hG with k' | k' <;> rw [k'] at k
      · exact k.symm
      · exfalso; unfold rowOf row at k; linarith [sg.2.1, sg.2.2.1]
      · exfalso; unfold rowOf row at k; linarith [sg.2.1, sg.2.2.1]
      · unfold rowOf row at k; linarith
    rw [XH] at sg hs h1
    have c' := disc.2 sg.2.2.2
    rw [← sig_eq (t := t) D S.half.1] at c'
    obtain ⟨-, e2, e3⟩ := tm.way_decode (D.lead t).1 (fo S.half.1) (own_at D S.half) hi'.foll own zero_le_one le_rfl k1 k2 (by rw [onWay_one, ← c']; exact hs)
    rw [e3] at h1
    exact .inr (.inr ⟨e2.symm, h1, h2, sg.2.1⟩)

/-- **A follower at rest on `H` or on its row stays**, if it is not `f₁`. -/
theorem Slack.still (S : Slack r α c b l f₁ f H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f) (hH : ¬ ∃ H, HomeX (plc r α c t) H)
    (hi : Fo r α c i) (fi : i ≠ f) (q : InHalf r α c b i ∨ 0 ≤ offs b' (plc r α c t l').1) (i1 : i ≠ f₁) (h : (plc r α c t i).2 = H ∨ (plc r α c t i).2 = rowOf w.1.col H i) (hl : r.Looks t i) :
    tgt r α c (t + 1) i = plc r α c t i := by
  rcases S.look O ht K hf hH hi fi q hl with k | ⟨k, -⟩ | ⟨k, -⟩
  · exact k
  · exfalso
    obtain ⟨k1, k2⟩ := abs_le.1 k
    have rl := rk_one l
    unfold rowOf row at h
    unfold row at k1 k2
    rcases h with h | h
    · linarith
    · rcases rank_ne (K.apart.2 i hi) with n | n <;> linarith
  · exact absurd k i1

/-- **One look of `f`**: it does not rise above its row, and it does not come to it from below. -/
theorem Slack.low_look (S : Slack r α c b l f₁ f H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f) (hH : ¬ ∃ H, HomeX (plc r α c t) H)
    (hl : r.Looks t f) : (tgt r α c (t + 1) f).2 ≤ (plc r α c t f).2 ∨ (tgt r α c (t + 1) f).2 < rowOf w.1.col H f := by
  have D := O.duo
  obtain ⟨-, e1, hT⟩ := D.look hl
  have hi' := D.inner t hf.1
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z])
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z'])
  have tm := SevenLastMono.team_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with k | k | ⟨-, -, -, -, -, -, -, -, -, -, -, -, h2⟩
  · exact .inl (by rw [k])
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT k with k | ⟨a, X, V, γ, s, g0, g1, ez, hs, hs0⟩
    · exact .inl (by rw [k])
    obtain ⟨G, mG, G1, G2⟩ := other K f₁ f
    have hG := (S.rest G mG G1).2
    have h1 : (plc r α c t G).2 = rowOf w.1.col X G := by
      by_contra hn
      obtain ⟨β, p, hp, hpc, -⟩ := (V.others G G2 (D.inner t mG.1).foll).2 (sub_ne_zero.2 hn)
      exact K.apart.2 G mG.1 (hpc.symm.trans (lead_col D K.apart hp))
    by_cases al : a = w.1.col l
    · right
      have own1 := V.own.1
      rw [al] at own1 ez
      have k2 : |(tgt r α c (t + 1) f).2 - row X (rk (palette w.1.col) (w.1.col l))| ≤ 1 / 4 := by rw [ez]; exact near_mix own1 (by rw [add_sub_cancel_left]; exact hs) g0 g1
      obtain ⟨a1, a2⟩ := abs_le.1 own1
      obtain ⟨a3, a4⟩ := abs_le.1 k2
      have h3 := S.low.1
      unfold rowOf row at h1 h3 hG ⊢
      unfold row at a1 a2 a3 a4
      rcases hG with h | h
      · have n1 : (rk (palette w.1.col) (w.1.col G) : ℝ) + rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) (w.1.col l) := by linarith
        have n2 : (rk (palette w.1.col) (w.1.col G) : ℝ) + rk (palette w.1.col) (w.1.col f) + 1 ≤ rk (palette w.1.col) (w.1.col l) := by
          have : rk (palette w.1.col) (w.1.col G) + rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) (w.1.col l) := by exact_mod_cast n1
          exact_mod_cast this
        linarith
      · rcases rank_ne (K.apart.2 f hf.1) with n | n <;> linarith
    · left
      have ow : (plc r α c t f).2 = row X (rk (palette w.1.col) a) := by
        by_contra h2
        obtain ⟨β, p, hp, hpc, -⟩ := V.own.2 (sub_ne_zero.2 h2)
        exact al (hpc.symm.trans (lead_col D K.apart hp))
      have s0 : s = 0 := by
        by_contra hn
        obtain ⟨β, p, hp, hpc, -⟩ := hs0 hn
        exact al (hpc.symm.trans (lead_col D K.apart hp))
      exact le_of_eq (by rw [ez, s0, ← ow]; ring)
  · exact .inl h2

/-- **A bad look of `l`**: it goes level and outwards, since `f` is more than `3/4` below it. -/
theorem Slack.lead_bad (S : Slack r α c b l f₁ f H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hf : Fo r α c f) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hl : r.Looks t l) (hS : ¬ Snd w.1.col (plc r α c t) l) :
    Lane b H (signalFor w.1.col (plc r α c 0) b H f₁) (plc r α c t l) (tgt r α c (t + 1) l) ∧ (0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c (t + 1) l).1) ∧
      (0 < offs b (plc r α c t l).1 ∨ (H - 1 / 3 ≤ (plc r α c t l).2 ∧ H - 1 / 3 ≤ (tgt r α c (t + 1) l).2)) := by
  have D := O.duo
  obtain ⟨m1, -⟩ := D.symm.bad_mono hl ⟨hH, hS⟩
  have pos : 0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c (t + 1) l).1 := fun h => (lt_min (by norm_num) h).trans_le m1
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact ⟨.inl ⟨z.le, (pos z).le⟩, pos, .inl z⟩
  have hi := (S.high.resolve_left (not_lt.2 z)).1
  obtain ⟨W, ⟨-, hW⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead t) D.b0 (D.look hl).2.2 (by linarith) hH (O.no_wait ht) hS
  have h1 := hW f (D.inner t hf)
  have h2 := rowOf_le w.1.col H f
  have h3 := S.low.1
  have h4 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rcases h with h | ⟨h, h', -⟩ | ⟨-, -, h⟩
  · linarith
  · refine ⟨?_, pos, .inr ⟨hi, by rw [h]; exact hi⟩⟩
    rcases z.lt_or_eq with k | k
    · exact .inr (.inr ⟨S.lane.disc k, h, h'⟩)
    · exact .inl ⟨k.ge, k.ge.trans h'⟩
  · linarith

/-- **One event keeps `Slack`**; `good` is what is needed of a good look of `l`. -/
theorem Slack.step (S : Slack r α c b l f₁ f H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f)
    (hH : (∃ i, r.Looks t i) → ¬ ∃ H, HomeX (plc r α c t) H)
    (good : r.Looks t l → Snd w.1.col (plc r α c t) l → Lane b H (signalFor w.1.col (plc r α c 0) b H f₁) (plc r α c t l) (tgt r α c (t + 1) l) ∧ H - 1 / 3 ≤ (tgt r α c (t + 1) l).2) :
    Slack r α c b l f₁ f H (t + 1) := by
  have D := O.duo
  have lead : Lane b H (signalFor w.1.col (plc r α c 0) b H f₁) (plc r α c (t + 1) l) (tgt r α c (t + 1) l) ∧ (0 < offs b (plc r α c (t + 1) l).1 → 0 < offs b (tgt r α c (t + 1) l).1) ∧
      (0 < offs b (plc r α c (t + 1) l).1 ∨ (H - 1 / 3 ≤ (plc r α c (t + 1) l).2 ∧ H - 1 / 3 ≤ (tgt r α c (t + 1) l).2)) := by
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      refine ⟨S.lane.mix D.b0 b0 b1, fun h => out_mix D.b0 b0 b1 S.out h, ?_⟩
      rcases S.high with h | ⟨h1, h2⟩
      · left
        show 0 < offs b (_ + β * (_ - _))
        rw [offs_mix D.b0]; exact SevenGoodForever.lt_mix b0 b1 h (S.out h)
      · exact .inr ⟨Settle.le_mix b0 b1 h1 h2, h2⟩
    · rw [e1]
      by_cases hS : Snd w.1.col (plc r α c t) l
      · obtain ⟨z, -⟩ := in_of_snd D hS
        obtain ⟨g1, g2⟩ := good hl hS
        exact ⟨g1, fun h => absurd h (not_lt.2 z), .inr ⟨(S.high.resolve_left (not_lt.2 z)).1, g2⟩⟩
      · exact S.lead_bad O ht hf.1 (hH ⟨l, hl⟩) hl hS
  refine ⟨lead.1, lead.2.1, lead.2.2, S.half, fun j hj j1 => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := S.rest j hj j1
    rcases D.one t j with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2, h1, mix_self]; exact ⟨rfl, h2⟩
    · rw [e1, S.still O ht K hf (hH ⟨j, hl⟩) hj.1 (half_ne D hj hf) (.inl hj) j1 h2 hl]; exact ⟨rfl, h2⟩
  · obtain ⟨h1, h2⟩ := S.low
    rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨Settle.mix_le b0 b1 h1 h2, h2⟩
    · rw [e1]
      exact ⟨h1, (S.low_look O ht K hf (hH ⟨f, hl⟩) hl).elim (fun k => k.trans h1) le_of_lt⟩

/-! ## 2. `f` below its row: the end -/

theorem Slack.high_half (S : Slack r α c b l f₁ f H t) (K : Stand r α c b l l' g H Z) (hj : InHalf r α c b j) (h : j ≠ f₁) : rowOf w.1.col H g ≤ (plc r α c t j).2 := by
  rcases (S.rest j hj h).2 with k | k <;> rw [k]
  · linarith [rowOf_le w.1.col H g]
  · exact (half_row K hj).ge

/-- No row under `H` is above that of `g`. -/
theorem row_top (K : Stand r α c b l l' g H Z) (hf : Fo r α c f) : rowOf w.1.col H f ≤ rowOf w.1.col H g := by
  have h1 := K.rows f hf
  have h2 := K.lev
  unfold rowOf row at *; linarith

/-- No homecoming while `f` is below its row. -/
theorem Slack.sunk_no_home (S : Slack r α c b l f₁ f H t) (D : Duo r α c e b b' l l') (K : Stand r α c b l l' g H Z) (hf : Fo r α c f) (h : Sunk r α c H f t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', hH⟩
  obtain ⟨G, mG, G1, -⟩ := other K f₁ f₁
  have h1 := hH.1 G (D.inner t mG.1)
  have h2 := hH.1 f (D.inner t hf)
  linarith [S.high_half K mG G1, row_top K hf, h.1]

/-- **`l` is blind for ever once `f` is below its row**, whatever `l'` does. -/
theorem Slack.sunk_blind (S : Slack r α c b l f₁ f H t) (D : Duo r α c e b b' l l') (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f) (h : Sunk r α c H f t) : ¬ Snd w.1.col (plc r α c t) l := fun hS =>
  h.1.ne (S.view D K hf (D.lead t) hS (.inl rfl)).1

theorem Slack.sunk_next (S : Slack r α c b l f₁ f H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f) (h : Sunk r α c H f t) :
    Slack r α c b l f₁ f H (t + 1) ∧ Sunk r α c H f (t + 1) := by
  have D := O.duo
  have hH := S.sunk_no_home D K hf.1 h
  refine ⟨S.step O ht K hf (fun _ => hH) fun _ hS => absurd hS (S.sunk_blind D K hf h), ?_⟩
  obtain ⟨h1, h2⟩ := h
  unfold Sunk
  rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact ⟨SevenLastBadInside.mix_lt b0 b1 h1 h2, h2⟩
  · rw [e1]; exact ⟨h1, (S.low_look O ht K hf hH hl).elim (fun k => k.trans_lt h1) id⟩

/-- **Once `f` is below its row the start is over in time.** -/
theorem Slack.sunk_ends (S : Slack r α c b l f₁ f H s) (O : Opn r α c e b b' l l' T) (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f) (h : Sunk r α c H f s) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False := by
  have D := O.duo
  obtain ⟨G, mG, G1, -⟩ := other K f₁ f₁
  have run : ∀ t, s ≤ t → t ≤ T → (Slack r α c b l f₁ f H t ∧ Sunk r α c H f t) ∧ (plc r α c t G).2 = (plc r α c s G).2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨⟨S, h⟩, rfl⟩
    | succ t ht ih =>
      intro h'
      obtain ⟨⟨S, h⟩, k⟩ := ih (by omega)
      refine ⟨S.sunk_next O (by omega) K hf h, ?_⟩
      rcases D.one t G with ⟨β, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, (S.rest G mG G1).1, mix_self]; exact k
      · rw [e1]; exact k
  exact SevenLastHomeAlone.blind_over (g := G) (y := (plc r α c s G).2) (v := s) O.symm hB.symm hN hJ mG.1 (fun τ a1 a2 => (run τ a1 a2).1.1.sunk_no_home D K hf.1 (run τ a1 a2).1.2)
    (fun τ a1 a2 _ => (run τ a1 a2).1.1.sunk_blind D K hf (run τ a1 a2).1.2) (fun τ a1 a2 => by
      obtain ⟨⟨S, -⟩, k⟩ := run τ a1 a2
      exact ⟨k, by rw [(S.rest G mG G1).1]; exact k⟩) hE

/-! ## 3. `l'` has left while `f` still waits on its row -/

/-- **`f` is on its row with an old target below it, and `l'` is not inside**; the other followers of the half of `l'` rest on `H` or on their rows, and `f₁` is between `H` and its row; as long as `f₁` is under way, `l` is below `H`. -/
structure Bides (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f₁ f : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  slack : Slack r α c b l f₁ f H t
  mine : (plc r α c t f).2 = rowOf w.1.col H f ∧ (tgt r α c t f).2 < rowOf w.1.col H f
  side : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1
  rest : ∀ j, InHalf r α c b' j → j ≠ f → tgt r α c t j = plc r α c t j ∧ ((plc r α c t j).2 = H ∨ (plc r α c t j).2 = rowOf w.1.col H j)
  stray : (rowOf w.1.col H f₁ ≤ (plc r α c t f₁).2 ∧ (plc r α c t f₁).2 ≤ H) ∧ (rowOf w.1.col H f₁ ≤ (tgt r α c t f₁).2 ∧ (tgt r α c t f₁).2 ≤ H) ∧
    ((plc r α c t f₁).2 = rowOf w.1.col H f₁ → (tgt r α c t f₁).2 = rowOf w.1.col H f₁)
  link : (plc r α c t f₁).2 = rowOf w.1.col H f₁ ∨ ((((plc r α c t f₁).2 = H ∧ (tgt r α c t f₁).2 = H) ∨ (plc r α c t l).2 < H) ∧ ((plc r α c t l).2 < H → (tgt r α c t l).2 < H))

theorem Bides.no_home (S : Bides r α c b b' l l' f₁ f H t) (D : Duo r α c e b b' l l') (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', hH⟩
  obtain ⟨G, mG, G1, -⟩ := other K f₁ f₁
  obtain ⟨m, hm, cm⟩ := K.low
  have h1 := hH.1 G (D.inner t mG.1)
  have h2 := hH.1 f (D.inner t hf.1)
  have h3 := hH.1 m (D.inner t hm)
  have h4 := S.slack.high_half K mG G1
  have h5 := low_row (H := H) K hm cm
  have h6 := S.mine.1
  have h7 := rowOf_le w.1.col H f
  by_cases mf : m = f
  · rw [mf] at h5; linarith
  have om : InHalf r α c b' m := (half_or D hm).resolve_left fun h => cm (K.half m h)
  rcases (S.rest m om mf).2 with k | k <;> linarith

/-- **A good view of a leader is final for `H`**, as long as `l'` is not at the height `H`: all followers are on their rows, and both leaders are in place. -/
theorem Bides.good_view (S : Bides r α c b b' l l' f₁ f H t) (D : Duo r α c e b b' l l') (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f) (q : (plc r α c t l').2 ≠ H ∨ Firm r α c H t)
    (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) : Firm r α c H t ∧ Spot r α c b H (plc r α c t l) ∧ Range w b' H (plc r α c t l') := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have fo : ∀ {f}, Fo r α c f → Foll w.1.n (plc r α c t f).1 := fun hf => (D.inner t hf).foll
  have hx' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.side.1).trans (offs_base D.b0').symm)
  obtain ⟨-, a, hI | hF⟩ := S.slack.view D K hf hp hS (.inr S.mine.1)
  · obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
    have y' := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) hx').1
    refine ⟨q.resolve_left (not_not.2 y'), ?_, hx', ?_, y'.le⟩
    · obtain ⟨k, hk, ho, s, -, s0, s1, -, -, ex, -⟩ := Sv.lead b l (D.lead t)
      have hk' : Fo r α c k := D.inner 0 (inner_of tm hk)
      exact .inr ⟨k, ⟨hk', by rw [← D.column t hk']; exact ho⟩, s, s0, s1, by rw [ex, sig_eq D hk']⟩
    · rw [y']; unfold row; linarith [(Nat.cast_nonneg (palette w.1.col).card : (0 : ℝ) ≤ _)]
  have pf : ∀ {f}, Fo r α c f → f ≠ p := fun hf => ne_of tm (fo hf) hp
  have mem : ∀ j, (plc r α c t j, if j = p then a else w.1.col j) ∈ seenBy w.1.col (plc r α c t) p a := fun j => Finset.mem_image_of_mem (fun i => (plc r α c t i, if i = p then a else w.1.col i)) (Finset.mem_univ j)
  have near : ∀ {j}, Fo r α c j → ((plc r α c t j).2 = H ∨ (plc r α c t j).2 = rowOf w.1.col H j) → gap w.1.col (plc r α c t) H j = 0 := fun {j} hj h => by
    have m1 := (abs_le.1 (final_sign D K.apart tm hp hF hj).1).2
    unfold gap at m1 ⊢
    rcases h with h | h
    · rw [h] at m1
      have := rk_one j
      unfold rowOf row at m1
      linarith
    · rw [h, sub_self]
  have F : Firm r α c H t := fun j hj => by
    rcases half_or D hj with mj | mj
    swap
    · by_cases jf : j = f
      · rw [jf]; exact sub_eq_zero.2 S.mine.1
      · exact near hj (S.rest j mj jf).2
    by_cases j1 : j = f₁
    swap
    · exact near hj (S.slack.rest j mj j1).2
    have pos : 0 ≤ gap w.1.col (plc r α c t) H j := by rw [j1]; exact sub_nonneg.2 S.stray.1.1
    obtain ⟨m1, m2⟩ := final_sign D K.apart tm hp hF hj
    rcases D.third hp with ⟨eb, -⟩ | ⟨-, ep⟩
    · rw [eb] at m2
      exact le_antisymm (m2.resolve_right fun h => h.2 (own_at D mj)).1 pos
    -- a view of `l'`, called by `f₁` with a colour that `l'` might have: then `l` waits at `(b, H)`
    by_contra hne
    obtain ⟨-, -, turn⟩ := (hF.1 _ (mem_seenBy (a := a) (col := w.1.col) (x := plc r α c t) (pf hj)) (fo hj)).2 hne
    have ll : l ≠ p := fun h => lead_ne D (h.trans ep)
    have k0 := mem l
    rw [ite_eq_right ll] at k0
    obtain ⟨-, k1, k2⟩ := turn b (D.lead t).1 _ k0 (D.lead t).2
    have np : ¬ Placed w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) b H (plc r α c t l, w.1.col l) := by
      rintro ⟨⟨v, hv, hvf, hvc⟩, -⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
      have jp : j ≠ p := ne_of tm hvf hp
      simp only [ite_eq_right jp] at hvc
      exact K.apart.2 j (D.inner 0 (inner_of tm hvf)) hvc
    rcases lt_trichotomy (w.1.col l) (w.1.col j) with k | k | k
    · exact np (k1 k)
    · exact K.apart.2 j hj k.symm
    · have at' := congrArg Prod.snd ((k2 k).resolve_left np)
      simp only at at'
      rcases S.link with h | ⟨⟨h, -⟩ | h, -⟩
      · exact hne (by unfold gap; rw [j1, h, sub_self])
      · exact hne (near hj (.inl (by rw [j1]; exact h)))
      · linarith
  refine ⟨F, ?_, hx', final_range tm hp hF (D.lead' t) hx'⟩
  by_cases hx : (plc r α c t l).1 = b
  · exact .inl ⟨hx, final_range tm hp hF (D.lead t) hx⟩
  rcases hF.2 b (D.lead t).1 _ (mem l) (D.lead t).2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨-, (h | ⟨v, hv, hvf, ho, ⟨s, s0, s1, e1, e2⟩, -⟩) | ⟨-, h, -⟩⟩
  · exact absurd h hx
  · exact absurd (congrArg Prod.fst h) hx
  · exact absurd h hx
  · exact absurd (congrArg Prod.fst h) hx
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    have hj : Fo r α c j := D.inner 0 (inner_of tm hvf)
    simp only [ite_eq_right (pf hj)] at e1 e2
    refine .inr ⟨j, ⟨hj, by rw [← D.column t hj]; exact ho⟩, s, s0, s1, ?_⟩
    rw [← sig_eq (t := t) D hj]
    exact Prod.ext (by show _ = b + s * (_ - b); unfold signalFor; unfold sigOf at e1; linarith) (by show _ = H + s * (_ - H); unfold signalFor; unfold sigOf at e2; linarith)
  · exact absurd h hx

/-- **One event**: `f` stays on its row and the state is kept, or `f` is below its row. -/
theorem Bides.next (S : Bides r α c b b' l l' f₁ f H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f)
    (q : ∀ p, r.Looks t p → Snd w.1.col (plc r α c t) p → (plc r α c t l').2 ≠ H ∨ Firm r α c H t) :
    Slack r α c b l f₁ f H (t + 1) ∧ (Bides r α c b b' l l' f₁ f H (t + 1) ∨ Sunk r α c H f (t + 1)) := by
  have D := O.duo
  have hH := S.no_home D K hf
  have go : ∀ {β p}, Leads (plc r α c t) β p → r.Looks t p → Snd w.1.col (plc r α c t) p → Firm r α c H t ∧ ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ tgt r α c (t + 1) p = partWay (plc r α c t p) (β, H) s := fun {β p} hp hl hS => by
    obtain ⟨F, R, R'⟩ := S.good_view D K hf (q p hl hS) hp hS
    exact ⟨F, firm_go F O ht K.apart R R' hf.1 hH hp hl⟩
  have S' : Slack r α c b l f₁ f H (t + 1) := S.slack.step O ht K hf (fun _ => hH) fun hl hS => by
    obtain ⟨-, s, s0, s1, ez⟩ := go (D.lead t) hl hS
    have hi := (S.slack.high.resolve_left (not_lt.2 (in_of_snd D hS).1)).1
    rw [ez]
    refine ⟨?_, Settle.le_mix s0 s1 hi (by linarith)⟩
    rcases lt_or_ge (offs b (plc r α c t l).1) 0 with k | k
    · exact .inr (.inl ⟨S.slack.lane.disc k, (S.slack.lane.disc k).mix D.b0 (disc_centre D.b0) s0 s1⟩)
    · refine .inl ⟨k, ?_⟩
      show 0 ≤ offs b (_ + s * (b - _))
      rw [offs_mix D.b0, offs_base D.b0]; nlinarith
  refine ⟨S', ?_⟩
  obtain ⟨m1, m2⟩ := S.mine
  rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, -, -⟩
  swap
  · rw [e0, m1] at m2; exact absurd m2 (lt_irrefl _)
  have ef : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [e1]; rfl
  rcases b0.lt_or_eq with b0 | b0
  · right
    exact ⟨by rw [ef, m1]; nlinarith, by rw [e2]; exact m2⟩
  left
  refine ⟨S', ⟨by rw [ef, ← b0, m1]; ring, by rw [e2]; exact m2⟩, ?_, fun j hj jf => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := S.side
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]
      refine ⟨?_, h2⟩
      show 0 ≤ offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']; exact Settle.le_mix b0 b1 h1 h2
    · rw [e1]
      refine ⟨h1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · obtain ⟨-, s, s0, s1, ez⟩ := go (D.lead' t) hl hS
        rw [ez]; show 0 ≤ offs b' (_ + s * (b' - _))
        rw [offs_mix D.b0', offs_base D.b0']; nlinarith
      · exact (le_min (by norm_num) h1).trans (D.bad_mono hl ⟨hH, hS⟩).1
  · obtain ⟨h1, h2⟩ := S.rest j hj jf
    rcases D.one t j with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2, h1, mix_self]; exact ⟨rfl, h2⟩
    · rw [e1, S.slack.still O ht K hf hH hj.1 jf (.inr S.side.1) (half_ne D S.slack.half hj).symm h2 hl]; exact ⟨rfl, h2⟩
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := S.stray
    rcases D.one t f₁ with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have ey : (plc r α c (t + 1) f₁).2 = (plc r α c t f₁).2 + β * ((tgt r α c t f₁).2 - (plc r α c t f₁).2) := by rw [e1]; rfl
      rw [e2, ey]
      refine ⟨⟨Settle.le_mix b0 b1 h1 h3, Settle.mix_le b0 b1 h2 h4⟩, ⟨h3, h4⟩, fun k => ?_⟩
      rcases h1.eq_or_lt with h | h
      · exact h5 h.symm
      by_contra h6
      exact (SevenGoodForever.lt_mix b0 b1 h (lt_of_le_of_ne h3 (Ne.symm h6))).ne' k
    · rw [e1]
      refine ⟨⟨h1, h2⟩, ?_⟩
      rcases S.slack.look O ht K hf hH S.slack.half.1 (half_ne D S.slack.half hf) (.inl S.slack.half) hl with k | ⟨k1, k2⟩ | ⟨-, k1, k2, -⟩
      · rw [k]; exact ⟨⟨h1, h2⟩, id⟩
      · obtain ⟨o1, o2⟩ := abs_le.1 k1
        obtain ⟨o3, o4⟩ := abs_le.1 k2
        have rl := rk_one l
        have n := (rank_ne (K.apart.2 f₁ S.slack.half.1)).resolve_left fun h => by unfold rowOf row at h1; unfold row at o2; linarith
        unfold rowOf row at h1 ⊢
        unfold row at o1 o2 o3 o4
        exact ⟨⟨by linarith, by linarith⟩, fun h => by linarith⟩
      · exact ⟨⟨k1, k2.trans h2⟩, fun h => le_antisymm (k2.trans h.le) k1⟩
  · -- the link
    have row1 : (plc r α c t f₁).2 = rowOf w.1.col H f₁ → (plc r α c (t + 1) f₁).2 = rowOf w.1.col H f₁ := fun h => by
      rcases D.one t f₁ with ⟨β, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; show (plc r α c t f₁).2 + β * ((tgt r α c t f₁).2 - (plc r α c t f₁).2) = _
        rw [h, S.stray.2.2 h]; ring
      · rw [e1]; exact h
    rcases S.link with h | ⟨h1, h2⟩
    · exact .inl (row1 h)
    by_cases rw1 : (plc r α c t f₁).2 = rowOf w.1.col H f₁
    · exact .inl (row1 rw1)
    right
    have lo : (plc r α c t l).2 < H → (plc r α c (t + 1) l).2 < H := fun h => by
      rcases D.one t l with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; exact SevenLastBadInside.mix_lt b0 b1 h (h2 h)
      · rw [e1]; exact h
    refine ⟨?_, fun h => ?_⟩
    · rcases D.one t f₁ with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · refine h1.imp (fun ⟨h3, h4⟩ => ?_) lo
        rw [e2, e1]
        exact ⟨by show (plc r α c t f₁).2 + β * ((tgt r α c t f₁).2 - (plc r α c t f₁).2) = H; rw [h3, h4]; ring, h4⟩
      · rcases S.slack.look O ht K hf hH S.slack.half.1 (half_ne D S.slack.half hf) (.inl S.slack.half) hl with k | ⟨k, -⟩ | ⟨-, -, -, k⟩
        · refine h1.imp (fun h3 => ?_) lo
          rw [k, e1]; exact ⟨h3.1, h3.1⟩
        · refine .inr (lo (h1.resolve_left fun h => ?_))
          have rl := rk_one l
          have := (abs_le.1 k).2
          unfold row at this
          linarith [h.1]
        · exact .inr (lo k)
    · rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e2]
        by_contra h3
        have h3 := not_lt.1 h3
        have h4 : H ≤ (plc r α c t l).2 := not_lt.1 fun h => absurd (h2 h) (not_lt.2 h3)
        rw [e1] at h
        exact absurd h (not_lt.2 (Settle.le_mix b0 b1 h4 h3))
      · rw [e1] at h
        by_cases hS : Snd w.1.col (plc r α c t) l
        · exact absurd (sub_eq_zero.1 ((go (D.lead t) hl hS).1 f₁ S.slack.half.1)) rw1
        · exact (D.symm.bad_mono hl ⟨hH, hS⟩).2.trans_lt h

theorem above_good (A : Above r α c b' H l' t) (D : Duo r α c e b b' l l') (hS : Snd w.1.col (plc r α c t) p) : (plc r α c t l').2 ≠ H := by
  rcases A with h | h
  · exact absurd h.1 (not_lt.2 (in_of_snd D hS).2)
  · exact h.1.ne'

/-- **`l'` above `H` or outside stays there**, or `l'` below `H` is as `Under` says, as long as `f` stays on its row. -/
theorem Bides.other_next (S : Bides r α c b b' l l' f₁ f H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f) (S' : Bides r α c b b' l l' f₁ f H (t + 1))
    (A : Above r α c b' H l' t ∨ Under r α c H l' t) : Above r α c b' H l' (t + 1) ∨ Under r α c H l' (t + 1) := by
  have D := O.duo
  have hH := S.no_home D K hf
  have firm : Firm r α c H t → Firm r α c H (t + 1) := fun F j hj => by
    have h0 : (plc r α c t j).2 = rowOf w.1.col H j := sub_eq_zero.1 (F j hj)
    refine sub_eq_zero.2 ?_
    by_cases jf : j = f
    · rw [jf]; exact S'.mine.1
    have h1 : (tgt r α c t j).2 = rowOf w.1.col H j := by
      by_cases j1 : j = f₁
      · rw [j1] at h0 ⊢; exact S.stray.2.2 h0
      rcases half_or D hj with mj | mj
      · rw [(S.slack.rest j mj j1).1]; exact h0
      · rw [(S.rest j mj jf).1]; exact h0
    rcases D.one t j with ⟨β, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1]; show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) = _
      rw [h0, h1]; ring
    · rw [e1]; exact h0
  rcases A with A | U
  · left
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · unfold Above
      rw [e2, e1]
      refine A.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨SevenGoodForever.lt_mix b0 b1 h.1 h.2, h.2⟩
      show 0 < offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']; exact SevenGoodForever.lt_mix b0 b1 h.1 h.2
    · have hS : ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
        have R := (S.good_view D K hf (.inl (above_good A D hS)) (D.lead' t) hS).2.2
        rcases A with h | h
        · exact absurd h.1 (not_lt.2 (in_of_snd D hS).2)
        · exact absurd R.2.2 (not_le.2 h.1)
      unfold Above
      rw [e1]
      rcases S.side.1.lt_or_eq with k | k
      · exact .inl ⟨k, (lt_min (by norm_num) k).trans_le (D.bad_mono hl ⟨hH, hS⟩).1⟩
      · have hx := (A.resolve_left fun h => h.1.ne k).1
        obtain ⟨W, ⟨-, hW⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (by rw [← k]; norm_num) hH (O.no_wait ht) hS
        have h1 := hW f (D.inner t hf.1)
        have h2 := rowOf_le w.1.col H f
        have h4 := S.mine.1
        have h6 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
        rcases h with h | ⟨h, -, -⟩ | ⟨-, -, h⟩
        · linarith
        · exact .inr ⟨hx, by rw [h]; exact hx⟩
        · linarith
  · right
    obtain ⟨⟨u1, u2⟩, u3⟩ := id U
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · refine ⟨?_, u3.imp (fun h => ?_) firm⟩ <;> rw [e2, e1]
      · exact ⟨Settle.mix_le b0 b1 u1 u2, u2⟩
      · exact ⟨SevenLastBadInside.mix_lt b0 b1 h.1 h.2, h.2⟩
    · by_cases hS : Snd w.1.col (plc r α c t) l'
      · obtain ⟨F, R, R'⟩ := S.good_view D K hf U.good (D.lead' t) hS
        obtain ⟨s, s0, s1, ez⟩ := firm_go F O ht K.apart R R' hf.1 hH (D.lead' t) hl
        refine ⟨?_, .inr (firm F)⟩
        rw [e1, ez]; exact ⟨u1, Settle.mix_le s0 s1 u1 le_rfl⟩
      · have k := (D.bad_mono hl ⟨hH, hS⟩).2
        refine ⟨?_, u3.imp (fun h => ?_) firm⟩ <;> rw [e1]
        · exact ⟨u1, k.trans u1⟩
        · exact ⟨h.1, k.trans_lt h.1⟩

/-! ## 4. All in order but the old targets of `f` and `l'` -/

theorem ray_disc (D : Duo r α c e b b' l l') (hf : InHalf r α c b f) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    Disc b H (signalFor w.1.col (plc r α c 0) b H f) (onWay b H (signalFor w.1.col (plc r α c 0) b H f) s) := by
  have k := (sig_facts (H := H) D hf).2.2.2
  have e1 : offs b (onWay b H (signalFor w.1.col (plc r α c 0) b H f) s).1 = s * offs b (signalFor w.1.col (plc r α c 0) b H f).1 := by
    show offs b (b + s * (_ - b)) = _
    rw [offs_mix D.b0, offs_base D.b0]; ring
  have e2 : H - (onWay b H (signalFor w.1.col (plc r α c 0) b H f) s).2 = s * (H - (signalFor w.1.col (plc r α c 0) b H f).2) := by
    show H - (H + s * (_ - H)) = _; ring
  have e3 : offs b (onWay b H (signalFor w.1.col (plc r α c 0) b H f) s).1 ^ 2 + (H - (onWay b H (signalFor w.1.col (plc r α c 0) b H f) s).2) ^ 2 = s ^ 2 / 9 := by
    rw [e1, e2]; linear_combination s ^ 2 * k
  refine ⟨by rw [e3]; nlinarith, fun h => ?_⟩
  rw [e3] at h
  obtain rfl : s = 1 := by nlinarith
  exact onWay_one _ _ _

/-- **All is in order for `H` but the old target of `f`, which is below its row, and perhaps that of `l'`**: with targets `y` in their place the state is in order.  The target of `l'` is in order, or `l'` is at `(b', H)` and its target is not inside. -/
structure Aged (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' f : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  team : Team (plc r α c t) w.1.col e
  mine : (plc r α c t f).2 = rowOf w.1.col H f ∧ (tgt r α c t f).2 < rowOf w.1.col H f
  high : H - 1 / 3 ≤ (plc r α c t l).2
  order : ∃ y, Service.InOrder w.1.col (plc r α c t) y H ∧ y f = plc r α c t f ∧ (∀ j, j ≠ f → j ≠ l' → y j = tgt r α c t j) ∧
    (y l' = tgt r α c t l' ∨ (plc r α c t l' = (b', H) ∧ y l' = (b', H) ∧ 0 ≤ offs b' (tgt r α c t l').1))

/-- **What an order for `H` says of `l` and its half.** -/
theorem half_of_order (D : Duo r α c e b b' l l') (K : Stand r α c b l l' g H Z) (tm : Team (plc r α c t) w.1.col e) (od : Service.InOrder w.1.col (plc r α c t) y H) (yl : y l = tgt r α c t l)
    (yj : ∀ j, InHalf r α c b j → y j = tgt r α c t j) (hi : H - 1 / 3 ≤ (plc r α c t l).2) :
    ∃ f₁, InHalf r α c b f₁ ∧ Lane b H (signalFor w.1.col (plc r α c 0) b H f₁) (plc r α c t l) (tgt r α c t l) ∧ offs b (plc r α c t l).1 ≤ 0 ∧ H - 1 / 3 ≤ (tgt r α c t l).2 ∧
      (∀ j, InHalf r α c b j → j ≠ f₁ → tgt r α c t j = plc r α c t j ∧ ((plc r α c t j).2 = H ∨ (plc r α c t j).2 = rowOf w.1.col H j)) ∧
      ((rowOf w.1.col H f₁ ≤ (plc r α c t f₁).2 ∧ (plc r α c t f₁).2 ≤ H) ∧ (rowOf w.1.col H f₁ ≤ (tgt r α c t f₁).2 ∧ (tgt r α c t f₁).2 ≤ H) ∧
        ((plc r α c t f₁).2 = rowOf w.1.col H f₁ → (tgt r α c t f₁).2 = rowOf w.1.col H f₁)) ∧
      ((plc r α c t f₁).2 = rowOf w.1.col H f₁ ∨ ((((plc r α c t f₁).2 = H ∧ (tgt r α c t f₁).2 = H) ∨ (plc r α c t l).2 < H) ∧ ((plc r α c t l).2 < H → (tgt r α c t l).2 < H))) := by
  have back : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Fo r α c f := fun hf => D.inner 0 (inner_of tm hf)
  have fo : ∀ {f}, Fo r α c f → Foll w.1.n (plc r α c t f).1 := fun hf => (D.inner t hf).foll
  have ne : ∀ β p, Leads (plc r α c t) β p → ∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col p := fun β p hp f hf => by
    rw [lead_col D K.apart hp]; exact K.apart.2 f (back hf)
  have inn : ∀ {f s}, InHalf r α c b f → 0 ≤ s → s ≤ 1 → offs b (onWay b H (signalFor w.1.col (plc r α c 0) b H f) s).1 ≤ 0 := fun {f s} hf s0 s1 => by
    show offs b (b + s * (_ - b)) ≤ 0
    rw [offs_mix D.b0, offs_base D.b0]
    have := (sig_facts (H := H) D hf).1
    nlinarith
  rcases od.1 with ⟨Sv, -⟩ | F
  · obtain ⟨f₁, hf, ho, s, s', s0, s1, s0', s1', ex, ey, -, down⟩ := Sv.lead b l (D.lead t)
    have hf' : InHalf r α c b f₁ := ⟨back hf, by rw [← D.column t (back hf)]; exact ho⟩
    rw [yl] at ey
    have sf := sig_facts (H := H) D hf'
    have still : ∀ {f}, InHalf r α c b f → (tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f)) ∨ (f₁ = f ∧ plc r α c t l = signalFor w.1.col (plc r α c 0) b H f₁) := fun {f} hg => by
      rcases rest_or_called od ne (fo hg.1) with h | ⟨β, p, hp, og, hs⟩
      · rw [yj f hg] at h; exact .inl h
      rcases D.third hp with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at og hs hp <;> rw [e2] at hs
      · obtain ⟨-, k⟩ := tm.signal_inj (D.lead t).1 hf ho (fo hg.1) og s0 s1 (by rw [← ex]; exact hs)
        exact .inr ⟨k, by rw [hs, ← k, sig_eq D hf'.1]⟩
      · exact absurd (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (fo hg.1)) (own_at D hg) og) D.ne
    rw [sig_eq D hf'.1] at ex ey
    have rl := rowOf_le w.1.col H f₁
    have below : ∀ {u : ℝ}, 0 ≤ u → ((onWay b H (signalFor w.1.col (plc r α c 0) b H f₁) u).2 < H ↔ 0 < u) := fun {u} hu => by
      show H + u * (_ - H) < H ↔ _
      constructor
      · intro h
        refine lt_of_le_of_ne hu fun h0 => ?_
        rw [← h0] at h; simp at h
      · intro h; nlinarith [sf.2.1]
    refine ⟨f₁, hf', .inr (.inl ⟨by rw [ex]; exact ray_disc D hf' s0 s1, by rw [ey]; exact ray_disc D hf' s0' s1'⟩), by rw [ex]; exact inn hf' s0 s1,
      by rw [ey]; exact disc_high (ray_disc D hf' s0' s1'), fun f h1 h2 => (still h1).resolve_right fun h => h2 h.1.symm, ?_, ?_⟩
    · have h1 := (Sv.foll f₁ hf).2
      rw [yj f₁ hf'] at h1
      rcases h1 with ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3, -⟩
      · rw [h1, h2]; exact ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩, id⟩
      · rw [h1, h2]; exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩, id⟩
      · exact ⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩, fun h => le_antisymm (h2.trans h.le) h1⟩
    · by_cases h0 : (plc r α c t f₁).2 = rowOf w.1.col H f₁
      · exact .inl h0
      right
      have ss : s ≤ s' := not_lt.1 fun h => h0 (down h)
      refine ⟨?_, fun h => ?_⟩
      · rcases still hf' with ⟨h1, h2⟩ | ⟨-, h1⟩
        · left; have h2 := h2.resolve_right h0; exact ⟨h2, by rw [h1]; exact h2⟩
        · right; rw [h1]; exact sf.2.1
      · rw [ex, below s0] at h
        rw [ey, below s0']; exact h.trans_le ss
  · have rows : ∀ {f}, InHalf r α c b f → tgt r α c t f = plc r α c t f ∧ (plc r α c t f).2 = rowOf w.1.col H f := fun {f} hf => by
      have x0 : gap w.1.col (plc r α c t) H f = 0 := by
        by_contra hn
        obtain ⟨β, q, hq, hc, -⟩ := F.back f (fo hf.1) hn
        exact ne β q hq f (fo hf.1) hc.2.1
      have y0 : gap w.1.col y H f = 0 := by
        by_contra hn
        obtain ⟨β, q, hq, hc, -⟩ := F.out f (fo hf.1) hn
        exact ne β q hq f (fo hf.1) hc.2.1
      unfold gap at x0 y0
      rw [yj f hf] at y0
      exact ⟨Prod.ext (tgt_line D hf.1) (by linarith), by linarith⟩
    have mk : ∀ {f₁}, InHalf r α c b f₁ → ((rowOf w.1.col H f₁ ≤ (plc r α c t f₁).2 ∧ (plc r α c t f₁).2 ≤ H) ∧ (rowOf w.1.col H f₁ ≤ (tgt r α c t f₁).2 ∧ (tgt r α c t f₁).2 ≤ H) ∧
        ((plc r α c t f₁).2 = rowOf w.1.col H f₁ → (tgt r α c t f₁).2 = rowOf w.1.col H f₁)) := fun {f₁} hf₁ => by
      obtain ⟨h1, h2⟩ := rows hf₁
      have rl := rowOf_le w.1.col H f₁
      rw [h1, h2]; exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩, id⟩
    have lead := F.lead b l (D.lead t)
    unfold LeadDone LeadWaits LeadMoves LeadHome at lead
    rw [yl] at lead
    rcases lead with ⟨⟨f, hf, hc⟩, -⟩ | ⟨h1, h2⟩ | ⟨-, -, -, -, -, f, hc, -⟩ | ⟨-, ⟨f, hf, ho, s, s', s0', ss, s1, ex, ey⟩ | ⟨-, h1, h2, h3, -⟩⟩
    · exact absurd hc (ne b l (D.lead t) f hf)
    · exact ⟨g, K.mg, .inl (by rw [h2, h1, offs_base D.b0]; exact ⟨le_rfl, le_rfl⟩), by rw [h1, offs_base D.b0], by rw [h2]; exact hi, fun f hf _ => ⟨(rows hf).1, .inr (rows hf).2⟩, mk K.mg, .inl (rows K.mg).2⟩
    · exact absurd hc.2.1 (ne b l (D.lead t) f hc.1)
    · have hf' : InHalf r α c b f := ⟨back hf, by rw [← D.column t (back hf)]; exact ho⟩
      rw [sig_eq D hf'.1] at ex ey
      exact ⟨f, hf', .inr (.inl ⟨by rw [ex]; exact ray_disc D hf' (s0'.trans ss) s1, by rw [ey]; exact ray_disc D hf' s0' (ss.trans s1)⟩), by rw [ex]; exact inn hf' (s0'.trans ss) s1,
        by rw [ey]; exact disc_high (ray_disc D hf' s0' (ss.trans s1)), fun f hf _ => ⟨(rows hf).1, .inr (rows hf).2⟩, mk hf', .inl (rows hf').2⟩
    · exact ⟨g, K.mg, .inl (by rw [h1, h2, offs_base D.b0]; exact ⟨le_rfl, le_rfl⟩), by rw [h1, offs_base D.b0], hi.trans h3, fun f hf _ => ⟨(rows hf).1, .inr (rows hf).2⟩, mk K.mg, .inl (rows K.mg).2⟩

/-- **`Aged` is `Slack`**, and `Bides` if `l'` is at `(b', H)` with a target that is not inside. -/
theorem Aged.slack (S : Aged r α c b' e l l' f H t) (D : Duo r α c e b b' l l') (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f) : ∃ f₁, Slack r α c b l f₁ f H t ∧ H - 1 / 3 ≤ (tgt r α c t l).2 ∧
    (plc r α c t l' = (b', H) → 0 ≤ offs b' (tgt r α c t l').1 → Bides r α c b b' l l' f₁ f H t) := by
  have tm := S.team
  obtain ⟨y, od, yf, yj, -⟩ := S.order
  have fl : ∀ {j}, Fo r α c j → j ≠ l' := fun hj => (SevenLastHomeOutSkewed.foll_ne D hj).2
  have ll : l ≠ l' := lead_ne D
  obtain ⟨f₁, h1, h2, h3, h4, h5, h6, h7⟩ := half_of_order D K tm od (yj l (SevenLastHomeOutSkewed.foll_ne D hf.1).1.symm ll) (fun j hj => yj j (half_ne D hj hf) (fl hj.1)) S.high
  have Sl : Slack r α c b l f₁ f H t := ⟨h2, fun h => absurd h (not_lt.2 h3), .inr ⟨S.high, h4⟩, h1, h5, S.mine.1.le, S.mine.2.le⟩
  refine ⟨f₁, Sl, h4, fun p1 p2 => ⟨Sl, S.mine, ⟨by rw [p1, offs_base D.b0'], p2⟩, fun j hj jf => ?_, h6, h7⟩⟩
  have fj := (D.inner t hj.1).foll
  rcases rest_or_called od (fun β p hp f hf => by rw [lead_col D K.apart hp]; exact K.apart.2 f (D.inner 0 (inner_of tm hf))) fj with h | ⟨β, p, hp, og, hs⟩
  · rw [yj j jf (fl hj.1)] at h; exact h
  · exfalso
    rcases D.third hp with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at og hs hp <;> rw [e2] at hs
    · exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol fj) og (own_at D hj))
    · exact no_signal_home tm D.even hp.1 p1 fj og hs

/-- **One event**: `Aged` is kept; or `f` has left its row; or `l'` has left `(b', H)` while `f` waits. -/
theorem Aged.next (S : Aged r α c b' e l l' f H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f) :
    Aged r α c b' e l l' f H (t + 1) ∨ ∃ f₁, (Slack r α c b l f₁ f H (t + 1) ∧ Sunk r α c H f (t + 1)) ∨ (Bides r α c b b' l l' f₁ f H (t + 1) ∧ (Above r α c b' H l' (t + 1) ∨ Under r α c H l' (t + 1))) := by
  have D := O.duo
  have tm := S.team
  obtain ⟨m1, m2⟩ := S.mine
  obtain ⟨f₁, Sl, h4, Bd⟩ := S.slack D K hf
  obtain ⟨y, od, yf, yj, yl⟩ := S.order
  have fl' : f ≠ l' := (SevenLastHomeOutSkewed.foll_ne D hf.1).2
  by_cases hk : ∃ i, r.Looks t i
  · left
    obtain ⟨i, hi⟩ := hk
    obtain ⟨e0, e1, hT⟩ := D.look hi
    have fi : f ≠ i := fun h => by rw [← h] at e0; rw [e0, m1] at m2; exact lt_irrefl _ m2
    have keep : ∀ k, k ≠ i → tgt r α c (t + 1) k = tgt r α c t k := fun k hk => by
      rcases D.one t k with ⟨β, -, -, -, h2⟩ | h'
      · exact h2
      · exact absurd (SevenNoSink.looks_same h'.1 hi) hk
    have yi : y i = plc r α c t i := by
      by_cases il : i = l'
      · rw [il] at e0 ⊢
        rcases yl with h | ⟨h1, h2, -⟩
        · exact h.trans e0
        · exact h2.trans h1.symm
      · exact (yj i fi.symm il).trans e0
    refine ⟨by rw [e1]; exact tm, by rw [e1, keep f fi]; exact ⟨m1, m2⟩, by rw [e1]; exact S.high, Function.update y i (tgt r α c (t + 1) i), by rw [e1]; exact look_order tm od hT yi,
      by rw [e1, Function.update_of_ne fi]; exact yf, fun j j1 j2 => ?_, ?_⟩
    · by_cases ji : j = i
      · rw [ji, Function.update_self]
      · rw [Function.update_of_ne ji, keep j ji]; exact yj j j1 j2
    · by_cases li : l' = i
      · left; rw [li, Function.update_self]
      · rw [Function.update_of_ne li, keep l' li, e1]; exact yl
  push Not at hk
  have mv : ∀ k, ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ plc r α c (t + 1) k = partWay (plc r α c t k) (tgt r α c t k) s ∧ tgt r α c (t + 1) k = tgt r α c t k := fun k =>
    (D.one t k).resolve_right fun h => hk k h.1
  choose a a0 a1 ep et using mv
  have zero : ∀ {k}, a k = 0 → plc r α c (t + 1) k = plc r α c t k := fun {k} h => by
    rw [ep k, h]; exact Prod.ext (by show _ + 0 * _ = _; ring) (by show _ + 0 * _ = _; ring)
  have sunk : a f ≠ 0 → Sunk r α c H f (t + 1) := fun h => by
    have b0 := lt_of_le_of_ne (a0 f) (Ne.symm h)
    refine ⟨?_, by rw [et f]; exact m2⟩
    rw [ep f]; show (plc r α c t f).2 + a f * ((tgt r α c t f).2 - (plc r α c t f).2) < _
    rw [m1]; nlinarith
  by_cases f0 : a f = 0
  swap
  · exact .inr ⟨f₁, .inl ⟨Sl.step O ht K hf (fun h => absurd h.choose_spec (hk _)) fun h => absurd h (hk l), sunk f0⟩⟩
  by_cases l0 : y l' = tgt r α c t l' ∨ a l' = 0
  · left
    obtain ⟨st, so⟩ := Service.inOrder_stop tm od (s := a) fun k => ⟨a0 k, a1 k⟩
    have eX : (fun k => partWay (plc r α c t k) (y k) (a k)) = plc r α c (t + 1) := by
      funext k
      by_cases k1 : k = f
      · rw [k1, yf, mix_self, zero f0]
      by_cases k2 : k = l'
      · rcases l0 with h | h
        · rw [k2, h, ← ep l']
        · rw [k2, zero h, h]; exact Prod.ext (by show _ + 0 * _ = _; ring) (by show _ + 0 * _ = _; ring)
      · rw [yj k k1 k2, ← ep k]
    rw [eX] at st so
    refine ⟨st, by rw [zero f0, et f]; exact ⟨m1, m2⟩, by rw [ep l]; exact Settle.le_mix (a0 l) (a1 l) S.high h4, y, so, by rw [zero f0]; exact yf, fun j j1 j2 => by rw [et j]; exact yj j j1 j2, ?_⟩
    rw [et l']
    rcases l0 with h | h
    · exact .inl h
    · rw [zero h]; exact yl
  obtain ⟨n1, n2⟩ := not_or.1 l0
  obtain ⟨p1, p2, p3⟩ := yl.resolve_left n1
  have b0 := lt_of_le_of_ne (a0 l') (Ne.symm n2)
  obtain ⟨S', h | h⟩ := (Bd p1 p3).next O ht K hf fun p hp => absurd hp (hk p)
  swap
  · exact .inr ⟨f₁, .inl ⟨S', h⟩⟩
  refine .inr ⟨f₁, .inr ⟨h, ?_⟩⟩
  have e2 : (plc r α c (t + 1) l').2 = H + a l' * ((tgt r α c t l').2 - H) := by rw [ep l', p1]; rfl
  rcases p3.lt_or_eq with k | k
  · refine .inl (.inl ⟨?_, by rw [et l']; exact k⟩)
    rw [ep l', p1]; show 0 < offs b' (b' + a l' * (_ - b'))
    rw [offs_mix D.b0', offs_base D.b0', zero_add, sub_zero]; exact mul_pos b0 k
  have hx : (tgt r α c t l').1 = b' := offs_inj D.b0' (k.symm.trans (offs_base D.b0').symm)
  rcases lt_trichotomy (tgt r α c t l').2 H with k | k | k
  · have : (plc r α c (t + 1) l').2 < H := by rw [e2]; nlinarith
    exact .inr ⟨⟨this.le, by rw [et l']; exact k.le⟩, .inl ⟨this, by rw [et l']; exact k⟩⟩
  · exact absurd (p2.trans (Prod.ext hx k).symm) n1
  · exact .inl (.inr ⟨by rw [e2]; nlinarith, by rw [et l']; exact k⟩)

/-! ## 5. `Dropped` ends the start -/

/-- **`Dropped` is `Aged`.** -/
theorem aged_of_dropped (h : Dropped r α c b b' l l' H t) (D : Duo r α c e b b' l l') : ∃ g Z f, Stand r α c b l l' g H Z ∧ InHalf r α c b' f ∧ Aged r α c b' e l l' f H t := by
  obtain ⟨Sk, f, hf, h1, h2, Q, hQ, od⟩ := h
  obtain ⟨⟨g, Z, K, -⟩, -, ⟨p1, -⟩, -⟩ := Sk.stale.again
  have fl := (SevenLastHomeOutSkewed.foll_ne D hf.1).2
  refine ⟨g, Z, f, K, hf, SevenLastMono.team_in D (by rw [p1, offs_base D.b0]) Sk.stale.lead, ⟨h1, h2⟩, by rw [p1]; show H - 1 / 3 ≤ H; linarith, _, od, ?_, fun j j1 j2 => ?_, ?_⟩
  · rw [Function.update_of_ne fl, Function.update_self]
  · rw [Function.update_of_ne j2, Function.update_of_ne j1]
  · rw [Function.update_self]
    exact hQ.imp_right fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3⟩

/-- **`Aged` ends the start**: `f` leaves its row within one epoch, and then `l` is blind. -/
theorem Aged.ends (S : Aged r α c b' e l l' f H s) (O : Opn r α c e b b' l l' T) (K : Stand r α c b l l' g H Z) (hf : InHalf r α c b' f) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (heldEpochs J N) s T) : False := by
  have D := O.duo
  have run : ∀ t, s ≤ t → t ≤ T → Aged r α c b' e l l' f H t ∨ ∃ f₁, (Slack r α c b l f₁ f H t ∧ Sunk r α c H f t) ∨ (Bides r α c b b' l l' f₁ f H t ∧ (Above r α c b' H l' t ∨ Under r α c H l' t)) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl S
    | succ t ht ih =>
      intro h
      rcases ih (by omega) with S | ⟨f₁, ⟨S, k⟩ | ⟨S, A⟩⟩
      · exact S.next O (by omega) K hf
      · exact .inr ⟨f₁, .inl (S.sunk_next O (by omega) K hf k)⟩
      · obtain ⟨S₁, S₂ | S₂⟩ := S.next O (by omega) K hf fun p _ hS => A.elim (fun A => .inl (above_good A D hS)) Under.good
        · exact .inr ⟨f₁, .inr ⟨S₂, S.other_next O (by omega) K hf S₂ A⟩⟩
        · exact .inr ⟨f₁, .inl ⟨S₁, S₂⟩⟩
  unfold heldEpochs at hE
  obtain ⟨u, E, E'⟩ := epochs_add 1 hE
  have uT := epochs_le E'
  obtain ⟨x, x1, x2, hl⟩ : ∃ a, s ≤ a ∧ a < u ∧ r.Looks a f := by
    obtain ⟨v', ⟨-, h⟩, hv⟩ := E
    have hv : v' ≤ u := hv
    obtain ⟨a, a', h1, h2, h3, h4, -⟩ := h f
    exact ⟨a, h1, by omega, h4⟩
  have e0 := (D.look hl).1
  have no : ¬ ((plc r α c x f).2 = rowOf w.1.col H f ∧ (tgt r α c x f).2 < rowOf w.1.col H f) := fun ⟨h1, h2⟩ => by
    rw [e0, h1] at h2; exact lt_irrefl _ h2
  rcases run x x1 (by omega) with S | ⟨f₁, ⟨S, k⟩ | ⟨S, -⟩⟩
  · exact no S.mine
  · exact S.sunk_ends O K hf k hB hN hJ (epochs_earlier x2.le E')
  · exact no S.mine

/-- **Every `Dropped` state ends the start**, wherever `l'` is and wherever it heads. -/
theorem dropped_ends (h : Dropped r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (heldEpochs J N) s T) : False := by
  obtain ⟨g, Z, f, K, hf, S⟩ := aged_of_dropped h O.duo
  exact S.ends O K hf hB hN hJ hE

/-- **At `Dropped` the start is not over yet**: `dropped_ends` takes out states that are not already over. -/
theorem dropped_not_over (h : Dropped r α c b b' l l' H t) (D : Duo r α c e b b' l l') : ¬ Over r α c t := by
  obtain ⟨Sk, f, hf, h1, h2, -⟩ := h
  obtain ⟨⟨g, Z, K, A⟩, -, ⟨p1, -⟩, -⟩ := Sk.stale.again
  have hH := A.no_home D K
  have ff := (D.inner t hf.1).foll
  have ne : ∀ {β q}, Leads (plc r α c t) β q → w.1.col f ≠ w.1.col q := fun hq => by rw [lead_col D K.apart hq]; exact K.apart.2 f hf.1
  rintro (h | h | ⟨H', h, -⟩)
  · obtain ⟨-, -, Ξ, ⟨Sv, -⟩ | F, -⟩ := (Service.clean_iff D.n5 D.two w.2.2.2).1 h
    · have gH := (A.rest g K.mg).1
      have gt : (plc r α c t g).2 ≤ Ξ := by
        have := rowOf_le w.1.col Ξ g
        rcases (Sv.foll g (D.inner t K.mg.1).foll).2 with ⟨-, k | k⟩ | ⟨-, -, k, -⟩
        · exact le_of_eq k
        · exact (le_of_eq k).trans (by linarith)
        · exact k
      rcases (Sv.foll f ff).2 with ⟨k, -⟩ | ⟨k, -⟩
      · have k : tgt r α c t f = plc r α c t f := k
        rw [k, h1] at h2; exact lt_irrefl _ h2
      · have k : rowOf w.1.col Ξ f ≤ (tgt r α c t f).2 := k
        unfold rowOf row at k h2; linarith
    · have x0 : gap w.1.col (plc r α c t) Ξ f = 0 := by
        by_contra hn
        obtain ⟨β, q, hq, hc, -⟩ := F.back f ff hn
        exact ne hq hc.2.1
      have y0 : gap w.1.col (tgt r α c t) Ξ f = 0 := by
        by_contra hn
        obtain ⟨β, q, hq, hc, -⟩ := F.out f ff hn
        exact ne hq hc.2.1
      unfold gap at x0 y0
      linarith
  · have := (h b l (D.lead t)).1.1
    change offs b (plc r α c t l).1 = 2 / 5 at this
    rw [p1, offs_base D.b0] at this; norm_num at this
  · exact hH (SevenMixed.home_x.1 ⟨H', h⟩)

/-! ## 6. The residual of case B -/

/-- The epochs of `falsely_ends`. -/
def fallEpochs (J N S : ℕ) : ℕ := dropAllEpochs J N S + heldEpochs J N

/-- **A leader that drops off a homecoming, with a false start after it (`Falsely`): the start is over in time.** -/
theorem falsely_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Falsely r α c b b' l l' σ T₁) (hE : r.EpochsBetween (fallEpochs J N (SevenStartEnds.size δ w.1)) σ T) : False := by
  unfold fallEpochs at hE
  obtain ⟨T₂, E, E'⟩ := epochs_add _ hE
  obtain ⟨-, H, τ, x, u, v, ⟨-, -, -, -, hv⟩, -, -, -, R⟩ := falsely_or_dropped (O.mono (epochs_le E')) n8 hB hN hJ h E
  exact dropped_ends R O hB hN hJ (epochs_earlier hv E')

/-- **What is left of `OutDropped`**: only its first case, `Called` at the first look of `l'` at a homecoming after a last step. -/
structure OutMet (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧ (∃ H, SevenLastHomeOutBack.Called r α c b b' l l' H σ) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ

/-- **`OutMet` implies `OutDropped`**, at the same times. -/
theorem OutMet.outDropped (h : OutMet r α c b b' l l' X t T) : OutDropped r α c b b' l l' X t T := by
  obtain ⟨h0, u, σ, hh, hu, h4⟩ := h
  exact ⟨⟨h0, u, σ, hh, hu, .inl h4⟩, u, σ, hh, hu, .inl h4⟩

/-- `OutCalled` up to `T₁`, and some more epochs: `OutMet`, if the start is not over. -/
theorem met_of_called (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutCalled r α c b b' l l' X t T₁) (hE : r.EpochsBetween (fallEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : OutMet r α c b b' l l' X t T := by
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, hu, h4 | h4⟩ := h.back
  · exact ⟨h.old, u, σ, ⟨h1, h2, h3.trans (epochs_le hE)⟩, hu, h4⟩
  · exact (falsely_ends O n8 hB hN hJ h4 (epochs_earlier h3 hE)).elim

/-- The epochs of `over_or_outMet`. -/
def allMetEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutBack.lateEpochs n κ ρ B J N S + fallEpochs J N S

/-- **`OutLeft` at the first last step is over in time or `OutMet`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outMet (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (allMetEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutMet r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  unfold allMetEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_outCalled D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (met_of_called ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hB hN hJ h hE₂)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutMet`, or `InLess` as it is. -/
def HomeMet (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutMet r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeMet` implies `HomeDropped`**, the residual of `SevenLastHomeOutSkewed.lean`, at the same times. -/
theorem HomeMet.homeDropped (h : HomeMet r α c b b' l l' t T) : HomeDropped r α c b b' l l' t T :=
  let ⟨X, R, h⟩ := h
  ⟨X, R, h.imp_left OutMet.outDropped⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeMet` for one of the leaders. -/
theorem over_or_homeMet (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (allMetEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeMet r α c b b' l l' t T ∨ HomeMet r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold allMetEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_homeCalled D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, .inl (met_of_called O n8 hB hN hJ h hE₂)⟩)
  · exact .inr (.inl ⟨X, R, .inr h⟩)
  · exact .inr (.inr ⟨X, R, .inl (met_of_called O.symm n8 hB.symm hN hJ h hE₂)⟩)
  · exact .inr (.inr ⟨X, R, .inr h⟩)

end SevenLastHomeOutDropped
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
