module

public import MobilityMatters.Survey.Separation.Async.SevenLastBareCloseOutLeft

@[expose] public section

/-!
# Even teams: `BareCloseOutLeftRest`, the followers above the twins and the followers behind

Hub task 8087, after 8068 (`SevenLastBareCloseOutLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1), the case that is left for `n ≥ 16`, gets a smaller residual; it is not closed, and no run that is never over is given.  Item (2), `n = 8..14` without twins on
their row, and item (3), whether a run reaches the case, are open.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns, the target of `l'` is outside, and `X` is a level that is read at `t`.  *Twins* at `h` are two free followers of the half of `l'`, of one colour, that rest at `h`.  In
`BareCloseOutLeftRest` twins on their row have the colour of `l'`, `l` has a smaller one, `l'` is more than `1/2` and at most `3/4` above them, and a follower of the half of `l'` is `1/4` under them.

## Results

1. **A follower above the twins, in either half** (`BareCloseOutSixteenHigh`): place and target more than `1/4` above them.  Two colours.
2. **A follower under the twins that is behind** (`BareCloseOutSixteenBehind`): place and target under them, and another follower with their colour is nearer to the base of `l'`; `l` does not have their colour.  Every follower of the half of `l` under the twins is of this
   kind.
3. **With one of the two the start is over in time** (`over_of_bareCloseOutSixteenStuck`), two colours, every even `n ≥ 8`, from the state at `t` only.
4. **So `BareCloseOutLeftRest` is over in time or it is `BareCloseOutSixteenRest`** (`over_or_bareCloseOutSixteenRest`), a condition on one state: `BareCloseOutLeftRest`, and there is no follower as in 1 or 2.
5. **Two colours, `n ≥ 16`** (`BareCloseOutSixteenRest.sixteen`).  Besides the places of 8068, what is left has no target of a follower above `X - 9/4`; no follower of the half of `l` under `X - 5/2`; and either the follower `k` at `X - 11/4` has the second colour and is the only one
   of this colour under `X - 5/2`, or it looks at `t`.  So a follower of the first colour at its row, at `X - 3/2`, does not rest: it is on its way to an old target at least `3/4` lower.
6. **`BareClose` is over in time or `BareCloseOutSixteenClose`** (`over_or_bareCloseOutSixteenClose`), two colours, even `n ≥ 8`.

**What is smaller.**  `BareCloseOutSixteenRest` is contained in `BareCloseOutLeftRest` (`BareCloseOutSixteenRest.old`), and `BareCloseOutSixteenClose` in `BareCloseOutLeftClose` (`BareCloseOutSixteenClose.old`); what they take out is over in time, by 4 and 6.  It is not shown
that a run reaches a state that is taken out.

## Why

* **No signal** (`bareCloseOutSixteen_no_signal`).  `BareCloseOutStuck` of 8047 has followers above the twins only in the half of `l'`, since one of the half of `l` might obey a signal of `l`.  It does not, as long as `l'` is on its base column between `h + 1/2` and `h + 1`.  In a
  service `l'` would be at the level, and a twin is neither there nor on its row under it.  In a final phase a leader off its column has all followers exactly on their rows; then `l'` is on no row, is not at the level and is not called, so no follower is shown with the colour of
  `l'`.  The twins and the looking follower are not at one height, so they are shown with two colours; with `l'` that makes three.
* **Above** (`BareCloseOutSixteenHigh.next`).  So the follower reads a level, and the twins fix it.  It is more than `1/4` above their row, so it takes a colour of a smaller rank and aims at least `3/4` above them.
* **Behind** (`BareCloseOutSixteenBehind.next`).  If the follower takes the colour of the twins, it is off its row, so it is the closest one for a leader of this colour.  This is not `l`, by its colour, and not `l'`, as another one is nearer.  So it takes a colour of a greater rank
  and aims lower.  The exception of the program that kept 8068 from ending (a leader of a smaller colour off its row) is not reached.
* **No homecoming.**  A homecoming has all followers at one height.  So `SevenLastHomeOutBack.over_or_called` ends the start.

## Status table

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases).  *Open* is `O : Opn … T` (*Duo*, a frame at the start, not over up to `T`), with *Now* `ht : t ≤ T`.  *Eight* is `n8 : 8 ≤ n`.  *Two* is `card`
(exactly two colours).  *Frame* is `hF`.  *Low* is `hH : Low` and `hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, `κ` the number of colours; *Bounds* is *Low* and `hJ : H + 8 κ + 10 ≤ J δ/α`.  *Home* is `home`, `home'` (both leaders on their base columns at `t`).  *Read* is
`R : Reads r α c t X`.  *Sink* is `sink` (at `t` no target of a follower is above its place).  *Past* is `P : Past` (from the last rest to `t`).  *Side* is `o` (`l'` is not inside at `t`), *Out* is `o'` or `out'` (the target of `l'` is outside at `t`).  *Twins* is
`W : BareCloseOutTwins` at `t`.  *Inner* is `hj` (`j` is a follower).  `hE` is a number of epochs, named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`bareCloseOutSixteen_no_signal`** | `tm : Team`, *Two*, `hi` (`i` is a follower), `hc`, `hcf` (the colours that are shown), `hG` (a service or a final phase is shown), `hp'`, `at'` (`p'` leads at `β'` and is on this column), `fi`, `hf`, `ow` (`f ≠ i` is a follower of its half), `fh`, `ih` (`f` is at `h`, `i` is not), `y1`, `y2` (`p'` is between `h + 1/2` and `h + 1`), `hp` (`p` leads at `β`) | PROVED, one view |
| **`bareCloseOutSixteen_look`** | *Open*, *Two*, *Now*, *Side*, *Twins*, `S : BareCloseOutSixteenSeat`, *Inner*, `jh` (`j` is not at `h`), `hl` (`j` looks) | PROVED, one look |
| `BareCloseOutSixteenStuck.no_home` | `S : BareCloseOutSixteenStuck` | PROVED, one state |
| `BareCloseOutSixteenSeat.next` | `S : BareCloseOutSixteenSeat`, *Duo*, *Side*, *Out* | PROVED, one event, any colours |
| **`BareCloseOutSixteenHigh.next`** | `S : BareCloseOutSixteenHigh`, *Twins*, *Open*, *Eight*, *Two*, *Now*, *Side*, *Out*, *Inner* | PROVED, one event |
| **`BareCloseOutSixteenBehind.next`** | `S : BareCloseOutSixteenBehind`, *Twins*, *Open*, *Eight*, *Now*, *Side*, *Inner* | PROVED, one event, any colours |
| `BareCloseOutSixteenStuck.lasts` | `S : BareCloseOutSixteenStuck`, *Open*, *Eight*, *Two*, *Side*, *Out*; for each `σ` from `t` to `T` | PROVED, over time |
| **`over_of_bareCloseOutSixteenStuck`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, *Home*, *Out*, `S : BareCloseOutSixteenStuck`, `hE` | PROVED: over in time; `SevenLastHomeOutBack.outEpochs` |
| `BareCloseOutSixteenRest.old` | `h : BareCloseOutSixteenRest` | PROVED: `BareCloseOutLeftRest` |
| **`over_or_bareCloseOutSixteenRest`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, *Home*, `L : BareCloseOutLeftRest`, `hE` | PROVED: over in time or `BareCloseOutSixteenRest`; `SevenLastHomeOutBack.outEpochs`; `BareCloseOutSixteenRest` is OPEN |
| `BareCloseOutSixteenRest.others` | `L : BareCloseOutSixteenRest`, *Sink*, *Twins*, `hX` (they are on their row under `X`), *Inner* | PROVED, one state, any colours |
| **`BareCloseOutSixteenRest.sixteen`** | `L : BareCloseOutSixteenRest`, *Past*, *Open*, `n16 : 16 ≤ n`, *Low*, `hE`, *Two*, *Home*, *Read* | PROVED, the state at `t`; `SevenLooseReturn.outEpochs` |
| `BareCloseOutSixteenClose.old` | `h : BareCloseOutSixteenClose` | PROVED: `BareCloseOutLeftClose` |
| **`over_or_bareCloseOutSixteenClose`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, `h : BareClose` up to `T₁`, `hE` from `T₁` to `T` | PROVED: over in time or `BareCloseOutSixteenClose`; `bareCloseOutEpochs`; `BareCloseOutSixteenClose` is OPEN |
| `BareCloseOutSixteenSeat`, `BareCloseOutSixteenHigh`, `BareCloseOutSixteenBehind`, `BareCloseOutSixteenStuck`, `BareCloseOutSixteenRest`, `BareCloseOutSixteenClose` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **The case that is left for `n ≥ 16`**, two colours, with the places of result 5.  The follower `1/4` under the twins may go back to their row while `l` is off the row of its own colour, and followers of the first colour may come down to old targets at most `1/4` above the twins.
  It is not shown to end, nor to be impossible, and no run with it is given.  Nothing is said here about the place or the target of `l`, nor whether the leaders can come to the home line of the twins.
* **`n` from 8 to 14 without twins on their row**: `BareCloseOutLeft` for these is not treated.  This is item (2).  Where there are twins, results 3 and 4 hold for these `n` too.
* **Whether an admitted run reaches the case**, item (3), and whether one reaches a state that is taken out here.
* **The statement from a start** is not composed here, as the task says.
* **Three or more colours**: a follower above the twins in the half of `l`, and results 3 to 6, are for two colours.
* A start that is not `RestRooted`; a start with a leader outside; what a run does after a homecoming in the case that is left.
* The numbers of epochs are sums, not claimed to be sharp.
* `n = 4` and `n = 6`; odd teams; what comes after the start is over (`Over` is not separation).
* So the correctness of the program for even teams stays open, and so does the headline row for Theorem 2.  The printed program of the paper is not formalised here.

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

namespace SevenLastBareCloseOutSixteen

open SevenSpan (plc tgt)
open SevenLastFalls (Views)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo sig_off)
open SevenLooseBreak (Low Opn)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeStrip (Reads)
open SevenLastHomeInRest (Past)
open SevenLastOutsideOld (RestRooted)
open SevenLastJoined (Stop Astray)
open SevenLastBareAstray (BareClose)
open SevenLastBareCloseJoin (bareCloseJoin_near)
open SevenLastBadInside (Shown svc_foll)
open SevenLastManyLeader (closest_one)
open SevenLastBareCloseOut
open SevenLastBareCloseOutLeft

/-! ## 1. One view: with `l'` on its base column no signal is shown -/

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {β β' X₀ h v : ℝ} {f i p p' : Fin n}

/-- **No signal beside twins**, two colours: a service or a final phase is shown to the follower `i`.  The leader `p'` is on its base column `β'`, more than `1/2` and less than `1` above the height `h` of a follower `f ≠ i` of its half, and `i` is not at the height `h`.
Then the other leader is on its base column too. -/
theorem bareCloseOutSixteen_no_signal (tm : Team x col e) (card : (palette col).card = 2) (hi : Foll n (x i).1) (hc : ∀ j, c j ∈ palette col) (hcf : ∀ q, q ≠ i → Foll n (x q).1 → c q = col q)
    (hG : InService n (palette col) (Shown x c v) X₀ ∨ InFinal n (palette col) (Shown x c v) X₀) (hp' : Leads x β' p') (at' : (x p').1 = β') (fi : f ≠ i) (hf : Foll n (x f).1) (ow : Own β' (x f).1)
    (fh : (x f).2 = h) (ih : (x i).2 ≠ h) (y1 : h + 1 / 2 < (x p').2) (y2 : (x p').2 < h + 1) (hp : Leads x β p) : (x p).1 = β := by
  have far : ∀ {k Z}, Foll n (x k).1 → Own β' (x k).1 → (x p').1 ≠ (sig n (palette col).card β' Z (x k).1 (rk (palette col) (c k))).1 := fun {k Z} hk hko h =>
    sig_off hp'.1 (tm.onCol hk) hko hk (rk_pos (hc _)) (rk_le (palette col) _) (h.symm.trans at')
  have reach : Reach n (palette col) (Shown x c v) β' X₀ ((x p').1, (x p').2 - v) → (x p').2 = X₀ + v := fun h => by
    rcases h with h | ⟨q, hq, hqf, hqo, ⟨s, -, -, e1, e2⟩, -⟩
    · have : (x p').2 - v = X₀ := congrArg Prod.snd h
      linarith
    · obtain ⟨j, rfl⟩ := Shown.ex hq
      have e1 : (x p').1 - β' = s * ((sig n (palette col).card β' X₀ (x j).1 (rk (palette col) (c j))).1 - β') := e1
      have e2 : (x p').2 - v - X₀ = s * ((sigOf n (palette col) β' X₀ (((x j).1, (x j).2 - v), c j)).2 - X₀) := e2
      have s0 : s = 0 := by
        rw [at', sub_self] at e1
        exact (mul_eq_zero.1 e1.symm).resolve_right fun h => far hqf hqo (Z := X₀) (by rw [at']; linarith)
      rw [s0, zero_mul] at e2; linarith
  have rf : (1 : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast rk_pos (mem_palette col f)
  have cf := hcf f fi hf
  rcases hG with hI | hF
  · exfalso
    have hy := reach (hI.2.2 β' hp'.1 _ (Shown.mem p') hp'.2)
    rcases svc_foll cf hf hI with h1 | h1 | ⟨γ, q, hq, hqo, h1, -⟩
    · linarith
    · unfold rowOf row at h1; linarith
    · obtain rfl : γ = β' := own_unique hq.1 hp'.1 (tm.onCol hf) hqo ow
      obtain rfl := tm.lead_one hq hp'
      exact far hf ow (Z := X₀ + v) (by rw [cf]; exact congrArg Prod.fst h1)
  · by_contra nb
    have right : ∀ q ∈ Shown x c v, Foll n q.1.1 → Right (palette col) X₀ q := by
      rcases hF.2 β hp.1 _ (Shown.mem p) hp.2 with h1 | h1 | h1 | h1
      · exact absurd h1.2.1 nb
      · exact absurd (congrArg Prod.fst h1) nb
      · exact absurd h1.1 nb
      · exact h1.1
    have at_ : ∀ j, Foll n (x j).1 → (x j).2 - v = X₀ - (rk (palette col) (c j) + 1 / 2) := fun j hj => right _ (Shown.mem j) hj
    have hh := at_ f hf
    rw [cf, fh] at hh
    rcases hF.2 β' hp'.1 _ (Shown.mem p') hp'.2 with h1 | h1 | ⟨-, -, -, q, hq, hqf, -, -, hq4⟩ | ⟨-, h1 | ⟨h1, -⟩⟩
    · have h1 : (x p').2 - v = X₀ - (rk (palette col) (c p') + 1 / 2) := h1.2.2
      exact bareCloseOutLeft_nat (d := rk (palette col) (c p')) (d' := rk (palette col) (col f)) (by linarith) (by linarith)
    · have h1 : (x p').2 - v = X₀ := congrArg Prod.snd h1
      linarith
    · have h1 : q.1.2 = X₀ - (rk (palette col) q.2 + 1 / 2) := right q hq hqf
      unfold off row at hq4
      rw [h1, sub_self, abs_zero] at hq4
      norm_num at hq4
    · have := reach h1
      linarith
    · have n1 : c f ≠ c p' := h1 _ (Shown.mem f) hf
      have n2 : c i ≠ c p' := h1 _ (Shown.mem i) hi
      have n3 : c i ≠ c f := fun h2 => ih (by
        have := at_ i hi
        rw [h2, cf] at this
        linarith)
      have := Finset.two_lt_card.2 ⟨_, hc f, _, hc i, _, hc p', n3.symm, n1, n2⟩
      omega

end view

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n} {s s₀ t σ T T₁ N J : ℕ} {H X h : ℝ}

/-- **`l'` has left its base column, or it is more than `1/2` and less than `1` above `h`.** -/
def BareCloseOutSixteenSeat (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop :=
  0 < offs b' (plc r α c t l').1 ∨ (h + 1 / 2 < (plc r α c t l').2 ∧ (plc r α c t l').2 < h + 1)

/-- **One look of a follower that is not at the height of the twins**, two colours, while `l'` is not inside: it stays, or it reads a final phase.  It obeys no signal, also none of `l`. -/
theorem bareCloseOutSixteen_look (O : Opn r α c e b b' l l' T) (card : (palette w.1.col).card = 2) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (W : BareCloseOutTwins r α c b b' l l' f g h t)
    (S : BareCloseOutSixteenSeat r α c b' l' h t) (hj : Inner w.1.n (plc r α c t j).1) (jh : (plc r α c t j).2 ≠ h) (hl : r.Looks t j) :
    tgt r α c (t + 1) j = plc r α c t j ∨
      (Team (plc r α c t) w.1.col e ∧ ∃ a X, Views w.1.col (plc r α c t) j a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c (t + 1) j).2 = (plc r α c t j).2 + β * (row X (rk (palette w.1.col) a) + s - (plc r α c t j).2) ∧ |s| ≤ 1 / 4) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have hb' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' o).trans (offs_base D.b0').symm)
  obtain ⟨y1, y2⟩ := S.resolve_left (not_lt.2 z')
  have fj : f ≠ j := fun h1 => jh (by rw [← h1]; exact W.rest.1)
  have nh : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, hH⟩
    exact jh ((hH.1 j hj).trans ((hH.1 f W.free.1).symm.trans W.rest.1))
  rcases SevenLastBadInside.gate tm (O.no_wait ht) nh hj.foll hT with h1 | ⟨κ, c1, c2, X₀, hG⟩
  · exact .inl h1
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p hp =>
    bareCloseOutSixteen_no_signal tm card hj.foll c1 c2 hG (D.lead' t) hb' fj W.free.1.foll W.own W.rest.1 jh y1 y2 hp
  rcases bareCloseOutLeft_look tm D.even hj.foll hT home with h1 | ⟨a, X, V, β, s, b0, b1, hz, hs⟩
  · exact .inl h1
  · refine .inr ⟨tm, a, X, V, β, s, b0, b1, hz, ?_⟩
    rcases hs with rfl | ⟨hs, -⟩
    · norm_num [abs_of_pos]
    · exact hs

/-! ## 2. Two kinds of followers that never come to the height of the twins -/

/-- **A follower above the twins**, of either half: its place and its target are more than `1/4` above them, and `l'` is seated. -/
structure BareCloseOutSixteenHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' j : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop where
  up : h + 1 / 4 < (plc r α c t j).2
  aim : h + 1 / 4 < (tgt r α c t j).2
  seat : BareCloseOutSixteenSeat r α c b' l' h t

/-- **A follower under the twins that is behind**: its place and its target are under them, `l` does not have their colour, and another follower with their colour is nearer to the base of `l'`. -/
structure BareCloseOutSixteenBehind (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l f j : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop where
  low : (plc r α c t j).2 < h
  aim : (tgt r α c t j).2 < h
  hue : w.1.col l ≠ w.1.col f
  near : ∃ m, Inner w.1.n (plc r α c t m).1 ∧ w.1.col m = w.1.col f ∧ |(plc r α c t m).1 - b'| < |(plc r α c t j).1 - b'|

/-- **Twins, and a follower of one of the two kinds.**  A condition on one state. -/
def BareCloseOutSixteenStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ f g h j, BareCloseOutTwins r α c b b' l l' f g h t ∧ Inner w.1.n (plc r α c t j).1 ∧ (BareCloseOutSixteenHigh r α c b' l' j h t ∨ BareCloseOutSixteenBehind r α c b' l f j h t)

theorem BareCloseOutSixteenStuck.no_home (S : BareCloseOutSixteenStuck r α c b b' l l' t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  obtain ⟨f, g, h, j, W, hj, S⟩ := S
  have h1 := hH.1 f W.free.1
  have h2 := hH.1 j hj
  rw [W.rest.1] at h1
  rcases S with S | S
  · linarith [S.up]
  · linarith [S.low]

/-- One event for the seat of `l'`. -/
theorem BareCloseOutSixteenSeat.next (S : BareCloseOutSixteenSeat r α c b' l' h t) (D : Duo r α c e b b' l l') (o : 0 ≤ offs b' (plc r α c t l').1) (o' : 0 < offs b' (tgt r α c t l').1) :
    BareCloseOutSixteenSeat r α c b' l' h (t + 1) := by
  unfold BareCloseOutSixteenSeat at S ⊢
  rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
  · rcases b0.eq_or_lt with rfl | b0
    · have : plc r α c (t + 1) l' = plc r α c t l' := by rw [e1]; unfold partWay; simp
      rw [this]; exact S
    · left
      rw [e1]
      show 0 < offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']
      nlinarith [mul_pos b0 o', mul_nonneg (sub_nonneg.2 b1) o]
  · rw [e1]; exact S

/-- **One event: a follower above the twins stays above them**, two colours. -/
theorem BareCloseOutSixteenHigh.next (S : BareCloseOutSixteenHigh r α c b' l' j h t) (W : BareCloseOutTwins r α c b b' l l' f g h t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2)
    (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (o' : 0 < offs b' (tgt r α c t l').1) (hj : Inner w.1.n (plc r α c t j).1) : BareCloseOutSixteenHigh r α c b' l' j h (t + 1) := by
  have D := O.duo
  have h3 := S.up
  suffices h1 : h + 1 / 4 < (plc r α c (t + 1) j).2 ∧ h + 1 / 4 < (tgt r α c (t + 1) j).2 from ⟨h1.1, h1.2, S.seat.next D o o'⟩
  rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have e3 : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
    rw [e2, e3]
    have := bareCloseOut_mix b0 b1 (neg_lt_neg h3) (neg_lt_neg S.aim)
    exact ⟨by linarith, S.aim⟩
  rw [e1]
  refine ⟨h3, ?_⟩
  rcases bareCloseOutSixteen_look O card ht o W S.seat hj (by linarith : h < _).ne' hl with h1 | ⟨tm, a, X, V, β, s, b0, b1, hz, hs⟩
  · rw [h1]; exact h3
  have eh := W.seen D n8 tm V (fun h1 => by rw [← h1, W.rest.1] at h3; linarith) (fun h1 => by rw [← h1, W.rest'.1] at h3; linarith)
  obtain ⟨h1, h2⟩ := abs_le.1 V.own.1
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  unfold row at h1 h2 hz
  have ne : a ≠ w.1.col f := fun h => by rw [h] at h1 h2; linarith
  have q := SevenLastBareAstray.bare_rank_gap V.mem (mem_palette w.1.col f) ne
  have q : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by
    rcases le_abs.1 q with q | q <;> linarith
  rw [hz]
  have := bareCloseOut_mix (q := -(X - ((rk (palette w.1.col) a : ℝ) + 1 / 2) + s)) (μ := -(h + 1 / 4)) b0 b1 (neg_lt_neg h3) (by linarith)
  linarith

/-- **One event: a follower under the twins that is behind stays under them**, any number of colours. -/
theorem BareCloseOutSixteenBehind.next (S : BareCloseOutSixteenBehind r α c b' l f j h t) (W : BareCloseOutTwins r α c b b' l l' f g h t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n)
    (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (hj : Inner w.1.n (plc r α c t j).1) : BareCloseOutSixteenBehind r α c b' l f j h (t + 1) := by
  have D := O.duo
  have h3 := S.low
  obtain ⟨m, hm, mc, mn⟩ := S.near
  suffices h1 : (plc r α c (t + 1) j).2 < h ∧ (tgt r α c (t + 1) j).2 < h from
    ⟨h1.1, h1.2, S.hue, m, D.inner (t + 1) hm, mc, by rw [D.column (t + 1) hm, D.column (t + 1) hj]; exact mn⟩
  rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact ⟨bareCloseOut_mix b0 b1 h3 S.aim, S.aim⟩
  rw [e1]
  refine ⟨h3, ?_⟩
  rcases bareCloseOut_look O ht o hj hl with h1 | ⟨tm, a, X, V, β, s, b0, b1, hz, hs, -⟩ | ⟨-, h1⟩
  · rw [h1]; exact h3
  swap
  · exact h1.trans_lt h3
  have eh := W.seen D n8 tm V (fun h1 => by rw [← h1, W.rest.1] at h3; exact lt_irrefl _ h3) (fun h1 => by rw [← h1, W.rest'.1] at h3; exact lt_irrefl _ h3)
  obtain ⟨h1, h2⟩ := abs_le.1 V.own.1
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have ne : a ≠ w.1.col f := fun ha => by
    have neg : (plc r α c t j).2 - row X (rk (palette w.1.col) a) ≠ 0 := by rw [ha]; unfold row; linarith
    obtain ⟨γ, p, hp, hpc, -, cl⟩ := V.own.2 neg
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact S.hue (hpc.trans ha)
    · exact absurd (cl m (fun h => by rw [h] at mn; exact lt_irrefl _ mn) hm.foll (mc.trans ha.symm)) (not_le.2 mn)
  unfold row at h1 h2 hz
  have q := SevenLastBareAstray.bare_rank_gap V.mem (mem_palette w.1.col f) ne
  have q : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) a := by
    rcases le_abs.1 q with q | q <;> linarith
  rw [hz]
  exact bareCloseOut_mix b0 b1 h3 (by linarith)

/-- **The two kinds last as long as the run is open**, two colours. -/
theorem BareCloseOutSixteenStuck.lasts (S : BareCloseOutSixteenStuck r α c b b' l l' t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (o : 0 ≤ offs b' (plc r α c t l').1)
    (o' : 0 < offs b' (tgt r α c t l').1) : ∀ σ, t ≤ σ → σ ≤ T → BareCloseOutSixteenStuck r α c b b' l l' σ ∧ 0 ≤ offs b' (plc r α c σ l').1 ∧ 0 < offs b' (tgt r α c σ l').1 := by
  intro σ hσ
  induction σ, hσ using Nat.le_induction with
  | base => exact fun _ => ⟨S, o, o'⟩
  | succ σ hσ ih =>
    intro h1
    obtain ⟨S, h3, h4⟩ := ih (by omega)
    refine ⟨?_, bareCloseOut_lead O h3 h4 fun _ => S.no_home⟩
    obtain ⟨f, g, h, j, W, hj, Q⟩ := S
    exact ⟨f, g, h, j, W.next O (by omega) h3, O.duo.inner (σ + 1) hj, Q.imp (fun Q => Q.next W O n8 card (by omega) h3 h4 hj) fun Q => Q.next W O n8 (by omega) h3 hj⟩

/-- **The target of `l'` outside, both leaders home, and a follower of one of the two kinds: over in time**, two colours, even `n ≥ 8`, from the state at `t` only. -/
theorem over_of_bareCloseOutSixteenStuck (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (out' : 0 < offs b' (tgt r α c t l').1) (S : BareCloseOutSixteenStuck r α c b b' l l' t)
    (hE : r.EpochsBetween (SevenLastHomeOutBack.outEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases SevenLastHomeOutBack.over_or_called D n8 hF hH hN hJ home home' out' hE with h | ⟨σ, s1, s2, h⟩
  · exact hO h
  · refine (S.lasts O n8 card (by rw [home', offs_base D.b0']) out' σ s1 s2).1.no_home ?_
    rcases h with ⟨⟨H, h⟩, -⟩ | ⟨H, h, -⟩
    exacts [⟨H, h.home⟩, ⟨H, h.1⟩]

/-! ## 3. The residual -/

/-- **The residual of this file, a condition on the state at `t` alone**: `BareCloseOutLeftRest`, and no follower is of one of the two kinds. -/
def BareCloseOutSixteenRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  BareCloseOutLeftRest r α c b b' l l' X t ∧ ¬ BareCloseOutSixteenStuck r α c b b' l l' t

/-- It is contained in `BareCloseOutLeftRest`. -/
theorem BareCloseOutSixteenRest.old (h : BareCloseOutSixteenRest r α c b b' l l' X t) : BareCloseOutLeftRest r α c b b' l l' X t := h.1

/-- **`BareCloseOutLeftRest` leads in time to the end of the start, or it is `BareCloseOutSixteenRest`**, two colours, even `n ≥ 8`. -/
theorem over_or_bareCloseOutSixteenRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (L : BareCloseOutLeftRest r α c b b' l l' X t)
    (hE : r.EpochsBetween (SevenLastHomeOutBack.outEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ BareCloseOutSixteenRest r α c b b' l l' X t := by
  by_cases S : BareCloseOutSixteenStuck r α c b b' l l' t
  · exact .inl (over_of_bareCloseOutSixteenStuck D n8 hF hH hN hJ card home home' L.1.1.1.old.old.out S hE)
  · exact .inr ⟨L, S⟩

/-- **The other followers in the residual**, with twins on their row: no follower has its target more than `1/4` above the twins; a follower under them is nearer to the base of `l'` than every other follower of their colour. -/
theorem BareCloseOutSixteenRest.others (L : BareCloseOutSixteenRest r α c b b' l l' X t) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2)
    (W : BareCloseOutTwins r α c b b' l l' f g h t) (hX : h = row X (rk (palette w.1.col) (w.1.col f))) (hj : Inner w.1.n (plc r α c t j).1) :
    (tgt r α c t j).2 ≤ h + 1 / 4 ∧ ((plc r α c t j).2 < h → ∀ q, Inner w.1.n (plc r α c t q).1 → w.1.col q = w.1.col f → |(plc r α c t j).1 - b'| ≤ |(plc r α c t q).1 - b'|) := by
  have B := L.1.2 f g h W hX
  refine ⟨not_lt.1 fun h1 => L.2 ⟨f, g, h, j, W, hj, .inl ⟨h1.trans_le (sink j hj), h1, .inr ⟨B.high.1, by linarith [B.high.2]⟩⟩⟩, fun h1 q hq hc => not_lt.1 fun h2 => ?_⟩
  exact L.2 ⟨f, g, h, j, W, hj, .inr ⟨h1, (sink j hj).trans_lt h1, B.first.ne, q, hq, hc, h2⟩⟩

/-- **With sixteen robots or more**, two colours, in the residual at the first last step: the state of `BareCloseOutLeftRest.sixteen`, and besides: no target of a follower is above `X - 9/4`, so every follower of the first colour that is
at least at `X - 7/4` is on its way down to an old target; no follower of the half of `l` is under `X - 5/2`; and if the follower `k` at `X - 11/4` has the second colour, it is the only one of this colour under `X - 5/2`. -/
theorem BareCloseOutSixteenRest.sixteen (L : BareCloseOutSixteenRest r α c b b' l l' X t) (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n16 : 16 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) :
    (rk (palette w.1.col) (w.1.col l) = 1 ∧ rk (palette w.1.col) (w.1.col l') = 2) ∧ (X - 2 < (plc r α c t l').2 ∧ (plc r α c t l').2 ≤ X - 7 / 4) ∧
      (∃ f g, BareCloseOutTwins r α c b b' l l' f g (X - 5 / 2) t ∧ rk (palette w.1.col) (w.1.col f) = 2) ∧
      (∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ X - 9 / 4 ∧ (¬ Own b' (plc r α c t j).1 → X - 5 / 2 ≤ (plc r α c t j).2)) ∧
      ∃ k, Inner w.1.n (plc r α c t k).1 ∧ Own b' (plc r α c t k).1 ∧ (plc r α c t k).2 = X - 11 / 4 ∧ (tgt r α c t k).2 ≤ X - 11 / 4 ∧
        ((rk (palette w.1.col) (w.1.col k) = 2 ∧ ∀ j, j ≠ k → Inner w.1.n (plc r α c t j).1 → rk (palette w.1.col) (w.1.col j) = 2 → X - 5 / 2 ≤ (plc r α c t j).2) ∨ r.Looks t k) := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (by rw [home, offs_base D.b0] : offs b (plc r α c t l).1 ≤ 0) (by rw [home', offs_base D.b0'] : offs b' (plc r α c t l').1 ≤ 0)
  obtain ⟨h1, h2, ⟨f, g, W, rf⟩, k, hk, ow, pk, tk, ck⟩ := L.1.sixteen P O n16 hH hN hE card home home' R
  have hX : X - 5 / 2 = row X (rk (palette w.1.col) (w.1.col f)) := by rw [rf]; unfold row; push_cast; ring
  have sink := (P.loose t P.le le_rfl).sink
  have inj : ∀ q, rk (palette w.1.col) (w.1.col q) = 2 → w.1.col q = w.1.col f := fun q hq => by
    by_contra ne
    have := SevenLastBareAstray.bare_rank_gap (mem_palette w.1.col q) (mem_palette w.1.col f) ne
    rw [hq, rf, sub_self, abs_zero] at this
    norm_num at this
  have oth := fun {j} hj => L.others (j := j) sink W hX hj
  refine ⟨h1, h2, ⟨f, g, W, rf⟩, fun j hj => ⟨by linarith [(oth hj).1], fun no => not_lt.1 fun low => ?_⟩, k, hk, ow, pk, tk, ck.imp (fun hc => ⟨hc, fun j jk hj cj => not_lt.1 fun low => jk ?_⟩) id⟩
  · exact absurd ((oth hj).2 low f W.free.1 rfl) (not_le.2 (bareCloseJoin_near D.even (D.lead' t).1 (tm.onCol W.free.1.foll) W.own no))
  · exact closest_one tm D.even (D.lead' t).1 hj.foll hk.foll ((oth hj).2 low k hk (inj k hc)) ((oth hk).2 (by linarith) j hj (inj j cj))

/-! ## 4. What is left of `BareClose` -/

/-- **The residual of `BareClose`**: `BareCloseOutSixteenRest` for one of the leaders at the first last step `t`. -/
def BareCloseOutSixteenClose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T₁ : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T₁ ∧ Stop r α c b b' l l' s₀ s t ∧ Astray r α c s₀ t ∧ ∃ X, Reads r α c t X ∧ (BareCloseOutSixteenRest r α c b b' l l' X t ∨ BareCloseOutSixteenRest r α c b' b l' l X t)

/-- It is contained in `BareCloseOutLeftClose`. -/
theorem BareCloseOutSixteenClose.old (h : BareCloseOutSixteenClose r α c b b' l l' s T₁) : BareCloseOutLeftClose r α c b b' l l' s T₁ := by
  obtain ⟨s₀, t, tT, S, A, X, R, h⟩ := h
  exact ⟨s₀, t, tT, S, A, X, R, h.imp (fun h => h.1) fun h => h.1⟩

/-- **`BareClose` leads in time to the end of the start, or it is `BareCloseOutSixteenClose`**, two colours, even `n ≥ 8`; the epochs are those of `over_or_bareCloseOutLeftClose`. -/
theorem over_or_bareCloseOutSixteenClose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (h : BareClose r α c b b' l l' s T₁) (hE : r.EpochsBetween (bareCloseOutEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ BareCloseOutSixteenClose r α c b b' l l' s T₁ := by
  rcases over_or_bareCloseOutLeftClose D n8 hF hH hN hJ card h hE with hO | ⟨s₀, t, tT, S, A, X, R, h⟩
  · exact .inl hO
  unfold bareCloseOutEpochs at hE
  have E := epochs_earlier tT (epochs_fewer hE (Nat.le_add_left _ _))
  have home := A.home _ _ (D.lead t)
  have home' := A.home _ _ (D.lead' t)
  rcases h with h | h
  · exact (over_or_bareCloseOutSixteenRest D n8 hF hH hN hJ card home home' h E).imp id fun h => ⟨s₀, t, tT, S, A, X, R, .inl h⟩
  · exact (over_or_bareCloseOutSixteenRest D.symm n8 hF hH.symm hN hJ card home' home h E).imp id fun h => ⟨s₀, t, tT, S, A, X, R, .inr h⟩

end SevenLastBareCloseOutSixteen
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
