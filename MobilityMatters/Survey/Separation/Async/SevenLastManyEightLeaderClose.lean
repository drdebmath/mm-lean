module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightLeaderSmall

/-!
# Even teams, eight robots, three or more colours: what follows a leader's last step with `LeaderLeftClose`

Hub task 8135, after 8120 (`SevenLastManyEightLeaderSmall.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
never the printed algorithm.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result.**

* **Item (1): settled.  The run of `leaderSmall_reached` is over in time under every admitted continuation** (`leaderClose_ends`): from the last step `t` on, a number of epochs that depends only on the start and on `δ` is enough.  So this run is no counterexample.
* **Item (2), `LeadStep` with `LeaderLeftClose` in general: smaller, not closed.**  The proof of item (1) uses only a condition on the state at `t`, the *closing state* (`LeaderCloseState`), and holds for every even team and any palette.  Taking the closing states out of `LeaderSmallLeft` gives
  `LeaderCloseLeft`, which is OPEN.  The containment is proved, what is taken out is over in time, and the run of item (1) is in the old residual and not in the new one.
* **Item (3): the first question only.**  `HomeSmall` for `l'` and `Joined` speak of the same leader if the target of `l` is on its base column (`leaderClose_same`).  If the targets of both leaders are off, they may speak of different leaders; this is not excluded.  No further reduction is joined in.

## The closing state

Under a height `X`: a follower `f`, strictly in the half of `l`, does not have the colour of `l`, and its place and target are `1/4` or more below its row; two followers `k`, `k'` of one colour rest exactly on their rows; `l` and its target are not inside, and the target is `2/5` or more outside if the place is.
For `l'` one of four cases holds, in place and target (`LeaderCloseAway`): (A) at the height `X` and not inside; (B) more than `2/5` outside; (C) outside and below the row of `k`; (D) both leaders are `2/5` or more outside.  At the last step of the run `X = 0`, `f = 1`, `k = 3`, `k' = 4`, `l = 0`, `l' = 7`, case (A).

**Why it lasts and ends.**
1. *Who sees a final phase reads `X`.*  A reading above `X` puts `f` more than `1/4` off, and with a reading below `X` both `k` and `k'` are above their rows and each is the closest one of its colour to a base of the other half, which is impossible for two followers.
2. *Under `X`* the follower `f` is off its row and must call the leader of its half, `l`, with its own colour.  Only `l`, which does not know its own colour, can believe this.  A service would need `l'` at its height `X`, and then `f` is neither at `X` nor on its row.  So `l'` has no good view, and `k`, `k'` stay.
3. `f` moves only for another colour, of a lower row, and stays `1/4` or more below its own row.
4. `l'` breaks outwards: level, then straight down, or down to the height of `l` if both wait at `2/5`.  These are the cases (A) to (D).  In none of them the places are a homecoming, but for a complete break, which is over.
5. A leader without a good view for ever, beside a follower that rests, ends the start (`SevenLastHomeAlone.blind_over`).

## Status

*Duo* is `D : Duo` (an admitted run of an even team with two leaders `l`, `l'` on the bases `b`, `b'`).  *Open* is `O : Opn` up to `T` (Duo, a frame at the start, and not over up to `T`) with `ht : t ≤ T`.  *Bounds* are `hF : IsFrame` at the start, `hH : Low` with the bound `H`, and `hN`, `hJ` (`N`, `J` large for `H`, the number `κ` of
colours and `δ / α`); *Bounds+* are the same with `H + 1` in `hN`, `hJ`.  *Closing* is `S : LeaderCloseState` at `t`.  *View* is `C : LeaderCloseView`, the same for one view with both leaders on their base columns.  *Last state* is `ex`, `ey`: the places at `t` are `leaderSmallPlace`, the targets `sameLastTarget (-(7/2))`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`leaderClose_ends`** (item 1) | `hδ : 0 < δ`, a start `x₀` with `h₀ : Cells`; then for every run `r` and `t`, `T`: `LeaderSmallRun r t`, `E` epochs from `t` to `T` | PROVED here, over time: over at some `u` with `t < u ≤ T`; `E` depends on `δ` and `x₀` only |
| **`leaderClose_over`** (item 1) | `Z : LeaderSmallRun r t`, `hH : Low`, `hN`, `hJ` (for three colours), `hE` (`leaderCloseEpochs` epochs from `t` to `T`) | PROVED here, over time |
| **`LeaderCloseState.over`** (item 2) | Closing, Duo, Bounds, `hE` (`leaderCloseEpochs` epochs from `t` to `T`) | PROVED here, over time, every even team, any palette |
| **`over_or_leaderClose`** (item 2) | Duo, `n8 : n = 8`, Bounds+, `K : RestRooted` at `s`, `W : HomeLed`, `c3 : 3 ≤ κ`, `hE` (`leaderSmallEpochs + leaderCloseEpochs` epochs from `s` to `T`) | PROVED here, over time: over, or `LeaderCloseLeft`, or `HomeRayLeft`; the last two are OPEN |
| **`leaderClose_join`** (what is taken out) | Duo, Bounds, `h : LeaderSmallLeft` up to `T₁`, `hE` (`leaderCloseEpochs` epochs from `T₁` to `T`) | PROVED here, over time: over, or `LeaderCloseLeft` |
| **`LeaderCloseLeft.old`** | `h : LeaderCloseLeft` | PROVED here: it is part of `LeaderSmallLeft` |
| **`leaderClose_strict`** | `hδ : 0 < δ`, `hδ' : δ ≤ 1/50` | PROVED here: a run in `LeaderSmallLeft` up to every `T ≥ t` and in `LeaderCloseLeft` for no `T` |
| **`leaderClose_same`** (item 3) | Duo, `h : Joined`, `home` (the target of `l` is on its base column) | PROVED here, one state: `HomePerchJoin` for `l'` |
| `leaderClose_off`, `leaderClose_joined_off` | `h : HomeSmall`, or `h : HomePerchJoin`, for `l'` | PROVED here, one state: the target of `l'` is off its base column |
| `leaderClose_stop` | `S`, `S' : Stop` after the same `s`, with any roots | PROVED here: the same time |
| `leaderClose_state` | Last state | PROVED here, one state: Closing |
| `leaderClose_hues`, `_side`, `_idle`, `_gap`, `_low` | none | PROVED here, about the last state |
| `LeaderCloseState.next`, `.away_next`, `.rests` | Closing, Open | PROVED here, one event |
| `LeaderCloseState.lasts` | Closing, `O : Opn` up to `T`, `t ≤ u ≤ T` | PROVED here, over time |
| `LeaderCloseState.view` | Closing, Duo, `z`, `z'` (no leader outside) | PROVED here, one state |
| `LeaderCloseState.blind` | Closing, Duo | PROVED here, one state |
| `LeaderCloseState.no_home` | Closing, Duo, `hW` (no complete break) | PROVED here, one state |
| `LeaderCloseState.side'`, `.at_k`, `.swap` | Closing | PROVED here, one state |
| `leaderClose_hold` | Duo, `hH` (no homecoming), `h` (`l'` and its target `2/5` or more outside) | PROVED here, one event |
| `leaderClose_level` | `5 ≤ n`, `hl` (a leader), `hT` (its look), `hH`, `hWt`, `hS` (no homecoming, no complete break, no good view), `hW` (a follower at `W`), `h1` (at most `2/5` outside), `h2` (more than `3/4` above `W`) | PROVED here, one look |
| `LeaderCloseView.final`, `.no_service` | View, `hp` (a leader), `hF : InFinal` or `hI : InService` | PROVED here, one view |
| `LeaderCloseView.blind`, `.swap`, `.homes`, `.f_ne` | View | PROVED here, one view |
| `LeaderCloseView.lead_or`, `.own` | View, `hp` (a leader); for `own` also `h` (`f` is in its half) | PROVED here, one view |
| `LeaderCloseView.look` | View, `hT` (a look of `l`), `hH`, `hW` (no homecoming, no complete break), `hS` (a good view) | PROVED here, one look |
| `LeaderCloseView.still`, `.sink` | View, `hT` (a look of `k`, of `f`) | PROVED here, one look |
| `leaderClose_clash` | `tm : Team`, `ho` (even), `hk`, `hk'`, `ne` (two followers), `hb`, `hb'` (bases), `o`, `o'` (each in the other half), `h`, `h'` (distances) | PROVED here, one state: impossible |
| `LeaderCloseState`, `LeaderCloseAway`, `LeaderCloseView`, `LeaderCloseAny`, `LeaderCloseLeft`, `leaderCloseEpochs` | | DEFINED |

Everything is a proof.  No search and no simulation was made for this file; the argument was found by hand.  `leaderClose_level` follows `SevenLastHomeAlone.level`, and `no_service`, `look` follow `Spot.view`, `Spot.look` there.

## Not covered here

* **`LeaderCloseLeft`**, OPEN, in both parts, each at a state that is not a closing state in either order of the leaders:
  * **(B)** `Astray` with `HomeSmall` and `Joined`.  No later reduction (`SevenLastHomeInPerchFirmHigh`, `SevenLastHomeInFitLooseCall`, the files `SevenLastHomeOut*`) is joined in.  If the targets of both leaders are off their base columns, it is not shown that `HomeSmall` and `Joined` speak of the same leader; and also for one leader
    the two may read different heights `X`;
  * **(L)** `LeadStep` with `LeaderLeftClose`, both alternatives.  It is not a closing state if, for example, each follower `1/4` or more below its row, in place and target, has the colour of the leader of its half; or no two followers of one colour rest on their rows; or the other leader or its target is not at the height that is read.
* That no run reaches (L) without a closing state: neither shown nor excluded.  No run that reaches `LeaderCloseLeft` is given, in either part, and none that is never over.
* That the second alternative of `LeaderLeftClose` is ever a closing state: not examined.  The run of this file has the first one.
* **`HomeRayLeft`**: OPEN, of other tasks.  So it is not proved that the start is over in the class `HomeLed`.
* `over_or_leaderClose` for two colours only (`κ ≤ 2`), for `n ≥ 10`, outside `HomeLed`, and for starts that are not `RestRooted`.
* `leaderClose_ends` speaks of the runs with `LeaderSmallRun`; that there are any is known for `δ ≤ 1/50` and the start `sameLastFirst c₁` only.
* The numbers of epochs are not claimed to be sharp.
* Odd teams, `n = 4`, and what happens after the start is over.
* The printed program.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
-/

@[expose] public section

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

namespace SevenLastManyEightLeaderClose

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (ne_zero offs_base)
open SevenReturns (offs_mix)
open SevenSeenInside (lev seenBy)
open SevenSeenOver (lev_gap)
open SevenHaltSix (base_of_offs)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLooseBreak (Low Opn)
open SevenLooseRun (Run)
open SevenLastFalls (Views rk_close)
open SevenLastHomeWide (height)
open SevenLastHomeFew (hull)
open SevenLastHomeOld (five8 odd8 baseL c₁ not_out in_of_snd)
open SevenLastOutsideOld (RestRooted)
open SevenLastMono (team_in out_stay)
open SevenLastHomeAlone (blind_over)
open SevenLastManyEightHomeState
open SevenLastManyEightSameLast
open SevenLastManyRoot (sideL sideR)
open SevenLastJoined (Stop TwoPending LeadStep Astray)
open SevenLastBareJoin (HomeSmall bareEpochs)
open SevenLastHueAfterOld (over_or_huesEight)
open SevenLastManyEightTwoWear (HomeLed)
open SevenLastManyEightHomeNext (HomeRayLeft)
open SevenLastHomeInPerchJoin (Joined HomePerchJoin joined_iff)
open SevenLastManyEightLeaderLeft (LeaderLeftClose)
open SevenLastManyEightLeaderSmall

/-! ## 1. One view -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β β' ρ X Z W : ℝ} {l l' f k k' p i : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- Two followers cannot both be the closest one to a base of the other half. -/
theorem leaderClose_clash (tm : Team x col e) (ho : ¬ Odd n) (hk : Inner n (x k).1) (hk' : Inner n (x k').1) (ne : k ≠ k') (hb : Base n β) (hb' : Base n β')
    (o : ¬ Own β (x k).1) (o' : ¬ Own β' (x k').1) (h : |(x k).1 - β| ≤ |(x k').1 - β|) (h' : |(x k').1 - β'| ≤ |(x k).1 - β'|) : False := by
  by_cases hq : β = β'
  · subst hq
    exact ne (tm.foll_inj hk.foll hk'.foll (dist_one ho hb (tm.onCol hk.foll) (tm.onCol hk'.foll) (le_antisymm h h')))
  · obtain rfl := SevenLastHomeWide.bases ho hb hb' hq
    unfold Own at o o'
    have h1 := sq_le_sq.2 h
    have h2 := sq_le_sq.2 h'
    push Not at o o'
    nlinarith

/-- **Both leaders on their base columns, `l'` at the height `X`; `f`, in the half of `l`, is `1/4` or more below its row and has another colour than `l`; `k` and `k'` have one colour and are on their rows.** -/
structure LeaderCloseView (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' f k k' : Fin n) (X : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  lead : Leads x b l
  lead' : Leads x b' l'
  ne : b ≠ b'
  home : (x l).1 = b
  home' : (x l').1 = b'
  top : (x l').2 = X
  ff : Inner n (x f).1
  half : 0 < (x f).1 * b
  hue : col f ≠ col l
  low : gap col x X f ≤ -(1 / 4)
  kk : Inner n (x k).1
  kk' : Inner n (x k').1
  kne : k ≠ k'
  same : col k = col k'
  on : gap col x X k = 0
  on' : gap col x X k' = 0

namespace LeaderCloseView

theorem swap (C : LeaderCloseView x col e b b' l l' f k k' X) : LeaderCloseView x col e b b' l l' f k' k X :=
  ⟨C.tm, C.even, C.lead, C.lead', C.ne, C.home, C.home', C.top, C.ff, C.half, C.hue, C.low, C.kk', C.kk, C.kne.symm, C.same.symm, C.on', C.on⟩

theorem lead_or (C : LeaderCloseView x col e b b' l l' f k k' X) (hp : Leads x β p) : (β = b ∧ p = l) ∨ (β = b' ∧ p = l') := by
  by_cases h : β = b
  · subst h; exact .inl ⟨rfl, C.tm.lead_one hp C.lead⟩
  · obtain rfl : β = b' := (SevenLastHomeWide.bases C.even C.lead.1 hp.1 (Ne.symm h)).trans (SevenLastHomeWide.bases C.even C.lead.1 C.lead'.1 C.ne).symm
    exact .inr ⟨rfl, C.tm.lead_one hp C.lead'⟩

theorem homes (C : LeaderCloseView x col e b b' l l' f k k' X) : ∀ β p, Leads x β p → (x p).1 = β := fun β p hp => by
  rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [C.home, C.home']

/-- Only `l` is the leader of the half of `f`. -/
theorem own (C : LeaderCloseView x col e b b' l l' f k k' X) (hp : Leads x β p) (h : Own β (x f).1) : p = l := by
  rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exfalso
    have h1 := SevenLastHomeWide.bases C.even C.lead.1 C.lead'.1 C.ne
    have h2 := C.half
    unfold Own at h
    rw [h1] at h
    linarith

theorem f_ne (C : LeaderCloseView x col e b b' l l' f k k' X) : f ≠ k := fun h => by
  have h1 := C.low
  have h2 := C.on
  rw [← h] at h2; linarith

/-- **A final view of a leader `p` reads `X`, and `p` is `l`.** -/
theorem final (C : LeaderCloseView x col e b b' l l' f k k' X) (hp : Leads x β p) (hF : InFinal n (palette col) (seenBy col x p a) Z) : Z = X ∧ p = l := by
  have low := C.low
  have r := C.on
  have r' := C.on'
  have lf := lev_gap (col := col) (x := x) (i := f) (Ξ := X)
  have lk := lev_gap (col := col) (x := x) (i := k) (Ξ := X)
  have lk' := lev_gap (col := col) (x := x) (i := k') (Ξ := X)
  have nf := ne_of C.tm C.ff.foll hp
  have nk := ne_of C.tm C.kk.foll hp
  have nk' := ne_of C.tm C.kk'.foll hp
  have h1 := (abs_le.1 (SevenSeenInside.final_near hF C.ff nf)).1
  have h2 : Z = X := by
    by_contra hne
    have hlt : Z < X := lt_of_le_of_ne (by linarith) hne
    obtain ⟨β₁, q₁, a1, -, a2, a3⟩ := SevenSeenInside.final_off hF C.kk nk (by intro h; linarith)
    obtain ⟨β₂, q₂, b1, -, b2, b3⟩ := SevenSeenInside.final_off hF C.kk' nk' (by intro h; linarith)
    have o1 := (a3.resolve_left fun h => by linarith [h.1]).2
    have o2 := (b3.resolve_left fun h => by linarith [h.1]).2
    exact leaderClose_clash C.tm C.even C.kk C.kk' C.kne a1.1 b1.1 o1 o2 (a2 k' nk' C.kk' C.same.symm) (b2 k nk C.kk C.same)
  subst h2
  refine ⟨rfl, ?_⟩
  obtain ⟨β₁, q, a1, a2, -, a3⟩ := SevenSeenInside.final_off hF C.ff nf (by intro h; linarith)
  obtain rfl := C.own a1 (a3.resolve_right fun h => by linarith [h.1]).2
  by_contra h
  rw [ite_eq_right (Ne.symm h)] at a2
  exact C.hue a2.symm

/-- **No leader sees a service.** -/
theorem no_service (C : LeaderCloseView x col e b b' l l' f k k' X) (hp : Leads x β p) (hI : InService n (palette col) (seenBy col x p a) Z) : False := by
  obtain ⟨S, -⟩ := SevenSeenService.serve_of C.tm hp hI
  have hZ : Z = X := by
    obtain ⟨g, hg, ho, s, -, -, -, -, -, ex, -⟩ := S.lead b' l' C.lead'
    have hsig : (signalFor col x b' Z g).1 ≠ b' := SevenMixed.sig_off C.lead'.1 (C.tm.onCol hg) ho hg (rk_pos (mem_palette col g)) (rk_le _ _)
    have hx := C.home'
    rw [ex] at hx
    have h6 : b' + s * ((signalFor col x b' Z g).1 - b') = b' := hx
    have hs : s = 0 := (mul_eq_zero.1 (by linarith : s * ((signalFor col x b' Z g).1 - b') = 0)).resolve_right (sub_ne_zero.2 hsig)
    have ht := C.top
    rw [ex, hs] at ht
    have ht : Z + 0 * ((signalFor col x b' Z g).2 - Z) = X := ht
    linarith
  subst hZ
  have low := C.low
  have h1 := rowOf_le col Z f
  rcases (S.foll f C.ff.foll).2 with ⟨-, h | h⟩ | ⟨-, -, -, ρ, q, hq, ho, h, -⟩
  · unfold gap at low; linarith
  · unfold gap at low; linarith
  · exact SevenMixed.sig_off hq.1 (C.tm.onCol C.ff.foll) ho C.ff.foll (rk_pos (mem_palette col f)) (rk_le _ _) ((congrArg Prod.fst h).symm.trans (C.homes ρ q hq))

/-- **`l'` has no good view.** -/
theorem blind (C : LeaderCloseView x col e b b' l l' f k k' X) : ¬ Snd col x l' := by
  rintro ⟨c, -, -, Z, hI | hF⟩
  · exact C.no_service C.lead' hI
  · have h := (C.final C.lead' hF).2
    subst h
    exact C.ne (C.tm.lead_base C.lead C.lead')

/-- **A good view of `l` leaves it on its base column.** -/
theorem look (C : LeaderCloseView x col e b b' l l' f k k' X) (hT : Turn col x l ρ z) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l) : z.1 = b := by
  obtain ⟨c, hc, -, Z, hI | hF⟩ := hS
  · exact (C.no_service C.lead hI).elim
  obtain ⟨rfl, -⟩ := C.final C.lead hF
  obtain ⟨zt, γ, -, -, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even C.lead hT hH hW (fun β p hp => by rw [C.homes β p hp]; exact not_out (ne_zero C.tm.n5 C.even hp.1) (offs_base (ne_zero C.tm.n5 C.even hp.1)).le) hc hF ⟨k, C.kk.foll, C.on⟩
  have h1 : zt.1 = b := by
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]
    · exact h
  rw [ez]; unfold partWay; simp only [h1, C.home]; ring

/-- **`k` stays.** -/
theorem still (C : LeaderCloseView x col e b b' l l' f k k' X) (hT : Turn col x k ρ z) : z = x k := by
  rcases SevenLastFalls.look_read C.tm C.even C.kk.foll hT C.homes with h | ⟨a, Z, V, -⟩
  · exact h
  exfalso
  have low := C.low
  have r := C.on
  have r' := C.on'
  obtain ⟨f1, f2⟩ := V.others f C.f_ne C.ff.foll
  rw [SevenLastHomeFew.gap_shift (X := X)] at f1 f2
  have h1 := (abs_le.1 f1).1
  rcases eq_or_lt_of_le (show Z ≤ X by linarith) with rfl | hlt
  · obtain ⟨β, p, hp, hc, ht, -⟩ := f2 (by intro h; linarith)
    obtain rfl := C.own hp (ht.resolve_right fun h => by linarith [h.1]).2
    exact C.hue hc.symm
  · obtain ⟨g1, g2⟩ := V.others k' C.kne.symm C.kk'.foll
    rw [SevenLastHomeFew.gap_shift (X := X)] at g1 g2
    have h2 := (abs_le.1 g1).2
    obtain ⟨β₂, p₂, b1, -, b2, -, b3⟩ := g2 (by intro h; linarith)
    have hk := height col x X k
    obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
    have hr : row Z (rk (palette col) a) = Z - (rk (palette col) a + 1 / 2) := rfl
    have ea : a = col k := rk_close V.mem (mem_palette col k) (abs_lt.2 ⟨by linarith, by linarith⟩)
    subst ea
    obtain ⟨β₁, p₁, a1, -, a2, a3⟩ := V.own.2 (by intro h; linarith)
    exact leaderClose_clash C.tm C.even C.kk C.kk' C.kne a1.1 b1.1 (a2.resolve_left fun h => by linarith [h.1]).2 (b2.resolve_left fun h => by linarith [h.1]).2
      (a3 k' C.kne.symm C.kk'.foll C.same.symm) (b3 C.same)

/-- **`f` stays `1/4` or more below its row.** -/
theorem sink (C : LeaderCloseView x col e b b' l l' f k k' X) (hT : Turn col x f ρ z) : z.2 - rowOf col X f ≤ -(1 / 4) := by
  have low : (x f).2 - rowOf col X f ≤ -(1 / 4) := C.low
  rcases SevenLastFalls.look_read C.tm C.even C.ff.foll hT C.homes with h | ⟨a, Z, V, γ, s, g0, g1, ez, hs, -⟩
  · rw [h]; exact low
  have r := C.on
  have r' := C.on'
  obtain ⟨k1, k2⟩ := V.others k C.f_ne.symm C.kk.foll
  obtain ⟨-, k2'⟩ := V.others k' C.swap.f_ne.symm C.kk'.foll
  rw [SevenLastHomeFew.gap_shift (X := X)] at k1 k2 k2'
  have h2 := (abs_le.1 k1).1
  have hZ : X ≤ Z := by
    by_contra h
    have h := not_le.1 h
    obtain ⟨β₁, p₁, a1, -, a2, a3, -⟩ := k2 (by intro h; linarith)
    obtain ⟨β₂, p₂, b1, -, b2, b3, -⟩ := k2' (by intro h; linarith)
    exact leaderClose_clash C.tm C.even C.kk C.kk' C.kne a1.1 b1.1 (a2.resolve_left fun h => by linarith [h.1]).2 (b2.resolve_left fun h => by linarith [h.1]).2
      (a3 k' C.swap.f_ne.symm C.kk'.foll C.same.symm) (b3 k C.f_ne.symm C.kk.foll C.same)
  have hR : rowOf col X f = X - (rk (palette col) (col f) + 1 / 2) := rfl
  have hr : row Z (rk (palette col) a) = Z - (rk (palette col) a + 1 / 2) := rfl
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  obtain ⟨-, s2⟩ := abs_le.1 hs
  have ha : a ≠ col f := by
    rintro rfl
    obtain ⟨β, p, hp, hc, ht, -⟩ := V.own.2 (by intro h; linarith)
    obtain rfl := C.own hp (ht.resolve_right fun h => by linarith [h.1]).2
    exact C.hue hc.symm
  have hk : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) a := by
    rcases Nat.lt_trichotomy (rk (palette col) (col f)) (rk (palette col) a) with h | h | h
    · exact_mod_cast h
    · exact absurd (rk_eq_of_mem V.mem (mem_palette col f) h.symm) ha
    · have : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col f) := by exact_mod_cast h
      linarith
  have aim : row Z (rk (palette col) a) + s - rowOf col X f ≤ -(1 / 4) := by linarith
  rw [ez]
  nlinarith [mul_nonneg g0 (sub_nonneg.2 aim), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 low)]

end LeaderCloseView

/-- **A break from a place at most `2/5` outside and more than `3/4` above the lowest follower keeps the height**, or the leader is at `2/5` and so is the other one. -/
theorem leaderClose_level (hn : 5 ≤ n) (hl : Leads x b i) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i)
    (hW : ∃ g, Inner n (x g).1 ∧ (x g).2 = W) (h1 : offs b (x i).1 ≤ 2 / 5) (h2 : W + 3 / 4 < (x i).2) :
    z.2 = (x i).2 ∨ (offs b (x i).1 = 2 / 5 ∧ ∃ β q, β ≠ b ∧ Leads x β q ∧ offs β (x q).1 = 2 / 5) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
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
  have hw : w + 3 / 4 < 0 := by
    obtain ⟨g, hg, rfl⟩ := hW
    have hgi : g ≠ i := fun h => hg b' hb' (h ▸ hw')
    have := hlow _ (inner_tidy (hQ.mem hgi) hg) hg.foll
    change w ≤ (x g).2 - (x i).2 at this
    linarith
  have flat : t.2 = 0 → z.2 = (x i).2 := fun h => by
    rw [hz]; unfold partWay; simp only [h]; ring
  rcases hB with ⟨o, ⟨⟨q, hq, hwt⟩, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩ | ⟨o, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h, -⟩⟩⟩
  · obtain ⟨b₂, hb₂, hne, hwd, ho, -⟩ := hwt
    obtain ⟨q, -, rfl⟩ := (hQ q).1 hq
    exact .inr ⟨o, b₂, q, hne, ⟨hb₂, hwd⟩, ho⟩
  · exact .inl (flat rfl)
  · exact .inl (flat rfl)
  · exact .inl (flat rfl)
  · exact .inl (flat rfl)
  · exact absurd ⟨lt_of_le_of_ne h1 o, hw⟩ h

end static

/-! ## 2. The state that lasts -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f k k' : Fin w.1.n}
  {s t u T N J : ℕ} {H X : ℝ}

/-- **Where `l'` is**, place and target.  (A) At the height `X`, not inside.  (B) More than `2/5` outside.  (C) Outside, and below the row of `k`.  (D) Both leaders are at `2/5` or farther outside. -/
def LeaderCloseAway (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' k : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  (((plc r α c t l').2 = X ∧ (tgt r α c t l').2 = X) ∧ 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1) ∨
  (2 / 5 < offs b' (plc r α c t l').1 ∧ 2 / 5 < offs b' (tgt r α c t l').1) ∨
  ((0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1) ∧ (plc r α c t l').2 < rowOf w.1.col X k ∧ (tgt r α c t l').2 < rowOf w.1.col X k) ∨
  ((2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c t l).1) ∧ 2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1)

/-- **The closing state**, a condition on places and targets at one time `t`: `f`, in the half of `l`, has another colour than `l` and is `1/4` or more below its row under `X`, with its target; `k` and `k'` have one colour and rest on their rows under `X`;
`l` is not inside; `l'` is in one of the four cases of `LeaderCloseAway`. -/
structure LeaderCloseState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f k k' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  ff : Inner w.1.n (plc r α c t f).1
  half : 0 < (plc r α c t f).1 * b
  hue : w.1.col f ≠ w.1.col l
  low : gap w.1.col (plc r α c t) X f ≤ -(1 / 4) ∧ gap w.1.col (tgt r α c t) X f ≤ -(1 / 4)
  kk : Inner w.1.n (plc r α c t k).1
  kk' : Inner w.1.n (plc r α c t k').1
  kne : k ≠ k'
  same : w.1.col k = w.1.col k'
  row : gap w.1.col (plc r α c t) X k = 0 ∧ tgt r α c t k = plc r α c t k
  row' : gap w.1.col (plc r α c t) X k' = 0 ∧ tgt r α c t k' = plc r α c t k'
  side : 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1
  /-- If `l` is at `2/5` or farther, so is its target. -/
  rim : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1
  away : LeaderCloseAway r α c b b' l l' k X t

namespace LeaderCloseState

variable (S : LeaderCloseState r α c b b' l l' f k k' X t)

include S

theorem side' : 0 ≤ offs b' (plc r α c t l').1 := by
  rcases S.away with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ | ⟨-, h, -⟩ <;> linarith

/-- The height of `k`. -/
theorem at_k : (plc r α c t k).2 = rowOf w.1.col X k := sub_eq_zero.1 S.row.1

/-- While no leader is outside the places are those of `LeaderCloseView`. -/
theorem view (D : Duo r α c e b b' l l') (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) : LeaderCloseView (plc r α c t) w.1.col e b b' l l' f k k' X := by
  refine ⟨team_in D z z', D.even, D.lead t, D.lead' t, D.ne, base_of_offs D.b0 (le_antisymm z S.side.1), base_of_offs D.b0' (le_antisymm z' S.side'), ?_,
    S.ff, S.half, S.hue, S.low.1, S.kk, S.kk', S.kne, S.same, S.row.1, S.row'.1⟩
  rcases S.away with ⟨⟨h, -⟩, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ | ⟨-, h, -⟩
  · exact h
  all_goals linarith

/-- **`l'` has no good view**, wherever the leaders are. -/
theorem blind (D : Duo r α c e b b' l l') : ¬ Snd w.1.col (plc r α c t) l' := fun h => by
  obtain ⟨z, z'⟩ := in_of_snd D h
  exact (S.view D z z').blind h

/-- **No homecoming.** -/
theorem no_home (D : Duo r α c e b b' l l') (hW : ¬ ∃ h, WaitX (plc r α c t) h) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h1, h2, -⟩
  have hk := (h1 k S.kk).symm.trans S.at_k
  have hr := rowOf_le w.1.col X k
  obtain ⟨⟨-, a2⟩, a3⟩ := h2 b l (D.lead t)
  obtain ⟨⟨a1', a2'⟩, a3'⟩ := h2 b' l' (D.lead' t)
  rcases S.away with ⟨⟨h, -⟩, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨⟨h, -⟩, h', -⟩
  · linarith
  · linarith
  · linarith
  · refine hW ⟨H + 1 / 10, fun β p hp => ?_, fun g hg => by rw [h1 g hg]; linarith⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := le_antisymm a2 h
      exact ⟨this, by rw [a3, this]; ring⟩
    · have := le_antisymm a2' h'
      exact ⟨this, by rw [a3', this]; ring⟩

/-- `k` rests after one event. -/
theorem rests (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : plc r α c (t + 1) k = plc r α c t k ∧ tgt r α c (t + 1) k = plc r α c t k := by
  have D := O.duo
  rcases D.one t k with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
  · rw [e1, e2, S.row.2]
    exact ⟨by unfold partWay; simp, rfl⟩
  · refine ⟨by rw [e1], ?_⟩
    rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
    · exact out_stay O ht S.kk hT (D.lead t) z
    rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
    · exact out_stay O ht S.kk hT (D.lead' t) z'
    exact (S.view D z z').still hT

theorem swap : LeaderCloseState r α c b b' l l' f k' k X t := by
  refine ⟨S.ff, S.half, S.hue, S.low, S.kk', S.kk, S.kne.symm, S.same.symm, S.row', S.row, S.side, S.rim, ?_⟩
  have h : rowOf w.1.col X k' = rowOf w.1.col X k := by unfold rowOf; rw [S.same]
  have h1 := S.away
  unfold LeaderCloseAway at h1 ⊢
  rw [h]; exact h1

end LeaderCloseState

/-- A leader at `2/5` or farther outside, with its target, stays so while there is no homecoming. -/
theorem leaderClose_hold (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (h : 2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1) :
    2 / 5 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    refine ⟨?_, h.2⟩
    show 2 / 5 ≤ offs b' (_ + β * (_ - _))
    rw [offs_mix D.b0']
    nlinarith [mul_nonneg b0 (sub_nonneg.2 h.2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h.1)]
  · rw [e1]
    refine ⟨h.1, le_trans (le_min le_rfl h.1) (D.bad_mono hl ⟨hH, SevenMixed.out_not_snd (D.lead' t) (by linarith [h.1]) D.b0' l'⟩).1⟩

/-- **The position of `l'` lasts.** -/
theorem LeaderCloseState.away_next (S : LeaderCloseState r α c b b' l l' f k k' X t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : LeaderCloseAway r α c b b' l l' k X (t + 1) := by
  have D := O.duo
  have hW := O.no_wait ht
  have hH := S.no_home D hW
  have hS := S.blind D
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hr := rowOf_le w.1.col X k
  have hk := S.at_k
  have mixo : ∀ {P Q : ℝ × ℝ} {β : ℝ}, offs b' (partWay P Q β).1 = offs b' P.1 + β * (offs b' Q.1 - offs b' P.1) := fun {P Q β} => by
    show offs b' (P.1 + β * (Q.1 - P.1)) = _
    rw [offs_mix D.b0']
  by_cases hd : (2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c t l).1) ∧ 2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1
  · exact .inr (.inr (.inr ⟨leaderClose_hold D.symm hH hd.1, leaderClose_hold D hH hd.2⟩))
  have away := S.away
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · unfold LeaderCloseAway
    rw [e1, e2, mixo]
    rcases away with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ | h
    · refine .inl ⟨⟨?_, h2⟩, by nlinarith [mul_nonneg b0 h4, mul_nonneg (sub_nonneg.2 b1) h3], h4⟩
      show _ + β * (_ - _) = X
      rw [h1, h2]; ring
    · refine .inr (.inl ⟨?_, h2⟩)
      rcases b0.eq_or_lt with rfl | b0
      · linarith
      · nlinarith [mul_pos b0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1.le)]
    · refine .inr (.inr (.inl ⟨⟨?_, h2⟩, ?_, h4⟩))
      · rcases b0.eq_or_lt with rfl | b0
        · linarith
        · nlinarith [mul_pos b0 h2, mul_nonneg (sub_nonneg.2 b1) h1.le]
      · show _ + β * (_ - _) < _
        rcases b0.eq_or_lt with rfl | b0
        · linarith
        · nlinarith [mul_pos b0 (sub_pos.2 h4), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h3.le)]
    · exact absurd h hd
  obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
  obtain ⟨W, hWf, hlo, o₁, h₁, β, b0, b1, hA, e3, e4, -⟩ := O.bad_look ht hl hH hS
  have hWk := hlo k S.kk
  -- outside by more than `2/5`: straight down, or sideways far below
  have far : 2 / 5 < offs b' (plc r α c t l').1 → LeaderCloseAway r α c b b' l l' k X (t + 1) := fun h => by
    unfold LeaderCloseAway
    rw [e1]
    rcases hA with ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨k1, -, k2⟩ | ⟨-, -, k1, -⟩
    · linarith
    · linarith
    · rw [k2, sub_self, mul_zero, add_zero] at e4
      refine .inr (.inr (.inl ⟨⟨by linarith, (lt_min (by norm_num) (by linarith)).trans_le m1⟩, by linarith, by linarith⟩))
    · rw [k1, sub_self, mul_zero, add_zero] at e3
      exact .inr (.inl ⟨h, by linarith⟩)
  rcases away with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ | h
  · by_cases h5 : 2 / 5 < offs b' (plc r α c t l').1
    · exact far h5
    rcases leaderClose_level D.n5 (D.lead' t) hT hH hW hS hWf (not_lt.1 h5) (by linarith) with h6 | ⟨h6, γ, q, hne, hq, h7⟩
    · refine .inl ?_
      rw [e1]
      exact ⟨⟨h1, h6.trans h1⟩, h3, (le_min (by norm_num) h3).trans m1⟩
    · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine .inr (.inr (.inr ⟨leaderClose_hold D.symm hH ⟨h7.ge, S.rim h7.ge⟩, ?_⟩))
        rw [e1]
        exact ⟨h6.ge, (le_min le_rfl h6.ge).trans m1⟩
      · exact absurd rfl hne
  · exact far h1
  · refine .inr (.inr (.inl ?_))
    rw [e1]
    exact ⟨⟨h1, (lt_min (by norm_num) h1).trans_le m1⟩, h3, m2.trans_lt h3⟩
  · exact absurd h hd

/-- **The closing state lasts** while the start is open. -/
theorem LeaderCloseState.next (S : LeaderCloseState r α c b b' l l' f k k' X t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : LeaderCloseState r α c b b' l l' f k k' X (t + 1) := by
  have D := O.duo
  have hW := O.no_wait ht
  have hH := S.no_home D hW
  obtain ⟨k1, k2⟩ := S.rests O ht
  obtain ⟨k1', k2'⟩ := S.swap.rests O ht
  have low : gap w.1.col (plc r α c (t + 1)) X f ≤ -(1 / 4) ∧ gap w.1.col (tgt r α c (t + 1)) X f ≤ -(1 / 4) := by
    obtain ⟨l1, l2⟩ := S.low
    rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · unfold gap at *
      rw [e1, e2]
      refine ⟨?_, l2⟩
      show _ + β * (_ - _) - _ ≤ _
      nlinarith [mul_nonneg b0 (sub_nonneg.2 l2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 l1)]
    · rw [e1]
      refine ⟨l1, ?_⟩
      unfold gap at l1 ⊢
      rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
      · rw [out_stay O ht S.ff hT (D.lead t) z]; exact l1
      rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
      · rw [out_stay O ht S.ff hT (D.lead' t) z']; exact l1
      exact (S.view D z z').sink hT
  have left : (0 ≤ offs b (plc r α c (t + 1) l).1 ∧ 0 ≤ offs b (tgt r α c (t + 1) l).1) ∧ (2 / 5 ≤ offs b (plc r α c (t + 1) l).1 → 2 / 5 ≤ offs b (tgt r α c (t + 1) l).1) := by
    obtain ⟨s1, s2⟩ := S.side
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · have h : offs b (partWay (plc r α c t l) (tgt r α c t l) β).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := offs_mix D.b0 _ _ β
      rw [e1, e2, h]
      refine ⟨⟨by nlinarith [mul_nonneg b0 s2, mul_nonneg (sub_nonneg.2 b1) s1], s2⟩, fun h1 => ?_⟩
      by_contra h2
      have h3 : offs b (plc r α c t l).1 < 2 / 5 := not_le.1 fun h => h2 (S.rim h)
      have h2 := not_le.1 h2
      rcases b0.eq_or_lt with rfl | b0
      · linarith
      · nlinarith [mul_pos b0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h3.le)]
    · rw [e1]
      by_cases hS : Snd w.1.col (plc r α c t) l
      · obtain ⟨z, z'⟩ := in_of_snd D hS
        have h := (S.view D z z').look hT hH hW hS
        rw [h, offs_base D.b0]
        exact ⟨⟨s1, le_rfl⟩, fun h => by linarith⟩
      · have m1 := (D.symm.bad_mono hl ⟨hH, hS⟩).1
        exact ⟨⟨s1, (le_min (by norm_num) s1).trans m1⟩, fun h => (le_min le_rfl h).trans m1⟩
  refine ⟨D.inner _ S.ff, by rw [D.column (t + 1) S.ff]; exact S.half, S.hue, low, D.inner _ S.kk, D.inner _ S.kk', S.kne, S.same, ⟨?_, by rw [k1, k2]⟩, ⟨?_, by rw [k1', k2']⟩, left.1, left.2, S.away_next O ht⟩
  · have := S.row.1
    unfold gap at *; rw [k1]; exact this
  · have := S.row'.1
    unfold gap at *; rw [k1']; exact this

theorem LeaderCloseState.lasts (S : LeaderCloseState r α c b b' l l' f k k' X t) (O : Opn r α c e b b' l l' T) : ∀ u, t ≤ u → u ≤ T → LeaderCloseState r α c b b' l l' f k k' X u := fun u tu => by
  induction u, tu using Nat.le_induction with
  | base => exact fun _ => S
  | succ u _ ih => exact fun h => (ih (by omega)).next O (by omega)

/-- The epochs from the closing state to the end. -/
def leaderCloseEpochs (J N : ℕ) : ℕ := J + (N + 2 + 1) + 1

/-- **From the closing state the start is over in time**, every even team, any palette. -/
theorem LeaderCloseState.over (S : LeaderCloseState r α c b b' l l' f k k' X t) (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (leaderCloseEpochs J N) t T) :
    ∃ u ≤ T, Over r α c u := by
  by_contra hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hno ⟨u, hu, h⟩⟩
  have L := S.lasts O
  exact blind_over (g := k) (y := rowOf w.1.col X k) O hH hN hJ (D.inner 0 S.kk) (fun τ h1 h2 => (L τ h1 h2).no_home D (O.no_wait h2)) (fun τ h1 h2 _ => (L τ h1 h2).blind D)
    (fun τ h1 h2 => ⟨(L τ h1 h2).at_k, by rw [(L τ h1 h2).row.2]; exact (L τ h1 h2).at_k⟩) hE

/-! ## 3. The smaller residual -/

/-- The closing state for some followers and some height, with `l'` or `l` as the leader that has no good view. -/
def LeaderCloseAny (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ f k k' X, LeaderCloseState r α c b b' l l' f k k' X t ∨ LeaderCloseState r α c b' b l' l f k k' X t

/-- **What is left of `LeaderSmallLeft`**: the state at the first last step `t` is not a closing state. -/
def LeaderCloseLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (HomeSmall r α c b b' l l' t ∨ HomeSmall r α c b' b l' l t) ∧ Joined r α c b b' l l' t) ∨
    (TwoPending r α c t ∧ (∀ g, ¬ SevenLooseCut.Called r α c t g) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧
      LeaderLeftClose r α c b b' l l' t)) ∧ ¬ LeaderCloseAny r α c b b' l l' t

/-- **Containment.** -/
theorem LeaderCloseLeft.old (h : LeaderCloseLeft r α c b b' l l' s T) : LeaderSmallLeft r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h, -⟩ := h
  exact ⟨s₀, t, tT, S, h⟩

/-- **What is taken out is over in time**, every even team, any palette. -/
theorem leaderClose_join {T₁ : ℕ} (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : LeaderSmallLeft r α c b b' l l' s T₁)
    (hE : r.EpochsBetween (leaderCloseEpochs J N) T₁ T) : (∃ u ≤ T, Over r α c u) ∨ LeaderCloseLeft r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h⟩ := h
  by_cases hC : LeaderCloseAny r α c b b' l l' t
  · obtain ⟨f, k, k', X, C | C⟩ := hC
    · exact .inl (C.over D hF hH hN hJ (epochs_earlier tT hE))
    · exact .inl (C.over D.symm hF hH.symm hN hJ (epochs_earlier tT hE))
  · exact .inr ⟨s₀, t, tT.trans (epochs_le hE), S, h, hC⟩

/-- The first last step after `s` is one time, whatever the root is. -/
theorem leaderClose_stop {s₁ s₂ t₁ t₂ : ℕ} (S : Stop r α c b b' l l' s₁ s t₁) (S' : Stop r α c b b' l l' s₂ s t₂) : t₁ = t₂ := by
  rcases Nat.lt_trichotomy t₁ t₂ with h | h | h
  · exact absurd S.step (S'.first t₁ (S'.root.trans S.late) h)
  · exact h
  · exact absurd S'.step (S.first t₂ (S.root.trans S'.late) h)

/-- **From a rest, eight robots, three colours or more, the class `HomeLed`**: over in time, or `LeaderCloseLeft`, or `HomeRayLeft`. -/
theorem over_or_leaderClose (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (c3 : 3 ≤ (palette w.1.col).card) (hE : r.EpochsBetween (leaderSmallEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + leaderCloseEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderCloseLeft r α c b b' l l' s T ∨ HomeRayLeft r α c b b' e l l' s T := by
  have hN₀ : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  have hJ₀ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α) := by linarith
  have small := over_or_leaderSmall (T := T) D n8 hF hH hN hJ K W c3 (epochs_fewer hE (Nat.le_add_right _ _))
  have hues := fun T' => over_or_huesEight (T := T') D n8.ge hF hH hN₀ hJ₀ K
  unfold leaderSmallEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastHueAfter.afterEpochs J N = L₁ at hE hues
  rw [Nat.add_assoc] at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases small with h | ⟨s₁, t₁, h1, S₁, h⟩ | h
  · exact .inl h
  · rcases hues T₁ hE₁ with ⟨u, hu, h'⟩ | ⟨s₀, t, tT, S, -⟩
    · exact .inl ⟨u, hu.trans T1, h'⟩
    · obtain rfl := leaderClose_stop S₁ S
      exact (leaderClose_join D hF hH hN₀ hJ₀ ⟨s₁, t₁, tT, S₁, h⟩ (epochs_fewer hE₂ (Nat.le_add_left _ _))).imp id .inl
  · exact .inr (.inr h)

/-! ## 4. `HomeSmall` and `Joined`: which leader -/

/-- `HomeSmall` for `l'` says that the target of `l'` is off its base column. -/
theorem leaderClose_off (h : HomeSmall r α c b b' l l' t) : offs b' (tgt r α c t l').1 ≠ 0 := by
  obtain ⟨X, -, h | h⟩ := h
  · exact h.old.out.ne'
  · exact h.old.old.inw.ne

/-- So does one order of `Joined`. -/
theorem leaderClose_joined_off (h : HomePerchJoin r α c b b' l l' t) : offs b' (tgt r α c t l').1 ≠ 0 := by
  obtain ⟨X, -, h | h⟩ := h
  · exact h.old.out.ne'
  · exact h.old.old.old.old.old.old.old.old.old.inw.ne

/-- **`HomeSmall` for `l'` and `Joined` speak of the same leader if the target of `l` is on its base column.** -/
theorem leaderClose_same (D : Duo r α c e b b' l l') (h : Joined r α c b b' l l' t) (home : (tgt r α c t l).1 = b) : HomePerchJoin r α c b b' l l' t :=
  (joined_iff.1 h).resolve_right fun h => leaderClose_joined_off h (by rw [home, offs_base D.b0])

end time

/-! ## 5. The run of `leaderSmall_reached` -/

section run

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 each_twiceₕ δ x₀ h₀} {t T N J : ℕ} {H : ℝ}

/-! The facts about the last state, one by one. -/

theorem leaderClose_hues : hueₕ 1 ≠ hueₕ 0 ∧ hueₕ 3 = hueₕ 4 := by decide

theorem leaderClose_side : 0 < (leaderSmallPlace 1).1 * -(7 / 2) := by
  show (0 : ℝ) < -(5 / 2) * -(7 / 2)
  norm_num

theorem leaderClose_idle : sameLastTarget (-(7 / 2)) 3 = leaderSmallPlace 3 ∧ sameLastTarget (-(7 / 2)) 4 = leaderSmallPlace 4 := by
  have h3 : ∀ (L R : ℝ × ℝ) (h₁ h₂ h₃ h₄ h₅ h₆ : ℝ), SevenLastManyRoot.st L R h₁ h₂ h₃ h₄ h₅ h₆ 3 = (-(1 / 2), h₃) := fun _ _ _ _ _ _ _ _ => rfl
  have h4 : ∀ (L R : ℝ × ℝ) (h₁ h₂ h₃ h₄ h₅ h₆ : ℝ), SevenLastManyRoot.st L R h₁ h₂ h₃ h₄ h₅ h₆ 4 = (1 / 2, h₄) := fun _ _ _ _ _ _ _ _ => rfl
  exact ⟨(h3 ..).trans (h3 ..).symm, (h4 ..).trans (h4 ..).symm⟩

theorem leaderClose_gap : gap hueₕ leaderSmallPlace 0 1 = -(1 / 4) ∧ gap hueₕ leaderSmallPlace 0 3 = 0 ∧ gap hueₕ leaderSmallPlace 0 4 = 0 :=
  ⟨(leaderSmall_gaps (j := 1) (by decide)).elim And.right fun h => absurd rfl h.1, (leaderSmall_gaps (j := 3) (by decide)).elim (fun h => absurd h.1 (by decide)) And.right,
    (leaderSmall_gaps (j := 4) (by decide)).elim (fun h => absurd h.1 (by decide)) And.right⟩

theorem leaderClose_low : gap hueₕ (sameLastTarget (-(7 / 2))) 0 1 ≤ -(1 / 4) := by
  have h2 : (leaderSmallPlace 1).2 = -(7 / 4) := rfl
  have h3 : (sameLastTarget (-(7 / 2)) 1).2 = -(7 / 2) := rfl
  have h1 := leaderClose_gap.1
  unfold gap at h1 ⊢
  rw [h2] at h1; rw [h3]
  linarith

/-- **At the last step the state is a closing state**: `f = 1`, `k = 3`, `k' = 4`, `X = 0`. -/
theorem leaderClose_state (ex : plc r 1 0 t = leaderSmallPlace) (ey : tgt r 1 0 t = sameLastTarget (-(7 / 2))) : LeaderCloseState r 1 0 (-(7 / 2)) (7 / 2) (0 : Fin 8) (7 : Fin 8) (1 : Fin 8) (3 : Fin 8) (4 : Fin 8) 0 t := by
  have p0 := leaderSmall_home0 (sideL.leads leaderSmall_cells)
  have p7 := leaderSmall_home0 (sideR.leads leaderSmall_cells)
  have hL : offs (-(7 / 2)) (-(7 / 2)) = 0 := offs_base (by norm_num)
  have hR : offs (7 / 2) (7 / 2) = 0 := offs_base (by norm_num)
  refine ⟨?_, ?_, leaderClose_hues.1, ?_, ?_, ?_, (by decide : (3 : Fin 8) ≠ 4), leaderClose_hues.2, ?_, ?_, ?_, ?_, .inl ?_⟩ <;> rw [ex] <;> try rw [ey]
  · exact leaderSmall_inner.2 (by decide)
  · exact leaderClose_side
  · exact ⟨leaderClose_gap.1.le, leaderClose_low⟩
  · exact leaderSmall_inner.2 (by decide)
  · exact leaderSmall_inner.2 (by decide)
  · exact ⟨leaderClose_gap.2.1, leaderClose_idle.1⟩
  · exact ⟨leaderClose_gap.2.2, leaderClose_idle.2⟩
  · rw [p0.1, p0.2]; exact ⟨hL.ge, hL.ge⟩
  · rw [p0.1, p0.2]; exact id
  · rw [p7.1, p7.2]; exact ⟨⟨rfl, rfl⟩, hR.ge, hR.ge⟩

/-- **Item (1): the run is over in time under every admitted continuation.**  `r` is any admitted run with the state `LeaderSmallRun` at `t`. -/
theorem leaderClose_over (Z : LeaderSmallRun r t) (hH : Low r 1 0 H (0 : Fin 8) (7 : Fin 8)) (hN : H + 27 + 2 * δ ≤ N * δ) (hJ : H + 34 ≤ J * δ) (hE : r.EpochsBetween (leaderCloseEpochs J N) t T) :
    ∃ u, t < u ∧ u ≤ T ∧ Over r 1 0 u := by
  have c : ((palette hueₕ).card : ℝ) = 3 := by exact_mod_cast Z.hues
  obtain ⟨u, hu, h⟩ := (leaderClose_state Z.at_t.1 Z.at_t.2).over (N := N) (J := J) Z.duo Z.frame hH (by show H + 6 * ((palette hueₕ).card : ℝ) + 9 + 2 * (δ / 1) ≤ N * (δ / 1); rw [c, div_one]; linarith)
    (by show H + 8 * ((palette hueₕ).card : ℝ) + 10 ≤ J * (δ / 1); rw [c, div_one]; linarith) hE
  exact ⟨u, not_le.1 fun h' => Z.notOver u h' h, hu, h⟩

/-- The same with a number of epochs that depends only on the start and on `δ`. -/
theorem leaderClose_ends (hδ : 0 < δ) (x₀ : Fin 8 → ℝ × ℝ) (h₀ : Cells x₀ (Equiv.refl _)) : ∃ E : ℕ, ∀ (r : Run five8 each_twiceₕ δ x₀ h₀) (t T : ℕ), LeaderSmallRun r t → r.EpochsBetween E t T →
    ∃ u, t < u ∧ u ≤ T ∧ Over r 1 0 u := by
  obtain ⟨H, hH0, hH⟩ : ∃ H : ℝ, 0 ≤ H ∧ ∀ g, (x₀ 0).2 ≤ (x₀ g).2 + H ∧ (x₀ 7).2 ≤ (x₀ g).2 + H := by
    have n0 : ∀ g, 0 ≤ |(x₀ 0).2 - (x₀ g).2| + |(x₀ 7).2 - (x₀ g).2| := fun g => by positivity
    refine ⟨∑ g, (|(x₀ 0).2 - (x₀ g).2| + |(x₀ 7).2 - (x₀ g).2|), Finset.sum_nonneg fun g _ => n0 g, fun g => ?_⟩
    have h := Finset.single_le_sum (f := fun g => |(x₀ 0).2 - (x₀ g).2| + |(x₀ 7).2 - (x₀ g).2|) (fun g _ => n0 g) (Finset.mem_univ g)
    constructor <;> linarith [le_abs_self ((x₀ 0).2 - (x₀ g).2), le_abs_self ((x₀ 7).2 - (x₀ g).2), abs_nonneg ((x₀ 0).2 - (x₀ g).2), abs_nonneg ((x₀ 7).2 - (x₀ g).2)]
  obtain ⟨N, hN⟩ := exists_nat_ge ((H + 27 + 2 * δ) / δ)
  obtain ⟨J, hJ⟩ := exists_nat_ge ((H + 34) / δ)
  refine ⟨leaderCloseEpochs J N, fun r t T Z hE => leaderClose_over Z ⟨hH0, ?_⟩ ((div_le_iff₀ hδ).1 hN) ((div_le_iff₀ hδ).1 hJ) hE⟩
  rw [Z.idle.1]; exact hH

/-- **The new residual is strictly smaller**: a run that is in `LeaderSmallLeft` up to every `T ≥ t`, and never in `LeaderCloseLeft`. -/
theorem leaderClose_strict (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 each_twiceₕ δ (sameLastFirst c₁) sameLast_three.cells) (t : ℕ), LeaderSmallRun r t ∧
    (∀ T, t ≤ T → LeaderSmallLeft r 1 0 (-(7 / 2)) (7 / 2) 0 7 0 T) ∧ ∀ T, ¬ LeaderCloseLeft r 1 0 (-(7 / 2)) (7 / 2) 0 7 0 T := by
  obtain ⟨r, t, Z, -, -, -, h, -⟩ := leaderSmall_reached hδ hδ'
  refine ⟨r, t, Z, h, fun T => ?_⟩
  rintro ⟨s₀, t', -, S, -, hC⟩
  obtain rfl : t' = t := by
    rcases Nat.lt_trichotomy t' t with h | h | h
    · exact absurd S.step (Z.first.1 t' h)
    · exact h
    · exact absurd Z.first.2 (S.first t (S.root.trans (Nat.zero_le t)) h)
  exact hC ⟨_, _, _, _, .inl (leaderClose_state Z.at_t.1 Z.at_t.2)⟩

end run

end SevenLastManyEightLeaderClose

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
