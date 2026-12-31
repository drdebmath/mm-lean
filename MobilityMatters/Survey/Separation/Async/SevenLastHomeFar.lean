module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeLeast
public import MobilityMatters.Survey.Separation.Async.SevenLastManyAfter

@[expose] public section

/-!
# Even teams, a last step with both leaders on their base columns, case B: the target of a leader outside, with far old targets, is over in time

Hub tasks 7801 and 7806 (`all_end` over every admitted run), after 7797 (`SevenLastHomeLeast.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: items (1) and (2) of the task are answered; item (3), the strip of the least depth, is closed here
where the target of `l'` is outside; where it is on the base column or inside, see `SevenLastHomeStrip.over_of_strip` (task 7806).

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of one of them, `l'`, is off its base column.  Here it is *outside*.  A follower is *free* (`Free`) if it is
the closest one of the colour of no leader.  `gap X j` is the height of `j` over its row under the height `X`.

## Results

1. **Item (1)**: the runs of `far_eight` (`eight_over`) and of `far_all`, every even `n ≥ 8` (`all_over`), **are over in time**.  `eight_ends` and `all_end` give the number of epochs, `outEpochs J N`, whatever the scheduler does after `t`: on every admitted run of that start which has that state (places and targets) at some time `t`.
2. **Item (2)**, a criterion on the state at `t` alone (`over_of_aside`), for even `n ≥ 5` and any colours: `l'` exactly on its base column with its target outside on its own height; `l` not outside, or going out; three free followers with places and
   targets at or below their rows under some `X`, **as far below as you like**; two of them with rows more than `3/4` under `l'`.  No `Margin`, no `near`, nothing on the other followers.
3. **At a first last step after a rest** (`over_of_set`, `over_of_out`) the hypotheses on targets are not needed: targets of followers are not above their places, and a target of `l'` outside is on its height (`at_first`).  For even `n ≥ 8`, with
   the height `X` that is read at `t`, all followers but at most three are free and on their rows; and the start is over in time if `l'` is above `X - 3/4`, or if two of these followers have rows more than `3/4` under `l'` or not above any
   follower.  This has the strip `X - 7/12 - ε < l' < X - 7/12` in it for `ε ≤ 1/6`, **if the target of `l'` is outside**.

## Why

* **Before `l'` leaves** (`Few`, `Eve`).  A free follower that looks sees every other free one exactly on its row (`on_row`).  So if one of these is at or below its row under `X`, the height read is at most `X`, and a look brings a follower
  above its row only by a wrong rank, so only if the height read is `X - 3/4` or less.  Then all others are `3/4` or more below their rows, and they rise by at most `1/2` in a look.  So at most one of three is above its row at any time, and
  one of the two low ones stays more than `3/4` under `l'`.
* **After `l'` has left** (`Lane`) no view is good and no follower gets a new target.  By the break rule and the low follower, `l'` goes level outwards, or is more than `2/5` outside, or both leaders are `2/5` or more outside.  In each
  case there is no homecoming.  After one more epoch all followers rest, and `SevenLastAloneAfter.dark_over` ends the start.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, the two leaders and their bases).  *Frame* is `hF : IsFrame …`.  *Low* is `hH : Low r α c H l l'` (at the start no leader is more than `H` over a robot).  *Many* is
`hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, and *Many'* is `hJ : H + 8 κ + 10 ≤ J δ/α`, with `κ` the number of colours.  *Rooted* is `K : RestRooted r α c b b' l l' s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`,
`home'` (at `t` both leaders exactly on their base columns).  *Out* is `out` (at `t` the target of `l'` is outside).  *Open* is `O : Opn r α c e b b' l l' T` (Duo, Frame, not over up to `T`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_aside`** | Duo, Frame, Low, Many, Many'; `S : Aside r α c b b' l l' W X t`; `hE` (`outEpochs J N` epochs from `t` to `T`) | PROVED |
| **`over_of_set`** | Duo, Frame, Low, Many, Many', Rooted, Home, Out; `hE` as before; `hW` (`3 ≤ W.card`); `free` (those of `W` are free, with places at or below their rows under `X`); `kW`, `kW'`, `kk` (two of `W`); `hk`, `hk'` (the row of each is not above any follower, or more than `3/4` under `l'`) | PROVED |
| **`over_of_out`** | Duo, `n8 : 8 ≤ n`, Frame, Low, Many, Many', Rooted, Home, Out; `hE` as before; `R : Reads r α c t X`; and, inside the conclusion, `l'` above `X - 3/4`, or two followers beside `E` as in `hk`, `hk'` | PROVED |
| **`eight_ends`** | `0 < δ ≤ 1/50`; `22 + 2 δ ≤ N δ`, `27 ≤ J δ`; second part: any admitted run of the start `first`, colours `hue`, with places `late` and targets `lateO` at `t` | PROVED; the first part gives such a run |
| **`all_end`** | `n8 : 8 ≤ n`, `hodd : ¬ Odd n`; `0 < δ ≤ δ₀` for some `δ₀ > 0` that depends on `n`; `24 + 2 δ ≤ N δ`, `29 ≤ J δ`; second part: any admitted run of the start `far0`, colours `alt`, with places `farP` and targets `farT` at `t` | PROVED; the first part gives such a run |
| **`all_end_state`** | the second part of `all_end`, for every `δ > 0` | PROVED |
| **`eight_over`** | `0 < δ ≤ 1/50`; colours `hue`, start `first` | PROVED: a run is given; no bound on the time is stated |
| **`all_over`** | `n8`, `hodd`, `0 < δ ≤ δ₀` as for `all_end`; colours `alt`, start `far0` | PROVED: a run is given; no bound on the time is stated |
| `at_first` | Duo, Frame, Low, Many, Rooted; `hO` (not over up to `T`); `hE` (`N + 3` epochs from `t` to `T`); inside the conclusion, `l'` not outside and its target outside | PROVED |
| `on_row` | `V : Views col x i a Z`; `two` (no leaders but `l` at `b` and `l'` at `b'`); `fi`, `fj` (`i`, `j` free); `ji : j ≠ i` | PROVED, one view |
| `look_free` | `tm : Team x col e`; `ho : ¬ Odd n`; `two`, `fi` as before; `hT` (a look of `i`); `home` (all leaders exactly on their base columns) | PROVED, one look |
| `free_same` | Duo; `h` (`i` free at `t`) | PROVED |
| `Few.look` | `S : Few … t`; Open; `ht : t ≤ T`; `hH` (no homecoming at `t`); `iW : i ∈ W`; `hT` (a look of `i` at `t`) | PROVED, one look |
| `Few.next` | `S : Few … t`; Open; `ht : t ≤ T`; `hH` (no homecoming at `t`) | PROVED, one event |
| `Few.low` | `S : Few … t`; `kW`, `kW'`, `kk` (two of `W`); `hk`, `hk'` (their rows more than `3/4` under `y`) | PROVED, one state |
| `Side.next` | `h : Side r α c b l t`; Duo; `hH` (no homecoming at `t`) | PROVED, one event |
| `Eve.next` | `S : Eve … t`; Open; `ht : t ≤ T`; `kW`, `kW'`, `kk`, `hk`, `hk'` as for `Few.low` | PROVED, one event |
| `Lane.no_home` | `S : Lane … t`; Open; `ht : t ≤ T` | PROVED, one state |
| `Lane.next` | `S : Lane … t`; Open; `hB0 : 0 ≤ B`, `hR` (`Rel` with `B` for both leaders up to `T`); `hN : B + 2 κ + 4 + 2 δ/α ≤ N δ/α`; `hE` (`N + 3` epochs from `t + 1` to `T`) | PROVED, one event |
| `wide_next` | Duo; `hB` (no homecoming at `t`, and no good view for `l'`); `h` (place and target of `l'` are `2/5` or more outside) | PROVED, one event |
| `far0_low` | `n8`, `hodd` | PROVED, the start `far0` |
| `Few`, `Side`, `Eve`, `Lane`, `Aside`, `outEpochs` | | DEFINED |

All of this is proof.  No simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Not covered here.**

* **The strip of the least depth where the target of `l'` is not outside**: `SevenLastHomeStrip.over_of_strip` ends it, if some follower has the colour of `l`; else it is open.
* **The target of `l'` outside, with `l'` at `X - 3/4` or lower** and at most one follower beside `E` whose row is more than `3/4` under `l'` or not above any follower.  `E` is a set of at most three followers that `over_of_out` gives, and it
  is not said which.
* **`n = 6`**: `over_of_aside` and `over_of_set` hold, but three free followers are not found there; `over_of_out` is for `n ≥ 8`.
* **Other runs with the starts of `far_eight` and `far_all`**: `eight_ends` and `all_end` are on the runs that have the state `late`, `lateO` or `farP`, `farT` at some time.  **A run that reaches `farP`, `farT` for `δ > δ₀`**, and the size of `δ₀`, stay open.
* **Both leaders off their base columns, or one of them, at `t`**: `Home` is used in `over_of_set` and `over_of_out`.
* From tasks 7780, 7784 and 7797, unchanged, **where the target of `l'` is not outside**: no follower with the colour of `l` while `g` is in the half of `l` (`hue`); the target of `l` strictly inside (`aim`); `l'` at `X - 7/12` or more, or with a
  way that is not `Gone`; all followers of the half of `l` of one colour (`mix`), and, with `F` above the lowest row, a leader whose colour no follower has; `Margin.old` for even `n ≥ 10`.
* **A time `t` that is not the first last step after a rest**, but for `over_of_aside`, which asks for the state only.
* **Case A2.1**, **case C**, and odd teams.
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

namespace SevenLastHomeFar

open Settle (mix_le le_mix)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo out_not_snd)
open SevenRowGroups (offs_base ne_zero)
open SevenReturns (offs_mix offs_end)
open SevenLastFalls (Views)
open SevenLooseBreak (Low Opn Rel)
open SevenLooseInner (LastStep)
open SevenLastHomeOld (gap_diff in_of_snd)
open SevenLastHomeWide (Nearest height same)
open SevenLastHomeStrip (Free Reads)

/-! ## 1. One look of a free follower -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' ρ X Z : ℝ} {l l' i j : Fin n} {z : ℝ × ℝ} {a : Fin m}

/-- **A free follower that moves sees every other free one exactly on its row**, whatever colour it takes for its own and however far others are from their rows. -/
theorem on_row (V : Views col x i a Z) (two : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (fi : Free x col b b' l l' i) (fj : Free x col b b' l l' j) (ji : j ≠ i) :
    gap col x Z j = 0 := by
  by_contra h
  obtain ⟨β, p, hp, hc, -, H, -⟩ := (V.others j ji fj.1.foll).2 h
  have no : ∀ f, Free x col b b' l l' f → ¬ Nearest x col β p f := fun f hf => by
    rcases two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hf.2.1, hf.2.2]
  refine no j fj ⟨hc.symm, fun k hk hkc => ?_⟩
  by_cases hki : k = i
  · subst hki
    by_contra hlt
    have hlt := not_le.1 hlt
    refine no k fi ⟨hkc, fun k' hk' hkc' => ?_⟩
    by_cases h' : k' = k
    · rw [h']
    · exact hlt.le.trans (H k' h' hk'.foll (hkc'.trans hc))
  · exact H k hki hk.foll (hkc.trans hc)

/-- **One look of a free follower, both leaders home**: it rises by at most `1/2`; and if it comes from its row under `X` or below to a height above it, reading `X` or less, then it has read `X - 3/4` or less. -/
theorem look_free (tm : Team x col e) (ho : ¬ Odd n) (two : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (fi : Free x col b b' l l' i) (hT : Turn col x i ρ z)
    (home : ∀ β p, Leads x β p → (x p).1 = β) : z.2 ≤ (x i).2 + 1 / 2 ∧ (z.2 ≤ (x i).2 ∨ ∃ Z, (∀ j, j ≠ i → Free x col b b' l l' j → gap col x Z j = 0) ∧
      ∀ X, Z ≤ X → gap col x X i ≤ 0 → 0 < gap col x X i + (z.2 - (x i).2) → Z ≤ X - 3 / 4) := by
  rcases SevenLastFalls.look_read tm ho fi.1.foll hT home with h | ⟨a, Z, V, β, s, b0, b1, ez, hs, hcall⟩
  · rw [h]; exact ⟨by linarith, .inl le_rfl⟩
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  refine ⟨by rw [ez]; nlinarith, .inr ⟨Z, fun j ji fj => on_row V two fi fj ji, fun X hZ h0 hup => ?_⟩⟩
  have hi := height col x X i
  have er : row Z (rk (palette col) a) = Z - rk (palette col) a - 1 / 2 := by unfold row; ring
  rcases Nat.lt_trichotomy (rk (palette col) a) (rk (palette col) (col i)) with h | h | h
  · have h : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col i) := by exact_mod_cast h
    linarith
  · exfalso
    have ea : a = col i := SevenLastFalls.rk_close V.mem (mem_palette col i) (by rw [h, sub_self, abs_zero]; exact one_pos)
    have no : ∀ {β p}, Leads x β p → col p = a → (∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) → False := fun {β p} hp hc H => by
      have near : Nearest x col β p i := ⟨(hc.trans ea).symm, fun k hk hkc => by
        by_cases hki : k = i
        · rw [hki]
        · exact H k hki hk.foll (hkc.trans hc)⟩
      rcases two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [fi.2.1 near, fi.2.2 near]
    have s0 : s = 0 := by
      by_contra h
      obtain ⟨β', p, hp, hc, H⟩ := hcall h
      exact no hp hc H
    have o0 : (x i).2 - row Z (rk (palette col) a) = 0 := by
      by_contra h
      obtain ⟨β', p, hp, hc, -, H⟩ := V.own.2 h
      exact no hp hc H
    have : z.2 = (x i).2 := by rw [ez, s0, add_zero, show row Z (rk (palette col) a) - (x i).2 = 0 by linarith, mul_zero, add_zero]
    rw [this] at hup; linarith
  · exfalso
    have h : (rk (palette col) (col i) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast h
    have : z.2 ≤ X - rk (palette col) (col i) - 1 / 2 := by
      rw [ez]; exact mix_le b0 b1 (by linarith) (by linarith)
    linarith

end static

/-! ## 2. While `l'` is still at home -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g i k k' : Fin w.1.n} {W : Finset (Fin w.1.n)}
  {s t u T N J : ℕ} {B H X y : ℝ}

/-- **Free followers at or below their rows under `X`**, places and targets, but for one of them; and a target above the row is at most `1/2` above the place. -/
structure Few (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (W : Finset (Fin w.1.n)) (X : ℝ) (t : ℕ) : Prop where
  card : 3 ≤ W.card
  free : ∀ i ∈ W, Free (plc r α c t) w.1.col b b' l l' i
  rise : ∀ i ∈ W, 0 < gap w.1.col (tgt r α c t) X i → gap w.1.col (tgt r α c t) X i ≤ gap w.1.col (plc r α c t) X i + 1 / 2
  one : ∃ v, ∀ i ∈ W, i ≠ v → gap w.1.col (plc r α c t) X i ≤ 0 ∧ gap w.1.col (tgt r α c t) X i ≤ 0

theorem free_same (D : Duo r α c e b b' l l') (t' : ℕ) (h : Free (plc r α c t) w.1.col b b' l l' i) : Free (plc r α c t') w.1.col b b' l l' i :=
  ⟨D.inner t' h.1, fun h' => h.2.1 ((same D t t').nearest h.1 h'), fun h' => h.2.2 ((same D t t').nearest h.1 h')⟩

/-- **A look of one of them**: at most `1/2` up; and from its row or below it comes above the row only while all others are `3/4` or more below theirs. -/
theorem Few.look (S : Few r α c b b' l l' W X t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (iW : i ∈ W)
    (hT : Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i)) :
    gap w.1.col (tgt r α c (t + 1)) X i ≤ gap w.1.col (plc r α c t) X i + 1 / 2 ∧
      (gap w.1.col (plc r α c t) X i ≤ 0 → gap w.1.col (tgt r α c (t + 1)) X i ≤ 0 ∨ ∀ j ∈ W, j ≠ i → gap w.1.col (plc r α c t) X j ≤ -(3 / 4)) := by
  have D := O.duo
  have fi := S.free i iW
  have down : (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 → gap w.1.col (tgt r α c (t + 1)) X i ≤ gap w.1.col (plc r α c t) X i + 1 / 2 ∧
      (gap w.1.col (plc r α c t) X i ≤ 0 → gap w.1.col (tgt r α c (t + 1)) X i ≤ 0 ∨ ∀ j ∈ W, j ≠ i → gap w.1.col (plc r α c t) X j ≤ -(3 / 4)) := fun h => by
    rw [gap_diff (x := plc r α c t) (y := tgt r α c (t + 1))]
    exact ⟨by linarith, fun h' => .inl (by linarith)⟩
  by_cases hin : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0
  swap
  · push Not at hin
    obtain ⟨β, p, hp, h⟩ := hin
    exact down (by rw [SevenLastInsideOld.out_still O ht fi.1 hT hp h])
  have tm := SevenLoosePending.team_le D hin
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH fi.1.foll hT with h | home | ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩
  · exact down (by rw [h])
  · obtain ⟨h1, h2⟩ := look_free tm D.even (fun β p hp => D.third hp) fi hT home
    rcases h2 with h2 | ⟨Z, hZ, h2⟩
    · exact down h2
    rw [gap_diff (x := plc r α c t) (y := tgt r α c (t + 1))]
    refine ⟨by linarith, fun h0 => ?_⟩
    rw [or_iff_not_imp_left]
    intro hup
    obtain ⟨v, hv⟩ := S.one
    obtain ⟨j, hj, hjv⟩ : ∃ j ∈ W.erase i, j ≠ v := by
      have c1 := Finset.card_erase_of_mem iW
      have c2 := S.card
      exact Finset.exists_mem_ne (by omega) v
    have jW := Finset.mem_of_mem_erase hj
    have e1 := hZ j (Finset.ne_of_mem_erase hj) (S.free j jW)
    rw [SevenLastHomeFew.gap_shift (X := X)] at e1
    have h3 := h2 X (by linarith [(hv j jW hjv).1]) h0 (not_le.1 hup)
    intro j' j'W j'i
    have e2 := hZ j' j'i (S.free j' j'W)
    rw [SevenLastHomeFew.gap_shift (X := X)] at e2
    linarith
  · exact down h

/-- **It lasts**: a second one cannot come above its row, as then the first one would be seen `3/4` below its row and so aim at its row at most. -/
theorem Few.next (S : Few r α c b b' l l' W X t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hH : ¬ ∃ H, HomeX (plc r α c t) H) : Few r α c b b' l l' W X (t + 1) := by
  have D := O.duo
  have ev : ∀ i ∈ W, (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + β * (gap w.1.col (tgt r α c t) X i - gap w.1.col (plc r α c t) X i) ∧
      gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (tgt r α c t) X i) ∨
      (plc r α c (t + 1) = plc r α c t ∧ gap w.1.col (tgt r α c (t + 1)) X i ≤ gap w.1.col (plc r α c t) X i + 1 / 2 ∧
        (gap w.1.col (plc r α c t) X i ≤ 0 → gap w.1.col (tgt r α c (t + 1)) X i ≤ 0 ∨ ∀ j ∈ W, j ≠ i → gap w.1.col (plc r α c t) X j ≤ -(3 / 4))) := fun i hi => by
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · refine .inl ⟨β, b0, b1, ?_, by unfold gap; rw [e2]⟩
      have : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by rw [e1]; rfl
      unfold gap; rw [this]; ring
    · exact .inr ⟨e1, S.look O ht hH hi hT⟩
  refine ⟨S.card, fun i hi => free_same D (t + 1) (S.free i hi), fun i hi h => ?_, ?_⟩
  · rcases ev i hi with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, h1, -⟩
    · rw [e2] at h ⊢
      have := S.rise i hi h
      rw [e1]
      rcases le_total (gap w.1.col (tgt r α c t) X i) (gap w.1.col (plc r α c t) X i) with h2 | h2 <;> nlinarith
    · rw [e1]; exact h1
  by_cases hx : ∃ i ∈ W, plc r α c (t + 1) = plc r α c t ∧ ∀ j ∈ W, j ≠ i → gap w.1.col (plc r α c t) X j ≤ -(3 / 4)
  · obtain ⟨i, -, e1, h⟩ := hx
    refine ⟨i, fun j hj ji => ?_⟩
    have h1 := h j hj ji
    refine ⟨by rw [e1]; linarith, ?_⟩
    rcases ev j hj with ⟨-, -, -, -, e2⟩ | ⟨-, h2, -⟩
    · rw [e2]
      by_contra h3
      linarith [S.rise j hj (not_le.1 h3), not_le.1 h3]
    · linarith
  · obtain ⟨v, hv⟩ := S.one
    refine ⟨v, fun i hi iv => ?_⟩
    obtain ⟨h1, h2⟩ := hv i hi iv
    rcases ev i hi with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, h3⟩
    · rw [e1, e2]; exact ⟨mix_le b0 b1 h1 h2, h2⟩
    · rw [e1]
      exact ⟨h1, (h3 h1).resolve_right fun h => hx ⟨i, hi, e1, h⟩⟩

/-- Of two of them one is low, place and target. -/
theorem Few.low (S : Few r α c b b' l l' W X t) (kW : k ∈ W) (kW' : k' ∈ W) (kk : k ≠ k') (hk : rowOf w.1.col X k + 3 / 4 < y) (hk' : rowOf w.1.col X k' + 3 / 4 < y) :
    ∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 + 3 / 4 < y ∧ (tgt r α c t g).2 + 3 / 4 < y := by
  obtain ⟨v, hv⟩ := S.one
  have key : ∀ g ∈ W, g ≠ v → rowOf w.1.col X g + 3 / 4 < y → Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 + 3 / 4 < y ∧ (tgt r α c t g).2 + 3 / 4 < y := fun g gW gv h => by
    obtain ⟨h1, h2⟩ := hv g gW gv
    unfold gap at h1 h2
    exact ⟨(S.free g gW).1, by linarith, by linarith⟩
  by_cases h : k = v
  · exact ⟨k', key k' kW' (fun h' => kk (h.trans h'.symm)) hk'⟩
  · exact ⟨k, key k kW h hk⟩

/-- What is asked of the other leader: it is not outside, or it does not come back from `2/5`. -/
def Side (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  offs b (plc r α c t l).1 ≤ 0 ∨ min (2 / 5) (offs b (plc r α c t l).1) ≤ offs b (tgt r α c t l).1

theorem Side.next (h : Side r α c b l t) (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) : Side r α c b l (t + 1) := by
  unfold Side at h ⊢
  rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · have e3 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + γ * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by
      rw [e1]; exact offs_mix D.b0 _ _ _
    rw [e2, e3]
    rcases le_or_gt (2 / 5) (offs b (tgt r α c t l).1) with h1 | h1
    · exact .inr ((min_le_left _ _).trans h1)
    rcases le_total (offs b (plc r α c t l).1) (offs b (tgt r α c t l).1) with h2 | h2
    · exact .inr ((min_le_right _ _).trans (mix_le b0 b1 h2 le_rfl))
    rcases h with h | h
    · exact .inl (mix_le b0 b1 h (h2.trans h))
    · have h3 := (min_le_iff.1 h).resolve_left (not_le.2 h1)
      exact .inr ((min_le_right _ _).trans (mix_le b0 b1 h3 le_rfl))
  · rw [e2]
    by_cases hS : Snd w.1.col (plc r α c t) l
    · exact .inl (in_of_snd D hS).1
    · exact .inr (D.symm.bad_mono hl ⟨hH, hS⟩).1

/-- **Before `l'` leaves**: it is exactly on its base column at the height `y`, with its target outside on the same height. -/
structure Eve (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (W : Finset (Fin w.1.n)) (X y : ℝ) (t : ℕ) : Prop where
  few : Few r α c b b' l l' W X t
  side : Side r α c b l t
  home : (plc r α c t l').1 = b'
  level : (plc r α c t l').2 = y ∧ (tgt r α c t l').2 = y
  out : 0 < offs b' (tgt r α c t l').1

/-! ## 3. After `l'` has left -/

/-- **After `l'` has left**: a follower `g` is more than `3/4` under the height `y`; and `l'` goes out on the height `y`; or it is more than `2/5` outside, place and target; or both leaders are `2/5` or more outside. -/
structure Lane (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (y : ℝ) (t : ℕ) : Prop where
  mg : Inner w.1.n (plc r α c t g).1
  low : (plc r α c t g).2 + 3 / 4 < y ∧ (tgt r α c t g).2 + 3 / 4 < y
  side : Side r α c b l t
  out : 0 < offs b' (plc r α c t l').1
  way : (((plc r α c t l').2 = y ∧ (tgt r α c t l').2 = y) ∧ offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c t l').1) ∨
    (2 / 5 < offs b' (plc r α c t l').1 ∧ 2 / 5 < offs b' (tgt r α c t l').1) ∨
    ((2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1) ∧ 2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c t l).1)

/-- **No homecoming**: `l'` is too high for a home line, or too far out, or both leaders wait and the break is complete. -/
theorem Lane.no_home (S : Lane r α c b b' l l' g y t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h1, h2, -⟩
  have D := O.duo
  obtain ⟨⟨k1, k2⟩, k3⟩ := h2 b' l' (D.lead' t)
  rcases S.way with ⟨⟨h, -⟩, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, h', -⟩
  · have := h1 g S.mg
    linarith [S.low.1]
  · linarith
  · obtain ⟨⟨-, j2⟩, j3⟩ := h2 b l (D.lead t)
    have e1 := le_antisymm k2 h
    have e2 := le_antisymm j2 h'
    refine O.no_wait ht ⟨H + 1 / 10, fun β p hp => ?_, fun f hf => by rw [h1 f hf]; linarith⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨e2, by rw [j3, e2]; norm_num⟩
    · exact ⟨e1, by rw [k3, e1]; norm_num⟩

/-- A leader at `2/5` or farther outside, place and target, stays there while it has no good view. -/
theorem wide_next (D : Duo r α c e b b' l l') (hB : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l')
    (h : 2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1) : 2 / 5 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e2, e1]
    refine ⟨?_, h.2⟩
    show 2 / 5 ≤ offs b' (_ + γ * (_ - _))
    rw [offs_mix D.b0']; exact le_mix b0 b1 h.1 h.2
  · have := (D.bad_mono hl hB).1
    rw [min_eq_left h.1] at this
    rw [e2]; exact ⟨h.1, this⟩

/-- **It lasts**, while `N + 3` epochs of an open run are left. -/
theorem Lane.next (S : Lane r α c b b' l l' g y t) (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) : Lane r α c b b' l l' g y (t + 1) := by
  have D := O.duo
  have htT : t ≤ T := by have := epochs_le hE; omega
  have hH := S.no_home O htT
  have hS : ∀ q, ¬ Snd w.1.col (plc r α c t) q := out_not_snd (D.lead' t) S.out D.b0'
  have side := S.side.next D hH
  have low : (plc r α c (t + 1) g).2 + 3 / 4 < y ∧ (tgt r α c (t + 1) g).2 + 3 / 4 < y := by
    obtain ⟨h1, h2⟩ := S.low
    rcases D.one t g with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · rw [e1, e2]
      refine ⟨?_, h2⟩
      show _ + γ * (_ - _) + 3 / 4 < y
      have := SevenLastBadInside.mix_lt b0 b1 (lt_sub_iff_add_lt.2 h1) (lt_sub_iff_add_lt.2 h2)
      linarith
    · rw [e1, SevenLastInsideOld.out_still O htT S.mg hT (D.lead' t) S.out]; exact ⟨h1, h1⟩
  have key : 0 < offs b' (plc r α c (t + 1) l').1 ∧ ((((plc r α c (t + 1) l').2 = y ∧ (tgt r α c (t + 1) l').2 = y) ∧ offs b' (plc r α c (t + 1) l').1 ≤ offs b' (tgt r α c (t + 1) l').1) ∨
      (2 / 5 < offs b' (plc r α c (t + 1) l').1 ∧ 2 / 5 < offs b' (tgt r α c (t + 1) l').1) ∨
      ((2 / 5 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1) ∧ 2 / 5 ≤ offs b (plc r α c (t + 1) l).1 ∧ 2 / 5 ≤ offs b (tgt r α c (t + 1) l).1)) := by
    by_cases both : (2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1) ∧ 2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c t l).1
    · have h1 := wide_next D ⟨hH, hS l'⟩ both.1
      exact ⟨by linarith [h1.1], .inr (.inr ⟨h1, wide_next D.symm ⟨hH, hS l⟩ both.2⟩)⟩
    have out := S.out
    have way : (((plc r α c t l').2 = y ∧ (tgt r α c t l').2 = y) ∧ offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c t l').1) ∨
        (2 / 5 < offs b' (plc r α c t l').1 ∧ 2 / 5 < offs b' (tgt r α c t l').1) := by
      rcases S.way with h | h | h
      exacts [.inl h, .inr h, absurd h both]
    rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, hT⟩
    · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
        rw [e1]; exact offs_mix D.b0' _ _ _
      have e4 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
      rw [e3, e4, e2]
      rcases way with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩
      · exact ⟨out.trans_le (le_mix b0 b1 le_rfl h3), .inl ⟨⟨by rw [h1, h2]; ring, h2⟩, mix_le b0 b1 h3 le_rfl⟩⟩
      · have : 2 / 5 < offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) :=
          (lt_min h1 h2).trans_le (le_mix b0 b1 (min_le_left _ _) (min_le_right _ _))
        exact ⟨by linarith, .inr (.inl ⟨this, h2⟩)⟩
    have hW := O.no_wait htT
    rw [e2]
    refine ⟨out, ?_⟩
    have lost : ∀ V, ((∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 = V) ∧ ∀ g, Inner w.1.n (plc r α c t g).1 → V ≤ (plc r α c t g).2) →
        (plc r α c t l').2 ≤ V - 2 * (palette w.1.col).card - 2 → False := fun V hV h =>
      O.finished_end hB0 hR hl hH (hS l') (.inr ⟨V, hV, .inl h⟩) hN hE
    rcases lt_trichotomy (offs b' (plc r α c t l').1) (2 / 5) with h5 | h5 | h5
    · obtain ⟨⟨h1, h2⟩, -⟩ := way.resolve_right fun h => by linarith [h.1]
      obtain ⟨V, hV, c1 | ⟨c1, c2, -⟩ | ⟨-, -, c3⟩⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT h5 hH hW (hS l')
      · exact (lost V hV c1).elim
      · exact .inl ⟨⟨h1, c1.trans h1⟩, c2⟩
      · have := hV.2 g S.mg
        linarith [S.low.1]
    · obtain ⟨⟨h1, h2⟩, -⟩ := way.resolve_right fun h => by linarith [h.1]
      by_cases hl5 : offs b (plc r α c t l).1 = 2 / 5
      · refine .inr (.inr ⟨⟨h5.ge, ?_⟩, hl5.ge, ?_⟩)
        · have := (D.bad_mono hl ⟨hH, hS l'⟩).1
          rwa [h5, min_self] at this
        · unfold Side at side
          rw [e2, hl5, min_self] at side
          exact side.resolve_left (by norm_num)
      · obtain ⟨c1, c2⟩ := SevenLoosePending.out_only D.n5 (D.lead' t) D.b0' D.step_pos hT h5.le hH hW (hS l') S.mg (by rw [h1]; exact S.low.1) fun β p hp h => by
          rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd h hl5
          · exact ⟨g, S.mg, by rw [h1]; exact S.low.1⟩
        exact .inl ⟨⟨h1, c1.trans h1⟩, by have := D.step_pos; rcases c2 with c2 | c2 <;> linarith⟩
    · refine .inr (.inl ⟨h5, ?_⟩)
      obtain ⟨V, hV1, hV2, o₁, h₁, β, -, -, hA, e3, -, -⟩ := O.bad_look htT hl hH (hS l')
      rcases hA with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨-, -, k, -⟩
      · linarith
      · linarith
      · exact (lost V ⟨hV1, hV2⟩ k).elim
      · rw [e3, k, sub_self, mul_zero, add_zero]; exact h5
  exact ⟨D.inner (t + 1) S.mg, low, side, key.1, key.2⟩

/-- **One event before `l'` leaves**: nothing changes, or it leaves. -/
theorem Eve.next (S : Eve r α c b b' l l' W X y t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (kW : k ∈ W) (kW' : k' ∈ W) (kk : k ≠ k')
    (hk : rowOf w.1.col X k + 3 / 4 < y) (hk' : rowOf w.1.col X k' + 3 / 4 < y) : Eve r α c b b' l l' W X y (t + 1) ∨ ∃ g, Lane r α c b b' l l' g y (t + 1) := by
  have D := O.duo
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, h1, h2, -⟩
    obtain ⟨g, mg, h3, -⟩ := S.few.low kW kW' kk hk hk'
    obtain ⟨-, h4⟩ := h2 b' l' (D.lead' t)
    rw [S.home, offs_base D.b0', S.level.1] at h4
    linarith [h1 g mg]
  have few := S.few.next O ht hH
  have side := S.side.next D hH
  have out := S.out
  obtain ⟨y1, y2⟩ := S.level
  rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, e0, -⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = γ * offs b' (tgt r α c t l').1 := by
      rw [e1]
      show offs b' (_ + γ * (_ - _)) = _
      rw [offs_mix D.b0', S.home, offs_base D.b0']; ring
    have e4 : (plc r α c (t + 1) l').2 = y := by
      rw [e1]; show _ + γ * (_ - _) = _; rw [y1, y2]; ring
    rcases b0.eq_or_lt with rfl | b0
    · refine .inl ⟨few, side, ?_, ⟨e4, by rw [e2]; exact y2⟩, by rw [e2]; exact out⟩
      rw [e1]; show _ + 0 * (_ - _) = _; rw [S.home]; ring
    · obtain ⟨g, mg, h3, h4⟩ := few.low kW kW' kk hk hk'
      exact .inr ⟨g, mg, ⟨h3, h4⟩, side, by rw [e3]; exact mul_pos b0 out, .inl ⟨⟨e4, by rw [e2]; exact y2⟩, by rw [e3, e2]; nlinarith⟩⟩
  · rw [e0, S.home, offs_base D.b0'] at out; exact absurd out (lt_irrefl _)

/-! ## 4. The criterion -/

/-- **The criterion on one state** `t`.  `l'` is exactly on its base column, with its target outside on its own height; `l` is not outside, or goes out (`Side`); three free followers have places and targets at or below their rows under
some height `X`, **as far below as you like**; and two of them have rows more than `3/4` under `l'`. -/
structure Aside (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (W : Finset (Fin w.1.n)) (X : ℝ) (t : ℕ) : Prop where
  card : 3 ≤ W.card
  free : ∀ i ∈ W, Free (plc r α c t) w.1.col b b' l l' i
  below : ∀ i ∈ W, gap w.1.col (plc r α c t) X i ≤ 0 ∧ gap w.1.col (tgt r α c t) X i ≤ 0
  two : ∃ k ∈ W, ∃ k' ∈ W, k ≠ k' ∧ rowOf w.1.col X k + 3 / 4 < (plc r α c t l').2 ∧ rowOf w.1.col X k' + 3 / 4 < (plc r α c t l').2
  side : Side r α c b l t
  home : (plc r α c t l').1 = b'
  out : 0 < offs b' (tgt r α c t l').1
  level : (tgt r α c t l').2 = (plc r α c t l').2

/-- Epochs up to `Over`: one in which `l'` leaves, one in which the followers come to rest, the epochs of a blind leader, and `N + 3`. -/
def outEpochs (J N : ℕ) : ℕ := 1 + (1 + (SevenLastAloneAfter.darkEpochs J N + (N + 2 + 1)))

/-- **From such a state the start is over in time**, any colours, even `n ≥ 5`, whatever the scheduler does after `t`. -/
theorem over_of_aside (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (S : Aside r α c b b' l l' W X t) (hE : r.EpochsBetween (outEpochs J N) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hN' : H + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  obtain ⟨u, ⟨u', E₁, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨m, ⟨m', E₂, hm⟩, hE⟩ := epochs_add 1 hE
  have hm : m' ≤ m := hm
  obtain ⟨T₁, E₃, E₄⟩ := epochs_add _ hE
  have t1 := epochs_le E₃
  have t2 := epochs_le E₄
  have um : u ≤ m' := E₂.1
  obtain ⟨k, kW, k', kW', kk, hk, hk'⟩ := S.two
  have all : ∀ τ, t ≤ τ → τ ≤ T₁ → Eve r α c b b' l l' W X (plc r α c t l').2 τ ∨ ∃ g, Lane r α c b b' l l' g (plc r α c t l').2 τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => .inl ⟨⟨S.card, S.free, fun i hi h => absurd h (not_lt.2 (S.below i hi).2), l, fun i hi _ => S.below i hi⟩, S.side, S.home, ⟨rfl, S.level⟩, S.out⟩
    | succ τ hτ ih =>
      intro h
      rcases ih (by omega) with h' | ⟨g, h'⟩
      · exact h'.next O (by omega) kW kW' kk hk hk'
      · exact .inr ⟨g, h'.next O hB0 hR hN' (epochs_earlier h E₄)⟩
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E₁ l'
  obtain ⟨g, Lv⟩ : ∃ g, Lane r α c b b' l l' g (plc r α c t l').2 v := (all v v1 (by omega)).resolve_left fun h => by
    have h1 := S.out
    rw [← v3, h.home, offs_base D.b0'] at h1; exact lt_irrefl _ h1
  have lane : ∀ τ, v ≤ τ → τ ≤ T₁ → Lane r α c b b' l l' g (plc r α c t l').2 τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => Lv
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O hB0 hR hN' (epochs_earlier h E₄)
  -- after one more epoch all followers rest for ever
  have rest : ∀ i, Inner w.1.n (plc r α c t i).1 → ∀ τ, m ≤ τ → τ ≤ T₁ → plc r α c τ i = plc r α c m i ∧ tgt r α c τ i = plc r α c m i := fun i hi => by
    obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E₂ i
    have key : ∀ τ, q ≤ τ → τ ≤ T₁ → plc r α c τ i = plc r α c q i ∧ tgt r α c τ i = plc r α c q i := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => ⟨rfl, q4.trans q3.symm⟩
      | succ τ hτ ih =>
        intro h
        obtain ⟨i1, i2⟩ := ih (by omega)
        rcases D.one τ i with ⟨γ, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
        · refine ⟨?_, e2.trans i2⟩
          rw [e1, i1, i2]; exact Prod.ext (by show _ + γ * (_ - _) = _; ring) (by show _ + γ * (_ - _) = _; ring)
        · have := SevenLastInsideOld.out_still O (by omega) (D.inner τ hi) hT (D.lead' τ) (lane τ (by omega) (by omega)).out
          exact ⟨by rw [e1]; exact i1, this.trans i1⟩
    intro τ h1 h2
    have a1 := key τ (by omega) h2
    have a2 := key m (by omega) t1
    exact ⟨a1.1.trans a2.1.symm, a1.2.trans a2.1.symm⟩
  have mg : Inner w.1.n (plc r α c t g).1 := D.inner t Lv.mg
  obtain ⟨F, hFd⟩ : ∃ F, F = max (plc r α c m l').2 (tgt r α c m l').2 - (H + 4 * (palette w.1.col).card + 5) := ⟨_, rfl⟩
  have floor : ∀ τ, m ≤ τ → τ ≤ T₁ → ∀ i, Inner w.1.n (plc r α c τ i).1 → F ≤ (plc r α c τ i).2 := fun τ a1 a2 i hi => by
    rw [(rest i (D.inner t hi) τ a1 a2).1, hFd]
    obtain ⟨⟨h1, -⟩, h2, -⟩ := (hR m (by omega)).2 i (D.inner m hi)
    linarith [max_le h1 h2]
  obtain ⟨u₁, h1, h2⟩ := SevenLastAloneAfter.dark_over (F := F) (y := (plc r α c m g).2) (k := g) D hF hH hN hJ (D.inner 0 mg)
    ⟨fun τ a1 a2 => (lane τ (by omega) a2).no_home O (by omega), fun τ a1 a2 => out_not_snd (D.lead' τ) (lane τ (by omega) a2).out D.b0' l', floor,
      fun τ a1 a2 => by rw [(rest g mg τ a1 a2).1, (rest g mg τ a1 a2).2]; exact ⟨rfl, rfl⟩⟩
    (by rw [hFd]; exact ⟨by linarith [le_max_left (plc r α c m l').2 (tgt r α c m l').2], by linarith [le_max_right (plc r α c m l').2 (tgt r α c m l').2]⟩) E₃
  exact O.opn u₁ (by omega) h2

/-! ## 5. At the first last step after a rest -/

/-- **At the first last step after a rest** targets of followers are not above their places.  If moreover `l'` is not outside and its target is
outside, then this target is on the height of `l'`, and some follower is more than `3/4` lower. -/
theorem at_first (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l') (hO : ∀ u ≤ T, ¬ Over r α c u)
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (st : s ≤ t)
    (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (N + 2 + 1) t T) :
    (∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) ∧
      (offs b' (plc r α c t l').1 ≤ 0 → 0 < offs b' (tgt r α c t l').1 → (tgt r α c t l').2 = (plc r α c t l').2 ∧
        ∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 + 3 / 4 < (plc r α c t l').2) := by
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hN' : H + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  have tT := epochs_le hE
  obtain ⟨s₀, h1, h2, h3, h4⟩ := SevenLastOutsideOld.restRooted_upto K st first
  have loose := SevenLooseReturn.loose_on (N := N) O hB0 hR hN' hE h2.loose (fun v h1 h2 h => h4 v h1 h2 (SevenLooseInner.LastRise.last h))
  have level : ∀ v, s₀ ≤ v → v ≤ t → offs b' (plc r α c v l').1 ≤ 0 → 0 < offs b' (tgt r α c v l').1 → (tgt r α c v l').2 = (plc r α c v l').2 := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => intro _ a1 a2; rw [h3] at a2; exact absurd a2 (not_lt.2 a1)
    | succ v hv ih =>
      intro hvt a1 a2
      have ih := ih (by omega)
      have L := loose v hv (by omega)
      have hH := L.no_home D
      have hW := O.no_wait (t := v) (by omega)
      rcases D.one v l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, hT⟩
      · rw [e2] at a2 ⊢
        have e3 : offs b' (plc r α c (v + 1) l').1 = offs b' (plc r α c v l').1 + γ * (offs b' (tgt r α c v l').1 - offs b' (plc r α c v l').1) := by
          rw [e1]; exact offs_mix D.b0' _ _ _
        have e4 : (plc r α c (v + 1) l').2 = (plc r α c v l').2 + γ * ((tgt r α c v l').2 - (plc r α c v l').2) := by rw [e1]; rfl
        have p0 : offs b' (plc r α c v l').1 ≤ 0 := by
          by_contra h
          have := (lt_min (not_le.1 h) a2).trans_le (le_mix b0 b1 (min_le_left _ _) (min_le_right (offs b' (plc r α c v l').1) _))
          linarith
        rw [e4, ih p0 a2]; ring
      rw [e2] at a1 ⊢
      by_cases hS : Snd w.1.col (plc r α c v) l'
      · exfalso
        obtain ⟨a, ha, hsd⟩ := hS
        obtain ⟨Q, σ, β, z, z1, z2, z3, z4, z5, z6, -⟩ := hT
        rcases SevenSeen.good_look D.n5 (D.cells v) (D.lead' v) ⟨Q, σ, β, z, z1, z2, z3, z4, z5, z6⟩ (.inr (.inr ⟨a, ha, hsd⟩)) with ⟨H, h, -⟩ | ⟨h, -⟩ | ⟨h, h'⟩
        · exact hH ⟨H, h⟩
        · exact hW h
        · refine h' ?_
          unfold Outside
          rw [ite_eq_right D.b0', ← offs_end D.b0']; exact a2
      · obtain ⟨V, hV, c1 | ⟨c1, -, -⟩ | ⟨c1, -⟩⟩ := SevenLooseHalves.break_in D.n5 (D.lead' v) D.b0' hT (by linarith) hH hW hS
        · exact (O.finished_end hB0 hR hl hH hS (.inr ⟨V, hV, .inl c1⟩) hN' (epochs_earlier hvt hE)).elim
        · exact c1
        · rw [c1] at a2; linarith
  have L := loose t h1 le_rfl
  refine ⟨L.sink, fun a1 a2 => ⟨level t h1 le_rfl a1 a2, ?_⟩⟩
  rcases L.way' with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · obtain ⟨g, hg, h, -⟩ := h a2; exact ⟨g, hg, h⟩
  · linarith
  · linarith

/-- **Case B, the target of `l'` outside, with a set of followers.**  At the first last step `t` after a rest, both leaders home: over in time if three free followers are at or below their rows under some height `X` and two of them have
rows more than `3/4` under `l'`.  Nothing is asked about targets of followers, about the target of `l`, or about the other followers. -/
theorem over_of_set (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (out : 0 < offs b' (tgt r α c t l').1) (hE : r.EpochsBetween (outEpochs J N) t T)
    (hW : 3 ≤ W.card) (free : ∀ i ∈ W, Free (plc r α c t) w.1.col b b' l l' i ∧ gap w.1.col (plc r α c t) X i ≤ 0) (kW : k ∈ W) (kW' : k' ∈ W) (kk : k ≠ k')
    (hk : (∀ f, Inner w.1.n (plc r α c t f).1 → rowOf w.1.col X k ≤ (plc r α c t f).2) ∨ rowOf w.1.col X k + 3 / 4 < (plc r α c t l').2)
    (hk' : (∀ f, Inner w.1.n (plc r α c t f).1 → rowOf w.1.col X k' ≤ (plc r α c t f).2) ∨ rowOf w.1.col X k' + 3 / 4 < (plc r α c t l').2) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  obtain ⟨sink, h⟩ := at_first D hF hH (fun u hu h => hO ⟨u, hu, h⟩) hN K st first (epochs_fewer hE (by unfold outEpochs; omega))
  obtain ⟨level, g, hg, low⟩ := h (by rw [home', offs_base D.b0']) out
  have row : ∀ {j}, (∀ f, Inner w.1.n (plc r α c t f).1 → rowOf w.1.col X j ≤ (plc r α c t f).2) ∨ rowOf w.1.col X j + 3 / 4 < (plc r α c t l').2 → rowOf w.1.col X j + 3 / 4 < (plc r α c t l').2 :=
    fun h => h.elim (fun h => by linarith [h g hg]) id
  refine hO (over_of_aside D hF hH hN hJ ⟨hW, fun i hi => (free i hi).1, fun i hi => ⟨(free i hi).2, ?_⟩, ⟨k, kW, k', kW', kk, row hk, row hk'⟩, .inl (by rw [home, offs_base D.b0]), home', out, level⟩ hE)
  have h1 := (free i hi).2
  have h2 := sink i (free i hi).1.1
  unfold gap at h1 ⊢; linarith

/-- **Case B, the target of `l'` outside, `n ≥ 8`, any colours, however far the old targets of followers are.**  At the first last step after a rest, both leaders home, under the height `X` read by the robot that looks: with at most three
exceptions `E` all followers are free and on their rows; and the start is over in time if `l'` is above `X - 3/4`, or if two followers beside `E` have rows more than `3/4` under `l'`, or have rows not above any follower. -/
theorem over_of_out (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (out : 0 < offs b' (tgt r α c t l').1) (hE : r.EpochsBetween (outEpochs J N) t T) (R : Reads r α c t X) :
    ∃ E : Finset (Fin w.1.n), (E.card ≤ 3 ∧ ∀ j ∉ E, Inner w.1.n (plc r α c t j).1 → gap w.1.col (plc r α c t) X j = 0 ∧ Free (plc r α c t) w.1.col b b' l l' j) ∧
      ((X - 3 / 4 < (plc r α c t l').2 ∨ ∃ k k', k ≠ k' ∧ ∀ j, j = k ∨ j = k' → (j ∉ E ∧ Inner w.1.n (plc r α c t j).1) ∧
        ((∀ f, Inner w.1.n (plc r α c t f).1 → rowOf w.1.col X j ≤ (plc r α c t f).2) ∨ rowOf w.1.col X j + 3 / 4 < (plc r α c t l').2)) → ∃ u ≤ T, Over r α c u) := by
  obtain ⟨E, hc, hr⟩ := SevenLastHomeStrip.rows_of_reads D home home' R
  refine ⟨E, ⟨hc, hr⟩, fun h => ?_⟩
  let W := Finset.univ.filter fun j => j ∉ E ∧ Inner w.1.n (plc r α c t j).1
  have mW : ∀ {j}, j ∈ W ↔ j ∉ E ∧ Inner w.1.n (plc r α c t j).1 := by simp [W]
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have hW : 3 ≤ W.card := by
    have c0 : (Finset.univ : Finset (Fin w.1.n)) ⊆ W ∪ E ∪ {l, l'} := fun j _ => by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mW]
      rcases tm.foll_or j with h | ⟨β, hp⟩
      · have := SevenLooseHalt.inner_of tm h
        tauto
      · rcases D.third hp with ⟨-, h⟩ | ⟨-, h⟩
        · exact .inr (.inl h)
        · exact .inr (.inr h)
    have c1 := Finset.card_le_card c0
    have c2 := Finset.card_union_le (W ∪ E) {l, l'}
    have c3 := Finset.card_union_le W E
    have c4 := Finset.card_le_two (a := l) (b := l')
    rw [Finset.card_univ, Fintype.card_fin] at c1
    omega
  have free : ∀ i ∈ W, Free (plc r α c t) w.1.col b b' l l' i ∧ gap w.1.col (plc r α c t) X i ≤ 0 := fun i hi => by
    obtain ⟨h1, h2⟩ := hr i (mW.1 hi).1 (mW.1 hi).2
    exact ⟨h2, h1.le⟩
  rcases h with h | ⟨k, k', kk, h⟩
  · obtain ⟨k, kW, k', kW', kk⟩ := Finset.one_lt_card.1 (by omega : 1 < W.card)
    have low := fun j => rowOf_le w.1.col X j
    exact over_of_set D hF hH hN hJ K st first home home' out hE hW free kW kW' kk (.inr (by linarith [low k])) (.inr (by linarith [low k']))
  · obtain ⟨h1, h2⟩ := h k (.inl rfl)
    obtain ⟨h1', h2'⟩ := h k' (.inr rfl)
    exact over_of_set D hF hH hN hJ K st first home home' out hE hW free (mW.2 h1) (mW.2 h1') kk h2 h2'

end time

/-! ## 6. The two runs of task 7797 are over in time -/

section eight

open SevenLastHomeOld (five8)
open SevenLastManyRoot (hue twice first first_cells late)

/-- **The run of `SevenLastHomeLeast.far_eight` is over in time**: case B, all four free followers with targets `1` below their rows at the first last step `t`; whatever the scheduler does after `t`. -/
theorem eight_ends {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) {N J : ℕ} (hN : 22 + 2 * δ ≤ N * δ) (hJ : 27 ≤ J * δ) :
    (∃ (r : SevenLooseRun.Run five8 twice δ first first_cells) (t : ℕ), EAdmitted (axesAt δ) (SevenNotRich.team five8 hue twice first first_cells).1 r ∧
      (∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ plc r 1 0 t = late ∧ tgt r 1 0 t = SevenLastHomeLeast.lateO) ∧
    ∀ (r : SevenLooseRun.Run five8 twice δ first first_cells) (t : ℕ), EAdmitted (axesAt δ) (SevenNotRich.team five8 hue twice first first_cells).1 r →
      plc r 1 0 t = late → tgt r 1 0 t = SevenLastHomeLeast.lateO → ∀ T, r.EpochsBetween (outEpochs J N) t T → ∃ u ≤ T, Over r 1 0 u := by
  refine ⟨?_, fun r t hr xt yt T hE => ?_⟩
  · obtain ⟨r, t, ⟨hr, -⟩, ⟨nl, hL, no⟩, -, xt, yt⟩ := SevenLastHomeLeast.far_run hδ hδ'
    exact ⟨r, t, hr, nl, hL, no, xt, yt⟩
  obtain ⟨D, hF, hH⟩ := SevenLastManyAfter.first_duo hδ hr
  have cd : ((palette hue).card : ℝ) = 2 := by
    have : (palette hue).card = 2 := by decide
    rw [this]; norm_num
  have e7 : SevenLastHomeLeast.lateO 7 = (4, 0) := SevenLastHomeLeast.lateO_right.trans SevenLastHomeLeast.out_eq
  have l7 : late 7 = (7 / 2, 0) := by rw [show late 7 = SevenLastManyRoot.BR from SevenLastManyRoot.st_ends.2]; rfl
  have l0 : late 0 = (-(7 / 2), 0) := by rw [show late 0 = SevenLastManyRoot.BL from SevenLastManyRoot.st_ends.1]; rfl
  have pd : ∀ {j : Fin 8}, j ∈ ({1, 2, 5, 6} : Finset (Fin 8)) → j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 := by decide
  have rw' : ∀ {j : Fin 8}, j ∈ ({1, 2, 5, 6} : Finset (Fin 8)) → (late j).2 = rowOf hue 0 j := fun {j} hj =>
    SevenLastManyRoot.late_rows j ((by decide : ∀ j : Fin 8, j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 → j ≠ 0 ∧ j ≠ 7) j (pd hj))
  refine over_of_aside (b := -(7 / 2)) (b' := 7 / 2) (l := 0) (l' := 7) (W := {1, 2, 5, 6}) (X := 0) (H := 1) D.symm hF hH.symm ?_ ?_
    ⟨by decide, fun j hj => ?_, fun j hj => ?_, ⟨1, by decide, 2, by decide, by decide, ?_, ?_⟩, .inl ?_, ?_, ?_, ?_⟩ hE
  · show (1 : ℝ) + 6 * ((palette hue).card : ℝ) + 9 + 2 * (δ / 1) ≤ N * (δ / 1)
    rw [cd, div_one]; linarith
  · show (1 : ℝ) + 8 * ((palette hue).card : ℝ) + 10 ≤ J * (δ / 1)
    rw [cd, div_one]; linarith
  · rw [xt]
    obtain ⟨h1, h2, h3⟩ := SevenLastHomeLeast.late_free.2 (pd hj)
    exact ⟨h1, h3, h2⟩
  · rw [xt, yt]
    have h1 := rw' hj
    have h2 := SevenLastHomeLeast.lateO_down (pd hj)
    constructor
    · show (late j).2 - rowOf hue 0 j ≤ 0
      linarith
    · show (SevenLastHomeLeast.lateO j).2 - rowOf hue 0 j ≤ 0
      linarith
  · rw [xt, l7]
    have : rowOf hue 0 1 ≤ 0 - 3 / 2 := rowOf_le hue 0 1
    show rowOf hue 0 1 + 3 / 4 < 0
    linarith
  · rw [xt, l7]
    have : rowOf hue 0 2 ≤ 0 - 3 / 2 := rowOf_le hue 0 2
    show rowOf hue 0 2 + 3 / 4 < 0
    linarith
  · rw [xt, l0, offs_base (by norm_num)]
  · rw [xt, l7]
  · rw [yt, e7, SevenLastHomeOld.offs_r]; norm_num
  · rw [xt, yt, e7, l7]

/-- **The run of `far_eight` is over at some time after `t`.** -/
theorem eight_over {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : SevenLooseRun.Run five8 twice δ first first_cells) (t u : ℕ),
    EAdmitted (axesAt δ) (SevenNotRich.team five8 hue twice first first_cells).1 r ∧ (∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧
      plc r 1 0 t = late ∧ tgt r 1 0 t = SevenLastHomeLeast.lateO ∧ t < u ∧ Over r 1 0 u := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((22 + 2 * δ) / δ)
  obtain ⟨J, hJ⟩ := exists_nat_ge (27 / δ)
  obtain ⟨⟨r, t, hr, nl, hL, no, xt, yt⟩, h⟩ := eight_ends hδ hδ' ((div_le_iff₀ hδ).1 hN) ((div_le_iff₀ hδ).1 hJ)
  obtain ⟨T, hE⟩ := epochs_exist hr.2.1 (outEpochs J N) t
  obtain ⟨u, -, hu⟩ := h r t hr xt yt T hE
  exact ⟨r, t, u, hr, nl, hL, no, xt, yt, not_le.1 fun h => no u h hu, hu⟩

end eight

section many

open SevenLastHomeLeast (alt alt_twice alt_two alt_card alt_row endl endr far0 far0_cells farP farT f₁ fol_alt half_big)
open SevenRowGroups (fol_iff at_col)

variable {n : ℕ} (n8 : 8 ≤ n) (hodd : ¬ Odd n)

include n8 hodd in
/-- The heights of the start `far0`: at most `5/2` between a leader and a robot under it. -/
theorem far0_low (g : Fin n) : (far0 n8 (endl n8)).2 ≤ (far0 n8 g).2 + 5 / 2 ∧ (far0 n8 (endr n8)).2 ≤ (far0 n8 g).2 + 5 / 2 := by
  obtain ⟨⟨s0, s1⟩, -⟩ := SevenLastHomeLeast.far_nums n8
  have eL : far0 n8 (endl n8) = (-half n, 0) := SevenLastHomeLeast.row2_l n8
  have eR : far0 n8 (endr n8) = SevenLastHomeLeast.wrong n := SevenLastHomeLeast.row2_r n8
  have wR : (SevenLastHomeLeast.wrong n).2 = -SevenLastHomeLeast.S₁ n := rfl
  have key : -(5 / 2) ≤ (far0 n8 g).2 := by
    rcases SevenLastHomeLeast.end_cases n8 g with rfl | rfl | h
    · rw [eL]; norm_num
    · rw [eR, wR]; linarith
    · have : (far0 n8 g).2 = SevenLastHomeLeast.h₀ n8 g := congrArg Prod.snd (SevenLastHomeLeast.row2_f h)
      rw [this]
      by_cases hg : g = f₁ n8
      · rw [hg, (SevenLastHomeLeast.heights n8 hodd).2.2.2.1]; norm_num
      · have : SevenLastHomeLeast.h₀ n8 g = rowOf alt 0 g := Function.update_of_ne hg _ _
        rw [this]
        rcases Nat.mod_two_eq_zero_or_one (g : ℕ) with h | h
        · rw [(alt_row n8).1 h]; norm_num
        · rw [(alt_row n8).2 h]
  rw [eL, eR, wR]
  constructor
  · show (0 : ℝ) ≤ _; linarith
  · linarith

/-- **Every admitted run with the state of `far_all` is over in time**, every even `n ≥ 8` and every `δ > 0`: colours `alt`, start `far0`, places `farP` and targets `farT` at `t`; whatever the scheduler does before or after `t`. -/
theorem all_end_state {δ : ℝ} (hδ : 0 < δ) {N J : ℕ} (hN : 24 + 2 * δ ≤ N * δ) (hJ : 29 ≤ J * δ) (r : SevenLooseRun.Run (by omega : 5 ≤ n) (alt_twice n8) δ (far0 n8) (far0_cells n8 hodd)) (t : ℕ)
    (hr : EAdmitted (axesAt δ) (SevenNotRich.team (by omega : 5 ≤ n) alt (alt_twice n8) (far0 n8) (far0_cells n8 hodd)).1 r) (xt : plc r 1 0 t = farP) (yt : tgt r 1 0 t = farT n8) (T : ℕ)
    (hE : r.EpochsBetween (outEpochs J N) t T) : ∃ u ≤ T, Over r 1 0 u := by
  have hn : 5 ≤ n := by omega
  have ev : n % 2 = 0 := Nat.even_iff.1 (Nat.not_odd_iff_even.1 hodd)
  have D : Duo r 1 0 (Equiv.refl _) (half n) (-half n) (endr n8) (endl n8) := by
    obtain ⟨D₀, e0⟩ := SevenLooseRun.even_run hodd (alt_two n8) hδ hr
    have e0 : plc r 1 0 0 = far0 n8 := e0
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := 0) (b' := -half n) (l' := endl n8) (by show Leads (plc r 1 0 0) _ _; rw [e0]; exact (SevenLastHomeLeast.leads2 n8 hodd (far0_cells n8 hodd)).1)
    have h1 := D₂.lead 0
    rw [e0] at h1
    rcases SevenLastHomeLeast.lead2 n8 hodd (far0_cells n8 hodd) h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl D₂.ne
    · exact D₂
  have hF := (SevenNotRich.framed_points hn (far0_cells n8 hodd)).isFrame
  have x0 : plc r 1 0 0 = far0 n8 := (SevenLooseRun.even_run hodd (alt_two n8) hδ hr).2
  have hH : Low r 1 0 (5 / 2) (endr n8) (endl n8) := ⟨by norm_num, fun g => by rw [x0]; exact (far0_low n8 hodd g).symm⟩
  have cd : ((palette (alt : Fin n → Fin 2)).card : ℝ) = 2 := by rw [alt_card n8]; norm_num
  have fr : Free (plc r 1 0 t) alt (half n) (-half n) (endr n8) (endl n8) (f₁ n8) := by
    obtain ⟨δ₀, h0, h⟩ := SevenLastHomeLeast.far_state n8 hodd
    obtain ⟨r₀, t₀, ⟨-, -, -, -, h, -⟩, x₀, -⟩ := h δ₀ h0 le_rfl
    rw [xt, ← x₀]; exact h
  have hc : Settle.Cells (plc r 1 0 t) (Equiv.refl _) := D.cells t
  have inn : ∀ {j : Fin n}, (j : ℕ) ≠ 0 ∧ (j : ℕ) + 1 ≠ n → Inner n (plc r 1 0 t j).1 := fun hj => (fol_iff hn hc).1 ((fol_alt hodd).2 hj)
  -- the followers `1` and `3`
  have small : ∀ j : Fin n, (j : ℕ) = 1 ∨ (j : ℕ) = 3 → Free (plc r 1 0 t) alt (half n) (-half n) (endr n8) (endl n8) j ∧ rowOf (alt : Fin n → Fin 2) 0 j = -(5 / 2) := fun j hj => by
    have oj : (j : ℕ) % 2 = 1 := by omega
    have fj : (j : ℕ) ≠ 0 ∧ (j : ℕ) + 1 ≠ n := by omega
    refine ⟨⟨inn fj, fun h => ?_, fun h => ?_⟩, (alt_row n8).2 oj⟩
    · have f5 : ((⟨n - 3, by omega⟩ : Fin n) : ℕ) ≠ 0 ∧ ((⟨n - 3, by omega⟩ : Fin n) : ℕ) + 1 ≠ n := by constructor <;> simp only <;> omega
      have h := h.2 (⟨n - 3, by omega⟩ : Fin n) (inn f5)
        ((SevenLastHomeLeast.alt_one (by show (n - 3) % 2 = 1; omega)).trans (SevenLastHomeLeast.alt_one (by show (n - 1) % 2 = 1; omega)).symm)
      have cl : ∀ f : Fin n, SevenRowGroups.colOf (Equiv.refl _) f - half n = ((f : ℕ) : ℝ) - ((n : ℝ) - 1) := fun f => by show ((f : ℕ) : ℝ) - half n - half n = _; unfold half; ring
      rw [at_col hn hc ((fol_alt hodd).2 fj), at_col hn hc ((fol_alt hodd).2 f5), cl, cl] at h
      have c1 : ((j : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : (j : ℕ) ≤ 3)
      have c2 : (8 : ℝ) ≤ n := by exact_mod_cast n8
      have c3 : (((⟨n - 3, by omega⟩ : Fin n) : ℕ) : ℝ) = (n : ℝ) - 3 := by show ((n - 3 : ℕ) : ℝ) = _; rw [Nat.cast_sub (by omega)]; norm_num
      rw [c3, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h
      linarith
    · have h1 : alt j = alt (endl n8) := h.1
      rw [SevenLastHomeLeast.alt_one oj, SevenLastHomeLeast.alt_zero (by show 0 % 2 = 0; rfl)] at h1
      exact absurd h1 (by decide)
  obtain ⟨a1, r1⟩ := small ⟨1, by omega⟩ (.inl rfl)
  obtain ⟨a3, r3⟩ := small ⟨3, by omega⟩ (.inr rfl)
  have n13 : (⟨1, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
  have n1f : (⟨1, by omega⟩ : Fin n) ≠ f₁ n8 := fun h => by have h : 1 = n - 2 := congrArg Fin.val h; omega
  have n3f : (⟨3, by omega⟩ : Fin n) ≠ f₁ n8 := fun h => by have h : 3 = n - 2 := congrArg Fin.val h; omega
  -- all followers are on their rows, with targets at or below them
  have F1 := (fol_alt hodd).1 (SevenLastHomeLeast.fol_f n8 hodd).1
  have below : ∀ j : Fin n, (j : ℕ) ≠ 0 ∧ (j : ℕ) + 1 ≠ n → gap alt (plc r 1 0 t) 0 j ≤ 0 ∧ gap alt (tgt r 1 0 t) 0 j ≤ 0 := fun j hj => by
    have h1 : (plc r 1 0 t j).2 = rowOf alt 0 j := by rw [xt]; exact congrArg Prod.snd (SevenLastHomeLeast.row2_f hj)
    have h2 : (tgt r 1 0 t j).2 = SevenLastHomeLeast.h₂ n8 j := by rw [yt]; exact congrArg Prod.snd (SevenLastHomeLeast.row2_f hj)
    have h3 : SevenLastHomeLeast.h₂ n8 j ≤ rowOf alt 0 j := by
      by_cases h : j = f₁ n8
      · subst h
        have h4 : rowOf alt 0 (f₁ n8) = -(3 / 2) := (SevenLastHomeLeast.heights n8 hodd).1
        rw [(SevenLastHomeLeast.heights n8 hodd).2.2.2.2, h4]; norm_num
      · exact (Function.update_of_ne h _ _).le
    unfold gap
    exact ⟨by linarith, by linarith⟩
  have xl : plc r 1 0 t (endl n8) = (-half n, 0) := by rw [xt]; exact SevenLastHomeLeast.row2_l n8
  have xr : plc r 1 0 t (endr n8) = (half n, 0) := by rw [xt]; exact SevenLastHomeLeast.row2_r n8
  have yl : tgt r 1 0 t (endl n8) = (-half n - 1 / 2, 0) := by rw [yt]; exact SevenLastHomeLeast.row2_l n8
  refine over_of_aside (W := ({⟨1, by omega⟩, ⟨3, by omega⟩, f₁ n8} : Finset (Fin n))) (X := 0) (H := 5 / 2) D hF hH ?_ ?_
    ⟨?_, fun i hi => ?_, fun i hi => ?_, ⟨(⟨1, by omega⟩ : Fin n), by simp, (⟨3, by omega⟩ : Fin n), by simp, n13, ?_, ?_⟩, .inl ?_, ?_, ?_, ?_⟩ hE
  · show (5 / 2 : ℝ) + 6 * ((palette (alt : Fin n → Fin 2)).card : ℝ) + 9 + 2 * (δ / 1) ≤ N * (δ / 1)
    rw [cd, div_one]; linarith
  · show (5 / 2 : ℝ) + 8 * ((palette (alt : Fin n → Fin 2)).card : ℝ) + 10 ≤ J * (δ / 1)
    rw [cd, div_one]; linarith
  · rw [Finset.card_eq_three.2 ⟨_, _, _, n13, n1f, n3f, rfl⟩]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [a1, a3, fr]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    refine below i ?_
    rcases hi with rfl | rfl | rfl
    · exact ⟨one_ne_zero, by simp only; omega⟩
    · exact ⟨three_ne_zero, by simp only; omega⟩
    · exact F1
  · rw [xl]; show rowOf alt 0 _ + 3 / 4 < 0
    rw [r1]; norm_num
  · rw [xl]; show rowOf alt 0 _ + 3 / 4 < 0
    rw [r3]; norm_num
  · rw [xr, offs_base D.b0]
  · rw [xl]
  · rw [yl, sub_eq_add_neg, (SevenLastHomeLeast.offs2 n8 _).1]; norm_num
  · rw [xl, yl]

/-- **The runs of `SevenLastHomeLeast.far_all` are over in time, and so is every admitted run with the same state**, every even `n ≥ 8`: case B, a free follower with its target `1` below its row at the first last step `t`.  The first part gives such
a run, the second is on every admitted run of the start `far0` with places `farP` and targets `farT` at some time `t`, as in `eight_ends`. -/
theorem all_end : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ N J : ℕ, 24 + 2 * δ ≤ N * δ → 29 ≤ J * δ →
    (∃ (r : SevenLooseRun.Run (by omega : 5 ≤ n) (alt_twice n8) δ (far0 n8) (far0_cells n8 hodd)) (t : ℕ),
      EAdmitted (axesAt δ) (SevenNotRich.team (by omega : 5 ≤ n) alt (alt_twice n8) (far0 n8) (far0_cells n8 hodd)).1 r ∧
      ((∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ (plc r 1 0 t (endr n8)).1 = half n ∧ (plc r 1 0 t (endl n8)).1 = -half n) ∧
      0 < offs (-half n) (tgt r 1 0 t (endl n8)).1 ∧ Free (plc r 1 0 t) alt (half n) (-half n) (endr n8) (endl n8) (f₁ n8) ∧ gap alt (tgt r 1 0 t) 0 (f₁ n8) = -1 ∧
      plc r 1 0 t = farP ∧ tgt r 1 0 t = farT n8) ∧
    ∀ (r : SevenLooseRun.Run (by omega : 5 ≤ n) (alt_twice n8) δ (far0 n8) (far0_cells n8 hodd)) (t : ℕ),
      EAdmitted (axesAt δ) (SevenNotRich.team (by omega : 5 ≤ n) alt (alt_twice n8) (far0 n8) (far0_cells n8 hodd)).1 r →
      plc r 1 0 t = farP → tgt r 1 0 t = farT n8 → ∀ T, r.EpochsBetween (outEpochs J N) t T → ∃ u ≤ T, Over r 1 0 u := by
  obtain ⟨δ₀, h0, h⟩ := SevenLastHomeLeast.far_state n8 hodd
  refine ⟨δ₀, h0, fun δ hδ hδ' N J hN hJ => ⟨?_, fun r t hr xt yt T hE => all_end_state n8 hodd hδ hN hJ r t hr xt yt T hE⟩⟩
  obtain ⟨r, t, ⟨⟨hr, -⟩, ⟨nl, hL, no, home, home', -⟩, out, -, fr, far, -⟩, xt, yt⟩ := h δ hδ hδ'
  exact ⟨r, t, hr, ⟨nl, hL, no, home, home'⟩, out, fr, far, xt, yt⟩

/-- **The runs of `far_all` are over at some time after `t`**, every even `n ≥ 8`. -/
theorem all_over : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ (r : SevenLooseRun.Run (by omega : 5 ≤ n) (alt_twice n8) δ (far0 n8) (far0_cells n8 hodd)) (t u : ℕ),
      EAdmitted (axesAt δ) (SevenNotRich.team (by omega : 5 ≤ n) alt (alt_twice n8) (far0 n8) (far0_cells n8 hodd)).1 r ∧
      ((∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ (plc r 1 0 t (endr n8)).1 = half n ∧ (plc r 1 0 t (endl n8)).1 = -half n) ∧
      0 < offs (-half n) (tgt r 1 0 t (endl n8)).1 ∧ Free (plc r 1 0 t) alt (half n) (-half n) (endr n8) (endl n8) (f₁ n8) ∧ gap alt (tgt r 1 0 t) 0 (f₁ n8) = -1 ∧
      t < u ∧ Over r 1 0 u := by
  obtain ⟨δ₀, h0, h⟩ := all_end n8 hodd
  refine ⟨δ₀, h0, fun δ hδ hδ' => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge ((24 + 2 * δ) / δ)
  obtain ⟨J, hJ⟩ := exists_nat_ge (29 / δ)
  obtain ⟨⟨r, t, hr, a, out, fr, far, xt, yt⟩, key⟩ := h δ hδ hδ' N J ((div_le_iff₀ hδ).1 hN) ((div_le_iff₀ hδ).1 hJ)
  obtain ⟨T, hE⟩ := epochs_exist hr.2.1 (outEpochs J N) t
  obtain ⟨u, -, hu⟩ := key r t hr xt yt T hE
  exact ⟨r, t, u, hr, a, out, fr, far, not_le.1 fun h => a.2.2.1 u h hu, hu⟩

end many

end SevenLastHomeFar

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
