module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInLure

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: the residual `Snare`

Hub task 7943, after 7926 (`SevenLastHomeInLure.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: case (1) of `Snare` is cut down by a condition on the other leader at `t`.  It says when a right call of the misreader **cannot come**; what follows a right call that does come is not treated.  Case (2) and `Perch` are as before.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns.  In case (1) a follower `i` of the half of `l'` (*the misreader*) is called at `t` for a colour that is not its own, under the level `X`; it is `3/4` or more above its own row for `X`.
`l'` is at the height `X` and its target is exactly the signal point of `i` under `X` (`Primed`).  `l` is the other leader.

## Results

1. **A leader that does not fit a service ends the start** (`snareOff_ends`), every even `n ≥ 8`, any number of colours, every scheduler.  `SnareOff`: `l` is under `X`, place and target, and its target is not strictly inside; or its place and its target are lower than `X - 1/3`.  Then from `Primed` the start is over in time.
   Nothing is asked of the followers beside `i`; so old targets under the rows, which stopped 7926, do no harm here.  An example is a leader `l` that rests on its own row for `X` at `t`.
2. **What is left is `CanFit`** (`snareOff_or_canFit`), a condition on the state at `t`: the target of `l` is strictly inside and `l` is at `X - 1/3` or higher; or its target is not inside, and its place or its target is at `X` or higher.
3. **The residual** (`over_or_noose`, `over_or_inSnare`, `over_or_homeSnare`): `Noose` in place of `Snare`, with `CanFit` added to case (1).  `Noose.snare` and `HomeSnare.lure` give the containment in the old ones.
4. **What is taken out is not over at `t`** (`snareOff_not_over`).

## Why

* **A right call needs both leaders.**  A robot beside `i` sees a level only in a service under exactly `X`, with `l'` at the signal point of `i` (`SevenLastHomeInLure.one_level`).  In a service under `X` the leader `l` is at `(b, X)` or on a ray from there to a signal point: at `X - 1/3` or higher, and strictly inside unless it is at `(b, X)`.
  A leader that is off the service is not there (`SnareOff.no_reach`), so nobody but `i` sees a level (`blank_snareOff`).
* **`i` is not called either** (`look_mute`).  It does not know its colour, so it could see a final phase too, in which `l` may be on its row.  But `l'` is strictly inside, and in a final phase this needs all followers on their rows; and then the point of `l'` is the signal point for the row on which `i` believes to be already, so `i` stays.
* **`l` stays off the service** (`Muted.next`): it never has a good view, so it does not rise and does not go inside.
* The end is that of `SevenLastHomeInStray.alone_ends`: only `i` can see a level, and `l'` stays on one height or leaves its base outwards.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot), `hN` and `hJ` (lower bounds for `N` and `J`); *Frame* is `hF : IsFrame`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`; *Dark* is `lostEpochs J N` epochs from `t` to `T`; *Long* is `crestEpochs` of them.
*In time* is `ht : t ≤ T`.  *Team* is `tm` (the team on its columns), `ho` its even size.  *Misread* is `hc` (`i` looks at `t`), `V : Views` of `i` at the level `X` for a colour `a`, `hi` (`i` in the half of `l'`), `high` (`i` is `3/4` or more above its row for `X`), `Q : Primed` for `l'` and `i`.
*Colours* is `hc`, `cf` (the colours that the robot that looks can think of).  *Two rows* is `hβ`, `mp`, `mq`, `pi`, `qi`, `pq`, `ep`, `eq` (two followers of the half of `β`, not `i`, exactly on their rows for `Y`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`snareOff_ends`** | Open, Eight, Bounds, Rooted, Exit, Dark, Home, Misread, `A : SnareOff` for `l` and `X` at `t` | PROVED: contradiction, so the start is over by `T` |
| `snareOff_or_canFit` | Open, Eight, `hH`, `hN`, Rooted, Exit, `home` | PROVED: `SnareOff` or `CanFit` for `l` |
| **`over_or_noose`** | Duo, Eight, Frame, Bounds, Rooted, Exit, Dark, Home, `h : Snare` | PROVED: over in time, or `Noose` |
| **`over_or_inSnare`** | Duo, Eight, Frame, Bounds, Rooted, Long, Home, `h : InLure` | PROVED: over in time, or `InSnare` |
| **`over_or_homeSnare`** | Duo, Eight, Frame, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeSnare` for one of the two leaders |
| `Noose.snare`; `HomeSnare.lure` | `h : Noose`; `h : HomeSnare` | PROVED: `Snare`; `HomeLure` |
| **`snareOff_not_over`** | Duo, Home, `top` (`l'` at `X`), `inw` (its target strictly inside), `hi` (`i` a follower), `high` (`i` is `3/4` or more above its row for `X`), `A : SnareOff` for `l` | PROVED: not over at `t` |
| `snare_way` | Team, `hβ`, `hf`, `hown` (a follower of the half of `β`), `home`, `hx` (the leader `p` on its base column, on the way to a signal point) | PROVED: it is at the level |
| `Muted.ends` | `S : Muted` at `t`, Open, Eight, Bounds, `rim` (if `l` is `2/5` or more outside, so is its target), Dark | PROVED: contradiction |
| `Muted.next` | `S : Muted`, Open, Eight, In time, `A : Alone` (only `i` sees a level) | PROVED: `Muted`, or `l'` has left its base outwards, after one event |
| `Muted.look` | `S : Muted`, Open, Eight, In time, `A : Alone`, `tm`, `off` (a leader off its base column), `hl` (`i` looks) | PROVED: `i` keeps its height |
| `Muted.other`; `Muted.sunk` | `S : Muted`, Duo; for `other` also `hp` (`p` in the half of `l`) | PROVED: `i ≠ p`; a follower far under `l'` |
| **`look_mute`** | Team, `hl` (the leader `l` of the base `b`), `hi` (`i` in its half), `k1`, `k2`, `pt` (`l` at the signal point of `i` for the rank `κ` under `Y`), Two rows, `hq'`, `A` (the leader of `β` is off the service), Colours, `hS` (`i` sees a level) | PROVED: `i` is on the row of rank `κ`, one view |
| `snare_level` | Team, `hl`, `high` (a leader at `Y - 1/3` or higher), Colours, Two rows, `hS` (a service) | PROVED: it is under `Y`, one view |
| `blank_snareOff` | Team, and the hypotheses `hl`, `high`, `ceil`, `hi`, `S`, `raise`, `io`, `hp`, `hq`, `pq`, `lp`, `lq`, `ZW` of `SevenLastHomeInLure.one_level`; `hq'`, `A` (the leader of `β` is off the service) | PROVED: `Blank` for `o`, one view |
| `SnareOff.no_reach` | `A : SnareOff`, Team, `hq`, `hc` (colours of the team), `e1` (the level is `Y`), `R : Reach` | PROVED: contradiction, one view |
| `SnareOff.no_point`; `SnareOff.mix` | `A : SnareOff`, `h1`, `h2` (inside, and at `Y - 1/3` or higher); `A`, `hb` (`β ≠ 0`), `g0`, `g1` (a part of the way) | PROVED: contradiction; `SnareOff` |
| `SnareOff`, `Muted`, `CanFit`, `Noose`, `InSnare`, `HomeSnare` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **What follows `InSnare`**, and which of its cases occur at a first last step.  In full they are, all with `n = 8` and the fields of `InLure`:
  * *case (1), `Ready` and `CanFit`*: a misread colour, `Crest`, the misreader is `j` itself, `3/4` or more above its own row, `l'` at the height `X` with its target exactly at the signal point of `j` under `X`; the other followers of the half of `l'` are exactly on their rows for `X`, those of the half of `l` are not under them, and two of these are exactly on them;
    a follower above its row has its target on the row or lower, or the target of `l` is strictly inside; **and** `l` is at `X - 1/3` or higher with its target strictly inside, or its target is not inside and its place or target is at `X` or higher.  It is not shown here that `l` is not above `X`;
  * *case (2), `Ready` for `l`*: a misread colour, `Crest`, the misreader `i` in the half of `l`, `3/4` or more above its own row, both leaders at the height `X`, the target of `l` exactly at the signal point of `i` under `X`, that of `l'` strictly inside; the followers of the half of `l'` other than `j` are exactly on their rows for `X`, `j` is above its row, and no follower of the half of `l` beside `i` is under its row,
    nor above it with its target above it too; and `j` is `Shallow` for `X`, or the run passes through `Fallen` for `X` within one epoch.  **The last is still a condition on a later state.**  Nothing new here: both leaders are at `X` with their targets inside, so neither is off the service;
  * *no misread colour, `Perch`* with at least three colours and `PerchLeft`.  Nothing new here.
  None of them is shown to end, nor to be impossible, and no run with one of them is given.  Nor is a run given with one of the states of `Snare` that are taken out here.
* **After a right call of the misreader** nothing is proved.  By hand only: if `l` rests at `(b, X)`, all followers beside `j` rest on their rows and `j` does not rise, the start is over when `l'` comes to the signal point.  Open points are a leader `l` that has looked before and now aims outwards from `(b, X)`, and a follower that is exactly on its row at `t` with an old target under it.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeSnare` as it is, for every even `n ≥ 8`.
* **A leader off its base column at `t`**; case C; **`n = 6`**; odd teams; case A2.1.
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

namespace SevenLastHomeInSnare

/-! ## 1. A leader that does not fit a service -/

section view

open SevenReturns (offs_mix offs_end)
open SevenRowGroups (ne_zero offs_base sig_point)
open SevenLastBadInside (Shown)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (lead_le)
open SevenLastHomeInStray (Blank)
open SevenLastHomeInLure (Within3 one_level)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l o p q q' : Fin n} {b β h W Y Z Ξ γ : ℝ} {z z' : ℝ × ℝ} {κ : ℕ}

/-- **Place `z` and target `z'` of the leader of the base `β` do not fit a service under `Y`**: neither is inside and both are under `Y`; or both are lower than `Y - 1/3`. -/
def SnareOff (β Y : ℝ) (z z' : ℝ × ℝ) : Prop := (0 ≤ offs β z.1 ∧ 0 ≤ offs β z'.1 ∧ z.2 < Y ∧ z'.2 < Y) ∨ (z.2 < Y - 1 / 3 ∧ z'.2 < Y - 1 / 3)

/-- Such a leader is at no signal point under `Y`. -/
theorem SnareOff.no_point (A : SnareOff β Y z z') (h1 : offs β z.1 < 0) (h2 : Y - 1 / 3 ≤ z.2) : False := by
  rcases A with ⟨a, -⟩ | ⟨a, -⟩ <;> linarith

/-- It fits no service under `Y`. -/
theorem SnareOff.no_reach (A : SnareOff β Y (x q) z') (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (hc : ∀ j, c j ∈ palette col) (e1 : Ξ + h = Y)
    (R : Reach n (palette col) (Shown x c h) β Ξ ((x q).1, (x q).2 - h)) : False := by
  rcases R with R | ⟨q', hq', hf, hown, ⟨s, s0, s1, h1, h2⟩, -⟩
  · have h1 : (x q).2 - h = Ξ := congrArg Prod.snd R
    rcases A with ⟨-, -, a, -⟩ | ⟨a, -⟩ <;> linarith
  · obtain ⟨j, rfl⟩ := Shown.ex hq'
    have b0 := ne_zero tm.n5 ho hq.1
    obtain ⟨g1, g2, g3, -⟩ := sig_point (Ξ := Ξ) tm.n5 ho hq.1 (tm.onCol hf) hown hf (rk_pos (hc j)) (rk_le (palette col) (c j))
    have h1 : (x q).1 - β = s * ((sig n (palette col).card β Ξ (x j).1 (rk (palette col) (c j))).1 - β) := h1
    have h2 : (x q).2 - h - Ξ = s * ((sig n (palette col).card β Ξ (x j).1 (rk (palette col) (c j))).2 - Ξ) := h2
    have g1 : offs β (sig n (palette col).card β Ξ (x j).1 (rk (palette col) (c j))).1 < 0 := g1
    have g2 : (sig n (palette col).card β Ξ (x j).1 (rk (palette col) (c j))).2 < Ξ := g2
    have g3 : Ξ - 1 / 3 ≤ (sig n (palette col).card β Ξ (x j).1 (rk (palette col) (c j))).2 := g3
    have o : offs β (x q).1 = s * offs β (sig n (palette col).card β Ξ (x j).1 (rk (palette col) (c j))).1 := by
      rw [offs_end b0, offs_end b0, h1]; ring
    rcases A with ⟨a1, -, a2, -⟩ | ⟨a, -⟩
    · rcases s0.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul] at h2; linarith
      · have := mul_neg_of_pos_of_neg h0 g1
        linarith
    · nlinarith [mul_le_mul_of_nonneg_left g3 s0]

theorem SnareOff.mix (hb : β ≠ 0) (A : SnareOff β Y z z') (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : SnareOff β Y (partWay z z' γ) z' := by
  have g2 := sub_nonneg.2 g1
  have low : ∀ {y}, z.2 < y → z'.2 < y → (partWay z z' γ).2 < y := fun {y} h1 h2 => by
    rw [SevenOver.part_snd]
    rcases g0.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_le_mul_of_nonneg_left h1.le g2, mul_lt_mul_of_pos_left h2 h]
  rcases A with ⟨a1, a2, a3, a4⟩ | ⟨a3, a4⟩
  · refine .inl ⟨?_, a2, low a3 a4, a4⟩
    rw [SevenOver.part_fst, offs_mix hb]
    nlinarith [mul_nonneg g0 a2, mul_nonneg g2 a1]
  · exact .inr ⟨low a3 a4, a4⟩

/-- **Then a robot beside the misreader sees no level.**  The hypotheses are those of `SevenLastHomeInLure.one_level`; the leader `q'` of the base `β` is off the service. -/
theorem blank_snareOff (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (high : Y - 1 / 3 ≤ (x l).2) (ceil : (x i).2 ≤ Y - 1) (hi : Mem x b i) (S : Within3 b W (x l))
    (raise : rowOf col Z i + 3 / 4 ≤ (x i).2) (io : i ≠ o) (hp : Foll n (x p).1) (hq : Foll n (x q).1) (pq : p ≠ q) (lp : (x p).2 ≤ rowOf col Z p) (lq : (x q).2 ≤ rowOf col Z q)
    (ZW : Z ≤ W) (hq' : Leads x β q') (A : SnareOff β W (x q') z') : Blank x col o := fun c h Ξ hc cf hS => by
  obtain ⟨hS, e1, -⟩ := one_level tm ho hl high ceil hi S raise io hp hq pq lp lq ZW hc cf hS
  exact A.no_reach tm ho hq' hc e1 (hS.2.2 β hq'.1 _ (Shown.mem q') hq'.2)

/-- **The level of a view while two followers of one half are exactly on their rows for `Y`** and a leader is at `Y - 1/3` or higher: a service that the robot `i` sees is under `Y`. -/
theorem snare_level (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (high : Y - 1 / 3 ≤ (x l).2) (hc : ∀ j, c j ∈ palette col) (cf : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f)
    (hβ : Base n β) (mp : Mem x β p) (mq : Mem x β q) (pi : p ≠ i) (qi : q ≠ i) (pq : p ≠ q) (ep : (x p).2 = rowOf col Y p) (eq : (x q).2 = rowOf col Y q)
    (hS : InService n (palette col) (Shown x c h) Ξ) : Ξ + h = Y := by
  have h1 := lead_le tm ho hl hc (.inl hS)
  have key : ∀ g, Mem x β g → g ≠ i → (x g).2 = rowOf col Y g → Ξ + h = Y ∨ ∃ j, Leads x β j ∧ ((x j).1, (x j).2 - h) = signalFor col x β Ξ g := fun g mg gi eg => by
    have k0 : (1 : ℝ) ≤ rk (palette col) (col g) := by exact_mod_cast rk_pos (mem_palette col g)
    have cg := cf g gi mg.1.foll
    unfold rowOf row at eg
    rcases hS.2.1 _ (Shown.mem g) mg.1.foll with (h3 | h3) | ⟨β₀, hβ₀, hown, -, l₀, hl₀, hw, hpt⟩
    · have h3 : (x g).2 - h = Ξ := h3
      linarith
    · have h3 : (x g).2 - h = Ξ - ((rk (palette col) (c g) : ℝ) + 1 / 2) := h3
      rw [cg] at h3
      exact .inl (by linarith)
    · obtain ⟨j, rfl⟩ := Shown.ex hl₀
      obtain rfl : β₀ = β := own_unique hβ₀ hβ (tm.onCol mg.1.foll) hown mg.2
      have hpt : ((x j).1, (x j).2 - h) = sig n (palette col).card β₀ Ξ (x g).1 (rk (palette col) (c g)) := hpt
      rw [cg] at hpt
      exact .inr ⟨j, ⟨hβ₀, hw⟩, hpt⟩
  rcases key p mp pi ep with h2 | ⟨j, hj, h2⟩
  · exact h2
  rcases key q mq qi eq with h3 | ⟨j', hj', h3⟩
  · exact h3
  obtain rfl := tm.lead_one hj hj'
  refine absurd (tm.signal_inj hβ mp.1.foll mp.2 mq.1.foll mq.2 zero_le_one le_rfl (Ξ := Ξ) ?_).2 pq
  rw [← h3, h2]; unfold onWay; ext <;> simp

/-- **The misreader is not called while the other leader is off the service.**  The leader `l` is at the signal point of `i` for some rank `κ` under `Y`, two followers of the other half are exactly on their rows for `Y`, and the leader `q'` is off the service.  If `i` sees a level then it stands on the row of rank `κ` already. -/
theorem look_mute (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (hi : Mem x b i) (k1 : 1 ≤ κ) (k2 : κ ≤ (palette col).card) (pt : x l = sig n (palette col).card b Y (x i).1 κ)
    (hβ : Base n β) (mp : Mem x β p) (mq : Mem x β q) (pi : p ≠ i) (qi : q ≠ i) (pq : p ≠ q) (ep : (x p).2 = rowOf col Y p) (eq : (x q).2 = rowOf col Y q)
    (hq' : Leads x β q') (A : SnareOff β Y (x q') z') (hc : ∀ j, c j ∈ palette col) (cf : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f)
    (hS : InService n (palette col) (Shown x c h) Ξ ∨ InFinal n (palette col) (Shown x c h) Ξ) : (x i).2 = row Y κ := by
  have b0 := ne_zero tm.n5 ho hl.1
  obtain ⟨s1, s2, s3, s4⟩ := sig_point (Ξ := Y) tm.n5 ho hl.1 (tm.onCol hi.1.foll) hi.2 hi.1.foll k1 k2
  rw [← pt] at s1 s2 s3 s4
  have hne : (x l).1 ≠ b := fun h => by rw [h, offs_base b0] at s1; exact lt_irrefl _ s1
  rcases hS with hS | hS
  · exact (A.no_reach tm ho hq' hc (snare_level tm ho hl s3 hc cf hβ mp mq pi qi pq ep eq hS) (hS.2.2 β hq'.1 _ (Shown.mem q') hq'.2)).elim
  rcases hS.2 b hl.1 _ (Shown.mem l) hl.2 with ⟨-, h1, -⟩ | h1 | ⟨h1, -⟩ | ⟨hR, h1 | ⟨-, h1, -⟩⟩
  · exact absurd h1 hne
  · exact absurd (congrArg Prod.fst h1) hne
  · exact absurd h1 hne
  swap
  · exact absurd h1 hne
  have e1 : Ξ + h = Y := by
    have h2 : (x p).2 - h = Ξ - ((rk (palette col) (c p) : ℝ) + 1 / 2) := hR _ (Shown.mem p) mp.1.foll
    rw [cf p pi mp.1.foll] at h2
    unfold rowOf row at ep
    linarith
  rcases h1 with h1 | ⟨r', hr', hf, hown, ⟨s, s0, s1', h1, h2⟩, -⟩
  · exact absurd (congrArg Prod.fst h1) hne
  obtain ⟨j, rfl⟩ := Shown.ex hr'
  obtain ⟨g1, g2, -, g4⟩ := sig_point (Ξ := Ξ) tm.n5 ho hl.1 (tm.onCol hf) hown hf (rk_pos (hc j)) (rk_le (palette col) (c j))
  have h1 : (x l).1 - b = s * ((sig n (palette col).card b Ξ (x j).1 (rk (palette col) (c j))).1 - b) := h1
  have h2 : (x l).2 - h - Ξ = s * ((sig n (palette col).card b Ξ (x j).1 (rk (palette col) (c j))).2 - Ξ) := h2
  have g4 : offs b (sig n (palette col).card b Ξ (x j).1 (rk (palette col) (c j))).1 ^ 2 + (Ξ - (sig n (palette col).card b Ξ (x j).1 (rk (palette col) (c j))).2) ^ 2 = 1 / 9 := g4
  have o : offs b (x l).1 = s * offs b (sig n (palette col).card b Ξ (x j).1 (rk (palette col) (c j))).1 := by
    rw [offs_end b0, offs_end b0, h1]; ring
  have o2 : Y - (x l).2 = s * (Ξ - (sig n (palette col).card b Ξ (x j).1 (rk (palette col) (c j))).2) := by linarith
  have hs : s = 1 := by
    rw [o, o2, mul_pow, mul_pow, ← mul_add, g4] at s4
    have : s ^ 2 = 1 := by linarith
    nlinarith
  subst hs
  have e2 : ((x l).1, (x l).2 - h) = sig n (palette col).card b Ξ (x j).1 (rk (palette col) (c j)) := Prod.ext (by simp only; linarith) (by simp only; linarith)
  have e3 : ((x l).1, (x l).2 - h) = sig n (palette col).card b Ξ (x i).1 κ := by
    rw [pt]; unfold sig; ext <;> simp only
    rw [← e1]; ring
  obtain ⟨-, -, e4⟩ := signals_decode (K := palette col) (Q := ∅) (Q' := ∅) (T := ((x i).1, 0)) (T' := ((x j).1, 0)) hl.1 (tm.onCol hi.1.foll) (tm.onCol hf)
    ⟨e3, k1, k2, hi.2, hi.1.foll, by simp⟩ ⟨e2, rk_pos (hc j), rk_le _ _, hown, hf, by simp⟩
  have ji : j = i := by
    by_contra ji
    refine ji (tm.way_decode (Ξ := Ξ) hl.1 hf hown hi.1.foll hi.2 zero_le_one le_rfl k1 k2 ?_).2.1
    rw [← e3, e2, cf j ji hf]; unfold onWay signalFor; ext <;> simp
  subst ji
  have h5 : (x j).2 - h = Ξ - ((rk (palette col) (c j) : ℝ) + 1 / 2) := hR _ (Shown.mem j) hf
  unfold row
  rw [e4]; linarith

end view

/-! ## 2. The state, and its end -/

section event

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (Up row_deep)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInStray (Alone Below le_next ge_next mem_next look_high alone_ends)
open SevenLastHomeInDrift (LeftBase SunkMate)
open SevenLastHomeInLure (Within3)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Y : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i p : Fin w.1.n} {t T N J : ℕ}

/-- **The state**: `SevenLastHomeInLure.Barred` without its follower `k`; instead the other leader `l` does not fit a service under `Y`. -/
structure Muted (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Y : ℝ) (l l' i : Fin w.1.n) (t : ℕ) : Prop where
  mem : Mem (plc r α c t) b' i
  up : Up r α c b' Y l' t
  near : Within3 b' Y (plc r α c t l') ∧ Within3 b' Y (tgt r α c t l')
  ceil : (plc r α c t i).2 ≤ Y - 1 ∧ (tgt r α c t i).2 ≤ Y - 1
  sink : ∀ j, i ≠ j → Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2
  lev : ∃ Z ≤ Y, (rowOf w.1.col Z i + 3 / 4 ≤ (plc r α c t i).2 ∧ rowOf w.1.col Z i + 3 / 4 ≤ (tgt r α c t i).2) ∧
    ∃ p q, p ≠ q ∧ (Mem (plc r α c t) b p ∧ Mem (plc r α c t) b q) ∧ (plc r α c t p).2 ≤ rowOf w.1.col Z p ∧ (plc r α c t q).2 ≤ rowOf w.1.col Z q
  snareOff : SnareOff b Y (plc r α c t l) (tgt r α c t l)

theorem Muted.other (S : Muted r α c b b' Y l l' i t) (D : Duo r α c e b b' l l') (hp : Mem (plc r α c t) b p) : i ≠ p := fun h => by
  subst h
  exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 ⟨e i, (e i).isLt, Settle.inner_at D.n5 (D.cells t) hp.1⟩ hp.2 S.mem.2)

theorem Muted.sunk (S : Muted r α c b b' Y l l' i t) (D : Duo r α c e b b' l l') : SunkMate r α c Y i t := by
  obtain ⟨Z, ZY, -, p, -, -, ⟨mp, -⟩, lp, -⟩ := S.lev
  have h1 := row_deep (w := w) Z p
  exact ⟨p, S.other D mp, mp.1, by linarith, by linarith [S.sink p (S.other D mp) mp.1]⟩

/-- **A look of the misreader while a leader is off its base column**: it does not change its height. -/
theorem Muted.look (S : Muted r α c b b' Y l l' i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (A : Alone r α c i t) (tm : Team (plc r α c t) w.1.col e)
    (off : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) (hl : r.Looks t i) : (tgt r α c (t + 1) i).2 = (plc r α c t i).2 := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  by_contra hz
  have hz' : tgt r α c (t + 1) i ≠ plc r α c t i := fun h => hz (congrArg Prod.snd h)
  obtain ⟨β, o, Ξ, κ, R, z1, z2⟩ := SevenLateSignals.gate_both tm (by omega) D.even (O.no_wait ht) A.no_home S.mem.1.foll hT hz' off
  obtain rfl : β = b' := own_unique R.lead.1 (D.lead' t).1 (tm.onCol S.mem.1.foll) R.own S.mem.2
  obtain rfl := tm.lead_one R.lead (D.lead' t)
  obtain ⟨Z, ZY, -, p, q, pq, ⟨mp, mq⟩, lp, lq⟩ := S.lev
  have k0 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col p) := Nat.cast_nonneg _
  have h1 : Ξ ≤ Y := by
    unfold rowOf row at lp
    rcases R.other p mp.1.foll (S.other D mp).symm with (h | h) | ⟨h, -⟩
    · linarith
    · unfold rowOf row at h; linarith
    · unfold rowOf row at h; linarith
  obtain ⟨s1, s2, -, s4⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even R.lead.1 (tm.onCol S.mem.1.foll) R.own S.mem.1.foll R.k1 R.k2
  rw [← R.point] at s1 s2 s4
  obtain rfl := S.near.1.level s1 s2 s4 h1
  -- the two followers of the other half are exactly on their rows
  have exact_row : ∀ g, Mem (plc r α c t) b g → (plc r α c t g).2 ≤ rowOf w.1.col Z g → (plc r α c t g).2 = rowOf w.1.col Ξ g := fun g mg lg => by
    rcases R.other g mg.1.foll (S.other D mg).symm with (h | h) | ⟨-, -, β₂, p₂, a1, a2, -, a4⟩
    · have := row_deep (w := w) Z g
      linarith
    · exact h
    · obtain rfl : β₂ = b := own_unique a1.1 (D.lead t).1 (tm.onCol mg.1.foll) a2 mg.2
      obtain rfl := tm.lead_one a1 (D.lead t)
      obtain ⟨g1, -, g3, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even a1.1 (tm.onCol mg.1.foll) mg.2 mg.1.foll (rk_pos (mem_palette w.1.col g)) (rk_le (palette w.1.col) (w.1.col g))
      refine (S.snareOff.no_point ?_ ?_).elim
      · rw [a4]; exact g1
      · rw [a4]; exact g3
  obtain ⟨c', hc, cf, Ξ₀, hS⟩ := (SevenLastBadInside.gate tm (O.no_wait ht) A.no_home S.mem.1.foll hT).resolve_left hz'
  have h2 := look_mute tm D.even R.lead S.mem R.k1 R.k2 R.point (D.lead t).1 mp mq (S.other D mp).symm (S.other D mq).symm pq (exact_row p mp lp) (exact_row q mq lq) (D.lead t) S.snareOff hc cf hS
  exact hz (le_antisymm z2 (h2.le.trans z1))

/-- **One event**, while only `i` sees a level: the state goes on, or `l'` leaves its base outwards. -/
theorem Muted.next (S : Muted r α c b b' Y l l' i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (A : Alone r α c i t) : Muted r α c b b' Y l l' i (t + 1) ∨ LeftBase r α c b' l' (t + 1) := by
  have D := O.duo
  have il : i ≠ l := fun h => S.mem.1 b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
  have il' : i ≠ l' := fun h => S.mem.1 b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  have B := (S.sunk D).below
  rcases A.up O ht il' S.up B with U | ⟨h, -, -⟩
  swap
  · exact .inr h
  left
  have near : Within3 b' Y (plc r α c (t + 1) l') ∧ Within3 b' Y (tgt r α c (t + 1) l') := by
    obtain ⟨h1, h2⟩ := S.near
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · exact ⟨by rw [e1]; exact h1.mix D.b0' h2 g0 g1, by rw [e2]; exact h2⟩
    · exact ⟨by rw [e1]; exact h1, h1.out (D.bad_mono hl ⟨A.no_home, A.not_snd l' il'⟩).1 (A.level O ht il' S.up B hl)⟩
  have snareOff : SnareOff b Y (plc r α c (t + 1) l) (tgt r α c (t + 1) l) := by
    rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact S.snareOff.mix D.b0 g0 g1
    · obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨A.no_home, A.not_snd l il⟩
      rw [e1]
      rcases S.snareOff with ⟨a1, -, a3, -⟩ | ⟨a3, -⟩
      · exact .inl ⟨a1, (le_min (by norm_num) a1).trans m1, a3, m2.trans_lt a3⟩
      · exact .inr ⟨a3, m2.trans_lt a3⟩
  have sink : ∀ k, i ≠ k → Inner w.1.n (plc r α c (t + 1) k).1 → (tgt r α c (t + 1) k).2 ≤ (plc r α c (t + 1) k).2 := fun k ik hk => by
    have hk := D.inner t hk
    rw [A.stay k ik hk]
    exact ge_next D (S.sink k ik hk) le_rfl
  have fall : ∀ {k y}, i ≠ k → Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ y → (plc r α c (t + 1) k).2 ≤ y := fun ik hk h => le_next D h ((S.sink _ ik hk).trans h)
  obtain ⟨Z, ZY, ⟨r1, r2⟩, p, q, pq, ⟨mp, mq⟩, lp, lq⟩ := S.lev
  have same : (tgt r α c (t + 1) i).2 = (tgt r α c t i).2 ∨ (tgt r α c (t + 1) i).2 = (plc r α c t i).2 → Muted r α c b b' Y l l' i (t + 1) := fun h =>
    ⟨mem_next D S.mem, U, near, ⟨le_next D S.ceil.1 S.ceil.2, by rcases h with h | h <;> rw [h]; exacts [S.ceil.2, S.ceil.1]⟩, sink,
      ⟨Z, ZY, ⟨ge_next D r1 r2, by rcases h with h | h <;> rw [h]; exacts [r2, r1]⟩, p, q, pq, ⟨mem_next D mp, mem_next D mq⟩, fall (S.other D mp) mp.1 lp, fall (S.other D mq) mq.1 lq⟩, snareOff⟩
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨hl, -, e1, hT⟩
  · exact same (.inl (congrArg Prod.snd e2))
  rcases SevenLastHomeInDrift.look_kinds O n8 ht A.no_home S.mem.1 hl with h | ⟨tm, h⟩
  · exact same (.inr (congrArg Prod.snd h))
  by_cases home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
  swap
  · push Not at home
    exact same (.inr (S.look O n8 ht A tm home hl))
  rcases look_high tm D.even n8 home hT (D.lead' t).1 (D.lead t).1 D.ne.symm S.mem mp mq pq lp lq r1 with h | ⟨Ξ, h1, ⟨h2, h3⟩, h4, p', q', pq', ⟨mp', mq'⟩, lp', lq'⟩
  · exact same (.inr (congrArg Prod.snd h))
  refine ⟨mem_next D S.mem, U, near, ⟨le_next D S.ceil.1 S.ceil.2, ?_⟩, sink, ⟨Ξ, h1.trans ZY, ⟨by rw [e1]; exact h2, h3⟩, p', q', pq', ⟨mem_next D mp', mem_next D mq'⟩, fall (S.other D mp') mp'.1 lp', fall (S.other D mq') mq'.1 lq'⟩, snareOff⟩
  rcases h4 with h4 | h4
  · exact h4.trans S.ceil.1
  · linarith

/-- **The start ends from this state.** -/
theorem Muted.ends (S : Muted r α c b b' Y l l' i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (rim : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1) (hE : r.EpochsBetween (lostEpochs J N) t T) : False := by
  have D := O.duo
  have il' : i ≠ l' := fun h => S.mem.1 b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  obtain ⟨k, ik, hk, -, -⟩ := S.sunk D
  refine alone_ends (V := Y) O hH hN hJ (fun τ => SunkMate r α c Y i τ ∧ (Muted r α c b b' Y l l' i τ ∨ LeftBase r α c b' l' τ)) S.mem.1 hk ik (fun τ _ G => G.1.below) (fun τ _ G U tm o io => ?_) (fun τ h G A => ⟨G.1.next D A, ?_⟩)
    ⟨S.sunk D, .inl S⟩ S.up rim hE
  · rcases G.2 with S | G
    · obtain ⟨Z, ZY, ⟨h, -⟩, p, q, pq, ⟨mp, mq⟩, lp, lq⟩ := S.lev
      exact blank_snareOff tm D.even (D.lead' τ) U.high.1 S.ceil.1 S.mem S.near.1 h io mp.1.foll mq.1.foll pq lp lq ZY (D.lead τ) S.snareOff
    · exact absurd U.inn (not_le.2 G.1)
  · rcases G.2 with S | G
    · exact S.next O n8 h A
    · exact .inr (G.next D il' A)

end event

/-! ## 3. The first last step -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest Crest)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInPerchThree (Shallow Fallen PerchLeft)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInDrift (Primed)
open SevenLastHomeInLure (two_low Snare InLure HomeLure over_or_homeLure)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {a : Fin w.1.m} {s t T N J : ℕ} {H X : ℝ}

/-- **From `Primed` the start ends in time, if the other leader `l` does not fit a service under `X`**: a right call of the misreader never comes.  Every even `n ≥ 8`; nothing is asked of the followers beside `i`, nor of their old targets. -/
theorem snareOff_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE₂ : r.EpochsBetween (lostEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (hc : r.Looks t i) (V : Views w.1.col (plc r α c t) i a X) (hi : i ∈ halfOf (plc r α c t) b')
    (high : 3 / 4 ≤ gap w.1.col (plc r α c t) X i) (Q : Primed r α c b' l' i X t) (A : SnareOff b X (plc r α c t l) (tgt r α c t l)) : False := by
  have D := O.duo
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D o.le o'.le
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))
  obtain ⟨p, q, pq, hpq, lp, lq⟩ := two_low tm D n8 V hi
  have rest : tgt r α c t i = plc r α c t i := (D.look hc).1
  have own := (abs_le.1 V.own.1).2
  have a1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  unfold row at own
  unfold gap at high
  obtain ⟨top, aim, -⟩ := Q
  obtain ⟨c1, c2, c3, c4⟩ := SevenRowGroups.sig_point (Ξ := X) D.n5 D.even (D.lead' t).1 (tm.onCol (mem_half.1 hi).1) (mem_half.1 hi).2 (mem_half.1 hi).1 (rk_pos (mem_palette w.1.col i)) (rk_le (palette w.1.col) (w.1.col i))
  change offs b' (signalFor w.1.col (plc r α c t) b' X i).1 < 0 at c1
  change (signalFor w.1.col (plc r α c t) b' X i).2 < X at c2
  change X - 1 / 3 ≤ (signalFor w.1.col (plc r α c t) b' X i).2 at c3
  change offs b' (signalFor w.1.col (plc r α c t) b' X i).1 ^ 2 + (X - (signalFor w.1.col (plc r α c t) b' X i).2) ^ 2 = 1 / 9 at c4
  rw [← aim] at c1 c2 c3 c4
  have S : Muted r α c b b' X l l' i t :=
    ⟨⟨inner_of tm (mem_half.1 hi).1, (mem_half.1 hi).2⟩, ⟨⟨by linarith, c3⟩, o'.le, .inl c1.le⟩,
      ⟨⟨0, 0, le_rfl, le_rfl, by rw [o', neg_zero], by linarith, by norm_num⟩, ⟨_, _, by linarith, by linarith, le_rfl, le_rfl, by rw [neg_sq]; exact c4.le⟩⟩,
      ⟨by linarith, by rw [rest]; linarith⟩, fun j _ hj => sink j hj, ⟨X, le_rfl, ⟨by linarith, by rw [rest]; linarith⟩, p, q, pq, hpq, lp, lq⟩, A⟩
  exact S.ends O n8 hH hN hJ (fun h => by linarith) hE₂

/-- **The leader `p` of the base `β` can still come into a service under `X`**: its target is strictly inside and it is at `X - 1/3` or higher; or its target is not inside, and its place or its target is at `X` or higher. -/
def CanFit (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  (offs β (tgt r α c t p).1 < 0 ∧ X - 1 / 3 ≤ (plc r α c t p).2) ∨ (0 ≤ offs β (tgt r α c t p).1 ∧ (X ≤ (plc r α c t p).2 ∨ X ≤ (tgt r α c t p).2))

/-- On its base column at a first last step a leader is off the service or `CanFit`. -/
theorem snareOff_or_canFit (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) :
    SnareOff b X (plc r α c t l) (tgt r α c t l) ∨ CanFit r α c b l X t := by
  refine or_iff_not_imp_right.2 fun h => ?_
  unfold CanFit at h
  push Not at h
  rcases lt_or_ge (offs b (tgt r α c t l).1) 0 with h0 | h0
  · have h1 := h.1 h0
    have h2 := ((SevenLastHomeJoin.at_step O.symm (by omega) hH.symm hN (SevenLastHomeInside.rooted_symm K) st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))).2 home h0).1
    exact .inr ⟨h1, h2.trans h1⟩
  · exact .inl ⟨by rw [home, offs_base O.duo.b0], h0, (h.2 h0).1, (h.2 h0).2⟩

/-- **What is left of `Snare`**: in case (1) moreover the other leader `l` can still come into a service under `X`. -/
def Noose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f = 0) ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ (plc r α c t l').2 = X ∧
    ((i = j ∧ SevenLastHomeInLure.Ready r α c b' b l' l i X t ∧ CanFit r α c b l X t) ∨
      (i ∈ halfOf (plc r α c t) b ∧ SevenLastHomeInLure.Ready r α c b b' l l' i X t ∧ offs b (tgt r α c t l).1 < 0 ∧ (plc r α c t l).2 = (plc r α c t l').2 ∧
        (Shallow r α c b' j (plc r α c t l').2 t ∨
          ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g (plc r α c t l').2 v)))

/-- It is a part of `Snare`. -/
theorem Noose.snare (h : Noose r α c b b' l l' X t) : Snare r α c b b' l l' X t := by
  obtain ⟨i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  exact ⟨i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun h => ⟨h.1, h.2.1⟩) id⟩

/-- **`Snare` leads in time to the end of the start, or it is `Noose`.** -/
theorem over_or_noose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (hE₂ : r.EpochsBetween (lostEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : Snare r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ Noose r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr ?_
  obtain ⟨i, a, j, h1, V, ne, hj, up, oth, h7, h8, h⟩ := h
  refine ⟨i, a, j, h1, V, ne, hj, up, oth, h7, h8, h.imp (fun ⟨ij, Q⟩ => ⟨ij, Q, ?_⟩) id⟩
  refine (snareOff_or_canFit O n8 hH hN K st first hE home).resolve_left fun A => ?_
  exact snareOff_ends O n8 hH hN hJ K st first hE hE₂ home home' h1.2.1 V (by rw [ij]; exact hj) h7 Q.1 A

/-- A point of the way from `(b, Ξ)` to a signal point that is on the base column is `(b, Ξ)`. -/
theorem snare_way {β Ξ s₀ : ℝ} {p f : Fin w.1.n} (tm : Team (plc r α c t) w.1.col e) (ho : ¬ Odd w.1.n) (hβ : Base w.1.n β) (hf : Foll w.1.n (plc r α c t f).1) (hown : Own β (plc r α c t f).1)
    (home : (plc r α c t p).1 = β) (hx : plc r α c t p = onWay β Ξ (signalFor w.1.col (plc r α c t) β Ξ f) s₀) : (plc r α c t p).2 = Ξ := by
  have b0 := SevenRowGroups.ne_zero tm.n5 ho hβ
  have g1 : offs β (signalFor w.1.col (plc r α c t) β Ξ f).1 < 0 :=
    (SevenRowGroups.sig_point (Ξ := Ξ) tm.n5 ho hβ (tm.onCol hf) hown hf (rk_pos (mem_palette w.1.col f)) (rk_le (palette w.1.col) (w.1.col f))).1
  have h1 : (plc r α c t p).1 = β + s₀ * ((signalFor w.1.col (plc r α c t) β Ξ f).1 - β) := congrArg Prod.fst hx
  have h2 : (plc r α c t p).2 = Ξ + s₀ * ((signalFor w.1.col (plc r α c t) β Ξ f).2 - Ξ) := congrArg Prod.snd hx
  have h3 : s₀ * ((signalFor w.1.col (plc r α c t) β Ξ f).1 - β) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · rw [h2, h]; ring
  · rw [sub_eq_zero.1 h, offs_base b0] at g1; exact absurd g1 (lt_irrefl _)

/-- **What is taken out is not over yet**: both leaders on their base columns, `l'` at the height `X` with its target strictly inside, a follower `i` that is not on its row for `X`, and `l` snareOff. -/
theorem snareOff_not_over (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (top : (plc r α c t l').2 = X) (inw : offs b' (tgt r α c t l').1 < 0)
    (hi : Inner w.1.n (plc r α c t i).1) (high : 3 / 4 ≤ gap w.1.col (plc r α c t) X i) (A : SnareOff b X (plc r α c t l) (tgt r α c t l)) : ¬ Over r α c t := by
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D o.le o'.le
  have ne : (tgt r α c t l').1 ≠ b' := fun h => by rw [h, offs_base D.b0'] at inw; exact lt_irrefl _ inw
  rintro (k | k | ⟨Z, k1, -⟩)
  · obtain ⟨-, -, Ξ, S | F⟩ := k.1
    · obtain ⟨f, hf, hown, s₀, -, -, -, -, -, hx, -⟩ := S.lead b l (D.lead t)
      obtain ⟨f', hf', hown', s₁, -, -, -, -, -, hx', -⟩ := S.lead b' l' (D.lead' t)
      have h1 := snare_way tm D.even (D.lead t).1 hf hown home hx
      have h2 := snare_way tm D.even (D.lead' t).1 hf' hown' home' hx'
      rcases A with ⟨-, -, a, -⟩ | ⟨a, -⟩ <;> linarith
    · rcases F.lead b' l' (D.lead' t) with ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨rows, ⟨f, hf, hown, s₀, -, -, -, -, hx, -⟩ | ⟨-, -, h, -⟩⟩
      · exact ne ((congrArg Prod.fst h).trans home')
      · exact ne ((congrArg Prod.fst h).trans home')
      · exact ne h
      · have h2 := snare_way tm D.even (D.lead' t).1 hf hown home' hx
        have h3 : (plc r α c t i).2 = rowOf w.1.col Ξ i := (rows i hi.foll).1
        unfold gap at high
        rw [h3, ← h2, top] at high; linarith
      · exact ne h
  · have h1 : offs b' (plc r α c t l').1 = 2 / 5 := (k b' l' (D.lead' t)).1.1
    rw [o'] at h1; norm_num at h1
  · obtain ⟨z, hz, β, hβ, hw, off⟩ := k1.2.2
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hz
    have hp : Leads (plc r α c t) β p := ⟨hβ, hw⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [off home, off home']

/-! ## 4. The joined statements -/

/-- `InLure` with `Noose` in place of `Snare`. -/
structure InSnare (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InLure r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Crest r α c b' l' X t ∧ Noose r α c b b' l l' X t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- **`InLure` leads in time to the end of the start, or it is `InSnare`.** -/
theorem over_or_inSnare (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : InLure r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ InSnare r α c b b' l l' X t := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E3 : r.EpochsBetween (lostEpochs J N) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs lostEpochs; omega)
  rcases h.why with ⟨hf, hC, hS⟩ | h'
  · exact (over_or_noose D n8 hF hH hN hJ K st first E1 E3 home home' hS).imp id fun h1 => ⟨h, .inl ⟨hf, hC, h1⟩⟩
  · exact .inr ⟨h, .inr h'⟩

/-- `HomeLure` with its second part cut down to `InSnare`; `OutRest` is untouched. -/
def HomeSnare (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InSnare r α c b b' l l' X t)

/-- It is a part of `HomeLure`. -/
theorem HomeSnare.lure (h : HomeSnare r α c b b' l l' t) : HomeLure r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.old⟩

/-- **Case B with both leaders on their base columns, at least eight robots: over in time, or `HomeSnare` for one order of the two leaders.** -/
theorem over_or_homeSnare (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeSnare r α c b b' l l' t ∨ HomeSnare r α c b' b l' l t := by
  rcases over_or_homeLure D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inSnare D n8 hF hH hN hJ K st first hE home home' h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inSnare D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE home' home h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInSnare

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
