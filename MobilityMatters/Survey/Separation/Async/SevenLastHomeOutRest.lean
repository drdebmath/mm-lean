module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeRest

@[expose] public section

/-!
# Even teams, case B with both leaders home and the target of `l'` outside: over in time when no old target is far and no foreign colour is read

Hub task 7815, after 7813 (`SevenLastHomeRest.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on the residual `OutRest`: a smaller residual `OutFar`, which is not shown to end, nor shown to be impossible.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of one of them, `l'`, is off its base column; here it is outside (`OutLeft`).  `X` is the height that the robot
reads which looks at `t` (`Reads`).  A follower is *free* (`Free`) if it is the closest one of the colour of no leader.  It is *sturdy* (`Sturdy`) if its place and its target are within `1/4` of its row under `X`.

## Results

All of them: even `n`, any colours, both leaders home at `t`; and `OutLeft`, except `over_or_homeFar`, which assumes only that the target of one leader is off its base column.

1. **Item (1), the band** (`over_of_band_rooted`, `n ≥ 8`): `SevenLastHomeRest.over_of_band` without its hypothesis `aim`, at a rooted first last step.  The reason in `OutLeft` is not `Blocked`; the target of `l` may be strictly inside.
2. **Near targets** (`over_of_near`, `n ≥ 8`): at a rooted first last step the start is over in time if no foreign colour is read (`Foreign`) and there are no far old targets (`FarAims`).  So in items (2) and (3) these states are closed: all
   followers of one colour; the target of `l` strictly inside, with all followers but one of one colour (`Lean`) or not, `HighAim` or not; the half of `l` of one colour; no follower of the colour of `l`.
3. **With a foreign colour or far old targets** (`over_of_sturdy`, `n ≥ 6`, a criterion on the state at `t`; `over_or_outFar`, `n ≥ 8`): over in time, unless `Thin` or `Tight`.  `Thin` is part of `Sparse`, and `Tight` is part of the target of
   `l` strictly inside with `Lean`.
4. **The residual**: `OutLeft` gives over in time or `OutFar` (`over_or_outFar`), and case B with both leaders home gives over in time or `HomeFar` for one of the leaders (`over_or_homeFar`).  `OutFar` is part of `OutRest` (`OutFar.rest`).
   The case of a target of `l'` strictly inside (`InRest`) is unchanged; it is its own task.

## Why

`SevenLastHomeRest.over_of_leaves` needs two followers of different colours near their rows, and two more when `l` goes inside: against a homecoming, and against a service at the height `h` of `l'`.  Here the follower does it that `OutLeft` gives
(`deep`): it is more than `3/4` below `l'`.

* **No service at the height `h`.**  While `l'` is at home, a service has the reading `h` (`serve_top`).  Then all followers beside the called one that are near their rows under `X` are at `h`, as their rows under `h` are too low.  A near follower with
  a low row never is (`still_off`, `view_off`).  This one could be called itself, by the leader of its own half only.  If `l` is inside and this is the only low row in the half of `l`, then `l` is high (`half_or_high`), its target is at
  most `1/3` lower (`aim_depth`), and it stays above `h` while it is inside (`look_high`, `level_look`); a leader in a service is never above the reading.
* **No homecoming.**  With two colours near their rows this is `SevenLastHomeRest.no_home`.  If all followers have one colour, no leader has it, so all are free and keep the heights of their targets, and one is always more than `3/4` below `h`.
  So `l'` goes out on `h` until it is more than `2/5` outside, and comes back to `2/5` only at `h - 2 κ - 11/4` or lower, too low for a homecoming; or it goes down at `2/5` to the other leader that waits there (`Track`, `level_look`),
  and then a homecoming would be a complete break, which is over.
* **Then `l'` is blind for ever**, as in `over_of_leaves`, and `SevenLastHomeAlone.blind_over` ends the start.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T`.  *Bounds* are `hF : IsFrame`,
`hH : Low` (at the start no leader is more than `H` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders
exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Sink* is `sink` (at `t` no target of a follower is above its place; `SevenLastHomeJoin.at_step` gives it under Rooted).  *Short* is `hE` with `leaveEpochs J N = J + N + 6`
epochs from `t` to `T`, *Long* with `restEpochs`.

`Parts` at `t`, in full: `d < 1/4` (`small`); `g ≠ g'` (`gg`), free, places and targets at most `d` below their rows and not above (`pair`); `h ≤ X - 3/4` (`low`); the followers of `G` have places and targets at most `1/4 + d` below and `1/4` above
their rows (`win`); two of `G` have different colours, or one of `G` is free with place and target more than `3/4` below `h`, and `Track` (`calm`); `l` is not outside, or its target is not further inside than it is or than `2/5` (`turn`); the
target of `l'` is outside, and `l'` is outside too, or exactly at home at `h`, its target on `h`, with `Side` (`way`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeFar`** | Duo, `8 ≤ n`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeFar` |
| **`over_or_outFar`** (items 2, 3) | Duo, `8 ≤ n`, Bounds, Rooted, Home, Long, Read, `h : OutLeft` | PROVED: over in time, or `OutFar` |
| **`over_of_near`** (items 2, 3) | Duo, `8 ≤ n`, Bounds, Rooted, Home, Long, Read, `h : OutLeft`, `own` (not `Foreign`), `far` (not `FarAims`) | PROVED, over time |
| **`over_of_band_rooted`** (item 1) | Duo, `8 ≤ n`, Bounds, Rooted, Home, Long, Read, `h : OutLeft`, `free` (not `Blocked`) | PROVED, over time |
| `over_of_sturdy` | Duo, `6 ≤ n`, Bounds, Home, Sink, `h : OutLeft`, `gg`, `small` (`d < 1/4`), `pair` (`g`, `g'` free, on their rows, targets at most `d` below), `calm` (two colours among the sturdy, or a free sturdy one more than `3/4` below `l'`), `S : Side` for the sturdy, Short | PROVED, over time |
| `over_of_parts` | Duo, `6 ≤ n`, Bounds, `P : Parts` at `t`, Short | PROVED, over time |
| `aim_depth` | Open, `6 ≤ n`, `hH`, `hN`, Rooted, `hE` (`N + 3` epochs from `t` to `T`), `hx` (`l'` at home), `hz` (its target strictly inside) | PROVED, one state |
| `OutFar.rest`, `HomeFar.rest` | `h : OutFar`; `h : HomeFar` | PROVED |
| `Parts.next` | `P : Parts`, Open, `6 ≤ n` | PROVED, one event |
| `Parts.foll` | `P : Parts`, Open, `6 ≤ n`, `hi` (a follower), `h1`, `h2` (place and target in the window) | PROVED, one event |
| `Parts.side` | `P : Parts`, Open, `6 ≤ n`, `k1`, `k2` (`l'` at home at `h`), `S : Side` | PROVED, one event |
| `Parts.look_out` | `P : Parts`, Open, `6 ≤ n`, `hl` (`l` looks), `h0` (`l` not inside), `k1`, `k2` | PROVED, one look |
| `Parts.track` | `P : Parts`, Open, `hf`, `f1` (a follower more than `3/4` below `h`), `Q : Track` | PROVED, one event |
| `Parts.far_next` | Duo, `hH` (no `HomeX`), `h1`, `h2` (`l'` and its target at least `2/5` outside) | PROVED, one event |
| `Parts.no_home` | `P : Parts`, Open | PROVED, one state |
| `Parts.room`, `Parts.off` | `P : Parts`; for `room` also Duo, `z`, `z'` (both leaders at home) | PROVED, one state |
| `still_off` | `Team`, `6 ≤ n`, `n` even, `lead`, `lead'`, `ne`, `two` (the leaders are `l`, `l'`, on two bases), `away` (`l` off its base column), `home'`, `low` (`l'` at `X - 3/4` or lower), `d < 1/4`, `hH`, `hW` (no `HomeX`, no `WaitX`), `hi`, `hT` (a follower and its look), `hg` (a follower beside it at most `d` below its row and not above), `hv` (if it is in the half of `l`: `l` above `l'`, or one beside it in the window, not at the height of `l'`) | PROVED, one look |
| `look_high` | `Team`, `6 ≤ n`, `Cells`, `n` even, `lead`, `lead'`, `home'`, `inn` (no leader outside), `away`, `high` (`l` above `l'`), `hT` (the look of `l`), `hH`, `hW`, `hS` (a good view), `hg` (a follower), `h1`, `h2` (`M` is not above `l`, nor above `X` plus the gap of this follower) | PROVED, one look |
| `level_look` | `5 ≤ n`, `hl` (a leader), `hb` (its base is not `0`), `hT` (its look), `hH`, `hW`, `hS` (a bad view), `ho` (at most `2/5` outside), `hf`, `deep` (a follower more than `3/4` below it) | PROVED, one look |
| `look_off` | `C : Room`, `6 ≤ n`, `Cells`, `hlow` (`l'` at `X - 3/4` or lower), `hv`, `w`, `off` (a follower in the window, not at the height of `l'`), `hT` (the look of `l`), `hW`, `hS` (a good view) | PROVED, one look |
| `view_off` | `C : Room`, `hlow`, `hv`, `w`, `off`, `hS` | PROVED, one view |
| `serve_top` | `Team`, `hl`, `hI` (a leader sees a service), `lead'`, `home'` | PROVED, one view |
| `one_level` | `d < 1/4`, two followers in the window at one height | PROVED, one state |
| `one_radius`, `turn_mix` | see the statements | PROVED: numbers |
| `Track`, `Side`, `Parts`, `Thin`, `Tight`, `OutFar`, `HomeFar` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Not covered here.**

* **What follows `OutFar`**, and whether it occurs at a first last step.  In full it is: `OutLeft`; and a foreign colour is read, or some follower has its target more than `1/4` below its row, or at least `n - 6` followers have it exactly `1/4`
  below; and one of
  * `Thin`: at most one free follower on its row has its target less than `1/4` below it; or all sturdy followers have one colour, and no free one of them is more than `3/4` below `l'`;
  * `Tight`: the target of `l` is strictly inside, and beside some follower of the half of `l` all sturdy followers have one colour, and no row more than `1/2` below `l'`.
* The cases are not shown to be disjoint, and no run or state with `OutFar`, or with `Parts`, is given.  That `OutFar` is a proper part of `OutRest` is not proved.  If the targets of both leaders are off their base columns, `HomeFar` is stated for one of
  them only.
* **The target of `l'` strictly inside**: `InRest` is taken over from `SevenLastHomeRest.lean` as it is.
* **A leader off its base column at `t`**, but for `over_of_parts`, which asks for the state only; and case C (both targets on the base columns).
* **`n = 6`** in the theorems at the first last step (`over_of_parts` and `over_of_sturdy` hold there), odd teams, case A2.1.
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

namespace SevenLastHomeOutRest

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open Settle (Cells)
open SevenSeenInside (seenBy)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (rk_close)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastHomeWide (Mixed height)
open SevenLastHomeFew (hull)
open SevenLastHomeStrip (Free Reads)
open SevenLastHomeJoin (OnRow Foreign FarAims Blocked HighAim OutLeft InLeft)
open SevenLastHomeRest (Win Room Sturdy Sparse Lean OutRest InRest HomeRest leaveEpochs restEpochs)

/-! ## 1. One look -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' ρ X Ξ d : ℝ} {l l' i f g g' u u' v : Fin n} {z : ℝ × ℝ} {c : Fin m}

/-- Two followers in the window at one height have one colour. -/
theorem one_level (hd : d < 1 / 4) (h : Win col x X d u) (h' : Win col x X d u') (hh : (x u).2 = (x u').2) : col u = col u' := by
  have r1 := height col x X u
  have r2 := height col x X u'
  obtain ⟨a1, a2⟩ := h
  obtain ⟨a3, a4⟩ := h'
  exact rk_close (mem_palette col u) (mem_palette col u') (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- **In a service a leader exactly on its base column is at the reading**, and any other leader is not above it. -/
theorem serve_top (tm : Team x col e) (hl : Leads x b i) (hI : InService n (palette col) (seenBy col x i c) Ξ) (lead' : Leads x b' l') (home' : (x l').1 = b') :
    (x l').2 = Ξ ∧ (x i).2 ≤ Ξ := by
  obtain ⟨S, -⟩ := SevenSeenService.serve_of tm hl hI
  constructor
  · obtain ⟨f, hf, ho, s, -, -, -, -, -, ex, -⟩ := S.lead b' l' lead'
    have hsig : (signalFor col x b' Ξ f).1 ≠ b' := SevenMixed.sig_off lead'.1 (tm.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le _ _)
    have hx := home'
    rw [ex] at hx
    have h6 : b' + s * ((signalFor col x b' Ξ f).1 - b') = b' := hx
    have hs : s = 0 := (mul_eq_zero.1 (by linarith : s * ((signalFor col x b' Ξ f).1 - b') = 0)).resolve_right (sub_ne_zero.2 hsig)
    rw [ex, hs]; unfold onWay; simp
  · obtain ⟨f, hf, ho, s, -, s0, -, -, -, ex, -⟩ := S.lead b i hl
    obtain ⟨σ, A, D, -, -, hD, -, -, F⟩ := sig_form hl.1 (tm.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le (palette col) (col f))
    have h1 : (x i).2 = Ξ + s * ((signalFor col x b Ξ f).2 - Ξ) := congrArg Prod.snd ex
    have h2 : (signalFor col x b Ξ f).2 = Ξ - D := congrArg Prod.snd (F Ξ)
    rw [h1, h2]
    nlinarith [mul_nonneg s0 hD.le]

/-- **A good view of `l` with both leaders at home is one of a final phase**, if one follower in the window is not at the height of `l'`. -/
theorem view_off (C : Room x col e b b' l l' g g' X d) (hlow : (x l').2 ≤ X - 3 / 4) (hv : Inner n (x v).1) (w : Win col x X d v) (off : (x v).2 ≠ (x l').2) (hS : Snd col x l) :
    ∃ c ∈ palette col, ∃ Z, InFinal n (palette col) (seenBy col x l c) Z := by
  have sm := C.small
  obtain ⟨c, hcK, -, Ξ, hI | hF⟩ := hS
  swap
  · exact ⟨c, hcK, Ξ, hF⟩
  exfalso
  have top := (serve_top C.tm C.lead hI C.lead' C.home').1
  obtain ⟨S, -⟩ := SevenSeenService.serve_of C.tm C.lead hI
  refine off (Eq.trans ?_ top.symm)
  rcases (S.foll v hv.foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, -, ρ, q, hq, ho, h1, -⟩
  · exact h1
  · have h1 : gap col x Ξ v = 0 := sub_eq_zero.2 h1
    rw [SevenLastHomeFew.gap_shift (X := X)] at h1
    linarith [w.1]
  · exact absurd ((congrArg Prod.fst h1).symm.trans (C.homes ρ q hq)) (SevenMixed.sig_off hq.1 (C.tm.onCol hv.foll) ho hv.foll (rk_pos (mem_palette col v)) (rk_le _ _))

/-- **Then a *Look* of `l` with a good view leaves it on its base column.** -/
theorem look_off (C : Room x col e b b' l l' g g' X d) (n6 : 6 ≤ n) (hc : Cells x e) (hlow : (x l').2 ≤ X - 3 / 4) (hv : Inner n (x v).1) (w : Win col x X d v) (off : (x v).2 ≠ (x l').2)
    (hT : Turn col x l ρ z) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l) : z.1 = b := by
  obtain ⟨c, hcK, Z, hF⟩ := view_off C hlow hv w off hS
  have hH : ¬ ∃ H, HomeX x H := fun ⟨H, hH⟩ => by
    obtain ⟨β, p, hp, h⟩ := hH.2.2
    exact h (C.homes β p hp)
  obtain ⟨zt, β, -, -, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even C.lead hT hH hW C.inn hcK hF (SevenLooseInner.row_ex C.tm hc n6 C.even C.lead hF)
  have h1 : zt.1 = b := by
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]
    · exact h
  rw [ez]; unfold partWay; simp only [h1, C.home]; ring

/-- **A good view of a leader strictly inside and above `l'`**, which is exactly at home, is one of a final phase, all followers are on their rows, and the leader goes towards the reading: it stays above each height `M` that it and the
reading are above. -/
theorem look_high (tm : Team x col e) (n6 : 6 ≤ n) (hc : Cells x e) (even : ¬ Odd n) (lead : Leads x b l) (lead' : Leads x b' l') (home' : (x l').1 = b') (inn : ∀ β p, Leads x β p → ¬ Outside β (x p).1)
    (away : (x l).1 ≠ b) (high : (x l').2 < (x l).2) (hT : Turn col x l ρ z) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l) (hg : Inner n (x g).1) {M : ℝ} (h1 : M ≤ (x l).2)
    (h2 : M ≤ X + gap col x X g) : M ≤ z.2 := by
  obtain ⟨c, hcK, -, Ξ, hI | hF⟩ := hS
  · obtain ⟨a1, a2⟩ := serve_top tm lead hI lead' home'
    linarith
  have hr : ∀ f, Inner n (x f).1 → gap col x Ξ f = 0 := by
    have hmem : (x l, c) ∈ seenBy col x l c := Finset.mem_image.2 ⟨l, Finset.mem_univ _, by simp⟩
    rcases hF.2 b lead.1 _ hmem lead.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h away
    · exact absurd (congrArg Prod.fst h) away
    · exact absurd h away
    · exact fun f hf => sub_eq_zero.2 (h _ (SevenSeenInside.mem_seenBy (ne_of tm hf.foll lead)) hf.foll)
  obtain ⟨zt, β, b0, b1, ez, -, h⟩ := SevenSeenOver.lead_go tm even lead hT hH hW inn hcK hF (SevenLooseInner.row_ex tm hc n6 even lead hF)
  have h3 : zt = (b, Ξ) := by
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h away
  have h4 := hr g hg
  rw [SevenLastHomeFew.gap_shift (X := X)] at h4
  rw [ez, h3]
  show M ≤ (x l).2 + β * (Ξ - (x l).2)
  exact (hull h1 (le_max_left (x l).2 Ξ) (by linarith : M ≤ Ξ) (le_max_right _ _) b0 b1).1

/-- **A look of a leader in a bad view, at most `2/5` outside**: some follower is more than `3/4` below it.  Then it stays at its height; or it is exactly `2/5` outside, and so is another leader. -/
theorem level_look (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hS : ¬ Snd col x i)
    (ho : offs b (x i).1 ≤ 2 / 5) (hf : Inner n (x f).1) (deep : (x f).2 + 3 / 4 < (x i).2) :
    z.2 = (x i).2 ∨ (offs b (x i).1 = 2 / 5 ∧ ∃ β p, Leads x β p ∧ β ≠ b ∧ offs β (x p).1 = 2 / 5) := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, -, -, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have lev : t.2 = 0 → z.2 = (x i).2 := fun h => by
    rw [hz]; show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _; rw [h]; ring
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, hs⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hu b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨c, hcK, hSd⟩, -⟩ | ⟨-, w, ⟨-, hlow⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hSd
    have h := Length.sound_down (-(x i).2) hSd
    rwa [back] at h
  have hw : w + 3 / 4 < 0 := by
    have hgi : f ≠ i := fun h => hf b' hb' (h ▸ hw')
    have := hlow _ (inner_tidy (hQ.mem hgi) hf) hf.foll
    change w ≤ (x f).2 - (x i).2 at this
    linarith
  rcases hB with ⟨h, ⟨-, q, hqQ, ⟨b'', hb'', hne, hw'', ho', -, -⟩, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩ | ⟨h, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h6, -⟩⟩⟩
  · obtain ⟨j, -, rfl⟩ := (hQ q).1 hqQ
    exact .inr ⟨h, b'', j, ⟨hb'', hw''⟩, hne, ho'⟩
  · exact .inl (lev rfl)
  · exact .inl (lev rfl)
  · exact .inl (lev rfl)
  · exact .inl (lev rfl)
  · exact absurd ⟨lt_of_le_of_ne ho h, hw⟩ h6

/-- Two points at distance `1/3` from one centre, below it, with one abscissa: they are one point. -/
theorem one_radius {σ σ' A A' D D' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) (hN : A ^ 2 + D ^ 2 = 1 / 9) (hN' : A' ^ 2 + D' ^ 2 = 1 / 9) (hD : 0 < D) (hD' : 0 < D') (h : σ * A = σ' * A') : D = D' := by
  have a3 : A ^ 2 = A' ^ 2 := by
    have h2 : (σ * A) ^ 2 = (σ' * A') ^ 2 := by rw [h]
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> linear_combination h2
  have a4 : (D - D') * (D + D') = 0 := by linear_combination hN - hN' - a3
  rcases mul_eq_zero.1 a4 with a5 | a5 <;> linarith

/-- **While `l` is off its base column a *Look* of a follower keeps its height**, if `l'` is exactly at home, at `X - 3/4` or lower, a follower `g₀` beside `i` is at most `d` below its row under `X` and not above, and for a follower `i` of
the half of `l`: `l` is higher than `l'`, or some follower beside `i` is in the window and not at the height of `l'`.  A follower that moves obeys a signal of `l`.  In a service `l'` is at the reading, all in the window beside `i` are too,
and `l` is not above it; in a final phase the follower is on its row already. -/
theorem still_off (tm : Team x col e) (n6 : 6 ≤ n) (even : ¬ Odd n) (lead : Leads x b l) (lead' : Leads x b' l') (ne : b ≠ b') (two : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l'))
    (away : (x l).1 ≠ b) (home' : (x l').1 = b') (low : (x l').2 ≤ X - 3 / 4) (hd : d < 1 / 4) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hi : Inner n (x i).1) (hT : Turn col x i ρ z)
    (hg : ∃ g₀, g₀ ≠ i ∧ Inner n (x g₀).1 ∧ -d ≤ gap col x X g₀ ∧ gap col x X g₀ ≤ 0)
    (hv : Own b (x i).1 → (x l').2 < (x l).2 ∨ ∃ v, v ≠ i ∧ Inner n (x v).1 ∧ Win col x X d v ∧ (x v).2 ≠ (x l').2) : z.2 = (x i).2 := by
  by_contra hz
  obtain ⟨β, q, Ξ, k, R, r1, r2⟩ := SevenLateSignals.gate_both tm n6 even hW hH hi.foll hT (fun h => hz (by rw [h])) ⟨b, l, lead, away⟩
  obtain ⟨rfl, rfl⟩ : β = b ∧ q = l := (two β q R.lead).resolve_right fun ⟨h1, h2⟩ => by
    subst h1 h2
    exact SevenMixed.sig_off lead'.1 (tm.onCol hi.foll) R.own hi.foll R.k1 R.k2 ((congrArg Prod.fst R.point).symm.trans home')
  have hv := hv R.own
  have sigb : ∀ {f Y}, Foll n (x f).1 → Own b' (x f).1 → (signalFor col x b' Y f).1 ≠ b' := fun {f Y} hf ho =>
    SevenMixed.sig_off lead'.1 (tm.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le _ _)
  obtain ⟨σ, A, D, hσ, -, hD, hN, -, F⟩ := sig_form lead.1 (tm.onCol hi.foll) R.own hi.foll R.k1 R.k2
  have p1 : (x q).1 = β + σ * A := by have := R.point; rw [F Ξ] at this; exact congrArg Prod.fst this
  have p2 : (x q).2 = Ξ - D := by have := R.point; rw [F Ξ] at this; exact congrArg Prod.snd this
  rcases R.leads b' l' lead' ne.symm with ⟨f, hf, ho, s, -, -, ex⟩ | ⟨-, rows⟩
  · -- `l'` is on a ray from its base column, so it is at the reading
    have hs : s = 0 := by
      have h6 : (x l').1 = b' + s * ((signalFor col x b' Ξ f).1 - b') := congrArg Prod.fst ex
      exact (mul_eq_zero.1 (by linarith : s * ((signalFor col x b' Ξ f).1 - b') = 0)).resolve_right (sub_ne_zero.2 (sigb hf ho))
    have top : (x l').2 = Ξ := by rw [ex, hs]; unfold onWay; simp
    rcases hv with hv | ⟨v, vi, mv, wv, hv⟩
    · linarith
    refine hv (Eq.trans ?_ top.symm)
    rcases R.other v mv.foll vi with (h | h) | ⟨-, -, γ, p, hp, ho', hne, h⟩
    · exact h
    · have h1 : gap col x Ξ v = 0 := sub_eq_zero.2 h
      rw [SevenLastHomeFew.gap_shift (X := X)] at h1
      linarith [wv.1]
    · rcases two γ p hp with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact absurd h1 hne
      · subst h1 h2
        exact absurd ((congrArg Prod.fst h).symm.trans home') (sigb mv.foll ho')
  -- all others are on their rows, and the reading is between `X - d` and `X`
  obtain ⟨g₀, gi, mg, g1, g2⟩ := hg
  have eg := rows g₀ mg.foll gi
  have e0 : gap col x Ξ g₀ = 0 := sub_eq_zero.2 eg
  rw [SevenLastHomeFew.gap_shift (X := X)] at e0
  have own : ∀ Y, ((x q).1, (x q).2 - (Ξ - Y)) = sig n (palette col).card β Y (x i).1 k := fun Y => by
    rw [F Y]; exact Prod.ext p1 (by simp only [p2]; ring)
  -- a signal that `l` shows is one for `i`, of the rank `k`
  have decode : ∀ {j k' Y}, Foll n (x j).1 → Own β (x j).1 → 1 ≤ k' → k' ≤ (palette col).card → ((x q).1, (x q).2 - (Ξ - Y)) = sig n (palette col).card β Y (x j).1 k' → j = i ∧ k' = k :=
    fun {j k' Y} hj ho k1 k2 h => by
      obtain ⟨-, h1, h2⟩ := signals_decode (K := palette col) (Q := ∅) (Q' := ∅) (T := ((x j).1, 0)) (T' := ((x i).1, 0)) lead.1 (tm.onCol hj) (tm.onCol hi.foll)
        ⟨h, k1, k2, ho, hj, by simp⟩ ⟨own Y, R.k1, R.k2, R.own, hi.foll, by simp⟩
      exact ⟨tm.foll_inj hj hi.foll h1, h2⟩
  rcases SevenLastBadInside.gate tm hW hH hi.foll hT with h | ⟨κ, hP, hκ, Y, hI | hF⟩
  · exact hz (by rw [h])
  · -- a service: `l'` is at its reading, `l` is not above it, and no follower beside `i` is on its row under it
    have top : (x l').2 - (x i).2 = Y := by
      rcases hI.2.2 b' lead'.1 _ (SevenLastBadInside.Shown.mem l') lead'.2 with h | ⟨p, hp, hf, ho, ⟨s, -, -, e1, e2⟩, -⟩
      · exact congrArg Prod.snd h
      · obtain ⟨j, rfl⟩ := SevenLastBadInside.Shown.ex hp
        have h1 := SevenMixed.sig_off (Ξ := Y) lead'.1 (tm.onCol hf) ho hf (rk_pos (hP j)) (rk_le (palette col) (κ j))
        have e1 : (x l').1 - b' = s * ((sig n (palette col).card b' Y (x j).1 (rk (palette col) (κ j))).1 - b') := e1
        have hs : s = 0 := (mul_eq_zero.1 (by linarith : s * ((sig n (palette col).card b' Y (x j).1 (rk (palette col) (κ j))).1 - b') = 0)).resolve_right (sub_ne_zero.2 h1)
        rw [hs, zero_mul] at e2
        have e2 : (x l').2 - (x i).2 - Y = 0 := e2
        linarith
    rcases hv with hv | ⟨j, ji, hj, wj, hv⟩
    · rcases hI.2.2 β lead.1 _ (SevenLastBadInside.Shown.mem q) lead.2 with h | ⟨p, hp, hf, ho, ⟨s, s0, -, -, e2⟩, -⟩
      · exact away (congrArg Prod.fst h)
      · obtain ⟨j, rfl⟩ := SevenLastBadInside.Shown.ex hp
        obtain ⟨σ', A', D', -, -, hD', -, -, F'⟩ := sig_form lead.1 (tm.onCol hf) ho hf (rk_pos (hP j)) (rk_le (palette col) (κ j))
        have e2 : (x q).2 - (x i).2 - Y = s * ((sig n (palette col).card β Y (x j).1 (rk (palette col) (κ j))).2 - Y) := e2
        rw [F' Y] at e2
        simp only at e2
        nlinarith [mul_nonneg s0 hD'.le]
    refine hv ?_
    rcases hI.2.1 _ (SevenLastBadInside.Shown.mem j) hj.foll with (h | h) | h
    · have h : (x j).2 - (x i).2 = Y := h
      linarith
    · exfalso
      have h : (x j).2 - (x i).2 = row Y (rk (palette col) (κ j)) := h
      have h' := rows j hj.foll ji
      rw [hκ j ji hj.foll] at h
      unfold rowOf at h'
      unfold row at h h'
      linarith
    · exfalso
      rcases SevenLastHomeFew.own_or (SevenLastHomeWide.bases even lead.1 lead'.1 ne) (x j).1 with ho | ho
      · have h1 := SevenLastHomeWide.desc_at tm lead hj.foll ho h
        -- the point is on circles of one radius for both readings, so they agree
        obtain ⟨σ', A', D', hσ', -, hD', hN', -, F'⟩ := sig_form lead.1 (tm.onCol hj.foll) ho hj.foll (rk_pos (hP j)) (rk_le (palette col) (κ j))
        rw [F' Y] at h1
        have a1 : (x q).1 = β + σ' * A' := congrArg Prod.fst h1
        have a2 : (x q).2 - (x i).2 = Y - D' := congrArg Prod.snd h1
        have a3 := one_radius hσ hσ' hN hN' hD hD' (by linarith : σ * A = σ' * A')
        linarith
      · have h1 := SevenLastHomeWide.desc_at tm lead' hj.foll ho h
        exact SevenMixed.sig_off lead'.1 (tm.onCol hj.foll) ho hj.foll (rk_pos (hP j)) (rk_le _ _) ((congrArg Prod.fst h1).symm.trans home')
  · -- a final phase: `i` is on its row, and the signal is the one for it
    rcases hF.2 β lead.1 _ (SevenLastBadInside.Shown.mem q) lead.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hr, h | ⟨-, h, -⟩⟩
    · exact away h
    · exact away (congrArg Prod.fst h)
    · exact away h
    swap
    · exact away h
    have h1 : (x i).2 - (x i).2 = row Y (rk (palette col) (κ i)) := hr _ (SevenLastBadInside.Shown.mem i) hi.foll
    have h2 : (x g₀).2 - (x i).2 = row Y (rk (palette col) (κ g₀)) := hr _ (SevenLastBadInside.Shown.mem g₀) mg.foll
    rw [hκ g₀ gi mg.foll] at h2
    have eY : Ξ - Y = (x i).2 := by unfold rowOf at eg; unfold row at eg h2; linarith
    rcases h with h | ⟨p, hp, hf, ho, ⟨s, s0, s1, e1, e2⟩, -⟩
    · exact away (congrArg Prod.fst h)
    obtain ⟨j, rfl⟩ := SevenLastBadInside.Shown.ex hp
    obtain ⟨σ', A', D', hσ', -, hD', hN', -, F'⟩ := sig_form lead.1 (tm.onCol hf) ho hf (rk_pos (hP j)) (rk_le (palette col) (κ j))
    have e1 : (x q).1 - β = s * ((sig n (palette col).card β Y (x j).1 (rk (palette col) (κ j))).1 - β) := e1
    have e2 : (x q).2 - (x i).2 - Y = s * ((sig n (palette col).card β Y (x j).1 (rk (palette col) (κ j))).2 - Y) := e2
    rw [F' Y] at e1 e2
    simp only at e1 e2
    have a1 : σ * A = s * (σ' * A') := by linarith
    have a2 : D = s * D' := by linarith
    have hs : s = 1 := SevenLastHomeRest.one_circle hσ hσ' hN hN' s0 a1 a2
    obtain ⟨rfl, hk⟩ := decode (Y := Y) hf ho (rk_pos (hP j)) (rk_le _ _) (by
      rw [F' Y, eY]; exact Prod.ext (by simp only; rw [hs] at e1; linarith) (by simp only; rw [hs] at e2; linarith))
    apply hz
    rw [← hk] at r1
    unfold row at r1 h1
    linarith

/-- What is kept of the offsets of a leader's place `a` and target `z`: a part of the way. -/
theorem turn_mix {a z β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : a ≤ 0 ∨ min (2 / 5) a ≤ z) : a + β * (z - a) ≤ 0 ∨ min (2 / 5) (a + β * (z - a)) ≤ z := by
  have b2 := sub_nonneg.2 b1
  by_cases h1 : a ≤ z
  · right; exact (min_le_right _ _).trans (by nlinarith [mul_nonneg b2 (sub_nonneg.2 h1)])
  have h1 := (not_le.1 h1).le
  rcases h with h | h
  · left; nlinarith [mul_nonneg b0 (sub_nonneg.2 h1)]
  · right
    rcases min_le_iff.1 h with h2 | h2
    · exact (min_le_left _ _).trans h2
    · exact (min_le_right _ _).trans (by nlinarith)

end static

/-! ## 2. The state, and that it lasts -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' i f : Fin w.1.n} {G : Fin w.1.n → Prop} {s t T N J : ℕ} {H X d h : ℝ}

/-- **Where `l'` is on its way out**, for the height `h` at which it left: place and target on `h`; or both more than `2/5` outside; or both at least `2/5` outside and at `h - 2 κ - 11/4` or lower; or both leaders at least `2/5` outside. -/
def Track (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop :=
  ((plc r α c t l').2 = h ∧ (tgt r α c t l').2 = h) ∨ (2 / 5 < offs b' (plc r α c t l').1 ∧ 2 / 5 < offs b' (tgt r α c t l').1) ∨
    ((2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1) ∧ (plc r α c t l').2 ≤ h - 2 * (palette w.1.col).card - 11 / 4 ∧ (tgt r α c t l').2 ≤ h - 2 * (palette w.1.col).card - 11 / 4) ∨
    ((2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1) ∧ 2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c t l).1)

/-- **What is asked of `l` while `l'` is still at home at the height `h`**: it and its target are not inside; or both are higher than `h`, with a follower of `G` whose row is more than `1` lower than they are; or beside each follower `i`
of its half some follower of `G` has its row more than `1/2` below `h`, or two of `G` have different colours. -/
def Side (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (G : Fin w.1.n → Prop) (X d h : ℝ) (t : ℕ) : Prop :=
  (0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1) ∨
    (∃ M, h < M ∧ M ≤ X - d ∧ (M ≤ (plc r α c t l).2 ∧ M ≤ (tgt r α c t l).2) ∧ ∃ f, G f ∧ rowOf w.1.col X f + 1 < M) ∨
    ∀ i, Inner w.1.n (plc r α c t i).1 → Own b (plc r α c t i).1 → (∃ v, v ≠ i ∧ G v ∧ rowOf w.1.col X v < h - 1 / 2) ∨ ∃ v v', v ≠ i ∧ v' ≠ i ∧ G v ∧ G v' ∧ w.1.col v ≠ w.1.col v'

/-- **The state**, places and targets.  Two free followers `g`, `g'` at most `d < 1/4` below their rows under `X` and not above (`pair`); a set `G` of followers in the window (`win`); two of them have different colours, or one of them is free,
more than `3/4` below `h`, and `l'` is on its `Track` (`calm`); the target of `l'` is outside, and `l'` is outside too, or exactly at home at `h ≤ X - 3/4` with its target on `h`, and then `Side` (`way`).  Nothing is asked of the other
followers. -/
structure Parts (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (G : Fin w.1.n → Prop) (X d h : ℝ) (t : ℕ) : Prop where
  small : d < 1 / 4
  gg : g ≠ g'
  low : h ≤ X - 3 / 4
  pair : ∀ i, i = g ∨ i = g' → Free (plc r α c t) w.1.col b b' l l' i ∧ (-d ≤ gap w.1.col (plc r α c t) X i ∧ gap w.1.col (plc r α c t) X i ≤ 0) ∧
    (-d ≤ gap w.1.col (tgt r α c t) X i ∧ gap w.1.col (tgt r α c t) X i ≤ 0)
  win : ∀ i, G i → Inner w.1.n (plc r α c t i).1 ∧ Win w.1.col (plc r α c t) X d i ∧ Win w.1.col (tgt r α c t) X d i
  calm : (∃ u u', G u ∧ G u' ∧ w.1.col u ≠ w.1.col u') ∨
    ((∃ f, G f ∧ Free (plc r α c t) w.1.col b b' l l' f ∧ (plc r α c t f).2 < h - 3 / 4 ∧ (tgt r α c t f).2 < h - 3 / 4) ∧ Track r α c b b' l l' h t)
  turn : offs b (plc r α c t l).1 ≤ 0 ∨ min (2 / 5) (offs b (plc r α c t l).1) ≤ offs b (tgt r α c t l).1
  way : 0 < offs b' (tgt r α c t l').1 ∧ (0 < offs b' (plc r α c t l').1 ∨ ((plc r α c t l').1 = b' ∧ (plc r α c t l').2 = h ∧ (tgt r α c t l').2 = h ∧ Side r α c b l G X d h t))

namespace Parts

/-- **No homecoming in this state.** -/
theorem no_home (P : Parts r α c b b' l l' g g' G X d h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H, hH⟩ => by
  have D := O.duo
  have sm := P.small
  have lo := P.low
  rcases P.calm with ⟨u, u', hu, hu', hc⟩ | ⟨⟨f, hf, -, f1, -⟩, T1⟩
  · obtain ⟨h1, h2, -⟩ := P.win u hu
    obtain ⟨h3, h4, -⟩ := P.win u' hu'
    exact SevenLastHomeRest.no_home sm h1 h3 hc h2 h4 ⟨H, hH⟩
  have hf := hH.1 f (P.win f hf).1
  obtain ⟨⟨o0, o1⟩, o2⟩ := hH.2.1 b' l' (D.lead' t)
  obtain ⟨hg, ⟨g1, -⟩, -⟩ := P.pair g (.inl rfl)
  have hg := hH.1 g hg.1
  have g2 := height w.1.col (plc r α c t) X g
  have g3 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rcases T1 with ⟨a1, -⟩ | ⟨a1, -⟩ | ⟨⟨a1, -⟩, a2, -⟩ | ⟨⟨a1, -⟩, a2, -⟩
  · linarith
  · linarith
  · linarith
  · obtain ⟨⟨-, o3⟩, o4⟩ := hH.2.1 b l (D.lead t)
    refine O.no_wait ht ⟨H + 1 / 10, fun β p hp => ?_, fun j hj => by rw [hH.1 j hj]; linarith⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : offs β (plc r α c t p).1 = 2 / 5 := le_antisymm o3 a2
      exact ⟨this, by rw [o4, this]; ring⟩
    · have : offs β (plc r α c t p).1 = 2 / 5 := le_antisymm o1 a1
      exact ⟨this, by rw [o2, this]; ring⟩

/-- While both leaders are on their base columns the places are those of `Room`. -/
theorem room (P : Parts r α c b b' l l' g g' G X d h t) (D : Duo r α c e b b' l l') (z : (plc r α c t l).1 = b) (z' : (plc r α c t l').1 = b') :
    Room (plc r α c t) w.1.col e b b' l l' g g' X d := by
  have z0 : offs b (plc r α c t l).1 ≤ 0 := by rw [z, offs_base D.b0]
  have z0' : offs b' (plc r α c t l').1 ≤ 0 := by rw [z', offs_base D.b0']
  refine ⟨SevenLastMono.team_in D z0 z0', D.even, D.lead t, D.lead' t, fun β p hp => D.third hp, fun β p hp => ?_, z, z', P.small, P.gg, fun i hi => ⟨(P.pair i hi).1, (P.pair i hi).2.1⟩⟩
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [not_out D.b0 z0, not_out D.b0' z0']

/-- One follower of `G` is not at the height `h`. -/
theorem off (P : Parts r α c b b' l l' g g' G X d h t) : ∃ v, G v ∧ (plc r α c t v).2 ≠ h := by
  rcases P.calm with ⟨u, u', hu, hu', hc⟩ | ⟨⟨f, hf, -, f1, -⟩, -⟩
  · by_contra hn
    push Not at hn
    exact hc (one_level P.small (P.win u hu).2.1 (P.win u' hu').2.1 ((hn u hu).trans (hn u' hu').symm))
  · exact ⟨f, hf, by linarith⟩

/-- **One event for a follower in the window.** -/
theorem foll (P : Parts r α c b b' l l' g g' G X d h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n6 : 6 ≤ w.1.n) (hi : Inner w.1.n (plc r α c t i).1) (h1 : Win w.1.col (plc r α c t) X d i)
    (h2 : Win w.1.col (tgt r α c t) X d i) :
    (Win w.1.col (plc r α c (t + 1)) X d i ∧ Win w.1.col (tgt r α c (t + 1)) X d i) ∧ (Free (plc r α c t) w.1.col b b' l l' i → (tgt r α c (t + 1) i).2 = (tgt r α c t i).2) ∧
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by
  have D := O.duo
  have lo := P.low
  unfold Win at h1 h2 ⊢
  rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · have e5 : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by rw [e1]; rfl
    have e3 : gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + β * (gap w.1.col (tgt r α c t) X i - gap w.1.col (plc r α c t) X i) := by
      unfold gap; rw [e5]; ring
    have e4 : gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (tgt r α c t) X i := by unfold gap; rw [e2]
    rw [e3, e4]
    exact ⟨⟨hull h1.1 h1.2 h2.1 h2.2 b0 b1, h2⟩, fun _ => by rw [e2], β, b0, b1, e5⟩
  · have e3 : gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i := by unfold gap; rw [e1]
    have e4 : gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) := by unfold gap; ring
    have key : (-(1 / 4) - d ≤ gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) ∧ gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) ≤ 1 / 4) ∧
        (Free (plc r α c t) w.1.col b b' l l' i → (tgt r α c (t + 1) i).2 = (plc r α c t i).2) := by
      have stay : (tgt r α c (t + 1) i).2 = (plc r α c t i).2 → (-(1 / 4) - d ≤ gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) ∧
          gap w.1.col (plc r α c t) X i + ((tgt r α c (t + 1) i).2 - (plc r α c t i).2) ≤ 1 / 4) ∧ (Free (plc r α c t) w.1.col b b' l l' i → (tgt r α c (t + 1) i).2 = (plc r α c t i).2) := fun h => by
        rw [h, sub_self, add_zero]; exact ⟨h1, fun _ => rfl⟩
      rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
      · exact stay (by rw [SevenLastInsideOld.out_still O ht hi hT (D.lead' t) z'])
      obtain ⟨k1, k2, -, S⟩ := P.way.2.resolve_left (not_lt.2 z')
      rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
      · exact stay (by rw [SevenLastInsideOld.out_still O ht hi hT (D.lead t) z])
      by_cases hl : (plc r α c t l).1 = b
      · exact (P.room D hl k1).foll hi h1 hT
      -- `l` is strictly inside
      refine stay (still_off (SevenLastMono.team_in D z z') n6 D.even (D.lead t) (D.lead' t) D.ne (fun β p hp => D.third hp) hl k1 (k2.trans_le lo) P.small (P.no_home O ht) (O.no_wait ht) hi hT ?_ fun ho => ?_)
      · by_cases h : g = i
        · exact ⟨g', fun h' => P.gg (h.trans h'.symm), (P.pair g' (.inr rfl)).1.1, (P.pair g' (.inr rfl)).2.1⟩
        · exact ⟨g, h, (P.pair g (.inl rfl)).1.1, (P.pair g (.inl rfl)).2.1⟩
      · rw [k2]
        rcases S with ⟨S, -⟩ | ⟨M, m1, -, ⟨m2, -⟩, -⟩ | S
        · exact absurd (offs_inj D.b0 ((le_antisymm z S).trans (offs_base D.b0).symm)) hl
        · exact .inl (by linarith)
        · right
          rcases S i hi ho with ⟨v, vi, hv, hr⟩ | ⟨v, v', vi, vi', hv, hv', hc⟩
          · refine ⟨v, vi, (P.win v hv).1, (P.win v hv).2.1, ?_⟩
            have := (P.win v hv).2.1.2
            unfold gap at this
            intro h; linarith
          · by_cases hh : (plc r α c t v).2 = h
            · refine ⟨v', vi', (P.win v' hv').1, (P.win v' hv').2.1, fun h' => hc (one_level P.small (P.win v hv).2.1 (P.win v' hv').2.1 (hh.trans h'.symm))⟩
            · exact ⟨v, vi, (P.win v hv).1, (P.win v hv).2.1, hh⟩
    rw [e3, e4]
    exact ⟨⟨h1, key.1⟩, fun hf => (key.2 hf).trans (by rw [e0]), 0, le_rfl, zero_le_one, by rw [e1]; ring⟩

/-- **A look of `l`, not inside**: its new target is not inside, while `l'` is at home. -/
theorem look_out (P : Parts r α c b b' l l' g g' G X d h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n6 : 6 ≤ w.1.n) (hl : r.Looks t l) (h0 : 0 ≤ offs b (plc r α c t l).1)
    (k1 : (plc r α c t l').1 = b') (k2 : (plc r α c t l').2 = h) : 0 ≤ offs b (tgt r α c (t + 1) l).1 := by
  have D := O.duo
  by_cases hS : Snd w.1.col (plc r α c t) l
  · obtain ⟨z, -⟩ := in_of_snd D hS
    obtain ⟨v, hv, ov⟩ := P.off
    have := look_off (P.room D (offs_inj D.b0 ((le_antisymm z h0).trans (offs_base D.b0).symm)) k1) n6 (D.cells t) (k2.trans_le P.low) (P.win v hv).1 (P.win v hv).2.1 (by rw [k2]; exact ov)
      (D.look hl).2.2 (O.no_wait ht) hS
    rw [this, offs_base D.b0]
  · exact (le_min (by norm_num) h0).trans (D.symm.bad_mono hl ⟨P.no_home O ht, hS⟩).1

/-- **`Side` lasts** while `l'` is at home. -/
theorem side (P : Parts r α c b b' l l' g g' G X d h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n6 : 6 ≤ w.1.n) (k1 : (plc r α c t l').1 = b') (k2 : (plc r α c t l').2 = h)
    (S : Side r α c b l G X d h t) : Side r α c b l G X d h (t + 1) := by
  have D := O.duo
  rcases S with ⟨s1, s2⟩ | ⟨M, m1, m2, ⟨m3, m4⟩, f, hf, m5⟩ | S
  · left
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      refine ⟨?_, s2⟩
      show 0 ≤ offs b (_ + β * (_ - _))
      rw [offs_mix D.b0]
      nlinarith [mul_nonneg b0 s2, mul_nonneg (sub_nonneg.2 b1) s1]
    · exact ⟨by rw [e1]; exact s1, P.look_out O ht n6 hl s1 k1 k2⟩
  · rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · refine .inr (.inl ⟨M, m1, m2, ⟨?_, by rw [e2]; exact m4⟩, f, hf, m5⟩)
      rw [e1]
      exact (hull m3 (le_max_left _ (tgt r α c t l).2) m4 (le_max_right _ _) b0 b1).1
    rcases le_or_gt 0 (offs b (plc r α c t l).1) with z | z
    · exact .inl ⟨by rw [e1]; exact z, P.look_out O ht n6 hl z k1 k2⟩
    refine .inr (.inl ⟨M, m1, m2, ⟨by rw [e1]; exact m3, ?_⟩, f, hf, m5⟩)
    have z' : offs b' (plc r α c t l').1 ≤ 0 := by rw [k1, offs_base D.b0']
    by_cases hS : Snd w.1.col (plc r α c t) l
    · obtain ⟨hg, ⟨g1, -⟩, -⟩ := P.pair g (.inl rfl)
      refine look_high (X := X) (g := g) (SevenLastMono.team_in D z.le z') n6 (D.cells t) D.even (D.lead t) (D.lead' t) k1 (fun β p hp => ?_) (fun h => ?_) (by linarith) hT (P.no_home O ht) (O.no_wait ht) hS hg.1 m3
        (by linarith)
      · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [not_out D.b0 z.le, not_out D.b0' z']
      · rw [h, offs_base D.b0] at z; exact lt_irrefl _ z
    · obtain ⟨f1, ⟨-, f2⟩, -⟩ := P.win f hf
      unfold gap at f2
      rcases level_look D.n5 (D.lead t) D.b0 hT (P.no_home O ht) (O.no_wait ht) hS (by linarith) f1 (by linarith) with h | ⟨h, -⟩
      · rw [h]; exact m3
      · linarith
  · refine .inr (.inr fun i hi ho => ?_)
    have hi' := D.inner t hi
    rw [D.column (t + 1) hi'] at ho
    exact S i hi' ho

/-- Two leaders far outside stay there. -/
theorem far_next (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (h1 : 2 / 5 ≤ offs b' (plc r α c t l').1) (h2 : 2 / 5 ≤ offs b' (tgt r α c t l').1) :
    2 / 5 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    refine ⟨?_, h2⟩
    show _ ≤ offs b' (_ + β * (_ - _))
    rw [offs_mix D.b0']
    exact (hull h1 (le_max_left _ (offs b' (tgt r α c t l').1)) h2 (le_max_right _ _) b0 b1).1
  · rw [e1]
    exact ⟨h1, (le_min le_rfl h1).trans (D.bad_mono hl ⟨hH, SevenMixed.out_not_snd (D.lead' t) (by linarith) D.b0' l'⟩).1⟩

/-- **`Track` lasts.** -/
theorem track (P : Parts r α c b b' l l' g g' G X d h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hf : Inner w.1.n (plc r α c t f).1) (f1 : (plc r α c t f).2 < h - 3 / 4)
    (Q : Track r α c b b' l l' h t) : Track r α c b b' l l' h (t + 1) := by
  have D := O.duo
  have hH := P.no_home O ht
  rcases Q with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨⟨a1, a2⟩, a3, a4⟩ | ⟨⟨a1, a2⟩, a3, a4⟩
  rotate_left 3
  · exact .inr (.inr (.inr ⟨far_next D hH a1 a2, far_next D.symm hH a3 a4⟩))
  all_goals rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · refine .inl ⟨?_, by rw [e2]; exact a2⟩
    rw [e1]; show _ + β * (_ - _) = _; rw [a1, a2]; ring
  · have o1 : 0 < offs b' (plc r α c t l').1 := by rw [← e0]; exact P.way.1
    have hS := SevenMixed.out_not_snd (col := w.1.col) (D.lead' t) o1 D.b0' l'
    rcases le_or_gt (offs b' (plc r α c t l').1) (2 / 5) with o2 | o2
    · rcases level_look D.n5 (D.lead' t) D.b0' hT hH (O.no_wait ht) hS o2 hf (by linarith) with h1 | ⟨h1, β, p, hp, ne, h2⟩
      · exact .inl ⟨by rw [e1]; exact a1, h1.trans a1⟩
      · obtain ⟨rfl, rfl⟩ := (D.third hp).resolve_right fun h => ne h.1
        have h3 : 2 / 5 ≤ offs β (tgt r α c t p).1 := by
          have := P.turn.resolve_left (by rw [h2]; norm_num)
          rwa [h2, min_self] at this
        exact .inr (.inr (.inr ⟨far_next D hH h1.ge (by rw [e0]; exact h1.ge), far_next D.symm hH h2.ge h3⟩))
    · obtain ⟨W, -, -, o₁, h₁, β, b0, b1, hA, e3, e4, -⟩ := O.bad_look ht hl hH hS
      rcases hA with ⟨q1, -⟩ | ⟨q1, -⟩ | ⟨-, -, q1⟩ | ⟨-, -, q1, -⟩
      · linarith
      · linarith
      · exact .inl ⟨by rw [e1]; exact a1, by rw [e4, q1, a1]; ring⟩
      · exact .inr (.inl ⟨by rw [e1]; exact o2, by rw [e3, q1, sub_self, mul_zero, add_zero]; exact o2⟩)
  · refine .inr (.inl ⟨?_, by rw [e2]; exact a2⟩)
    rw [e1]
    show _ < offs b' (_ + β * (_ - _))
    rw [offs_mix D.b0']
    exact (lt_min a1 a2).trans_le (hull (min_le_left _ _) (le_max_left _ (offs b' (tgt r α c t l').1)) (min_le_right (offs b' (plc r α c t l').1) _) (le_max_right _ _) b0 b1).1
  · have hS := SevenMixed.out_not_snd (col := w.1.col) (D.lead' t) (by linarith) D.b0' l'
    obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, e3, e4, -⟩ := O.bad_look ht hl hH hS
    have hW := hW f hf
    rcases hA with ⟨q1, -⟩ | ⟨q1, -⟩ | ⟨q0, q1, q2⟩ | ⟨-, -, q1, -⟩
    · linarith
    · linarith
    · refine .inr (.inr (.inl ⟨⟨by rw [e1]; exact a1.le, ?_⟩, by rw [e1]; linarith, by rw [e4, q2]; linarith⟩))
      rw [e3, q1]
      exact (hull a1.le le_rfl le_rfl a1.le b0 b1).1
    · exact .inr (.inl ⟨by rw [e1]; exact a1, by rw [e3, q1, sub_self, mul_zero, add_zero]; exact a1⟩)
  · refine .inr (.inr (.inl ⟨far_next D hH a1 a2, ?_, by rw [e2]; exact a4⟩))
    rw [e1]
    show _ + β * (_ - _) ≤ _
    exact (hull (min_le_left _ (tgt r α c t l').2) a3 (min_le_right _ _) a4 b0 b1).2
  · have hS := SevenMixed.out_not_snd (col := w.1.col) (D.lead' t) (by linarith) D.b0' l'
    exact .inr (.inr (.inl ⟨far_next D hH a1 a2, by rw [e1]; exact a3, (D.bad_mono hl ⟨hH, hS⟩).2.trans a3⟩))

/-- **The state lasts**, while the start is open. -/
theorem next (P : Parts r α c b b' l l' g g' G X d h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n6 : 6 ≤ w.1.n) : Parts r α c b b' l l' g g' G X d h (t + 1) := by
  have D := O.duo
  have hH := P.no_home O ht
  have sm := P.small
  refine ⟨sm, P.gg, P.low, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hf, ⟨a1, a2⟩, a3, a4⟩ := P.pair i hi
    obtain ⟨-, h2, β, b0, b1, h3⟩ := P.foll O ht n6 hf.1 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have h4 : gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (tgt r α c t) X i := by unfold gap; rw [h2 hf]
    have h5 : gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + β * (gap w.1.col (tgt r α c t) X i - gap w.1.col (plc r α c t) X i) := by unfold gap; rw [h3]; ring
    rw [h4, h5]
    exact ⟨SevenLastHomeFar.free_same D (t + 1) hf, hull a1 a2 a3 a4 b0 b1, a3, a4⟩
  · obtain ⟨h1, h2, h3⟩ := P.win i hi
    exact ⟨D.inner (t + 1) h1, (P.foll O ht n6 h1 h2 h3).1⟩
  · refine P.calm.imp id fun ⟨⟨f, hf, ff, f1, f2⟩, Q⟩ => ?_
    obtain ⟨h1, h2, h3⟩ := P.win f hf
    obtain ⟨-, h4, β, b0, b1, h5⟩ := P.foll O ht n6 h1 h2 h3
    refine ⟨⟨f, hf, SevenLastHomeFar.free_same D (t + 1) ff, ?_, by rw [h4 ff]; exact f2⟩, P.track O ht h1 f1 Q⟩
    rw [h5]
    exact (hull (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _) b0 b1).2.trans_lt (max_lt f1 f2)
  · rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      show offs b (_ + β * (_ - _)) ≤ 0 ∨ min _ (offs b (_ + β * (_ - _))) ≤ _
      rw [offs_mix D.b0]
      exact turn_mix b0 b1 P.turn
    · rw [e1]
      rcases le_or_gt (offs b (plc r α c t l).1) 0 with z | z
      · exact .inl z
      · exact .inr (D.symm.bad_mono hl ⟨hH, SevenMixed.out_not_snd (D.lead t) z D.b0 l⟩).1
  · obtain ⟨o1, o2⟩ := P.way
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e1, e2]
      refine ⟨o1, ?_⟩
      rcases b0.eq_or_lt with rfl | b0
      · rw [show partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' from SevenRowGroups.part_zero]
        exact o2.imp id fun ⟨k1, k2, k3, S⟩ => ⟨k1, k2, k3, P.side O ht n6 k1 k2 S⟩
      · left
        show 0 < offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']
        have h0 : 0 ≤ offs b' (plc r α c t l').1 := by
          rcases o2 with h | ⟨h, -⟩
          · exact h.le
          · rw [h, offs_base D.b0']
        nlinarith [mul_pos b0 o1, mul_nonneg (sub_nonneg.2 b1) h0]
    · have h1 : 0 < offs b' (plc r α c t l').1 := by rw [← e0]; exact o1
      have hS := SevenMixed.out_not_snd (col := w.1.col) (D.lead' t) h1 D.b0' l'
      rw [e1]
      exact ⟨(lt_min (by norm_num) h1).trans_le (D.bad_mono hl ⟨hH, hS⟩).1, .inl h1⟩

end Parts

/-- **The start is over in time from `Parts`**, a statement on the state at `t` only, whatever the scheduler does after `t`. -/
theorem over_of_parts (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (P : Parts r α c b b' l l' g g' G X d h t) (hE : r.EpochsBetween (leaveEpochs J N) t T) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨t₁, ⟨t₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : t₁' ≤ t₁ := h1
  obtain ⟨t₂, ⟨t₂', E₂, h2⟩, hE⟩ := epochs_add 1 hE
  have h2 : t₂' ≤ t₂ := h2
  have h3 := epochs_le hE
  have h4 : t₁ ≤ t₂' := E₂.1
  have all : ∀ τ, t ≤ τ → τ ≤ T → Parts r α c b b' l l' g g' G X d h τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => P
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega) n6
  -- `l'` leaves within one epoch, and never comes back
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E₁ l'
  have out : ∀ τ, v ≤ τ → τ ≤ T → 0 < offs b' (plc r α c τ l').1 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact P.way.1
    | succ τ hτ ih =>
      intro h
      have h0 := ih (by omega)
      rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]
        show 0 < offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']
        have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_zero.2 h0) (neg_lt_zero.2 (all τ (by omega) (by omega)).way.1)
        linarith
      · rw [e1]; exact h0
  -- then no follower gets a new target, and `g` rests after one more epoch
  have mg := (P.pair g (.inl rfl)).1.1
  obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E₂ g
  have rest : ∀ τ, q ≤ τ → τ ≤ T → plc r α c τ g = plc r α c q g ∧ tgt r α c τ g = plc r α c q g := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, q4.trans q3.symm⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one τ g with ⟨γ, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
      · refine ⟨?_, e2.trans i2⟩
        rw [e1, i1, i2]; exact Prod.ext (by show _ + γ * (_ - _) = _; ring) (by show _ + γ * (_ - _) = _; ring)
      · have := SevenLastInsideOld.out_still O (by omega) (D.inner τ mg) hT (D.lead' τ) (out τ (by omega) (by omega))
        exact ⟨by rw [e1]; exact i1, this.trans i1⟩
  exact SevenLastHomeAlone.blind_over (g := g) (y := (plc r α c q g).2) (v := q) O hH hN hJ (D.inner 0 mg) (fun τ a1 a2 => (all τ (by omega) a2).no_home O a2)
    (fun τ a1 a2 _ => SevenMixed.out_not_snd (D.lead' τ) (out τ (by omega) a2) D.b0' l') (fun τ a1 a2 => by rw [(rest τ a1 a2).1, (rest τ a1 a2).2]; exact ⟨rfl, rfl⟩)
    (epochs_earlier (by omega) hE)

/-! ## 3. The first last step -/

/-- **A leader at home with its target strictly inside has it at most `1/3` lower**, at the first last step after a rest. -/
theorem aim_depth (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (N + 2 + 1) t T)
    (hx : (plc r α c t l').1 = b') (hz : offs b' (tgt r α c t l').1 < 0) : (plc r α c t l').2 - 1 / 3 ≤ (tgt r α c t l').2 := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  obtain ⟨s₀, st, k2, h0, k4⟩ := SevenLastOutsideOld.restRooted_upto K st first
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have L := SevenLooseReturn.loose_on (N := N) O hB hR (by linarith) hE k2.loose (fun v h1 h2 h => k4 v h1 h2 (SevenLooseInner.LastRise.last h))
  have zt : offs b' (plc r α c t l').1 = 0 := by rw [hx]; exact offs_base D.b0'
  rcases SevenLastOutsideOld.leg_or_rest D (congrFun h0 l') t st with h | ⟨u, su, ut, hl, e1, way⟩
  · rw [h, zt] at hz; exact absurd hz (lt_irrefl _)
  rw [e1] at hz ⊢
  obtain ⟨γ, g0, g1, ep⟩ := way t ut.le le_rfl
  have eo : offs b' (plc r α c u l').1 + γ * (offs b' (tgt r α c (u + 1) l').1 - offs b' (plc r α c u l').1) = 0 := by
    rw [← offs_mix D.b0', ← zt, ep]; rfl
  have hS : Snd w.1.col (plc r α c u) l' := by
    by_contra hS
    have h1 := (D.bad_mono hl ⟨(L u su ut.le).no_home D, hS⟩).1
    rcases min_le_iff.1 h1 with h1 | h1
    · linarith
    · nlinarith
  have hin := SevenLooseHalt.inside_of D hS
  have hp := hin b' l' (D.lead' u)
  have hg : γ = 0 := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos g0 hz.le
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 g1) hp
    exact (mul_eq_zero.1 (le_antisymm h1 (by linarith))).resolve_right hz.ne
  have e2 : plc r α c t l' = plc r α c u l' := by rw [ep, hg]; exact SevenRowGroups.part_zero
  rw [e2]
  have hx' : (plc r α c u l').1 = b' := e2 ▸ hx
  have tm := SevenLoosePending.team_le D hin
  have zb : (tgt r α c (u + 1) l').1 ≠ b' := fun h => by rw [h, offs_base D.b0'] at hz; exact lt_irrefl _ hz
  obtain ⟨q, hq, σ, s0, s1, ⟨-, a2⟩, -⟩ := SevenLooseInner.out_of tm (D.cells u) n6 D.even (D.lead' u) D.b0' D.step_pos (D.look hl).2.2 hS hin hx' (fun h => zb (by rw [h]; exact hx')) zb
  obtain ⟨-, d0, d1, -⟩ := (SevenLooseCut.sig_num tm D.even (D.lead' u).1 D.b0' hq).1
  have d2 : SevenSeenService.sigD w.1.col (plc r α c u) b' q ≤ 1 / 3 := by nlinarith [sq_nonneg (SevenLooseCut.inA w.1.col (plc r α c u) b' q)]
  rw [a2]
  nlinarith [mul_nonneg (sub_nonneg.2 s1) d0.le]

/-- **`OutLeft` with sturdy followers**: over in time, if two free followers on their rows have targets at most `d < 1/4` below; two sturdy followers have different colours, or a free sturdy one is more than `3/4` below `l'`; and `Side` holds
for the sturdy followers.  `sink` is what `at_step` gives. -/
theorem over_of_sturdy (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) (h : OutLeft r α c b b' l l' X t) (gg : g ≠ g') (small : d < 1 / 4)
    (pair : ∀ i, i = g ∨ i = g' → OnRow r α c b b' l l' X t i ∧ -d ≤ gap w.1.col (tgt r α c t) X i)
    (calm : (∃ u u', Sturdy r α c X t u ∧ Sturdy r α c X t u' ∧ w.1.col u ≠ w.1.col u') ∨
      ∃ f, Sturdy r α c X t f ∧ Free (plc r α c t) w.1.col b b' l l' f ∧ (plc r α c t f).2 < (plc r α c t l').2 - 3 / 4)
    (S : Side r α c b l (Sturdy r α c X t) X d (plc r α c t l').2 t) (hE : r.EpochsBetween (leaveEpochs J N) t T) : ∃ v ≤ T, Over r α c v := by
  have le0 : ∀ {i}, OnRow r α c b b' l l' X t i → gap w.1.col (tgt r α c t) X i ≤ 0 := fun {i} hi => by
    have h3 := sink i hi.1.1
    have h4 := hi.2
    unfold gap at h4 ⊢; linarith
  have d0 : 0 ≤ d := by linarith [(pair g (.inl rfl)).2, le0 (pair g (.inl rfl)).1]
  have wide : ∀ {y : Fin w.1.n → ℝ × ℝ} {i}, |gap w.1.col y X i| ≤ 1 / 4 → Win w.1.col y X d i := fun h => ⟨by linarith [(abs_le.1 h).1], (abs_le.1 h).2⟩
  refine over_of_parts (g := g) (g' := g') (G := Sturdy r α c X t) (X := X) (d := d) (h := (plc r α c t l').2) D n6 hF hH hN hJ
    ⟨small, gg, h.low, fun i hi => ?_, fun i hi => ⟨hi.1, wide hi.2.1, wide hi.2.2⟩, calm.imp id fun ⟨f, hf, ff, f1⟩ => ⟨⟨f, hf, ff, f1, (sink f hf.1).trans_lt f1⟩, .inl ⟨rfl, h.level⟩⟩,
      .inl (by rw [home, offs_base D.b0]), h.out, .inr ⟨home', rfl, h.level, S⟩⟩ hE
  obtain ⟨h1, h2⟩ := pair i hi
  exact ⟨h1.1, by rw [h1.2]; exact ⟨by linarith, le_rfl⟩, h2, le0 h1⟩

/-- **Places and targets near the rows: over in time**, at the first last step `t` after a rest, both leaders home, `OutLeft`; no foreign colour is read and there are no far old targets.  Nothing is asked of the target of `l`, and all
followers may have one colour. -/
theorem over_of_near (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (restEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) (own : ¬ Foreign r α c X t) (far : ¬ FarAims r α c X t) :
    ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E2 : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer E1 (by unfold SevenLooseReturn.outEpochs; omega)
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first E2
  have near := SevenLastHomeJoin.near_all D home home' R own far sink
  obtain ⟨g, g', gg, ⟨hg, hg'⟩, h1, h2⟩ := SevenLastHomeJoin.two_on D home home' R far
  obtain ⟨g₀, i₀, deep⟩ := h.deep
  have low := h.low
  have z0 : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have z0' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have tm := SevenLastMono.team_in D z0.le z0'.le
  have rowlow : ∀ j, Inner w.1.n (plc r α c t j).1 → (plc r α c t j).2 + 3 / 4 < (plc r α c t l').2 → rowOf w.1.col X j < (plc r α c t l').2 - 1 / 2 := fun j hj hd => by
    have := (abs_le.1 (near j hj).1).1
    unfold gap at this; linarith
  have st' : ∀ {j}, Inner w.1.n (plc r α c t j).1 → Sturdy r α c X t j := fun {j} hj => ⟨hj, near j hj⟩
  -- the state, from `calm` and `Side`
  have fin : ((∃ u u', Inner w.1.n (plc r α c t u).1 ∧ Inner w.1.n (plc r α c t u').1 ∧ w.1.col u ≠ w.1.col u') ∨ Free (plc r α c t) w.1.col b b' l l' g₀) →
      Side r α c b l (Sturdy r α c X t) X (-gap w.1.col (tgt r α c t) X g') (plc r α c t l').2 t → False := fun hc S => by
    refine hO (over_of_sturdy (g := g) (g' := g') (X := X) D (by omega) hF hH hN hJ home home' sink h gg (by linarith) (fun i hi => ?_)
      (hc.imp (fun ⟨u, u', hu, hu', hc⟩ => ⟨u, u', st' hu, st' hu', hc⟩) fun hf => ⟨g₀, st' i₀, hf, by linarith⟩) S (epochs_fewer hE (by unfold restEpochs; omega)))
    rcases hi with rfl | rfl
    · exact ⟨hg, by linarith⟩
    · exact ⟨hg', by linarith⟩
  by_cases hc : ∃ u u', Inner w.1.n (plc r α c t u).1 ∧ Inner w.1.n (plc r α c t u').1 ∧ w.1.col u ≠ w.1.col u'
  swap
  · -- all followers have one colour, so no leader has it, and all rows are low
    push Not at hc
    have hue : ∀ {b b' : ℝ} {l l' : Fin w.1.n}, Duo r α c e b b' l l' → w.1.col g₀ ≠ w.1.col l := fun {b b' l l'} D h => by
      have kind : ∀ j, Inner w.1.n (plc r α c t j).1 ∨ j = l ∨ j = l' := fun j => by
        rcases Settle.inner_or D.n5 (D.cells t) j with h | ⟨β, h⟩
        · exact .inl h
        · exact .inr ((D.third h).imp And.right And.right)
      have all : ∀ j, j ≠ l' → w.1.col j = w.1.col g₀ := fun j hj => by
        rcases kind j with h1 | h1 | h1
        · exact hc _ _ h1 i₀
        · rw [h1]; exact h.symm
        · exact absurd h1 hj
      obtain ⟨k, k1, k2⟩ := w.2.2.2 l'
      obtain ⟨u, u', hu⟩ := D.two
      have all' : ∀ j, w.1.col j = w.1.col g₀ := fun j => by
        by_cases hj : j = l'
        · rw [hj, ← k2]; exact all k k1
        · exact all j hj
      exact hu ((all' u).trans (all' u').symm)
    refine fin (.inr ⟨i₀, fun h => hue D h.1, fun h => hue D.symm h.1⟩) (.inr (.inr fun i _ _ => .inl ?_))
    obtain ⟨v, hv, vi⟩ : ∃ v, Inner w.1.n (plc r α c t v).1 ∧ v ≠ i := by
      by_cases h : g = i
      · exact ⟨g', hg'.1.1, fun h' => gg (h.trans h'.symm)⟩
      · exact ⟨g, hg.1.1, h⟩
    refine ⟨v, vi, st' hv, ?_⟩
    have := rowlow g₀ i₀ deep
    unfold rowOf at this ⊢
    rwa [hc v g₀ hv i₀]
  refine fin (.inl hc) ?_
  rcases le_or_gt 0 (offs b (tgt r α c t l).1) with aim | aim
  · exact .inl ⟨z0.ge, aim⟩
  by_cases hs : ∀ i, Inner w.1.n (plc r α c t i).1 → Own b (plc r α c t i).1 → ∃ v, v ≠ i ∧ Inner w.1.n (plc r α c t v).1 ∧ rowOf w.1.col X v < (plc r α c t l').2 - 1 / 2
  · exact .inr (.inr fun i hi ho => .inl ((hs i hi ho).imp fun v hv => ⟨hv.1, st' hv.2.1, hv.2.2⟩))
  -- `g₀` is the only follower with a low row, and it is in the half of `l`
  push Not at hs
  obtain ⟨i, hi, ho, hs⟩ := hs
  have only : ∀ j, Inner w.1.n (plc r α c t j).1 → rowOf w.1.col X j < (plc r α c t l').2 - 1 / 2 → j = i := fun j hj h => by
    by_contra hne; exact absurd h (not_lt.2 (hs j hne hj))
  obtain rfl := only g₀ i₀ (rowlow g₀ i₀ deep)
  rcases SevenLastHomeJoin.half_or_high O.symm n8 hH.symm hN (SevenLastHomeInside.rooted_symm K) st first E1 home' home aim (fun j hj => (near j hj).1) with k | ⟨k, -⟩
  · -- the half of `l` rests at the height of `l`, so another row is low too
    exfalso
    have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
    obtain ⟨j, hj, ne⟩ := Finset.exists_mem_ne (by omega : 1 < (halfOf (plc r α c t) b).card) g₀
    have ij := inner_of tm (mem_half.1 hj).1
    have e1 := (k j hj).1.trans (k g₀ (mem_half.2 ⟨i₀.foll, ho⟩)).1.symm
    exact ne (only j ij (rowlow j ij (by rw [e1]; exact deep)))
  · -- `l` is high, and stays so as long as it is inside
    have a1 := aim_depth O.symm (by omega) hH.symm hN (SevenLastHomeInside.rooted_symm K) st first E2 home aim
    have a2 : rowOf w.1.col X g₀ ≤ X - 5 / 2 := by
      obtain ⟨v, hv, ne⟩ : ∃ v, Inner w.1.n (plc r α c t v).1 ∧ v ≠ g₀ := by
        by_cases h : g = g₀
        · exact ⟨g', hg'.1.1, fun h' => gg (h.trans h'.symm)⟩
        · exact ⟨g, hg.1.1, h⟩
      have b1 := hs v ne hv
      have b2 := rowlow g₀ i₀ deep
      have b3 : 1 ≤ rk (palette w.1.col) (w.1.col v) := rk_pos (mem_palette w.1.col v)
      unfold rowOf row at b1 b2 ⊢
      have b4 : (rk (palette w.1.col) (w.1.col v) : ℝ) < rk (palette w.1.col) (w.1.col g₀) := by linarith
      have b4 : rk (palette w.1.col) (w.1.col v) < rk (palette w.1.col) (w.1.col g₀) := by exact_mod_cast b4
      have b5 : (2 : ℝ) ≤ rk (palette w.1.col) (w.1.col g₀) := by exact_mod_cast (by omega : 2 ≤ rk (palette w.1.col) (w.1.col g₀))
      linarith
    exact .inr (.inl ⟨X - 7 / 12, by linarith, by linarith, ⟨by linarith, by linarith⟩, g₀, st' i₀, by linarith⟩)

/-- **Item (1), the band, without a hypothesis on the target of `l`**: at a rooted first last step the start is over in time from `OutLeft` whenever its reason is not `Blocked`. -/
theorem over_of_band_rooted (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (restEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) (free : ¬ Blocked r α c b l X t) : ∃ v ≤ T, Over r α c v := by
  simp only [Blocked, not_or] at free
  exact over_of_near D n8 hF hH hN hJ K st first hE home home' R h free.1 free.2.1

/-- **Few near targets, smaller than `Sparse`**: at most one free follower on its row has its target less than `1/4` below it; or all sturdy followers have one colour, and no free one of them is more than `3/4` below `l'`. -/
def Thin (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  (∀ g g', OnRow r α c b b' l l' X t g → OnRow r α c b b' l l' X t g' → -(1 / 4) < gap w.1.col (tgt r α c t) X g → -(1 / 4) < gap w.1.col (tgt r α c t) X g' → g = g') ∨
    ((∀ u u', Sturdy r α c X t u → Sturdy r α c X t u' → w.1.col u = w.1.col u') ∧
      ∀ f, Sturdy r α c X t f → Free (plc r α c t) w.1.col b b' l l' f → (plc r α c t l').2 - 3 / 4 ≤ (plc r α c t f).2)

/-- **The target of `l` strictly inside, smaller than with `Lean`**: beside some follower `i` of the half of `l` all sturdy followers have one colour, and no row more than `1/2` below `l'`. -/
def Tight (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  offs b (tgt r α c t l).1 < 0 ∧ ∃ i, (Inner w.1.n (plc r α c t i).1 ∧ Own b (plc r α c t i).1) ∧ (∀ v, v ≠ i → Sturdy r α c X t v → (plc r α c t l').2 - 1 / 2 ≤ rowOf w.1.col X v) ∧
    ∀ v v', v ≠ i → v' ≠ i → Sturdy r α c X t v → Sturdy r α c X t v' → w.1.col v = w.1.col v'

/-- **What is left with the target of `l'` outside**: `OutLeft`; a foreign colour is read, or there are far old targets; and `Thin` or `Tight`. -/
structure OutFar (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : OutLeft r α c b b' l l' X t
  far : Foreign r α c X t ∨ FarAims r α c X t
  why : Thin r α c b b' l l' X t ∨ Tight r α c b l l' X t

/-- It is part of `OutRest`. -/
theorem OutFar.rest (h : OutFar r α c b b' l l' X t) : OutRest r α c b b' l l' X t :=
  ⟨h.old, h.why.imp (fun k => k.imp id And.left) fun ⟨k, i, _, _, k'⟩ => ⟨k, i, k'⟩⟩

/-- **Items (2) and (3)**: `OutLeft` at the first last step: over in time or `OutFar`. -/
theorem over_or_outFar (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (restEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) : (∃ v ≤ T, Over r α c v) ∨ OutFar r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold restEpochs leaveEpochs; omega))
  refine .inr ⟨h, ?_, ?_⟩
  · by_contra hf
    obtain ⟨own, far⟩ := not_or.1 hf
    exact hO (over_of_near D n8 hF hH hN hJ K st first hE home home' R h own far)
  by_contra hw
  obtain ⟨h1, h2⟩ := not_or.1 hw
  obtain ⟨h1, h3⟩ := not_or.1 h1
  push Not at h1
  obtain ⟨g, g', hg, hg', a1, a2, gg⟩ := h1
  have d1 := le_max_left (-gap w.1.col (tgt r α c t) X g) (-gap w.1.col (tgt r α c t) X g')
  have d2 := le_max_right (-gap w.1.col (tgt r α c t) X g) (-gap w.1.col (tgt r α c t) X g')
  refine hO (over_of_sturdy (g := g) (g' := g') (X := X) (d := max (-gap w.1.col (tgt r α c t) X g) (-gap w.1.col (tgt r α c t) X g')) D (by omega) hF hH hN hJ home home' sink h gg (max_lt (by linarith) (by linarith)) (fun i hi => ?_) ?_ ?_
    (epochs_fewer hE (by unfold restEpochs; omega)))
  · rcases hi with rfl | rfl
    · exact ⟨hg, by linarith⟩
    · exact ⟨hg', by linarith⟩
  · by_contra hc
    obtain ⟨c1, c2⟩ := not_or.1 hc
    push Not at c1 c2
    exact h3 ⟨fun u u' hu hu' => c1 u u' hu hu', c2⟩
  · rcases le_or_gt 0 (offs b (tgt r α c t l).1) with aim | aim
    · exact .inl ⟨by rw [home, offs_base D.b0], aim⟩
    refine .inr (.inr fun i hi ho => ?_)
    by_contra hc
    obtain ⟨c1, c2⟩ := not_or.1 hc
    push Not at c1 c2
    exact h2 ⟨aim, i, ⟨hi, ho⟩, c1, fun v v' k1 k2 k3 k4 => c2 v v' k1 k2 k3 k4⟩

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomeFar (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutFar r α c b b' l l' X t ∨ InRest r α c b b' l l' X t)

/-- It is part of `HomeRest`. -/
theorem HomeFar.rest (h : HomeFar r α c b b' l l' t) : HomeRest r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutFar.rest id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: at the first last step `t` after a rest the target of a leader is off its base column.  Then the start is over in time, or `HomeFar` holds at `t` for one of the leaders. -/
theorem over_or_homeFar (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (restEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeFar r α c b b' l l' t ∨ HomeFar r α c b' b l' l t := by
  rcases SevenLastHomeRest.over_or_homeRest D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact (over_or_outFar D n8 hF hH hN hJ K st first hE home home' R h.old).imp id fun h => .inl ⟨X, R, .inl h⟩
  · exact .inr (.inl ⟨X, R, .inr h⟩)
  · exact (over_or_outFar D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE home' home R h.old).imp id fun h => .inr ⟨X, R, .inl h⟩
  · exact .inr (.inr ⟨X, R, .inr h⟩)

end time

end SevenLastHomeOutRest

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
