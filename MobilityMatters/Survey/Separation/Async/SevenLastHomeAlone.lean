module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeStrip
public import MobilityMatters.Survey.Separation.Async.SevenRestsShared

@[expose] public section

/-!
# Even teams, a last step with both leaders on their base columns: the strip when no follower has the colour of `l`

Hub task 7809, after 7806 (`SevenLastHomeStrip.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

`SevenLastHomeStrip.over_of_strip` ends the start from the strip if some follower has the colour of `l` (`hue`).  Without such a follower both leaders have one colour, which only they have; a leader may then go up to the reading, and the
potential of that file fails.  **Here this case is closed** (`over_of_strip_alone`), and with it **the strip for any colours** (`over_of_lane`), from the state at `t` only, for even `n ≥ 8`.

## Why no potential is needed

* **Followers rest after one epoch.**  Nobody has the colour of a leader, so nobody calls one.  A follower that looks finds the others and itself exactly on their rows, and keeps its height (`Spot.foll`).
* **A good view of a leader** (`Spot.view`, `Spot.only`, `Spot.call`, `Spot.band`) is one of a final phase for one height `Z`.  Both leaders are on their base columns, between the lowest row and `Z`.  At most one follower is off its row,
  and it calls the leader that looks.
* **If the followers do not rest on their rows for one common height**, the same follower is off its row in every good view, and it can call one of the two leaders only.  The other one is blind for ever, and `SevenLastHomeFew.blind_ends`
  ends the start.
* **If they do, for `Z`**, let the *band* be the base column between the lowest row and `Z` (`Fit`).  A target of a leader off the band stays off it (`off_next`): its later looks are bad, and a bad look leads outside, or down from below the band, or
  straight down inside; from above `Z` it goes out at one height (`level`).  So this leader is blind for ever.  If no target leaves the band, all views are good after one more epoch, and `SevenSeenService.over_of_final` ends the start.

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders; `O : Opn` is `D` with a frame and a start that is not over up to `T`.  *Bounds* are `hF : IsFrame`, `hH : Low` (in the frame each
leader is at most `H` above each robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Short* is `hE` with `aloneEpochs J N size = 43 size + J + N + 6` epochs from `t` to `T`, *Long* the same with `stripEpochs J N size = 2 J · 43 size + N + 4`; `size`
(`SevenStartEnds.size`) depends on the start and `δ` only.

`Lane` at `t`, in full, is `SevenLastHomeStrip.Strip` without `hue`, for followers `g ≠ g'` (`gg`): `d < 1/4` (`small`); all places and targets of followers at most `1/4` from their rows (`near`); `g`, `g'` free, on their rows, with targets at most `d` below
and not above (`free`); two colours in the half of `l` (`mix`); `F` is the lowest row, or the row of `l'` while both leader colours occur among the followers (`floor`); `M` at most `1/2` above each row (`roof`); both leaders on their base
columns (`home`, `home'`); the target of `l` not strictly inside (`aim`); the target of `l'` not outside (`strip`); its way, the first point left out, `Gone` for `F`, `M` (`way`).

*Alone* is `K : Lone`, which does not change in the run: no follower has the colour of a leader (`alone`); `d < 1/4` (`small`); `g ≠ g'` are followers (`gg`, `mem`); two colours in the half of `l` (`mix`); `M` at most `1/2` above each row (`roof`).
*Quiet* is `S : Quiet` at a time, places and targets: all followers at most `1/4` from their rows (`near`); `g`, `g'` at most `d` below and not above (`pair`); `l` not inside (`side`); `l'` not inside, or not above `M` (`side'`).
*View* is `C : Spot`, the places of Quiet at one time with no leader outside, `n` even, `Team`; *Final* is `hp` (a leader) and `hF` (its final view for `Z`).

| Source: our seventh revision | Hypotheses | Status |
|---|---|---|
| **`over_of_lane`**: the strip, any colours | `D`, `8 ≤ n`, Bounds, `Lane` at `t`, Long | PROVED, over time |
| **`over_of_strip_alone`** | `D`, `8 ≤ n`, Bounds, `Lane` at `t`, `none` (no follower has the colour of `l`), Short | PROVED, over time |
| **`over_of_quiet`**: no row and no way is named, `l'` need not be low | `D`, `8 ≤ n`, Bounds, Alone, Quiet at `t`, Short | PROVED, over time |
| `Quiet.ends` | Quiet at `s`, `8 ≤ n`, `O`, Alone, `hH`, `hN`, `hJ`, Short from `s` | PROVED, over time: no such open run |
| `Quiet.next`, `Quiet.foll` | Quiet, `O`, Alone, `t ≤ T`; for `foll` `hi` (a follower) | PROVED, one step |
| `off_next` | `O`, `t ≤ T`, `hH` (no homecoming), `h0` (all followers on their rows for `Z`), `inn` (inside, `l'` is at most `3/4` above each follower), `hS` (a good view has it in the band), `h` (its target is off the band) | PROVED, one step |
| `blind_over` | `O`, `hH`, `hN`, `hJ`, `hg` (a follower), `calm` (no homecoming), `bl` (no good view of `l'`), `hy` (`g` rests at `y`), `J + N + 4` epochs | PROVED, over time: no such open run |
| `alone_of` | `D`, `h` (no follower has the colour of `l`) | PROVED |
| `Quiet.spot`, `Quiet.no_home`, `Lone.top` | Quiet, Alone; for `spot` also `D`, `z`, `z'` (no leader outside); for `top` Alone only | PROVED, one state |
| `level` | `n ≥ 5`, `hl` (a leader), `hT` (its look), `hH`, `hWt`, `hS` (no homecoming, no `WaitX`, no good view), `hW` (a follower at `W`), `h1` (less than `2/5` outside), `h2` (more than `3/4` above `W`) | PROVED, one look |
| `Spot.look`, `Spot.foll` | View, `hT` (the look), `hW` (no `WaitX`); for `look` `hp`, `hS : Snd`; for `foll` `hi` (a follower) | PROVED, one look |
| `Spot.view` | View, `hp` (a leader), `hS : Snd` | PROVED, one view |
| `Spot.call`, `Spot.only`, `Spot.some_right`, `Spot.reads`, `Spot.band` | View, Final; for `call`, `only` followers off their rows; for `reads` `h0` (all on their rows for `Z₀`); for `band` `homes` (both leaders at home), `hq` (a leader) | PROVED, one view |
| `Spot.no`, `Spot.free`, `Spot.lead_or`, `Spot.pane`, `Spot.calm` | View; for `pane` `h` (`l'` at `X - 1` or lower); for the first three `hf` (a follower) or `hp` (a leader) | PROVED, one state |
| `Spot`, `Lone`, `Quiet`, `Fit`, `aloneEpochs`, `Lane` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  `Spot.call` and `Spot.only` follow `SevenLastHomeStrip.Pane.call` and `Pane.two`, and `level` follows `SevenLastHomeWide.straight`.

**Not covered here.**

* **Whether a run reaches `Lane`** at a first last step, with or without a follower of the colour of `l`: no run and no state is given.
* **The other limits of the strip** stay as in `SevenLastHomeStrip.lean`: two free followers with targets at most `d < 1/4` below, all targets of followers within `1/4` of their rows, two colours in the half of `l`, and the target of `l` not strictly
  inside.  Outside the strip `over_of_quiet` allows a target of `l'` on its base column at any height, or outside, but only if no follower has the colour of a leader.
* **`n = 6`**, odd teams, and the cases A2.1 and C.  So the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeAlone

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy lev)
open SevenSeenOver (lev_gap)
open SevenSeenService (SeesFinal)
open SevenLooseBreak (Low Opn Rel)
open SevenLooseHalt (inner_of ne_of)
open SevenRowGroups (Fol fol_iff offs_base ne_zero)
open SevenReturns (offs_mix offs_end offs_inj)
open SevenLastFalls (Views rk_close)
open SevenLastHomeOld (shown_seen not_out in_of_snd)
open SevenLastHomeWide (Mem Mixed Nearest Floor Gone height straight same)
open SevenLastHomeFew (hull blind_ends)
open SevenLastHomeStrip (Free Pane stripEpochs over_of_strip)
open SevenRestsShared (Alone low not_fol rows_good)

/-! ## 1. One view -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β ρ X Z Z₀ d W : ℝ} {l l' i f f' p q g g' : Fin n} {z : ℝ × ℝ} {c : Fin m}

/-- **The places**, no leader outside: no follower has the colour of a leader (`alone`); every follower is at most `1/4` from its row under `X`, and `g`, `g'` are at most `d < 1/4` below theirs and not above; the half of `l` has two
colours; `l` is on its base column, and `l'` is on its own or at `X - 1` or lower. -/
structure Spot (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' g g' : Fin n) (X d : ℝ) : Prop where
  tm : Team x col e
  cells : Cells x e
  even : ¬ Odd n
  lead : Leads x b l
  lead' : Leads x b' l'
  ne : b ≠ b'
  inn : ∀ β p, Leads x β p → ¬ Outside β (x p).1
  alone : Alone e col
  near : ∀ i, Inner n (x i).1 → |gap col x X i| ≤ 1 / 4
  small : d < 1 / 4
  gg : g ≠ g'
  pair : ∀ i, i = g ∨ i = g' → Inner n (x i).1 ∧ -d ≤ gap col x X i ∧ gap col x X i ≤ 0
  mix : Mixed x col b
  home : (x l).1 = b
  side : (x l').1 = b' ∨ (x l').2 ≤ X - 1

namespace Spot

/-- No leader has the colour of a follower. -/
theorem no (C : Spot x col e b b' l l' g g' X d) (hf : Inner n (x f).1) (hp : Leads x β p) : col f ≠ col p :=
  C.alone p (not_fol C.tm.n5 C.cells hp) f ((fol_iff C.tm.n5 C.cells).2 hf)

theorem free (C : Spot x col e b b' l l' g g' X d) (hf : Inner n (x f).1) : Free x col b b' l l' f :=
  ⟨hf, fun h => C.no hf C.lead h.1, fun h => C.no hf C.lead' h.1⟩

theorem lead_or (C : Spot x col e b b' l l' g g' X d) (hp : Leads x β p) : (β = b ∧ p = l) ∨ (β = b' ∧ p = l') := by
  by_cases h : β = b
  · subst h; exact .inl ⟨rfl, C.tm.lead_one hp C.lead⟩
  · obtain rfl : β = b' := (SevenLastHomeWide.bases C.even C.lead.1 hp.1 (Ne.symm h)).trans (SevenLastHomeWide.bases C.even C.lead.1 C.lead'.1 C.ne).symm
    exact .inr ⟨rfl, C.tm.lead_one hp C.lead'⟩

/-- While `l'` is low the places are those of `SevenLastHomeStrip.Pane`, under the height `X - d`. -/
theorem pane (C : Spot x col e b b' l l' g g' X d) (h : (x l').2 ≤ X - 1) : Pane x col e b b' l l' g g' (X - d) d 0 := by
  have sh : ∀ j, gap col x (X - d) j = gap col x X j + d := fun j => by rw [SevenLastHomeFew.gap_shift (X := X)]; ring
  obtain ⟨i1, g1, g2⟩ := C.pair g (.inl rfl)
  obtain ⟨i2, g3, g4⟩ := C.pair g' (.inr rfl)
  have sm := C.small
  refine ⟨C.tm, C.even, C.lead, C.lead', C.ne, C.inn, C.free i1, C.free i2, C.gg, by linarith, by linarith, le_rfl, fun i hi => ?_, ?_, ?_, by linarith, C.mix, C.home⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 (C.near i hi)
    rw [sh]; exact ⟨by linarith, by linarith⟩
  · rw [sh]; exact ⟨by linarith, by linarith⟩
  · rw [sh]; exact ⟨by linarith, by linarith⟩

theorem calm (C : Spot x col e b b' l l' g g' X d) : ¬ ∃ H, HomeX x H :=
  Pane.no_home (X := X) (ε := 0) (by norm_num) C.mix fun i hi => by
    obtain ⟨h1, h2⟩ := abs_le.1 (C.near i hi); exact ⟨h1, by linarith⟩

/-- **A good view of a leader**: both leaders are on their base columns, and the view is one of a final phase. -/
theorem view (C : Spot x col e b b' l l' g g' X d) (hp : Leads x β p) (hS : Snd col x p) :
    (∀ ρ q, Leads x ρ q → (x q).1 = ρ) ∧ ∃ c ∈ palette col, ∃ Z, InFinal n (palette col) (seenBy col x p c) Z := by
  rcases C.side with hx | hx
  swap
  · have P := C.pane hx
    refine ⟨fun ρ q hq => ?_, ?_⟩
    · rcases C.lead_or hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [C.home, P.home_of_snd C.lead' P.low hp hS]
    · obtain ⟨c, hc, Z, -, -, hF, -⟩ := P.view hp hS
      exact ⟨c, hc, Z, hF⟩
  have homes : ∀ ρ q, Leads x ρ q → (x q).1 = ρ := fun ρ q hq => by
    rcases C.lead_or hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [C.home, hx]
  refine ⟨homes, ?_⟩
  obtain ⟨c, hc, -, Ξ, hI | hF⟩ := hS
  swap
  · exact ⟨c, hc, Ξ, hF⟩
  -- a service with both leaders at home: all followers are on their rows
  obtain ⟨S, -⟩ := SevenSeenService.serve_of C.tm hp hI
  have top : ∀ ρ q, Leads x ρ q → x q = (ρ, Ξ) := fun ρ q hq => by
    obtain ⟨f, hf, ho, s, -, -, -, -, -, ex, -⟩ := S.lead ρ q hq
    have hsig : (signalFor col x ρ Ξ f).1 ≠ ρ := SevenMixed.sig_off hq.1 (C.tm.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le _ _)
    have hx := homes ρ q hq
    rw [ex] at hx
    have h6 : ρ + s * ((signalFor col x ρ Ξ f).1 - ρ) = ρ := hx
    have hs : s = 0 := (mul_eq_zero.1 (by linarith : s * ((signalFor col x ρ Ξ f).1 - ρ) = 0)).resolve_right (sub_ne_zero.2 hsig)
    rw [ex, hs]; unfold onWay; simp
  have good : ∀ f, Inner n (x f).1 → (x f).2 = Ξ ∨ gap col x Ξ f = 0 := fun f hf => by
    rcases (S.foll f hf.foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, -, ρ, q, hq, ho, h1, -⟩
    · exact .inl h1
    · exact .inr (sub_eq_zero.2 h1)
    · exact absurd ((congrArg Prod.fst h1).symm.trans (homes ρ q hq)) (SevenMixed.sig_off hq.1 (C.tm.onCol hf.foll) ho hf.foll (rk_pos (mem_palette col f)) (rk_le _ _))
  have r0 := height col x X
  have rΞ := height col x Ξ
  have rk1 : ∀ j, (1 : ℝ) ≤ rk (palette col) (col j) := fun j => by exact_mod_cast rk_pos (mem_palette col j)
  have mixd : ∀ u u', Inner n (x u).1 → Inner n (x u').1 → (x u).2 = Ξ → gap col x Ξ u' = 0 → False := fun u u' hu hu' h h' => by
    have a1 := abs_le.1 (C.near u hu)
    have a2 := abs_le.1 (C.near u' hu')
    linarith [r0 u, r0 u', rΞ u', rk1 u, a1.1, a1.2, a2.1, a2.2]
  have right : ∀ f, Inner n (x f).1 → gap col x Ξ f = 0 := by
    obtain ⟨u, u', hu, hu', hne⟩ := C.mix
    have one : gap col x Ξ u = 0 := by
      refine (good u hu.1).resolve_left fun h => ?_
      rcases good u' hu'.1 with h' | h'
      · refine hne (rk_close (mem_palette col u) (mem_palette col u') (abs_lt.2 ?_))
        have a1 := abs_le.1 (C.near u hu.1)
        have a2 := abs_le.1 (C.near u' hu'.1)
        constructor <;> linarith [r0 u, r0 u', a1.1, a1.2, a2.1, a2.2]
      · exact mixd u u' hu.1 hu'.1 h h'
    exact fun f hf => (good f hf).resolve_left fun h => mixd f u hf hu.1 h one
  refine ⟨c, hc, Ξ, fun q hq hf => ?_, fun ρ hρ q hq hw => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    have h0 : off (palette col) Ξ (x j, if j = p then c else col j) = 0 := by
      rw [ite_eq_right (ne_of C.tm hf hp)]; exact right j (inner_of C.tm hf)
    show |off (palette col) Ξ (x j, if j = p then c else col j)| ≤ 1 / 4 ∧ (off (palette col) Ξ (x j, if j = p then c else col j) ≠ 0 → _)
    rw [h0]
    exact ⟨by norm_num, fun h => absurd rfl h⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact .inr (.inl (top ρ j ⟨hρ, hw⟩))

/-- **A follower off its row in a final view of a leader** calls this leader, which takes the colour of the follower for its own. -/
theorem call (C : Spot x col e b b' l l' g g' X d) (hp : Leads x β p) (hF : InFinal n (palette col) (seenBy col x p c) Z) (hf : Inner n (x f).1) (h : gap col x Z f ≠ 0) :
    c = col f ∧ (∀ k, Inner n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β|) ∧ ((gap col x Z f < 0 ∧ Own β (x f).1) ∨ (0 < gap col x Z f ∧ ¬ Own β (x f).1)) := by
  have hl := lev_gap (col := col) (x := x) (i := f) (Ξ := Z)
  obtain ⟨β', q, hq, hcq, hcl, hd⟩ := SevenSeenInside.final_off hF hf (ne_of C.tm hf.foll hp) fun h' => h (by linarith)
  by_cases hqp : q = p
  · subst hqp
    rw [ite_eq_left rfl] at hcq
    obtain rfl := C.tm.lead_base hq hp
    exact ⟨hcq, fun k hk hc => hcl k (ne_of C.tm hk.foll hp) hk hc, hd.imp (fun h => ⟨by linarith [h.1], h.2⟩) fun h => ⟨by linarith [h.1], h.2⟩⟩
  · rw [ite_eq_right hqp] at hcq
    exact absurd hcq.symm (C.no hf hq)

/-- **At most one follower is off its row** in a final view of a leader. -/
theorem only (C : Spot x col e b b' l l' g g' X d) (hp : Leads x β p) (hF : InFinal n (palette col) (seenBy col x p c) Z) (hf : Inner n (x f).1) (hf' : Inner n (x f').1)
    (h : gap col x Z f ≠ 0) (h' : gap col x Z f' ≠ 0) : f = f' := by
  obtain ⟨c1, k1, -⟩ := C.call hp hF hf h
  obtain ⟨c2, k2, -⟩ := C.call hp hF hf' h'
  exact C.tm.foll_inj hf.foll hf'.foll (dist_one C.even hp.1 (C.tm.onCol hf.foll) (C.tm.onCol hf'.foll) (le_antisymm (k1 f' hf' (c2.symm.trans c1)) (k2 f hf (c1.symm.trans c2))))

/-- Some follower is exactly on its row in a final view of a leader. -/
theorem some_right (C : Spot x col e b b' l l' g g' X d) (hp : Leads x β p) (hF : InFinal n (palette col) (seenBy col x p c) Z) : ∃ f, Inner n (x f).1 ∧ gap col x Z f = 0 := by
  obtain ⟨u, u', hu, hu', hne⟩ := C.mix
  by_cases h : gap col x Z u = 0
  · exact ⟨u, hu.1, h⟩
  by_cases h' : gap col x Z u' = 0
  · exact ⟨u', hu'.1, h'⟩
  exact absurd (congrArg col (C.only hp hF hu.1 hu'.1 h h')) hne

/-- **If all followers are on their rows for `Z₀`, a final view of a leader reads `Z₀`.** -/
theorem reads (C : Spot x col e b b' l l' g g' X d) (hp : Leads x β p) (hF : InFinal n (palette col) (seenBy col x p c) Z) (h0 : ∀ f, Inner n (x f).1 → gap col x Z₀ f = 0) : Z = Z₀ := by
  obtain ⟨f, hf, h⟩ := C.some_right hp hF
  have h1 := h0 f hf
  rw [SevenLastHomeFew.gap_shift (X := Z₀)] at h
  linarith

/-- **The places of the leaders in a final view**: at home between the lowest row and the reading. -/
theorem band (C : Spot x col e b b' l l' g g' X d) (homes : ∀ ρ q, Leads x ρ q → (x q).1 = ρ) (hp : Leads x β p) (hF : InFinal n (palette col) (seenBy col x p c) Z) (hq : Leads x ρ q) :
    low col Z ≤ (x q).2 ∧ (x q).2 ≤ Z := by
  have top : ∀ a, row Z (rk (palette col) a) ≤ Z := fun a => by
    have : (0 : ℝ) ≤ rk (palette col) a := Nat.cast_nonneg _
    unfold row; linarith
  have lo : ∀ a, low col Z ≤ row Z (rk (palette col) a) := fun a => SevenLastHomeWide.row_le a
  have hZ : low col Z ≤ Z := (lo c).trans (top c)
  rcases SevenSeenOver.home_place C.tm (fun f hf => ne_of C.tm hf hp) hF hq (homes ρ q hq) with ⟨h, -⟩ | h | ⟨h1, h2, -⟩ | ⟨-, h1, h2⟩
  · rw [h]; exact ⟨lo _, top _⟩
  · rw [h]; exact ⟨hZ, le_rfl⟩
  · exact ⟨(lo _).trans h1, h2⟩
  · exact ⟨h1, h2⟩

/-- **A *Look* of a leader with a good view leaves it on its base column.** -/
theorem look (C : Spot x col e b b' l l' g g' X d) (hp : Leads x β p) {s : ℝ} (hT : Turn col x p s z) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x p) : z.1 = β := by
  obtain ⟨homes, c, hc, Z, hF⟩ := C.view hp hS
  obtain ⟨f, hf, h0⟩ := C.some_right hp hF
  obtain ⟨zt, γ, -, -, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even hp hT C.calm hW C.inn hc hF ⟨f, hf.foll, h0⟩
  have h1 : zt.1 = β := by
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]
    · exact h
  rw [ez]; unfold partWay; simp only [h1, homes β p hp]; ring

/-- **A *Look* of a follower keeps its height**: it finds the others and itself on their rows, as nobody calls a leader. -/
theorem foll (C : Spot x col e b b' l l' g g' X d) (hi : Inner n (x i).1) {s : ℝ} (hT : Turn col x i s z) (hW : ¬ ∃ H, WaitX x H) : z.2 = (x i).2 := by
  rcases C.side with hx | hx
  swap
  · exact ((C.pane hx).foll hi hT hW).2 (C.free hi)
  have homes : ∀ ρ q, Leads x ρ q → (x q).1 = ρ := fun ρ q hq => by
    rcases C.lead_or hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [C.home, hx]
  rcases SevenLastFalls.look_read C.tm C.even hi.foll hT homes with h | ⟨a, Z, V, γ, s, -, -, ez, -, hcall⟩
  · exact congrArg Prod.snd h
  obtain ⟨j, ji, hj, j1, j2⟩ : ∃ j, j ≠ i ∧ Inner n (x j).1 ∧ -d ≤ gap col x X j ∧ gap col x X j ≤ 0 := by
    by_cases h : g = i
    · exact ⟨g', fun h' => C.gg (h.trans h'.symm), C.pair g' (.inr rfl)⟩
    · exact ⟨g, h, C.pair g (.inl rfl)⟩
  have j0 : gap col x Z j = 0 := by
    by_contra h
    obtain ⟨ρ, q, hq, hc, -⟩ := (V.others j ji hj.foll).2 h
    exact C.no hj hq hc.symm
  rw [SevenLastHomeFew.gap_shift (X := X)] at j0
  have sm := C.small
  have ea : a = col i := by
    obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
    obtain ⟨n1, n2⟩ := abs_le.1 (C.near i hi)
    have r0 := height col x X i
    unfold row at o1 o2
    exact rk_close V.mem (mem_palette col i) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have s0 : s = 0 := by
    by_contra h
    obtain ⟨ρ, q, hq, hc, -⟩ := hcall h
    exact C.no hi hq (hc.trans ea).symm
  have o0 : (x i).2 - row Z (rk (palette col) a) = 0 := by
    by_contra h
    obtain ⟨ρ, q, hq, hc, -⟩ := V.own.2 h
    exact C.no hi hq (hc.trans ea).symm
  rw [ez, s0, add_zero, show row Z (rk (palette col) a) - (x i).2 = 0 by linarith, mul_zero, add_zero]

end Spot

/-- **A break that begins on the base column, or inside, more than `3/4` above the lowest follower keeps its height**: the leader goes out. -/
theorem level (hn : 5 ≤ n) (hl : Leads x b i) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i)
    (hW : ∃ g, Inner n (x g).1 ∧ (x g).2 = W) (h1 : offs b (x i).1 < 2 / 5) (h2 : W + 3 / 4 < (x i).2) : z.2 = (x i).2 := by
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
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h, -⟩⟩⟩
  · exact absurd h h1.ne
  · rw [hz]; unfold partWay; simp only; ring
  · rw [hz]; unfold partWay; simp only; ring
  · exact absurd ⟨h1, hw⟩ h

end static

/-! ## 2. Over time -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' i p : Fin w.1.n}
  {s t u v T N J : ℕ} {H X F M y β d Z : ℝ}

/-- **What does not change in the run**: no follower has the colour of a leader; two followers `g ≠ g'`; two colours in the half of `l`; `M` is at most `1/2` above each row under `X`. -/
structure Lone (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b : ℝ) (g g' : Fin w.1.n) (X d M : ℝ) : Prop where
  alone : Alone e w.1.col
  small : d < 1 / 4
  gg : g ≠ g'
  mem : ∀ i, i = g ∨ i = g' → Inner w.1.n (plc r α c 0 i).1
  mix : ∀ t, Mixed (plc r α c t) w.1.col b
  roof : ∀ i, Inner w.1.n (plc r α c 0 i).1 → M ≤ rowOf w.1.col X i + 1 / 2

/-- **The state that lasts**, places and targets: every follower at most `1/4` from its row under `X`, `g` and `g'` at most `d` below theirs and not above; `l` not inside; `l'` not inside, or not above `M`. -/
structure Quiet (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (X d M : ℝ) (t : ℕ) : Prop where
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X i| ≤ 1 / 4
  pair : ∀ i, i = g ∨ i = g' → (-d ≤ gap w.1.col (plc r α c t) X i ∧ gap w.1.col (plc r α c t) X i ≤ 0) ∧ (-d ≤ gap w.1.col (tgt r α c t) X i ∧ gap w.1.col (tgt r α c t) X i ≤ 0)
  side : 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1
  side' : (0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1) ∨ ((plc r α c t l').2 ≤ M ∧ (tgt r α c t l').2 ≤ M)

theorem Lone.top (K : Lone r α c e b g g' X d M) : M ≤ X - 1 := by
  linarith [K.roof g (K.mem g (.inl rfl)), rowOf_le w.1.col X g]

/-- While no leader is outside the places are those of `Spot`. -/
theorem Quiet.spot (S : Quiet r α c b b' l l' g g' X d M t) (D : Duo r α c e b b' l l') (K : Lone r α c e b g g' X d M) (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) :
    Spot (plc r α c t) w.1.col e b b' l l' g g' X d := by
  refine ⟨SevenLastMono.team_in D z z', D.cells t, D.even, D.lead t, D.lead' t, D.ne, fun β p hp => ?_, K.alone, fun i hi => (S.near i hi).1, K.small, K.gg,
    fun i hi => ⟨D.inner t (K.mem i hi), (S.pair i hi).1⟩, K.mix t, offs_inj D.b0 ((le_antisymm z S.side.1).trans (offs_base D.b0).symm), ?_⟩
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [not_out D.b0 z, not_out D.b0' z']
  · rcases S.side' with h | h
    · exact .inl (offs_inj D.b0' ((le_antisymm z' h.1).trans (offs_base D.b0').symm))
    · exact .inr (h.1.trans K.top)

theorem Quiet.no_home (S : Quiet r α c b b' l l' g g' X d M t) (K : Lone r α c e b g g' X d M) : ¬ ∃ H, HomeX (plc r α c t) H :=
  Pane.no_home (X := X) (ε := 0) (by norm_num) (K.mix t) fun i hi => by
    obtain ⟨h1, h2⟩ := abs_le.1 (S.near i hi).1; exact ⟨h1, by linarith⟩

/-- **One event for a follower**: it goes on, and the height of its target does not change. -/
theorem Quiet.foll (S : Quiet r α c b b' l l' g g' X d M t) (O : Opn r α c e b b' l l' T) (K : Lone r α c e b g g' X d M) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1) :
    (tgt r α c (t + 1) i).2 = (tgt r α c t i).2 ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by
  have D := O.duo
  rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact ⟨by rw [e2], β, b0, b1, by rw [e1]; rfl⟩
  · refine ⟨?_, 0, le_rfl, zero_le_one, by rw [e1]; ring⟩
    rw [e0]
    rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
    · rw [SevenLastInsideOld.out_still O ht hi hT (D.lead t) z]
    rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
    · rw [SevenLastInsideOld.out_still O ht hi hT (D.lead' t) z']
    exact (S.spot D K z z').foll hi hT (O.no_wait ht)

/-- **`Quiet` lasts**, while the start is open. -/
theorem Quiet.next (S : Quiet r α c b b' l l' g g' X d M t) (O : Opn r α c e b b' l l' T) (K : Lone r α c e b g g' X d M) (ht : t ≤ T) : Quiet r α c b b' l l' g g' X d M (t + 1) := by
  have D := O.duo
  have hH := S.no_home K
  have go : ∀ {i}, Inner w.1.n (plc r α c t i).1 → gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (tgt r α c t) X i ∧
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + β * (gap w.1.col (tgt r α c t) X i - gap w.1.col (plc r α c t) X i) := fun {i} hi => by
    obtain ⟨h1, β, b0, b1, h2⟩ := S.foll O K ht hi
    unfold gap
    exact ⟨by rw [h1], β, b0, b1, by rw [h2]; ring⟩
  have mixo : ∀ {ρ : ℝ} {P Q : ℝ × ℝ} {β : ℝ}, ρ ≠ 0 → 0 ≤ β → β ≤ 1 → 0 ≤ offs ρ P.1 → 0 ≤ offs ρ Q.1 → 0 ≤ offs ρ (partWay P Q β).1 := fun {ρ P Q β} hρ b0 b1 h1 h2 => by
    show 0 ≤ offs ρ (P.1 + β * (Q.1 - P.1))
    rw [offs_mix hρ]
    nlinarith [mul_nonneg b0 h2, mul_nonneg (sub_nonneg.2 b1) h1]
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · have hi := D.inner t hi
    obtain ⟨h1, β, b0, b1, h2⟩ := go hi
    obtain ⟨n1, n2⟩ := S.near i hi
    rw [h1, h2]
    obtain ⟨a1, a2⟩ := abs_le.1 n1
    obtain ⟨a3, a4⟩ := abs_le.1 n2
    exact ⟨abs_le.2 (hull a1 a2 a3 a4 b0 b1), n2⟩
  · obtain ⟨h1, β, b0, b1, h2⟩ := go (D.inner t (K.mem i hi))
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := S.pair i hi
    rw [h1, h2]
    exact ⟨hull a1 a2 a3 a4 b0 b1, a3, a4⟩
  · obtain ⟨s1, s2⟩ := S.side
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e1, e2]; exact ⟨mixo D.b0 b0 b1 s1 s2, s2⟩
    · rw [e1]
      refine ⟨s1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l
      · obtain ⟨z, z'⟩ := in_of_snd D hS
        rw [(S.spot D K z z').look (D.lead t) hT (O.no_wait ht) hS, offs_base D.b0]
      · exact (le_min (by norm_num) s1).trans (D.symm.bad_mono hl ⟨hH, hS⟩).1
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e1, e2]
      refine S.side'.imp (fun ⟨s1, s2⟩ => ⟨mixo D.b0' b0 b1 s1 s2, s2⟩) fun ⟨s1, s2⟩ => ⟨?_, s2⟩
      show _ + β * (_ - _) ≤ M
      nlinarith [mul_nonneg b0 (sub_nonneg.2 s2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 s1)]
    · rw [e1]
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · obtain ⟨z, z'⟩ := in_of_snd D hS
        have C := S.spot D K z z'
        refine .inl ⟨?_, ?_⟩
        · rw [(C.view (D.lead' t) hS).1 _ _ (D.lead' t), offs_base D.b0']
        · rw [C.look (D.lead' t) hT (O.no_wait ht) hS, offs_base D.b0']
      · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
        exact S.side'.imp (fun ⟨s1, _⟩ => ⟨s1, (le_min (by norm_num) s1).trans m1⟩) fun ⟨s1, _⟩ => ⟨s1, m2.trans s1⟩

/-- **A leader that is blind for ever ends the start**, beside a follower that rests. -/
theorem blind_over (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hg : Inner w.1.n (plc r α c 0 g).1)
    (calm : ∀ τ, v ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H) (bl : ∀ τ, v ≤ τ → τ ≤ T → r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l')
    (hy : ∀ τ, v ≤ τ → τ ≤ T → (plc r α c τ g).2 = y ∧ (tgt r α c τ g).2 = y) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) v T) : False := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hvT := epochs_le hE
  have hrel := ((hR v hvT).2 g (D.inner v hg)).2.1
  rw [(hy v le_rfl hvT).1] at hrel
  have h1 : -(1 / 3) ≤ offs b' (tgt r α c v l').1 := by
    by_contra h
    have h := not_le.1 h
    have hp : Leads (tgt r α c v) b' l' := Settle.same_lead D.n5 (D.cells v) (fun j => ((D.stay v).2 j).2) (D.lead' v)
    obtain ⟨h1, h2⟩ := abs_lt.1 (SevenSeenOver.inside_abs D.b0' hp.2 (not_out D.b0' (by linarith)))
    rw [offs_end D.b0'] at h
    rcases sign_cases D.b0' with hs | hs <;> rw [hs] at h <;> linarith
  refine blind_ends (g := g) (y := y) O hB hR (N := N) (by linarith) hg J v calm bl (fun τ m1 m2 => ?_) ?_ hE
  · obtain ⟨h2, h3⟩ := hy τ m1 m2
    rw [h2, h3]; exact ⟨⟨le_rfl, by linarith⟩, le_rfl⟩
  · linarith

/-- **In the band**: on the base column between the lowest row and `Z`. -/
def Fit (col : Fin w.1.n → Fin w.1.m) (Z β : ℝ) (q : ℝ × ℝ) : Prop := q.1 = β ∧ low col Z ≤ q.2 ∧ q.2 ≤ Z

/-- **A target off the band stays off it**, if all followers are on their rows for `Z` and a good view has the leader in the band. -/
theorem off_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (h0 : ∀ i, Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) Z i = 0)
    (inn : offs b' (plc r α c t l').1 < 0 → ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t l').2 ≤ (plc r α c t i).2 + 3 / 4)
    (hS : Snd w.1.col (plc r α c t) l' → Fit w.1.col Z b' (plc r α c t l')) (h : ¬ Fit w.1.col Z b' (tgt r α c t l')) : ¬ Fit w.1.col Z b' (tgt r α c (t + 1) l') := by
  have D := O.duo
  rcases D.one t l' with ⟨-, -, -, -, e2⟩ | ⟨hl, e0, -, hT⟩
  · rw [e2]; exact h
  rw [e0] at h
  have hS : ¬ Snd w.1.col (plc r α c t) l' := fun h' => h (hS h')
  obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
  obtain ⟨W, ⟨f, hf, hfW⟩, hlo, -⟩ := O.bad_look ht hl hH hS
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hW : W ≤ Z - 3 / 2 := by
    have := h0 f hf
    have := rowOf_le w.1.col Z f
    unfold gap at *; linarith
  have hlow : low w.1.col Z = Z - ((palette w.1.col).card + 1 / 2) := rfl
  rintro ⟨f1, f2, f3⟩
  have o1 : offs b' (tgt r α c (t + 1) l').1 = 0 := by rw [f1, offs_base D.b0']
  rcases lt_trichotomy (offs b' (plc r α c t l').1) 0 with ho | ho | ho
  · by_cases deep : (plc r α c t l').2 ≤ W - 2 * (palette w.1.col).card - 2
    · linarith
    · have h3 := straight D.n5 (D.lead' t) hT hH (O.no_wait ht) hS ⟨f, hf, hfW⟩ hlo (by linarith) (by rw [← hfW]; exact inn ho f hf) (not_le.1 deep)
      rw [h3] at o1; linarith
  · have hx : (plc r α c t l').1 = b' := offs_inj D.b0' (ho.trans (offs_base D.b0').symm)
    by_cases h1 : low w.1.col Z ≤ (plc r α c t l').2
    · have h2 : Z < (plc r α c t l').2 := not_le.1 fun h2 => h ⟨hx, h1, h2⟩
      have h3 := level D.n5 (D.lead' t) hT hH (O.no_wait ht) hS ⟨f, hf, hfW⟩ (by rw [ho]; norm_num) (by linarith)
      linarith
    · exact h1 (f2.trans m2)
  · have := (lt_min (by norm_num) ho).trans_le m1
    linarith

/-- How many epochs it takes when no follower has the colour of `l`: `J`, `N` are as in `over_of_strip`, `S` is `SevenStartEnds.size`. -/
def aloneEpochs (J N S : ℕ) : ℕ := 1 + (1 + (43 * S + (J + (N + 2 + 1) + 1)))

/-- **From a `Quiet` state an open run has fewer than `43 · size + J + N + 6` epochs**, if no follower has the colour of a leader; even `n ≥ 8`. -/
theorem Quiet.ends (S : Quiet r α c b b' l l' g g' X d M s) (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (K : Lone r α c e b g g' X d M) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (aloneEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  have hg := K.mem g (.inl rfl)
  obtain ⟨u, E0, hE⟩ := epochs_add 1 hE
  have hsu := epochs_le E0
  have huT := epochs_le hE
  obtain ⟨u₀, E0, hu₀⟩ := E0
  have hu₀ : u₀ ≤ u := hu₀
  have und : ∀ t, s ≤ t → t ≤ T → Quiet r α c b b' l l' g g' X d M t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => (ih (by omega)).next O K (by omega)
  -- the followers go where they went at `s`, and rest after one epoch
  have aims : ∀ i, Inner w.1.n (plc r α c 0 i).1 → ∀ t, s ≤ t → t ≤ T → (tgt r α c t i).2 = (tgt r α c s i).2 := by
    intro i hi t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ t ht ih => exact fun h => ((und t ht (by omega)).foll O K (by omega) (D.inner t hi)).1.trans (ih (by omega))
  have rests : ∀ i, Inner w.1.n (plc r α c 0 i).1 → ∀ t, u ≤ t → t ≤ T → (plc r α c t i).2 = (tgt r α c s i).2 := by
    intro i hi
    obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E0 i
    have key : ∀ t, v ≤ t → t ≤ T → (plc r α c t i).2 = (tgt r α c s i).2 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; rw [v3]
      | succ t ht ih =>
        intro h
        obtain ⟨-, β, -, -, h2⟩ := (und t (by omega) (by omega)).foll O K (by omega) (D.inner t hi)
        rw [h2, ih (by omega), aims i hi t (by omega) (by omega)]; ring
    exact fun t h1 h2 => key t (by omega) h2
  have calm : ∀ τ, s ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ m1 m2 => (und τ m1 m2).no_home K
  have hy : ∀ τ, u ≤ τ → τ ≤ T → (plc r α c τ g).2 = (tgt r α c s g).2 ∧ (tgt r α c τ g).2 = (tgt r α c s g).2 := fun τ m1 m2 =>
    ⟨rests g hg τ m1 m2, aims g hg τ (by omega) m2⟩
  -- one blind leader is enough
  have stop : ∀ v, u ≤ v → r.EpochsBetween (J + (N + 2 + 1) + 1) v T →
      ((∀ τ, v ≤ τ → τ ≤ T → r.Looks τ l → ¬ Snd w.1.col (plc r α c τ) l) ∨ ∀ τ, v ≤ τ → τ ≤ T → r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l') → False := by
    intro v hv E h
    rcases h with h | h
    · exact blind_over O.symm hH.symm hN hJ hg (fun τ m1 m2 => calm τ (by omega) m2) h (fun τ m1 m2 => hy τ (by omega) m2) E
    · exact blind_over O hH hN hJ hg (fun τ m1 m2 => calm τ (by omega) m2) h (fun τ m1 m2 => hy τ (by omega) m2) E
  have spot : ∀ {τ p}, u ≤ τ → τ ≤ T → Snd w.1.col (plc r α c τ) p → Spot (plc r α c τ) w.1.col e b b' l l' g g' X d := fun {τ p} m1 m2 hS => by
    obtain ⟨z, z'⟩ := in_of_snd D hS
    exact (und τ (by omega) m2).spot D K z z'
  by_cases al : ∃ Z, ∀ i, Inner w.1.n (plc r α c 0 i).1 → (tgt r α c s i).2 = rowOf w.1.col Z i
  swap
  · -- one follower is off its row for ever, and it can call one leader only
    refine stop u le_rfl (epochs_fewer hE (by omega)) ?_
    by_contra hn
    push Not at hn
    obtain ⟨⟨t₁, a1, a2, -, S1⟩, t₂, a3, a4, -, S2⟩ := hn
    have C1 := spot a1 a2 S1
    have C2 := spot a3 a4 S2
    obtain ⟨-, c₁, -, Z₁, F1⟩ := C1.view (D.lead t₁) S1
    obtain ⟨-, c₂, -, Z₂, F2⟩ := C2.view (D.lead' t₂) S2
    have off : ∀ Z, ∃ i, Inner w.1.n (plc r α c 0 i).1 ∧ (tgt r α c s i).2 ≠ rowOf w.1.col Z i := fun Z => by
      by_contra h
      push Not at h
      exact al ⟨Z, h⟩
    have g1 : ∀ Z i, Inner w.1.n (plc r α c 0 i).1 → gap w.1.col (plc r α c t₁) Z i = (tgt r α c s i).2 - rowOf w.1.col Z i := fun Z i hi => by unfold gap; rw [rests i hi t₁ a1 a2]
    have g2 : ∀ Z i, Inner w.1.n (plc r α c 0 i).1 → gap w.1.col (plc r α c t₂) Z i = (tgt r α c s i).2 - rowOf w.1.col Z i := fun Z i hi => by unfold gap; rw [rests i hi t₂ a3 a4]
    obtain ⟨f₁, i1, h1⟩ := off Z₁
    obtain ⟨f₂, i2, h2⟩ := off Z₂
    have n1 : gap w.1.col (plc r α c t₁) Z₁ f₁ ≠ 0 := by rw [g1 _ _ i1]; exact sub_ne_zero.2 h1
    have n2 : gap w.1.col (plc r α c t₂) Z₂ f₂ ≠ 0 := by rw [g2 _ _ i2]; exact sub_ne_zero.2 h2
    -- a third follower is on its row in both views, so they read one height
    obtain ⟨h, hh⟩ : ∃ h, h ∉ ({f₁, f₂, l, l'} : Finset (Fin w.1.n)) := by
      by_contra hc
      push Not at hc
      have k1 := Finset.card_le_card (fun x _ => hc x : (Finset.univ : Finset (Fin w.1.n)) ⊆ {f₁, f₂, l, l'})
      have k2 := Finset.card_le_four (a := f₁) (b := f₂) (c := l) (d := l')
      rw [Finset.card_univ, Fintype.card_fin] at k1
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    obtain ⟨k1, k2, k3, k4⟩ := hh
    have hi : Inner w.1.n (plc r α c 0 h).1 := by
      rcases Settle.inner_or D.n5 (D.cells 0) h with h' | ⟨β, h'⟩
      · exact h'
      · rcases D.third h' with ⟨-, h'⟩ | ⟨-, h'⟩
        exacts [absurd h' k3, absurd h' k4]
    have q1 : gap w.1.col (plc r α c t₁) Z₁ h = 0 := by
      by_contra h'; exact k1 (C1.only (D.lead t₁) F1 (D.inner _ hi) (D.inner _ i1) h' n1)
    have q2 : gap w.1.col (plc r α c t₂) Z₂ h = 0 := by
      by_contra h'; exact k2 (C2.only (D.lead' t₂) F2 (D.inner _ hi) (D.inner _ i2) h' n2)
    obtain rfl : Z₁ = Z₂ := by
      rw [g1 _ _ hi] at q1
      rw [g2 _ _ hi] at q2
      unfold rowOf row at q1 q2
      linarith
    have n3 : gap w.1.col (plc r α c t₂) Z₁ f₁ ≠ 0 := by rw [g2 _ _ i1, ← g1 _ _ i1]; exact n1
    have d1 := (C1.call (D.lead t₁) F1 (D.inner _ i1) n1).2.2
    have d2 := (C2.call (D.lead' t₂) F2 (D.inner _ i1) n3).2.2
    rw [g1 _ _ i1, D.column t₁ i1] at d1
    rw [g2 _ _ i1, D.column t₂ i1] at d2
    have bb := SevenLastHomeWide.bases D.even (D.lead 0).1 (D.lead' 0).1 D.ne
    have onc : OnCol w.1.n (plc r α c 0 f₁).1 := by
      have := C1.tm.onCol (D.inner t₁ i1).foll
      rwa [D.column t₁ i1] at this
    rcases d1 with ⟨d1, o1⟩ | ⟨d1, o1⟩ <;> rcases d2 with ⟨d2, o2⟩ | ⟨d2, o2⟩
    · exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 onc o1 o2)
    · linarith
    · linarith
    · have o1 : ¬ 0 ≤ (plc r α c 0 f₁).1 * b := o1
      have o2 : ¬ 0 ≤ (plc r α c 0 f₁).1 * b' := o2
      rw [bb, mul_neg] at o2
      linarith [not_le.1 o1, not_le.1 o2]
  -- all followers rest on their rows for `Z`
  obtain ⟨Z, al⟩ := al
  have right : ∀ τ, u ≤ τ → τ ≤ T → ∀ i, Inner w.1.n (plc r α c τ i).1 → gap w.1.col (plc r α c τ) Z i = 0 := fun τ m1 m2 i hi => by
    have hi := D.inner 0 hi
    unfold gap; rw [rests i hi τ m1 m2, al i hi, sub_self]
  have fits : ∀ {τ p}, u ≤ τ → τ ≤ T → (∃ β, Leads (plc r α c τ) β p) → Snd w.1.col (plc r α c τ) p →
      (∀ ρ q, Leads (plc r α c τ) ρ q → Fit w.1.col Z ρ (plc r α c τ q)) ∧ SeesFinal r α c τ p := fun {τ p} m1 m2 ⟨β, hp⟩ hS => by
    have C := spot m1 m2 hS
    obtain ⟨homes, a, ha, Z', hF⟩ := C.view hp hS
    obtain rfl := C.reads hp hF (right τ m1 m2)
    exact ⟨fun ρ q hq => ⟨homes ρ q hq, C.band homes hp hF hq⟩, a, ha, _, hF⟩
  obtain ⟨u₁, E1, hE⟩ := epochs_add 1 hE
  obtain ⟨v, E2, hE⟩ := epochs_add _ hE
  have hu1 := epochs_le E1
  have h1v := epochs_le E2
  have hvT := epochs_le hE
  by_cases bad : ∃ τ, u ≤ τ ∧ τ ≤ v ∧ (¬ Fit w.1.col Z b (tgt r α c τ l) ∨ ¬ Fit w.1.col Z b' (tgt r α c τ l'))
  · -- a leader whose target leaves the band is blind for ever
    obtain ⟨τ, m1, m2, h⟩ := bad
    refine stop τ m1 (epochs_earlier m2 hE) (h.imp (fun h => ?_) fun h => ?_)
    · have key : ∀ t, τ ≤ t → t ≤ T → ¬ Fit w.1.col Z b (tgt r α c t l) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact fun _ => h
        | succ t ht ih =>
          intro h2
          have St := und t (by omega) (by omega)
          exact off_next O.symm (by omega) (calm t (by omega) (by omega)) (right t (by omega) (by omega)) (fun h => absurd h (not_lt.2 St.side.1))
            (fun hS => (fits (by omega) (by omega) ⟨b, D.lead t⟩ hS).1 _ _ (D.lead t)) (ih (by omega))
      intro t k1 k2 hl hS
      have h3 := key t k1 k2
      rw [(D.look hl).1] at h3
      exact h3 ((fits (by omega) k2 ⟨b, D.lead t⟩ hS).1 _ _ (D.lead t))
    · have key : ∀ t, τ ≤ t → t ≤ T → ¬ Fit w.1.col Z b' (tgt r α c t l') := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact fun _ => h
        | succ t ht ih =>
          intro h2
          have St := und t (by omega) (by omega)
          refine off_next O (by omega) (calm t (by omega) (by omega)) (right t (by omega) (by omega)) (fun h i hi => ?_)
            (fun hS => (fits (by omega) (by omega) ⟨b', D.lead' t⟩ hS).1 _ _ (D.lead' t)) (ih (by omega))
          have h4 := (St.side'.resolve_left fun h' => absurd h (not_lt.2 h'.1)).1
          have h5 := K.roof i (D.inner 0 hi)
          have h6 := (abs_le.1 (St.near i hi).1).1
          unfold gap at h6
          linarith
      intro t k1 k2 hl hS
      have h3 := key t k1 k2
      rw [(D.look hl).1] at h3
      exact h3 ((fits (by omega) k2 ⟨b', D.lead' t⟩ hS).1 _ _ (D.lead' t))
  -- else all views are good after one more epoch
  have fit : ∀ τ, u ≤ τ → τ ≤ v → ∀ β p, Leads (plc r α c τ) β p → Fit w.1.col Z β (tgt r α c τ p) := fun τ m1 m2 β p hp => by
    by_contra h
    refine bad ⟨τ, m1, m2, ?_⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl h, .inr h]
  have leads : ∀ {τ β p} τ', Leads (plc r α c τ) β p → Leads (plc r α c τ') β p := fun {τ β p} τ' hp => Settle.same_lead D.n5 (D.cells τ) (D.cells τ') hp
  have place : ∀ τ, u₁ ≤ τ → τ ≤ v → ∀ β p, Leads (plc r α c τ) β p → Fit w.1.col Z β (plc r α c τ p) := by
    intro τ m1 m2 β p hp
    obtain ⟨u₂, E1, hu₂⟩ := E1
    have hu₂ : u₂ ≤ u₁ := hu₂
    obtain ⟨q, q1, q2, -, q3, -⟩ := SevenLooseCut.next_look D E1 p
    have key : ∀ t, q ≤ t → t ≤ v → Fit w.1.col Z β (plc r α c t p) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; rw [q3]; exact fit u le_rfl (by omega) β p (leads u hp)
      | succ t ht ih =>
        intro h
        obtain ⟨p1, p2, p3⟩ := ih (by omega)
        rcases D.one t p with ⟨γ, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
        · obtain ⟨p4, p5, p6⟩ := fit t (by omega) (by omega) β p (leads t hp)
          rw [e1]
          refine ⟨?_, hull p2 p3 p5 p6 b0 b1⟩
          show _ + γ * (_ - _) = β
          rw [p1, p4]; ring
        · rw [e1]; exact ⟨p1, p2, p3⟩
    exact key τ (by omega) m2
  have good : ∀ τ, u₁ ≤ τ → τ ≤ v → ∀ p, Snd w.1.col (plc r α c τ) p := fun τ m1 m2 p => by
    have z : offs b (plc r α c τ l).1 ≤ 0 := by rw [(place τ m1 m2 b l (D.lead τ)).1, offs_base D.b0]
    have z' : offs b' (plc r α c τ l').1 ≤ 0 := by rw [(place τ m1 m2 b' l' (D.lead' τ)).1, offs_base D.b0']
    have C := (und τ (by omega) (by omega)).spot D K z z'
    exact rows_good C.tm C.cells C.inn K.alone (fun f hf => right τ (by omega) (by omega) f ((fol_iff D.n5 (D.cells τ)).1 hf)) (fun β q hq => .inl (place τ m1 m2 β q hq)) p
  obtain ⟨x, hx, hO⟩ := SevenSeenService.over_of_final D.pos n8 D.even D.two D.adm O.frame E2
    (fun q τ m1 m2 _ => SevenMixed.Duo.sees_iff.2 (.inr (good τ m1 m2.le q)))
    (fun τ m1 m2 β p hp => by
      have hb := ne_zero D.n5 D.even hp.1
      exact ⟨not_out hb (by rw [(place τ m1 m2 β p hp).1, offs_base hb]), not_out hb (by rw [(fit τ (by omega) m2 β p hp).1, offs_base hb])⟩)
    (fun τ m1 m2 β p hp _ => (fits (by omega) (by omega) ⟨β, hp⟩ (good τ m1 m2.le p)).2)
  exact O.opn x (by omega) hO

/-- **The start is over in time from a `Quiet` state**, if no follower has the colour of a leader; `l'` may be at any height on its base column, or outside. -/
theorem over_of_quiet (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : Lone r α c e b g g' X d M) (S : Quiet r α c b b' l l' g g' X d M t) (hE : r.EpochsBetween (aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  exact S.ends n8 ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩ K hH hN hJ hE

/-! ## 3. The strip without `hue` -/

/-- If no follower has the colour of `l`, then `l'` has this colour, and no follower has the colour of a leader. -/
theorem alone_of (D : Duo r α c e b b' l l') (h : ∀ f, Inner w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col l) : Alone e w.1.col := by
  have kind : ∀ j, ¬ Inner w.1.n (plc r α c t j).1 → j = l ∨ j = l' := fun j hj => by
    rcases Settle.inner_or D.n5 (D.cells t) j with h | ⟨β, h⟩
    · exact absurd h hj
    · exact (D.third h).imp And.right And.right
  obtain ⟨k, k1, k2⟩ := w.2.2.2 l
  have hk : k = l' := (kind k fun hk => h k hk k2).resolve_left k1
  subst hk
  intro p hp f hf
  have hf := (fol_iff D.n5 (D.cells t)).1 hf
  rcases kind p fun h => hp ((fol_iff D.n5 (D.cells t)).2 h) with rfl | rfl
  · exact h f hf
  · rw [k2]; exact h f hf

/-- **The strip, any colours**: the fields of `SevenLastHomeStrip.Strip` without `hue`. -/
structure Lane (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (X d F M : ℝ) (t : ℕ) : Prop where
  small : d < 1 / 4
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X i| ≤ 1 / 4
  gg : g ≠ g'
  free : ∀ i, i = g ∨ i = g' → Free (plc r α c t) w.1.col b b' l l' i ∧ gap w.1.col (plc r α c t) X i = 0 ∧ -d ≤ gap w.1.col (tgt r α c t) X i ∧ gap w.1.col (tgt r α c t) X i ≤ 0
  mix : Mixed (plc r α c t) w.1.col b
  floor : Floor (plc r α c t) w.1.col X F l' l
  roof : ∀ i, Inner w.1.n (plc r α c t i).1 → M ≤ rowOf w.1.col X i + 1 / 2
  home : (plc r α c t l).1 = b
  home' : (plc r α c t l').1 = b'
  aim : 0 ≤ offs b (tgt r α c t l).1
  strip : offs b' (tgt r α c t l').1 ≤ 0
  way : ∀ β, 0 < β → β ≤ 1 → Gone b' F M (partWay (plc r α c t l') (tgt r α c t l') β)

/-- **The strip without a follower of the colour of `l` is over in time**, within `43 · size + J + N + 6` epochs, from the state at `t` only; even `n ≥ 8`. -/
theorem over_of_strip_alone (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (S : Lane r α c b b' l l' g g' X d F M t) (none : ∀ f, Inner w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col l)
    (hE : r.EpochsBetween (aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  have hFl : F = row X (palette w.1.col).card := S.floor.resolve_right fun ⟨_, _, f, hf, h⟩ => none f hf h
  have roof : ∀ i, Inner w.1.n (plc r α c t i).1 → max F M ≤ rowOf w.1.col X i + 1 / 2 := fun i hi => max_le (by
    have : row X (palette w.1.col).card ≤ rowOf w.1.col X i := SevenLastHomeWide.row_le (w.1.col i)
    linarith) (S.roof i hi)
  have K : Lone r α c e b g g' X d (max F M) :=
    ⟨alone_of D none, S.small, S.gg, fun i hi => D.inner 0 (S.free i hi).1.1, fun τ => (same D t τ).mixed S.mix, fun i hi => roof i (D.inner t hi)⟩
  refine over_of_quiet D n8 hF hH hN hJ K (X := X) (d := d) (M := max F M) (g := g) (g' := g') ⟨S.near, fun i hi => ?_, ⟨by rw [S.home, offs_base D.b0], S.aim⟩, ?_⟩ hE
  · obtain ⟨-, h1, h2, h3⟩ := S.free i hi
    rw [h1]; exact ⟨⟨by linarith, le_rfl⟩, h2, h3⟩
  rcases S.strip.eq_or_lt with h | h
  · exact .inl ⟨by rw [S.home', offs_base D.b0'], h.ge⟩
  -- the target of `l'` is strictly inside: the way is not above `max F M`, and neither is its first point
  have key : ∀ β, 0 < β → β ≤ 1 → (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) ≤ max F M := fun β b0 b1 => by
    rcases S.way β b0 b1 with h1 | h1 | ⟨-, h1⟩
    · have h1 : 0 < offs b' (_ + β * (_ - _)) := h1
      rw [offs_mix D.b0', S.home', offs_base D.b0'] at h1
      nlinarith
    · exact h1.le.trans (le_max_left _ _)
    · exact h1.trans (le_max_right _ _)
  have t1 : (tgt r α c t l').2 ≤ max F M := by simpa using key 1 one_pos le_rfl
  refine .inr ⟨?_, t1⟩
  by_contra h2
  have h2 := not_le.1 h2
  generalize (plc r α c t l').2 = P at *
  generalize (tgt r α c t l').2 = Q at *
  generalize max F M = R at *
  have h6 : 0 < P - Q := by linarith
  have h7 := key ((P - R) / (2 * (P - Q))) (div_pos (by linarith) (by linarith)) (by rw [div_le_one (by linarith)]; linarith)
  have h8 : (P - R) / (2 * (P - Q)) * (Q - P) = -(P - R) / 2 := by field_simp; ring
  linarith

/-- **The strip is over in time, any colours**: `SevenLastHomeStrip.over_of_strip` without `hue`, in the same number of epochs. -/
theorem over_of_lane (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (S : Lane r α c b b' l l' g g' X d F M t) (hE : r.EpochsBetween (stripEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_cases hue : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l
  · exact over_of_strip D n8 hF hH hN hJ ⟨S.small, S.near, S.gg, S.free, hue, S.mix, S.floor, S.roof, S.home, S.home', S.aim, S.strip, S.way⟩ hE
  · push Not at hue
    refine over_of_strip_alone D n8 hF hH hN hJ S hue (epochs_fewer hE ?_)
    have h1 := SevenSeen.size_pos D.pos w
    have h2 : 1 ≤ J := by
      rcases Nat.eq_zero_or_pos J with rfl | h
      · have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
        have := hH.1
        simp only [Nat.cast_zero, zero_mul] at hJ
        linarith
      · exact h
    unfold aloneEpochs stripEpochs
    generalize SevenStartEnds.size δ w.1 = Y at *
    obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨Y, rfl⟩ := Nat.exists_eq_add_of_le h1
    nlinarith [Nat.zero_le (J * Y)]

end time

end SevenLastHomeAlone

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
