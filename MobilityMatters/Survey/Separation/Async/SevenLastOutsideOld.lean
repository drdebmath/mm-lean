module

public import MobilityMatters.Survey.Separation.Async.SevenLastInsideOld

@[expose] public section

/-!
# Even teams, a last step while a leader is strictly inside, with any target: a part of case B

Hub task 7736, after 7728 (`SevenLastInsideOld.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  Even teams with `n ≥ 8`; `n = 6` is not treated.

**Case B**: at the first last step `t` some leader has a target off its base column.  This file closes the part of B with a leader strictly inside at `t`, if at most one follower has an old target at `t`, and if the
clause `LooseOrder` goes back to a time at which that leader rested.  **B with both leaders on their base columns stays open.**

## Results

1. **A leader strictly inside at the first last step: the start is over in time** (`over_of_inner`), whatever the target of this leader is (home, another point inside, or outside), and whatever the other leader does.
   It needs `RestRooted` and at most one old follower target.  This contains case A1 with these hypotheses; `SevenLastInsideOld.over_of_inside` has A1 from less.
2. **From any quiet way of a leader strictly inside the start is over in time** (`over_of_stroll`), without a hypothesis on the past of the leaders.
3. **The reduction** (`over_or_left_outside`, and `start_left_outside` from time 0): the start is over in time, or `OutsideLeft` holds: `InsideLeft`, and at the first last step two followers have old targets or all
   leaders are exactly on their base columns.

## Why

* **The view at `t`.**  `SevenLastInsideOld.midway_of_step`: all followers are exactly on their rows under `X`, and the leader `l'` is at a quiet point, not lower than `X - 1/3`.
* **The way of `l'` is quiet** (`way_of_step`): it calls no follower.  Take the last look of `l'` before `t`.  There are four kinds of legs.  A rest or a level leg outwards is quiet (`calm_level`).  A leg on a ray of a level `Y`
  has `X ≤ Y`, as followers do not rise (`Before.level`), and then the ray is quiet for `X` (`calm_ray`).  A leg straight down is impossible: two followers of the half would have been called on it, and
  signal points of different followers have different abscissas (`Before.no_dive`).
* **Each later look inside is good or goes level outwards** (`own_look`).  A good view is final (`final_own`) and gives the base column.  Each other look gains `δ/α`, so `l'` comes onto its base column or outside
  within `N + 1` epochs (`Stroll.lands`).  Meanwhile the other leader does not go inside, and no follower gets a new target (`Stroll.next`).
* **After the landing** `SevenLastInsideOld.over_of_landed` ends the start.

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders.  *Bounds* are `hF : IsFrame`, `hH : Low` (in the frame each leader is at most `H` above each follower), `hN` and `hJ`
(lower bounds for `N`, `J`).  *Open* is `O : Opn` (`D`, a frame, not over up to `T`), `hB0`, `hR` (`Rel` with `B` up to `T`), and `hN` for `B`.  *Epochs* is `hE`.
*View* is `h : Team`, `hc : Cells`, `ho` (`n` even) for one configuration `x`.  *Others* is `rows` (the places `x₀` of the followers beside `f` are on the rows under `X`) and `hf` (`f` is a follower).
*First* is `first`: no last step from `s` to `t`, `t` not counted.  *Set* is `K : Before`, which has `Opn`, `8 ≤ n`, `t ≤ T`, `Indoors` and `LooseOrder` from `s` to `t`, First, all followers on their rows under `X` at `t`, and `l'` at
`X - 1/3` or higher at `t`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_inner`** | `D`, `8 ≤ n`, Bounds, `K : RestRooted` at `s`, `s ≤ t`, First, `St : LastStep` at `t`, `hq`, `hin` (a leader is strictly inside at `t`), `one` (at most one old follower target at `t`), Epochs: `N + 1 + aloneEpochs` from `t` | PROVED, over time |
| `over_of_midway` | `D`, `8 ≤ n`, Bounds, `K : LooseOrder` at `s`, `h0` (`l'` rests at `s`), `s ≤ t`, First, `St`, `hin` for `l'`, `one`, Epochs: the same | PROVED, over time |
| **`over_or_left_outside`** | `D`, `8 ≤ n`, Bounds, `K : RestRooted` at `s`, Epochs: `outsideEpochs` from `s` | PROVED, over time; what is left is OPEN |
| **`start_left_outside`** | `D`, `8 ≤ n`, Bounds, `W` (no leader outside at time 0), Epochs: `outsideEpochs` from 0 | PROVED, over time; the same is left |
| **`over_of_stroll`** | `D`, `8 ≤ n`, Bounds, `ab : Absent` (no follower has the colour of a leader), `tm` (`Team` at some time `s`), Others, `dp` (the target of `f` is at most `κ + 1/2` below its row), `S : Stroll` at `t`, Epochs: `N + 1 + aloneEpochs` from `t` | PROVED, over time |
| **`way_of_step`** | `O : Opn`, `8 ≤ n`, `hH`, `hN`, `K : LooseOrder` at `s`, `h0` (`l'` rests at `s`), `s ≤ t`, First, `M : Midway` at `t`, `hin`, Epochs: `outEpochs` from `t` | PROVED, over time |
| `Before.way` | Set, Open, `M : Midway` at `t`, `s ≤ u < t`, `hl` (`l'` looks at `u`), `e3` (its target at `t` is the one it got), `way` (it is on the way since `u`), Epochs: `N + 3` from `u + 1` | PROVED, over time |
| `Before.ray` | Set, `M : Midway` at `t`, `s ≤ u < t`, `way`, `hg`, `o1`, `o2` with `q0`, `q1`, `q0'`, `q1'` (place at `u` and target are on the ray of `g` for the level `Y`), `good` (the half is on `Y` or on its rows under `Y`) | PROVED, over time |
| `way_out` | Open, `S : Loose` at `u`, `hl`, `e3`, `g0`, `g1`, `ep` (the place at `t` is on the way from the place at `u`), `M : Midway` at `t`, `hin`, `out` (the target is outside), Epochs: `N + 3` from `u + 1` | PROVED, over time |
| `way_level`, `way_level'` | `D`, `M : Midway`, `h1` (the way is level), `h2` (not inwards); for `way_level'` from an earlier point `p`, with `g1`, `ep` | PROVED, one state |
| `Before.level` | Set, `s ≤ u < t`, `h3` (`l'` is not above `Y` from `u` to `t`), `good` | PROVED, over time |
| `Before.no_dive` | Set, `s ≤ u < t`, `h3` (straight down from `u` to `t`), `h4` (all followers at most `3/4` below `l'` at `u`) | PROVED, over time: impossible |
| `Before.call` | Set, `s ≤ v < t`, `hg` (`g` is in the half of `l'`), `hC` (`g` is called at `v`) | PROVED, one step |
| `Before.sink`, `Before.two`, `Before.inner` | Set; times between `s` and `t`; for `sink`, `inner` a follower `g` | PROVED |
| `Stroll.lands` | Open, `8 ≤ n`, Others, `S : Stroll` at `t`, the target is on the base column or outside or at most `k` least moves away, `k + 1` epochs from `t` to `u`, Epochs: `N + 3` from `u` | PROVED, over time |
| `Stroll.to_look` | Open, `8 ≤ n`, Others, `S : Stroll` at `t`, `E` (an epoch from `t` to `u`), Epochs: `N + 3` from `u` | PROVED, over time |
| `Stroll.next` | Open, `8 ≤ n`, Others, `S : Stroll` at `t`, Epochs: `N + 3` from `t + 1` | PROVED, one step |
| `leg_or_rest` | `D`, `h0` (`l'` rests at `s`), `s ≤ t` | PROVED, over time |
| `first_call` | `D`, `hg` (`g` is a follower), `h0` (`g` rests at `u`), `u ≤ t` | PROVED, over time |
| `sinks` | `D`, `L` (`Loose` from `s` to `t`), `hg` | PROVED, over time |
| `RestRooted.old`, `restRooted_upto` | `K : RestRooted` at `s`; for `restRooted_upto` also `s ≤ v` and no last step from `s` to `v`, `v` not counted | PROVED |
| `restRooted_rest` | `D`, `6 ≤ n`, `h0` (all robots rest at `s`), `W` (no leader outside at `s`) | PROVED, one state |
| `home_of_step` | `D`, `St : LastStep` at `t`, `h` (no leader strictly inside) | PROVED, one step |
| `insideLeft_mono` | `h : InsideLeft` up to `T`, `T ≤ T'` | PROVED |
| `own_look` | `5 ≤ n`, `tm` (`Team` if no leader is outside), `hc`, `ho`, `8 ≤ n`, `0 < ρ`, `hp`, `hin`, `high`, `quiet`, `hH`, `hW` (no `HomeX`, no `WaitX`), `hSin` (a good view only with no leader outside), `rows`, `low` (`f` not above its row), `hj` (a follower beside `f`), `hT` (the look) | PROVED, one view |
| `final_own` | View, `8 ≤ n`, `hp`, `hin`, `high`, `rows`, `low`, `hS : Snd` | PROVED, one view |
| `calm_ray` | `5 ≤ n`, `n` even, `hB : Base`, `hf`, `hof` (`f` is a follower of this half), `X ≤ Y`, `s0`, `s1`, `s0'`, `s1'`, `hp`, `hz` (both ends are on the ray of `f` for `Y`) | PROVED, geometry |
| `calm_level` | `b ≠ 0`, `5 ≤ n`, `n` even, `hB : Base`, `hq` (a quiet point), `h1` (at `X - 1/3` or higher), `hz` (level), `hle` (not inwards) | PROVED, geometry |
| `disc_of_quiet` | `5 ≤ n`, `n` even, `hb : Base`, `h : Quiet`, `hin`, `h1`, `h2` (between `X - 1/3` and `X`) | PROVED, geometry |
| `calm_part` | `h : Calm`, `0 ≤ β ≤ 1` | PROVED, geometry |
| `on_ray` | `5 ≤ n`, `hc : Cells`, `b ≠ 0`, `hg`, `h : On` | PROVED, geometry |
| `offs_inj`, `parts_of_dist` | `b ≠ 0`, `h`; `0 < ρ`, `0 ≤ A`, `0 ≤ B`, `h` | PROVED |
| `Stroll`, `Landed`, `Leg`, `Before`, `RestRooted`, `OutsideLeft`, `outsideEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **Case B with all leaders exactly on their base columns** (`home_of_step`: at a last step no leader is outside), a leader having its target outside or strictly inside.  Nothing is proved about it, and no run is given
  that is not over.  By hand, a state of this kind with the target strictly inside looks reachable; that is neither a Lean proof nor a computation.
* **Two or more old follower targets** at the last step, also with a leader strictly inside.  Here case B is not closed either.
* **Case A2.1** (hub task 7735) and **case C**, as far as `InsideLeft` leaves them.
* **A `LooseOrder` or an `OldRooted` that is not `RestRooted`**: `over_of_midway` needs that the leader strictly inside rested at a time with `LooseOrder` and with no last step since.  `OldRooted` allows a root at which a leader is
  on its way, and for it `SevenLastInsideOld.over_or_left_inside` is still the best reduction.
* After a last step: nothing is said about a run that goes on from a case that is left.
* A start with a leader outside, and a first frame reached with old targets of the rules that act before a frame.
* `n = 6`; odd teams; the correctness of the whole program and the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastOutsideOld

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Duo Turn Snd)
open SevenReturns (offs_mix)
open SevenRowGroups (ne_zero offs_base sg Fol colOf at_col fol_iff quiet_ray sg_point part_zero)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn Rel)
open SevenLoosePending (team_le HalfKept)
open SevenLooseInner (LastStep LooseOrder Indoors row_ex)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseReturn (Loose LastRise)
open SevenLooseHalves (Nearest FitAt KeptAt Beside)
open SevenOver (HomeX WaitX part_fst part_snd)
open SevenHaltSix (Rim rim_base)
open SevenLastAlone (aloneEpochs)
open SevenLastAloneRest (same_fst)
open SevenLastCross (half_other)
open SevenLastCrossOld (OldRooted OldLeft)
open SevenLastInsideOld
open SevenSeenService (halfOf mem_half)

/-! ## Quiet ways -/

section geometry

variable {n m : ℕ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β γ X Y s s' : ℝ} {f : Fin n} {p q z : ℝ × ℝ}

/-- A part of a quiet way, from its start, is quiet. -/
theorem calm_part (h : SevenRowGroups.Calm e col b X p q) (b0 : 0 ≤ β) (b1 : β ≤ 1) : SevenRowGroups.Calm e col b X p (partWay p q β) := fun γ g0 g1 => by
  rw [(SevenLastDown.part_part p q β γ).2]
  exact h (γ * β) (mul_nonneg g0 b0) (by nlinarith)

/-- A quiet point inside, not above `X` and not lower than `X - 1/3`, is in the closed disc of radius `1/3` about `(b, X)`. -/
theorem disc_of_quiet (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n b) (h : SevenRowGroups.Quiet e col b X p) (hin : offs b p.1 < 0) (h1 : X - 1 / 3 ≤ p.2) (h2 : p.2 ≤ X) :
    (offs b p.1) ^ 2 + (X - p.2) ^ 2 ≤ 1 / 9 := by
  rcases h with h | h | h | h | ⟨f, hf, hof, rfl⟩
  · linarith
  · linarith
  · linarith
  · exact h.le
  · exact (sg_point hn ho hb hf hof).2.2.2.le

/-- **A level way towards the base column or outside is quiet**, from a quiet point not lower than `X - 1/3`. -/
theorem calm_level (hb : b ≠ 0) (hn : 5 ≤ n) (ho : ¬ Odd n) (hB : Base n b) (hq : SevenRowGroups.Quiet e col b X p) (h1 : X - 1 / 3 ≤ p.2) (hz : z.2 = p.2)
    (hle : offs b p.1 ≤ offs b z.1) : SevenRowGroups.Calm e col b X p z := by
  intro γ g0 g1
  have e1 : offs b (partWay p z γ).1 = offs b p.1 + γ * (offs b z.1 - offs b p.1) := by rw [part_fst, offs_mix hb]
  have e2 : (partWay p z γ).2 = p.2 := by rw [part_snd, hz]; ring
  by_cases h2 : 0 ≤ offs b (partWay p z γ).1
  · exact .inl h2
  by_cases h3 : X < p.2
  · exact .inr (.inl (by rw [e2]; exact h3))
  rw [not_le] at h2
  rw [not_lt] at h3
  have h4 : 0 ≤ γ * (offs b z.1 - offs b p.1) := mul_nonneg g0 (by linarith)
  have hin : offs b p.1 < 0 := by linarith
  rcases h4.eq_or_lt with h5 | h5
  · have : partWay p z γ = p := by
      refine Prod.ext ?_ e2
      rcases mul_eq_zero.1 h5.symm with h6 | h6
      · rw [h6, part_zero]
      · have h7 : offs b z.1 = offs b p.1 := by linarith
        have h8 : z.1 = p.1 := by
          unfold offs at h7
          rw [ite_eq_right hb, ite_eq_right hb] at h7
          have h9 : Real.sign b ≠ 0 := fun h => hb (Real.sign_eq_zero_iff.1 h)
          have := mul_left_cancel₀ h9 h7
          linarith
        rw [part_fst, h8]; ring
    rw [this]; exact hq
  · refine .inr (.inr (.inr (.inl ?_)))
    have d := disc_of_quiet hn ho hB hq hin h1 h3
    rw [e2]
    nlinarith

/-- **A way along a ray of a level `Y ≥ X` is quiet for `X`**, if it is not lower than `X - 1/3`. -/
theorem calm_ray (hn : 5 ≤ n) (ho : ¬ Odd n) (hB : Base n b) (hf : Fol e f) (hof : Own b (colOf e f)) (hXY : X ≤ Y) (s0 : 0 ≤ s) (s1 : s ≤ 1) (s0' : 0 ≤ s') (s1' : s' ≤ 1)
    (hp : p = partWay (b, Y) (sg e col b Y f) s) (hz : z = partWay (b, Y) (sg e col b Y f) s') : SevenRowGroups.Calm e col b X p z := by
  intro γ g0 g1
  have t0 : 0 ≤ s + γ * (s' - s) := by nlinarith
  have t1 : s + γ * (s' - s) ≤ 1 := by nlinarith
  have em : partWay p z γ = partWay (b, Y) (sg e col b Y f) (s + γ * (s' - s)) := by
    rw [hp, hz]
    exact Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)
  rw [em]
  obtain ⟨k1, k2⟩ := quiet_ray (col := col) (Ξ := Y) hn ho hB hf hof t0 t1
  rcases hXY.eq_or_lt with rfl | hlt
  · exact k1
  by_cases h1 : 0 ≤ offs b (partWay (b, Y) (sg e col b Y f) (s + γ * (s' - s))).1
  · exact .inl h1
  by_cases h2 : X < (partWay (b, Y) (sg e col b Y f) (s + γ * (s' - s))).2
  · exact .inr (.inl h2)
  rw [not_lt] at h2
  refine .inr (.inr (.inr (.inl ?_)))
  have h3 : (s + γ * (s' - s)) ^ 2 ≤ 1 := by nlinarith
  nlinarith

end geometry

/-! ## One look of the inside leader -/

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ρ X : ℝ} {p f : Fin n} {z : ℝ × ℝ}

/-- **A good view of the leader `p` strictly inside is a final view under `X`**: the followers beside `f` are on their rows under `X`, `f` is on its row or lower, and `p` is not lower than `X - 1/3`. -/
theorem final_own (h : Team x col e) (hc : Cells x e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hp : Leads x b p) (hin : offs b (x p).1 < 0) (high : X - 1 / 3 ≤ (x p).2)
    (rows : ∀ i, i ≠ f → Foll n (x i).1 → gap col x X i = 0) (low : Foll n (x f).1 → gap col x X f ≤ 0) (hS : Snd col x p) :
    ∃ a ∈ palette col, InFinal n (palette col) (seenBy col x p a) X := by
  obtain ⟨a, ha, -, Y, hX⟩ := id hS
  have mem : ∀ j, (x j, if j = p then a else col j) ∈ seenBy col x p a := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨j, hj, jf, -⟩ := half_other h ho n8 hp.1 f f
  obtain ⟨k, hk, kf, kj⟩ := half_other h ho n8 hp.1 f j
  obtain ⟨j1, j2⟩ := mem_half.1 hj
  obtain ⟨k1, k2⟩ := mem_half.1 hk
  have rr : ∀ Y j, rowOf col Y j = Y - (rk (palette col) (col j) + 1 / 2) := fun _ _ => rfl
  have gj : (x j).2 - rowOf col X j = 0 := rows j jf j1
  have gk : (x k).2 - rowOf col X k = 0 := rows k kf k1
  rcases hX with hX | hX
  swap
  · obtain ⟨r1, -⟩ := ray_of_final h hc ho hp hp hin hX
    have r2 : (x j).2 - rowOf col Y j = 0 := r1 j j1
    rw [rr] at r2 gj
    obtain rfl : Y = X := by linarith
    exact ⟨a, ha, hX⟩
  have hpY := (ray_of_reach h hc ho hp hin hp (hX.2.2 b hp.1 _ (mem p) hp.2)).2.2
  -- what a follower of the half on its row under `X` says about the level
  have lev : ∀ j, Foll n (x j).1 → Own b (x j).1 → (x j).2 - rowOf col X j = 0 → Y = X ∨ (x p).1 = (sig n (palette col).card b Y (x j).1 (rk (palette col) (col j))).1 := by
    intro j j1 j2 gj
    have hlow := row_under X col j
    rcases hX.2.1 _ (mem j) j1 with (h1 | h1) | ⟨β, hβ, hβo, -, z, hz, hzw, hzs⟩
    · have h1 : (x j).2 = Y := h1
      linarith
    · have h1 : (x j).2 = row Y (rk (palette col) (if j = p then a else col j)) := h1
      rw [ite_eq_right (ne_of h j1 hp)] at h1
      have h1 : (x j).2 = rowOf col Y j := h1
      rw [rr] at h1 gj
      exact .inl (by linarith)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      have hβo : Own β (x j).1 := hβo
      obtain rfl := own_unique hβ hp.1 (h.onCol j1) hβo j2
      obtain rfl := Settle.lead_one h.n5 hc ⟨hβ, hzw⟩ hp
      have hzs : x i = sig n (palette col).card β Y (x j).1 (rk (palette col) (if j = i then a else col j)) := hzs
      rw [ite_eq_right (ne_of h j1 hp)] at hzs
      exact .inr (congrArg Prod.fst hzs)
  obtain rfl : Y = X := by
    rcases lev j j1 j2 gj with h1 | h1
    · exact h1
    rcases lev k k1 k2 gk with h2 | h2
    · exact h2
    exact absurd (h.foll_inj k1 j1 (SevenMixed.sig_col hp.1 (h.onCol k1) k2 k1 (h.onCol j1) j2 j1 (rk_pos (mem_palette col k)) (rk_le _ _) (rk_pos (mem_palette col j)) (rk_le _ _)
      (h2.symm.trans h1))) kj
  have right : ∀ z ∈ seenBy col x p a, Foll n z.1.1 → Right (palette col) Y z := by
    intro z hz hF
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    have hF : Foll n (x i).1 := hF
    have l1 : (x i).2 ≤ rowOf col Y i := by
      have : gap col x Y i ≤ 0 := by
        by_cases hif : i = f
        · rw [hif]; exact low (hif ▸ hF)
        · exact (rows i hif hF).le
      unfold gap at this; linarith
    have l2 := row_under Y col i
    rcases hX.2.1 _ (mem i) hF with (h1 | h1) | ⟨-, -, -, ⟨h1, h2⟩, -⟩
    · have h1 : (x i).2 = Y := h1
      linarith
    · exact h1
    · have h1 : row Y (rk (palette col) (if i = p then a else col i)) < (x i).2 := h1
      rw [ite_eq_right (ne_of h hF hp)] at h1
      exact absurd l1 (not_le.2 h1)
  have zero : ∀ z ∈ seenBy col x p a, Foll n z.1.1 → off (palette col) Y z = 0 := fun z hz hF => sub_eq_zero.2 (right z hz hF)
  exact ⟨a, ha, fun z hz hF => ⟨by rw [zero z hz hF, abs_zero]; norm_num, fun h1 => absurd (zero z hz hF) h1⟩,
    fun β hβ z hz hw => .inr (.inr (.inr ⟨right, .inl (hX.2.2 β hβ z hz hw)⟩))⟩

/-- The length of a move is at most the sum of its two parts. -/
theorem parts_of_dist {A B : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ρ ^ 2 ≤ A ^ 2 + B ^ 2) : ρ ≤ A + B := by
  by_contra h1
  rw [not_le] at h1
  nlinarith [mul_nonneg hA hB]

/-- **One look of the leader `p` strictly inside**, at a quiet point not lower than `X - 1/3`; the followers beside `f` are on their rows under `X`, `f` is on its row or lower.  The new way is quiet and not lower
than `X - 1/3`; it ends on the base column or outside, or at least `ρ` nearer. -/
theorem own_look (hn : 5 ≤ n) (tm : (∀ β q, Leads x β q → offs β (x q).1 ≤ 0) → Team x col e) (hc : Cells x e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hρ : 0 < ρ) (hp : Leads x b p)
    (hin : offs b (x p).1 < 0) (high : X - 1 / 3 ≤ (x p).2) (quiet : SevenRowGroups.Quiet e col b X (x p)) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H)
    (hSin : Snd col x p → ∀ β q, Leads x β q → offs β (x q).1 ≤ 0)
    (rows : ∀ i, i ≠ f → Inner n (x i).1 → gap col x X i = 0) (low : Inner n (x f).1 → gap col x X f ≤ 0) (hj : ∃ j, j ≠ f ∧ Inner n (x j).1) (hT : Turn col x p ρ z) :
    SevenRowGroups.Calm e col b X (x p) z ∧ X - 1 / 3 ≤ z.2 ∧ (z.2 ≤ X ∨ z.2 = (x p).2) ∧
      (0 ≤ offs b z.1 ∨ -offs b z.1 - z.2 + ρ ≤ -offs b (x p).1 - (x p).2) := by
  have hb := ne_zero hn ho hp.1
  by_cases hS : Snd col x p
  · -- the way home
    have hins := hSin hS
    have h := tm hins
    obtain ⟨a, ha, hI⟩ := final_own h hc ho n8 hp hin high (fun i hi hi' => rows i hi (inner_of h hi')) (fun h' => low (inner_of h h')) hS
    obtain ⟨-, -, disc, hX⟩ := ray_of_final h hc ho hp hp hin hI
    have hne : (x p).1 ≠ b := fun h1 => by rw [h1, offs_base hb] at hin; exact lt_irrefl _ hin
    obtain ⟨zt, β, b0, b1, e1, hd, h1⟩ := SevenSeenOver.lead_go h ho hp hT hH hW (fun β q hq => SevenHaltSix.not_outside (ne_zero hn ho hq.1) (hins β q hq)) ha hI
      (row_ex h hc (by omega) ho hp hI)
    have h2 : zt = (b, X) := by
      rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact h1
      · exact absurd h1 hne
    subst h2
    have cm := calm_to (z := ((b, X) : ℝ × ℝ)) hb quiet hin disc rfl (by show X - 1 / 3 ≤ X; linarith)
    have o1 : offs b z.1 = (1 - β) * offs b (x p).1 := by rw [e1, part_fst, offs_mix hb, offs_base hb]; ring
    have o2 : z.2 = (x p).2 + β * (X - (x p).2) := by rw [e1, part_snd]
    refine ⟨by rw [e1]; exact calm_part cm b0 b1, by rw [o2]; nlinarith, .inl (by rw [o2]; nlinarith), ?_⟩
    rcases hd with rfl | hd
    · left; rw [o1]; simp
    · right
      have d1 : Service.sqDist (x p) z = (β * -offs b (x p).1) ^ 2 + (β * (X - (x p).2)) ^ 2 := by
        have h3 : (z.1 - (x p).1) ^ 2 = (offs b z.1 - offs b (x p).1) ^ 2 := by
          unfold offs
          rw [ite_eq_right hb, ite_eq_right hb, show Real.sign b * (z.1 - b) - Real.sign b * ((x p).1 - b) = Real.sign b * (z.1 - (x p).1) by ring, mul_pow]
          rcases hb.lt_or_gt with h4 | h4
          · rw [Real.sign_of_neg h4]; ring
          · rw [Real.sign_of_pos h4]; ring
        unfold Service.sqDist
        rw [h3, o1, o2]; ring
      rw [d1] at hd
      have := parts_of_dist hρ (mul_nonneg b0 (by linarith)) (mul_nonneg b0 (by linarith)) hd
      rw [o1, o2]; linarith
  -- the view is not good: level, outwards
  obtain ⟨j, jf, hj⟩ := hj
  have gj : (x j).2 - rowOf col X j = 0 := rows j jf hj
  have rj := row_under X col j
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  obtain ⟨W, ⟨-, hW'⟩, h1⟩ := SevenLooseHalves.break_in hn hp hb hT (by linarith) hH hW hS
  have hWj := hW' j hj
  obtain ⟨z2, z1, -⟩ : z.2 = (x p).2 ∧ offs b (x p).1 ≤ offs b z.1 ∧ W + 3 / 4 < (x p).2 := by
    rcases h1 with h1 | h1 | ⟨-, -, h1⟩
    · linarith
    · exact h1
    · linarith
  refine ⟨calm_level hb hn ho hp.1 quiet high z2 z1, by rw [z2]; exact high, .inr z2, ?_⟩
  rcases SevenMixed.rule_lead hn hc hp hb hT with ⟨H, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, w, -, hw, t, β, b0, b1, e1, hd, hG⟩
  · exact absurd ⟨H, h⟩ hH
  · exact absurd h hW
  · exact absurd h hS
  rcases hd with rfl | hd
  · have ez : z = t := by rw [e1]; exact Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)
    subst ez
    left
    rcases hG with ⟨h2, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩⟩
    · linarith
    · rw [h2]; norm_num
    · rw [h2]; norm_num
    · have := hw j hj
      linarith
  · right
    have h3 : (z.1 - (x p).1) ^ 2 = (offs b z.1 - offs b (x p).1) ^ 2 := by
      unfold offs
      rw [ite_eq_right hb, ite_eq_right hb, show Real.sign b * (z.1 - b) - Real.sign b * ((x p).1 - b) = Real.sign b * (z.1 - (x p).1) by ring, mul_pow]
      rcases hb.lt_or_gt with h4 | h4
      · rw [Real.sign_of_neg h4]; ring
      · rw [Real.sign_of_pos h4]; ring
    unfold Service.sqDist at hd
    rw [h3, z2, sub_self] at hd
    have := parts_of_dist hρ (sub_nonneg.2 z1) le_rfl hd
    rw [z2]; linarith

end view

/-! ## The run until the inside leader is on its base column or outside -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X Y B : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g : Fin w.1.n} {s t u v T N J : ℕ}
  {y z : ℝ × ℝ} {x₀ : Fin w.1.n → ℝ × ℝ}

/-- **The state while the leader `l'` is strictly inside, with any quiet way**: the followers beside `f` rest at `x₀`, `f` keeps its target `y` and is on its row or lower, `l` is on its base column or outside,
`Loose` holds; the way of `l'` is quiet, and its place and target are not lower than `X - 1/3`, the target at most `1/3` above `X`. -/
structure Stroll (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' f : Fin w.1.n) (X : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (y : ℝ × ℝ)
    (t : ℕ) : Prop where
  rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → plc r α c t i = x₀ i ∧ tgt r α c t i = x₀ i
  aim : tgt r α c t f = y
  low : Inner w.1.n (plc r α c t f).1 → gap w.1.col (plc r α c t) X f ≤ 0
  rim : Rim r α c b l t
  loose : Loose r α c b b' l l' t
  inn : offs b' (plc r α c t l').1 < 0
  calm : SevenRowGroups.Calm e w.1.col b' X (plc r α c t l') (tgt r α c t l')
  high : X - 1 / 3 ≤ (plc r α c t l').2
  high' : X - 1 / 3 ≤ (tgt r α c t l').2
  roof : (tgt r α c t l').2 ≤ X + 1 / 3

/-- The same without the leader `l'` inside: it is on its base column or outside. -/
structure Landed (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (b b' : ℝ) (l l' f : Fin w.1.n) (X : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (y : ℝ × ℝ) (t : ℕ) : Prop where
  rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → plc r α c t i = x₀ i ∧ tgt r α c t i = x₀ i
  aim : tgt r α c t f = y
  low : Inner w.1.n (plc r α c t f).1 → gap w.1.col (plc r α c t) X f ≤ 0
  rim : Rim r α c b l t
  rim' : Rim r α c b' l' t
  loose : Loose r α c b b' l l' t

/-- **One event**: the leader lands, or it is still inside; then its target is the old one, or it has looked at rest and the new target is on the base column, outside, or at least `δ / α` nearer. -/
theorem Stroll.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T)
    (rows : ∀ i, i ≠ f → Inner w.1.n (plc r α c 0 i).1 → (x₀ i).2 - rowOf w.1.col X i = 0) (hf : Inner w.1.n (plc r α c 0 f).1)
    (S : Stroll r α c e b b' l l' f X x₀ y t) :
    Landed r α c b b' l l' f X x₀ y (t + 1) ∨ (Stroll r α c e b b' l l' f X x₀ y (t + 1) ∧ (tgt r α c (t + 1) l' = tgt r α c t l' ∧ ¬ r.Looks t l' ∨
      r.Looks t l' ∧ (0 ≤ offs b' (tgt r α c (t + 1) l').1 ∨
        -offs b' (tgt r α c (t + 1) l').1 - (tgt r α c (t + 1) l').2 + δ / α ≤ -offs b' (tgt r α c t l').1 - (tgt r α c t l').2))) := by
  have D := O.duo
  have hT : t ≤ T := by have := epochs_le hE; omega
  have ob := offs_base D.b0'
  have hin := S.inn
  have no := S.loose.no_home D
  have nw := O.no_wait hT
  have rows' : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = 0 := fun i hi hi' => by
    have := rows i hi (D.inner 0 hi')
    unfold gap; rwa [(S.rest i hi hi').1]
  have nr : ¬ LastRise r α c t := fun ⟨_, _, _, _, h⟩ => by rw [h b' l' (D.lead' t), ob] at hin; exact lt_irrefl _ hin
  have still : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → tgt r α c (t + 1) i = plc r α c t i := fun i hi hl => by
    refine Prod.ext (same_fst D hi) ?_
    by_cases hp : offs b (plc r α c t l).1 ≤ 0
    · have tm := team_le D (t := t) fun β p hp' => by
        rcases D.third hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hp, hin.le]
      refine stay_inside (f := f) tm (D.cells t) D.even n8 nw (D.lead' t) hin S.high S.calm.start (fun β p h1 h2 => ?_) (fun j h1 h2 => rows' j h1 (inner_of tm h2))
        (fun h => S.low (inner_of tm h)) hi.foll (D.look hl).2.2
      rcases D.third h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [S.rim.1, absurd rfl h2]
    · exact congrArg Prod.snd ((out_still O hT hi (D.look hl).2.2 (D.lead t)) (not_le.1 hp))
  have mv : ∀ i, (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i) ∨
      (r.Looks t i ∧ tgt r α c t i = plc r α c t i ∧ plc r α c (t + 1) = plc r α c t) := fun i => (D.one t i).imp_right fun h => ⟨h.1, h.2.1, h.2.2.1⟩
  have rest' : ∀ i, i ≠ f → Inner w.1.n (plc r α c (t + 1) i).1 → plc r α c (t + 1) i = x₀ i ∧ tgt r α c (t + 1) i = x₀ i := fun i hi hi' => by
    have hi0 := D.inner t hi'
    obtain ⟨h1, h2⟩ := S.rest i hi hi0
    rcases mv i with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e2⟩
    · rw [e1, e2, h1, h2]; exact ⟨SevenGoodForever.part_same, rfl⟩
    · rw [still i hi0 hl, e2]; exact ⟨h1, h1⟩
  have rim := Landing.rim_next (x₀ := x₀) (f := f) (X := X) (y := y) (z := tgt r α c t l') O n8 hT rows
    ⟨S.rest, S.aim, S.low, S.rim, S.loose, rfl, hin.le, fun _ => ⟨S.calm, S.high⟩⟩ hin
  have loose := SevenLooseReturn.loose_step O hB0 hR hN hE S.loose nr
  have low' : Inner w.1.n (plc r α c (t + 1) f).1 → gap w.1.col (plc r α c (t + 1)) X f ≤ 0 := fun hf => by
    have hf0 := D.inner t hf
    have h0 := S.low hf0
    rcases mv f with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2⟩
    · have h1 := S.loose.sink f hf0
      unfold gap at h0 ⊢
      rw [e1, part_snd]
      nlinarith
    · unfold gap; rw [e2]; exact h0
  have aim' : tgt r α c (t + 1) f = y := by
    rcases mv f with ⟨β, -, -, -, e2⟩ | ⟨hl, h1, e2⟩
    · rw [e2, S.aim]
    · rw [still f (D.inner t hf) hl, ← h1, S.aim]
  by_cases hl : r.Looks t l'
  · obtain ⟨h1, e2, hTn⟩ := D.look hl
    obtain ⟨j, jf, hj⟩ := SevenPoor.other_foll (e := e) (by omega) D.even (D.lead' t).1 f
    have hj : Inner w.1.n (plc r α c t j).1 := (fol_iff D.n5 (D.cells t)).1 hj.1
    obtain ⟨c1, c2, c3, c4⟩ := own_look (f := f) (X := X) D.n5 (team_le D) (D.cells t) D.even n8 D.step_pos (D.lead' t) hin S.high S.calm.start no nw (fun h => SevenLooseHalt.inside_of D h)
      rows' S.low ⟨j, jf, hj⟩ hTn
    refine .inr ⟨⟨rest', aim', low', rim, loose, by rw [e2]; exact hin, by rw [e2]; exact c1, by rw [e2]; exact S.high, c2, ?_⟩, .inr ⟨hl, by rw [h1]; exact c4⟩⟩
    rcases c3 with h | h
    · linarith
    · rw [h, ← h1]; exact S.roof
  obtain ⟨β, b0, b1, e1, e2⟩ := (D.one t l').resolve_right fun h => hl h.1
  have o1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
    rw [e1, part_fst, offs_mix D.b0']
  by_cases h2 : offs b' (plc r α c (t + 1) l').1 < 0
  · refine .inr ⟨⟨rest', aim', low', rim, loose, h2, ?_, ?_, by rw [e2]; exact S.high', by rw [e2]; exact S.roof⟩, .inl ⟨e2, hl⟩⟩
    · rw [e1, e2]; exact S.calm.move b0 b1
    · rw [e1, part_snd]; nlinarith [S.high, S.high']
  · rw [not_lt] at h2
    have h3 : 0 ≤ offs b' (tgt r α c t l').1 := by
      by_contra h3
      rw [not_le] at h3
      have := SevenLooseHalves.mix_lt b0 b1 hin h3
      linarith
    refine .inl ⟨rest', aim', low', rim, ⟨h2, by rw [e2]; exact h3, fun h4 => ?_⟩, loose⟩
    rw [e2]
    rcases h3.eq_or_lt with h5 | h5
    · rw [← h5] at o1; nlinarith
    · exact h5

/-- In one epoch the inside leader lands, or it looks, at rest at the end of its old way. -/
theorem Stroll.to_look (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (E : r.Epoch t u) (hE : r.EpochsBetween (N + 2 + 1) u T)
    (rows : ∀ i, i ≠ f → Inner w.1.n (plc r α c 0 i).1 → (x₀ i).2 - rowOf w.1.col X i = 0) (hf : Inner w.1.n (plc r α c 0 f).1) (S : Stroll r α c e b b' l l' f X x₀ y t) :
    (∃ v, t ≤ v ∧ v ≤ u ∧ Landed r α c b b' l l' f X x₀ y v) ∨
      ∃ v, t ≤ v ∧ v < u ∧ Stroll r α c e b b' l l' f X x₀ y v ∧ r.Looks v l' ∧ plc r α c v l' = tgt r α c t l' ∧ tgt r α c v l' = tgt r α c t l' := by
  obtain ⟨v, v1, v2, v3, v4, v5⟩ := SevenLooseCut.next_look O.duo E l'
  have key : ∀ τ, t ≤ τ → τ ≤ v → (∃ v₀, t ≤ v₀ ∧ v₀ ≤ u ∧ Landed r α c b b' l l' f X x₀ y v₀) ∨ Stroll r α c e b b' l l' f X x₀ y τ := by
    intro τ h
    induction τ, h using Nat.le_induction with
    | base => exact fun _ => .inr S
    | succ τ h ih =>
      intro h2
      rcases ih (by omega) with K | K
      · exact .inl K
      rcases K.next O n8 hB0 hR hN (epochs_earlier (by omega) hE) rows hf with K' | ⟨K', -⟩
      · exact .inl ⟨τ + 1, by omega, by omega, K'⟩
      · exact .inr K'
  rcases key v v1 le_rfl with K | K
  · exact .inl K
  · exact .inr ⟨v, v1, v2, K, v3, v4, v5⟩

/-- **The inside leader comes onto its base column or outside** within `k + 1` epochs, if its target is on the base column, outside, or at most `k` least moves away. -/
theorem Stroll.lands (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) u T)
    (rows : ∀ i, i ≠ f → Inner w.1.n (plc r α c 0 i).1 → (x₀ i).2 - rowOf w.1.col X i = 0) (hf : Inner w.1.n (plc r α c 0 f).1) :
    ∀ (k t : ℕ), Stroll r α c e b b' l l' f X x₀ y t → (0 ≤ offs b' (tgt r α c t l').1 ∨ -offs b' (tgt r α c t l').1 + (X + 1 / 3 - (tgt r α c t l').2) ≤ k * (δ / α)) →
      r.EpochsBetween (k + 1) t u → ∃ v, t ≤ v ∧ v ≤ u ∧ Landed r α c b b' l l' f X x₀ y v := by
  have D := O.duo
  intro k
  induction k with
  | zero =>
    intro t S h E
    obtain ⟨u', E, hu⟩ := E
    have hu : u' ≤ u := hu
    rcases S.to_look O n8 hB0 hR hN E (epochs_earlier hu hE) rows hf with ⟨v, v1, v2, h1⟩ | ⟨v, -, -, S', -, h0, -⟩
    · exact ⟨v, v1, by omega, h1⟩
    · have h1 := S'.inn
      have h2 := S.roof
      rw [h0] at h1
      rcases h with h | h
      · linarith
      · simp only [Nat.cast_zero, zero_mul] at h; linarith
  | succ k ih =>
    intro t S h E
    obtain ⟨u', E, E'⟩ := E
    have E' : r.EpochsBetween (k + 1) u' u := E'
    have hu := epochs_le E'
    rcases S.to_look O n8 hB0 hR hN E (epochs_earlier hu hE) rows hf with ⟨v, v1, v2, h1⟩ | ⟨v, v1, v2, S', hl, h0, h3⟩
    · exact ⟨v, v1, by omega, h1⟩
    have h1 := S'.inn
    rw [h0] at h1
    have h := h.resolve_left (not_le.2 h1)
    push_cast at h
    rcases S'.next O n8 hB0 hR hN (epochs_earlier (by omega) hE) rows hf with K | ⟨K, ⟨-, h4⟩ | ⟨-, h4⟩⟩
    · exact ⟨v + 1, by omega, by omega, K⟩
    · exact absurd hl h4
    · rw [h3] at h4
      obtain ⟨v', a1, a2, a3⟩ := ih (v + 1) K (h4.imp_right fun h4 => by linarith) (epochs_earlier (by omega) E')
      exact ⟨v', by omega, a2, a3⟩

/-- **From any quiet way of a leader strictly inside the start is over in time**: all followers beside `f` rest on their rows under `X`, `f` was on its row at some earlier time or is on it now with any old target,
and no follower has the colour of a leader. -/
theorem over_of_stroll (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (ab : SevenLastAlone.Absent r α c l l')
    (tm : Team (plc r α c s) w.1.col e) (hf : Inner w.1.n (plc r α c 0 f).1) (rows : ∀ i, i ≠ f → Inner w.1.n (plc r α c 0 i).1 → (x₀ i).2 - rowOf w.1.col X i = 0)
    (dp : -((palette w.1.col).card + 1 / 2) ≤ (tgt r α c t f).2 - rowOf w.1.col X f) (S : Stroll r α c e b b' l l' f X x₀ (tgt r α c t f) t)
    (hE : r.EpochsBetween (N + 1 + aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hρ := D.step_pos
  obtain ⟨u, E, hE⟩ := epochs_add (N + 1) hE
  have start : 0 ≤ offs b' (tgt r α c t l').1 ∨ -offs b' (tgt r α c t l').1 + (X + 1 / 3 - (tgt r α c t l').2) ≤ N * (δ / α) := by
    right
    obtain ⟨u', E', -⟩ := E
    obtain ⟨v, -, -, -, v4, -⟩ := SevenLooseCut.next_look D E' l'
    have h1 := (SevenCalledBack.lead_offs (D.lead' v) D.b0').1
    rw [v4] at h1
    have := S.high'
    linarith [hH.1]
  obtain ⟨v, v1, v2, L⟩ := S.lands (N := N) O n8 hB hR (by linarith) (epochs_fewer hE (by unfold aloneEpochs; omega)) rows hf N t start E
  refine hO (over_of_landed (X := X) (f := f) D (by omega) hF hH hN hJ ab tm L.rim L.rim' L.loose hf (fun i hi hi' => ?_) (L.low (D.inner v hf)) (by rw [L.aim]; exact dp) (epochs_earlier v2 hE))
  obtain ⟨h1, h2⟩ := L.rest i hi hi'
  exact ⟨h2.trans h1.symm, by unfold gap; rw [h1]; exact rows i hi (D.inner 0 hi')⟩

/-! ## The way of a leader at a time `t`, from its last look -/

/-- **The leg of the leader `l'` that is not finished at `t`**: it looked at `u < t`, and since then it is on the way to the target it got. -/
def Leg (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l' : Fin w.1.n) (u t : ℕ) : Prop :=
  u < t ∧ r.Looks u l' ∧ tgt r α c t l' = tgt r α c (u + 1) l' ∧
    ∀ v, u ≤ v → v ≤ t → ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c v l' = partWay (plc r α c u l') (tgt r α c (u + 1) l') γ

/-- A leader that rests at `s` rests at each later time, or it is on a leg that began after `s`. -/
theorem leg_or_rest (D : Duo r α c e b b' l l') (h0 : tgt r α c s l' = plc r α c s l') : ∀ t, s ≤ t → tgt r α c t l' = plc r α c t l' ∨ ∃ u, s ≤ u ∧ Leg r α c l' u t := by
  intro t h
  induction t, h using Nat.le_induction with
  | base => exact .inl h0
  | succ t h ih =>
    by_cases hl : r.Looks t l'
    · obtain ⟨-, e2, -⟩ := D.look hl
      refine .inr ⟨t, h, Nat.lt_succ_self t, hl, rfl, fun v h1 h2 => ⟨0, le_rfl, zero_le_one, ?_⟩⟩
      rw [part_zero]
      obtain rfl | rfl : v = t ∨ v = t + 1 := by omega
      · rfl
      · rw [e2]
    obtain ⟨β, b0, b1, e1, e2⟩ := (D.one t l').resolve_right fun h => hl h.1
    rcases ih with h1 | ⟨u, u1, u2, u3, u4, u5⟩
    · exact .inl (by rw [e2, e1, h1, SevenGoodForever.part_same])
    · refine .inr ⟨u, u1, by omega, u3, e2.trans u4, fun v h1 h2 => ?_⟩
      rcases h2.lt_or_eq with h3 | rfl
      · exact u5 v h1 (by omega)
      obtain ⟨γ, g0, g1, g2⟩ := u5 t (by omega) le_rfl
      exact ⟨γ + β * (1 - γ), by nlinarith, by nlinarith, by rw [e1, g2, u4, (SevenLastDown.part_part _ _ _ _).1]⟩

/-- Followers do not rise while `Loose` holds. -/
theorem sinks (D : Duo r α c e b b' l l') (L : ∀ v, s ≤ v → v ≤ t → Loose r α c b b' l l' v) (hg : Inner w.1.n (plc r α c 0 g).1) :
    ∀ u v, s ≤ u → u ≤ v → v ≤ t → (plc r α c v g).2 ≤ (plc r α c u g).2 := by
  intro u v h1 h2
  induction v, h2 using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ v h2 ih => exact fun h => ((L v (by omega) (by omega)).sink.fall D (D.inner v hg)).1.trans (ih (by omega))

/-- **A follower that rests at `u` keeps its place until it is called.** -/
theorem first_call (D : Duo r α c e b b' l l') (hg : Inner w.1.n (plc r α c 0 g).1) (h0 : tgt r α c u g = plc r α c u g) :
    ∀ t, u ≤ t → (plc r α c t g = plc r α c u g ∧ tgt r α c t g = plc r α c u g) ∨ ∃ v, u ≤ v ∧ v < t ∧ SevenLooseCut.Called r α c v g := by
  intro t h
  induction t, h using Nat.le_induction with
  | base => exact .inl ⟨rfl, h0⟩
  | succ t h ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨v, v1, v2, v3⟩
    swap
    · exact .inr ⟨v, v1, by omega, v3⟩
    rcases D.one t g with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · exact .inl ⟨by rw [e1, h1, h2, SevenGoodForever.part_same], by rw [e2, h2]⟩
    · by_cases h3 : tgt r α c (t + 1) g = plc r α c t g
      · exact .inl ⟨by rw [e2, h1], by rw [h3, h1]⟩
      · exact .inr ⟨t, h, by omega, D.inner t hg, hl, h3⟩

/-- `offs` for an end base tells the abscissa. -/
theorem offs_inj {b u v : ℝ} (hb : b ≠ 0) (h : offs b u = offs b v) : u = v := by
  unfold offs at h
  rw [ite_eq_right hb, ite_eq_right hb] at h
  have := mul_left_cancel₀ (fun h => hb (Real.sign_eq_zero_iff.1 h) : Real.sign b ≠ 0) h
  linarith

/-- The point at the fraction `s'` of a ray, in the numbers of the half. -/
theorem on_ray {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b s' : ℝ} {g : Fin n} {p : ℝ × ℝ} (hn : 5 ≤ n) (hc : Cells x e) (hb : b ≠ 0) (hg : Fol e g)
    (h : SevenSeenService.On (SevenLooseCut.inA col x b g) (SevenSeenService.sigD col x b g) Y s' (-offs b p.1) p.2) : p = partWay (b, Y) (sg e col b Y g) s' := by
  have e0 : sg e col b Y g = (b + SevenSeenService.sigA col x b g, Y - SevenSeenService.sigD col x b g) := by
    rw [← SevenSeenService.signal_at, sg, ← at_col hn hc hg]; rfl
  obtain ⟨h1, h2⟩ := h
  rw [e0]
  refine Prod.ext (offs_inj hb ?_) (by rw [part_snd]; simp only; linarith)
  rw [part_fst, offs_mix hb, offs_base hb]
  have e1 : offs b (b + SevenSeenService.sigA col x b g) = -SevenLooseCut.inA col x b g := by
    unfold offs SevenLooseCut.inA
    rw [ite_eq_right hb]; ring
  simp only
  rw [e1]; linarith

/-- The setting for the last leg of the leader `l'` before `t`: no last step from `s` to `t`, both leaders are inside or on their base columns with their targets, `Loose` and `HalfKept` hold on the way, and at `t`
all followers are on their rows under `X` while `l'` is not lower than `X - 1/3`. -/
structure Before (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (s t T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  n8 : 8 ≤ w.1.n
  le : t ≤ T
  order : ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v
  first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v
  rows : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = X - SevenSeenService.below w.1.col i
  high : X - 1 / 3 ≤ (plc r α c t l').2

theorem Before.sink (K : Before r α c e b b' l l' X s t T) (hg : Inner w.1.n (plc r α c 0 g).1) (h1 : s ≤ u) (h2 : u ≤ v) (h3 : v ≤ t) : (plc r α c v g).2 ≤ (plc r α c u g).2 :=
  sinks K.opn.duo (fun v h1 h2 => (K.order v h1 h2).2.loose) hg u v h1 h2 h3

/-- **What a call of a follower `g` of the half of `l'` says** at `v < t`: `l'` stands on a signal point for `g` under a reading `Z`, and the others of the half are on `Z` or on their rows. -/
theorem Before.call (K : Before r α c e b b' l l' X s t T) (h1 : s ≤ v) (h2 : v < t) (hg : g ∈ halfOf (plc r α c v) b') (hC : SevenLooseCut.Called r α c v g) :
    offs b' (plc r α c v l').1 < 0 ∧ ∃ Z k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ plc r α c v l' = sig w.1.n (palette w.1.col).card b' Z (plc r α c v g).1 k ∧
      (∀ j ∈ halfOf (plc r α c v) b', j ≠ g → (plc r α c v j).2 = Z ∨ (plc r α c v j).2 = Z - SevenSeenService.below w.1.col j) ∧
      (plc r α c v l').2 < Z ∧ Z - 1 / 3 ≤ (plc r α c v l').2 := by
  have D := K.opn.duo
  obtain ⟨J, -⟩ := K.order v h1 h2.le
  have hin := SevenLooseInner.called_inside K.opn (by have := K.le; omega) J (K.first v h1 h2) hg hC
  have W : Beside r α c b b' l l' v v := fun v' h3 h4 => by
    obtain rfl : v' = v := by omega
    exact ⟨J.1.1, hin⟩
  obtain ⟨-, hl, hz⟩ := hC
  rcases SevenLooseHalves.call_in D W le_rfl le_rfl hl hg with h | ⟨Z, k, hK, hs, -⟩
  · exact absurd h hz
  have tm := team_le D (J.all D)
  obtain ⟨g1, g2⟩ := mem_half.1 hg
  obtain ⟨-, o2, o3, -⟩ := SevenRowGroups.sig_point (κ := (palette w.1.col).card) (Ξ := Z) D.n5 D.even (D.lead' v).1 (tm.onCol g1) g2 g1 hK.pos hK.le
  rw [← hs] at o2 o3
  exact ⟨hin, Z, k, hK.pos, hK.le, hs, fun j hj hne => hK.rest j hne (SevenLooseHalves.half_at D W le_rfl le_rfl hj).2.2.1, o2, o3⟩

/-- Two followers of the half beside `ν`. -/
theorem Before.two (K : Before r α c e b b' l l' X s t T) (h1 : s ≤ u) (h2 : u ≤ t) (ν : Fin w.1.n) :
    ∃ i ∈ halfOf (plc r α c u) b', ∃ j ∈ halfOf (plc r α c u) b', i ≠ ν ∧ j ≠ ν ∧ j ≠ i := by
  have D := K.opn.duo
  have tm := team_le D ((K.order u h1 h2).1.all D)
  obtain ⟨i, hi, iν, -⟩ := half_other tm D.even K.n8 (D.lead' u).1 ν ν
  obtain ⟨j, hj, jν, ji⟩ := half_other tm D.even K.n8 (D.lead' u).1 ν i
  exact ⟨i, hi, j, hj, iν, jν, ji⟩

theorem Before.inner (K : Before r α c e b b' l l' X s t T) (h1 : s ≤ u) (h2 : u ≤ t) (hg : g ∈ halfOf (plc r α c u) b') : Inner w.1.n (plc r α c 0 g).1 := by
  have D := K.opn.duo
  exact D.inner 0 (inner_of (team_le D ((K.order u h1 h2).1.all D)) (mem_half.1 hg).1)

/-- **No dive inside**: at `t` the leader is not on a leg straight down that began at `u` with all followers at most `3/4` below it. -/
theorem Before.no_dive (K : Before r α c e b b' l l' X s t T) (h1 : s ≤ u) (h2 : u < t) (h3 : ∀ v, u ≤ v → v ≤ t → (plc r α c v l').1 = (plc r α c u l').1 ∧ (plc r α c v l').2 ≤ (plc r α c u l').2)
    (h4 : ∀ g, Inner w.1.n (plc r α c u g).1 → (plc r α c u l').2 - 3 / 4 ≤ (plc r α c u g).2) : False := by
  have D := K.opn.duo
  have bel : ∀ j, 3 / 2 ≤ SevenSeenService.below w.1.col j := fun j => by
    have : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast rk_pos (mem_palette w.1.col j)
    unfold SevenSeenService.below; linarith
  obtain ⟨J, L⟩ := K.order u h1 h2.le
  obtain ⟨ν, a, V, hK⟩ := L.half'
  have hv := (h3 t h2.le le_rfl).2
  have hh := K.high
  rcases hK with ⟨-, rest⟩ | hK
  swap
  · have h5 := h4 ν (D.inner u (K.inner h1 h2.le V.mem))
    have h6 := hK.1
    have := bel ν
    linarith
  obtain ⟨i, hi, j, hj, iν, jν, ji⟩ := K.two h1 h2.le ν
  -- both are called on this leg
  have called : ∀ g ∈ halfOf (plc r α c u) b', g ≠ ν → ∃ v, u ≤ v ∧ v < t ∧ ∃ Z k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧
      (plc r α c u l').1 = (sig w.1.n (palette w.1.col).card b' Z (plc r α c u g).1 k).1 := fun g hg hne => by
    have hi0 := K.inner h1 h2.le hg
    rcases first_call D hi0 (rest g hg hne) t h2.le with ⟨h5, -⟩ | ⟨v, v1, v2, hC⟩
    · exfalso
      have h6 := K.rows g (D.inner t hi0)
      rw [h5] at h6
      have h7 := h4 g (D.inner u hi0)
      have := bel g
      linarith
    · have hg' : g ∈ halfOf (plc r α c v) b' := by
        rw [(SevenLooseInner.nearest_at D J (K.order v (by omega) v2.le).1 V).1]; exact hg
      obtain ⟨-, Z, k, k1, k2, hs, -⟩ := K.call (by omega) v2 hg' hC
      refine ⟨v, v1, v2, Z, k, k1, k2, ?_⟩
      rw [← (h3 v v1 v2.le).1, hs, D.column u (D.inner v hi0)]
  obtain ⟨-, -, -, Z, k, k1, k2, e1⟩ := called i hi iν
  obtain ⟨-, -, -, Z', k', k1', k2', e2⟩ := called j hj jν
  have tm := team_le D (J.all D)
  obtain ⟨i1, i2⟩ := mem_half.1 hi
  obtain ⟨j1, j2⟩ := mem_half.1 hj
  exact ji (tm.foll_inj j1 i1 (SevenMixed.sig_col (D.lead' u).1 (tm.onCol j1) j2 j1 (tm.onCol i1) i2 i1 k1' k2' k1 k2 (e2.symm.trans e1)))

/-- **A service that the leader saw at its last look had a level `Y ≥ X`.** -/
theorem Before.level (K : Before r α c e b b' l l' X s t T) (h1 : s ≤ u) (h2 : u < t) (h3 : ∀ v, u ≤ v → v ≤ t → (plc r α c v l').2 ≤ Y)
    (good : ∀ g ∈ halfOf (plc r α c u) b', (plc r α c u g).2 = Y ∨ (plc r α c u g).2 = Y - SevenSeenService.below w.1.col g) : X ≤ Y := by
  have D := K.opn.duo
  have bel : ∀ j, 3 / 2 ≤ SevenSeenService.below w.1.col j := fun j => by
    have : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast rk_pos (mem_palette w.1.col j)
    unfold SevenSeenService.below; linarith
  -- a follower on its row under `Y` only sinks
  have onrow : ∀ g ∈ halfOf (plc r α c u) b', (plc r α c u g).2 = Y - SevenSeenService.below w.1.col g → X ≤ Y := fun g hg h => by
    have hi0 := K.inner h1 h2.le hg
    have h5 := K.sink hi0 h1 h2.le le_rfl
    rw [K.rows g (D.inner t hi0), h] at h5
    linarith
  obtain ⟨J, L⟩ := K.order u h1 h2.le
  obtain ⟨ν, a, V, hK⟩ := L.half'
  have hh := K.high
  have hv := h3 t h2.le le_rfl
  rcases hK with ⟨-, rest⟩ | hK
  swap
  · refine onrow ν V.mem ((good ν V.mem).resolve_left fun h => ?_)
    have h5 := hK.1
    have h6 := h3 u le_rfl h2.le
    have := bel ν
    linarith
  obtain ⟨i, hi, j, hj, iν, jν, ji⟩ := K.two h1 h2.le ν
  by_contra hXY
  have atY : ∀ g ∈ halfOf (plc r α c u) b', (plc r α c u g).2 = Y := fun g hg => (good g hg).resolve_right fun h => hXY (onrow g hg h)
  -- somebody beside `ν` is called
  have ex : ∃ v, u ≤ v ∧ v < t ∧ ∃ g ∈ halfOf (plc r α c u) b', g ≠ ν ∧ SevenLooseCut.Called r α c v g := by
    have hi0 := K.inner h1 h2.le hi
    rcases first_call D hi0 (rest i hi iν) t h2.le with ⟨h5, -⟩ | ⟨v, v1, v2, hC⟩
    · exfalso
      have h6 := K.rows i (D.inner t hi0)
      rw [h5, atY i hi] at h6
      have := bel i
      linarith
    · exact ⟨v, v1, v2, i, hi, iν, hC⟩
  obtain ⟨v1, v2, g, hg, gν, hC⟩ := Nat.find_spec ex
  have hmin := fun v' => Nat.find_min ex (m := v')
  generalize Nat.find ex = v at v1 v2 hC hmin
  -- another one still rests
  obtain ⟨q, hq, qν, qg⟩ : ∃ q ∈ halfOf (plc r α c u) b', q ≠ ν ∧ q ≠ g := by
    by_cases h : i = g
    · exact ⟨j, hj, jν, by rw [← h]; exact ji⟩
    · exact ⟨i, hi, iν, h⟩
  have hqY : (plc r α c v q).2 = Y := by
    rcases first_call D (K.inner h1 h2.le hq) (rest q hq qν) v v1 with ⟨h5, -⟩ | ⟨v', a1, a2, a3⟩
    · rw [h5]; exact atY q hq
    · exact absurd ⟨a1, by omega, q, hq, qν, a3⟩ (hmin v' a2)
  obtain ⟨Jv, Lv⟩ := K.order v (by omega) v2.le
  obtain ⟨hhv, Vv⟩ := SevenLooseInner.nearest_at (t' := v) D J Jv V
  obtain ⟨hin, Z, k, -, -, -, oth, z1, z2⟩ := K.call (by omega) v2 (by rw [hhv]; exact hg) hC
  have eZ : Z = Y := by
    rcases oth q (by rw [hhv]; exact hq) qg with h | h
    · exact h.symm.trans hqY
    · have := h3 v v1 v2.le
      have := bel q
      linarith
  subst eZ
  obtain ⟨ν', a', V', K'⟩ := Lv.half'
  obtain rfl : ν' = ν := by
    by_contra h
    exact lt_asymm (V'.min ν Vv.mem (Ne.symm h)) (Vv.min ν' V'.mem h)
  have W : Beside r α c b b' l l' v v := fun v' h3 h4 => by
    obtain rfl : v' = v := by omega
    exact ⟨Jv.1.1, hin⟩
  have C := (SevenLoosePending.kept_of_call D (by have := K.n8; omega) W le_rfl V' (by rw [hhv]; exact hg) gν hC (K'.imp_left And.left)).1
  have hν0 := K.inner h1 h2.le V.mem
  have h5 := K.sink hν0 (by omega : s ≤ v) v2.le le_rfl
  rw [K.rows ν' (D.inner t hν0)] at h5
  rcases oth ν' V'.mem (Ne.symm gν) with h | h
  · have := bel ν'
    linarith
  · linarith

/-- At `Midway` a level way towards the base column or outside, or no way at all, is quiet. -/
theorem way_level (D : Duo r α c e b b' l l') (M : Midway r α c e b b' l l' X t) (h1 : (tgt r α c t l').2 = (plc r α c t l').2)
    (h2 : offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c t l').1) :
    SevenRowGroups.Calm e w.1.col b' X (plc r α c t l') (tgt r α c t l') ∧ X - 1 / 3 ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ X + 1 / 3 :=
  ⟨calm_level D.b0' D.n5 D.even (D.lead' t).1 M.quiet M.high h1 h2, by rw [h1]; exact M.high, by rw [h1]; linarith [M.below]⟩

/-- The same from the place `p` where the leg began. -/
theorem way_level' (D : Duo r α c e b b' l l') (M : Midway r α c e b b' l l' X t) {p : ℝ × ℝ} {γ : ℝ} (g1 : γ ≤ 1) (ep : plc r α c t l' = partWay p (tgt r α c t l') γ)
    (h1 : (tgt r α c t l').2 = p.2) (h2 : offs b' p.1 ≤ offs b' (tgt r α c t l').1) :
    SevenRowGroups.Calm e w.1.col b' X (plc r α c t l') (tgt r α c t l') ∧ X - 1 / 3 ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ X + 1 / 3 := by
  have op : offs b' (plc r α c t l').1 = offs b' p.1 + γ * (offs b' (tgt r α c t l').1 - offs b' p.1) := by
    nth_rw 1 [ep]
    rw [part_fst, offs_mix D.b0']
  have hp : (plc r α c t l').2 = p.2 + γ * ((tgt r α c t l').2 - p.2) := by
    nth_rw 1 [ep]
    rw [part_snd]
  exact way_level D M (by rw [hp, h1]; ring) (by rw [op]; nlinarith)

/-- **The target of the leader is outside**: it is on a level leg, which is quiet. -/
theorem way_out (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (u + 1) T) (S : Loose r α c b b' l l' u) (hl : r.Looks u l')
    (e3 : tgt r α c t l' = tgt r α c (u + 1) l') {γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (ep : plc r α c t l' = partWay (plc r α c u l') (tgt r α c t l') γ)
    (M : Midway r α c e b b' l l' X t) (hin : offs b' (plc r α c t l').1 < 0) (out : 0 < offs b' (tgt r α c t l').1) :
    SevenRowGroups.Calm e w.1.col b' X (plc r α c t l') (tgt r α c t l') ∧ X - 1 / 3 ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ X + 1 / 3 := by
  have D := O.duo
  have uT := epochs_le hE
  have hT := (D.look hl).2.2
  rw [← e3] at hT
  have hP : offs b' (plc r α c u l').1 < 0 := by
    by_contra h
    rw [not_lt] at h
    rw [ep, part_fst, offs_mix D.b0'] at hin
    linarith [mul_nonneg g0 out.le, mul_nonneg (sub_nonneg.2 g1) h]
  have no := S.no_home D
  by_cases hS : Snd w.1.col (plc r α c u) l'
  · exfalso
    have hins := SevenLooseHalt.inside_of D hS
    have tm := team_le D hins
    obtain ⟨Y, g, hg, q, q', -, -, q0', -, -, ⟨h1, -⟩, -⟩ := SevenLooseCut.ride_of tm tm D.even (D.lead' u) D.b0' D.step_pos hT hS hins hP
      (fun h => by rw [h] at out; linarith) (y := fun g => (plc r α c u g).2) fun _ _ => rfl
    have h2 := (SevenLooseCut.sig_num tm D.even (D.lead' u).1 D.b0' hg).1.1
    linarith [mul_nonneg q0' h2.le]
  · obtain ⟨W, hW, h1 | ⟨h1, h2, -⟩ | ⟨h1, -, -⟩⟩ := SevenLooseHalves.break_in D.n5 (D.lead' u) D.b0' hT (by linarith) no (O.no_wait (by omega)) hS
    · exact (O.finished_end hB0 hR hl no hS (.inr ⟨W, hW, .inl h1⟩) hN hE).elim
    · exact way_level' D M g1 ep h1 h2
    · rw [h1] at out; linarith

/-- **A way along a ray of the level `Y`** that a good view at `u` gave is quiet at `t`. -/
theorem Before.ray (K : Before r α c e b b' l l' X s t T) (M : Midway r α c e b b' l l' X t) (su : s ≤ u) (ut : u < t)
    (way : ∀ v, u ≤ v → v ≤ t → ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c v l' = partWay (plc r α c u l') (tgt r α c t l') γ) (hg : g ∈ halfOf (plc r α c u) b') {q q' : ℝ}
    (q0 : 0 ≤ q) (q1 : q ≤ 1) (q0' : 0 ≤ q') (q1' : q' ≤ 1)
    (o1 : SevenSeenService.On (SevenLooseCut.inA w.1.col (plc r α c u) b' g) (SevenSeenService.sigD w.1.col (plc r α c u) b' g) Y q (-offs b' (plc r α c u l').1) (plc r α c u l').2)
    (o2 : SevenSeenService.On (SevenLooseCut.inA w.1.col (plc r α c u) b' g) (SevenSeenService.sigD w.1.col (plc r α c u) b' g) Y q' (-offs b' (tgt r α c t l').1) (tgt r α c t l').2)
    (good : ∀ j ∈ halfOf (plc r α c u) b', (plc r α c u j).2 = Y ∨ (plc r α c u j).2 = Y - SevenSeenService.below w.1.col j) :
    SevenRowGroups.Calm e w.1.col b' X (plc r α c t l') (tgt r α c t l') ∧ X - 1 / 3 ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ X + 1 / 3 := by
  have D := K.opn.duo
  have hB' := (D.lead' u).1
  have tm := team_le D ((K.order u su ut.le).1.all D)
  obtain ⟨c1, c2⟩ := mem_half.1 hg
  have hf := (fol_iff D.n5 (D.cells u)).2 (inner_of tm c1)
  have hof : Own b' (colOf e g) := by rw [← at_col D.n5 (D.cells u) hf]; exact c2
  have r1 := on_ray D.n5 (D.cells u) D.b0' hf o1
  have r2 := on_ray D.n5 (D.cells u) D.b0' hf o2
  obtain ⟨-, d0, dn, -⟩ := (SevenLooseCut.sig_num tm D.even hB' D.b0' hg).1
  have d3 : SevenSeenService.sigD w.1.col (plc r α c u) b' g ≤ 1 / 3 := by
    nlinarith [sq_nonneg (SevenLooseCut.inA w.1.col (plc r α c u) b' g)]
  obtain ⟨-, o1⟩ := o1
  obtain ⟨-, o2⟩ := o2
  generalize SevenSeenService.sigD w.1.col (plc r α c u) b' g = d at d0 dn d3 o1 o2
  have k1 := mul_nonneg q0 d0.le
  have k2 := mul_nonneg q0' d0.le
  have k3 : q * d ≤ 1 / 3 := by nlinarith
  have k4 : q' * d ≤ 1 / 3 := by nlinarith
  have hXY : X ≤ Y := K.level su ut (fun v h1 h2 => by
    obtain ⟨γ', a1, a2, a3⟩ := way v h1 h2
    rw [a3, part_snd]; nlinarith) good
  obtain ⟨γ, g0, g1, ep⟩ := way t ut.le le_rfl
  have hp3 : Y - 1 / 3 ≤ (plc r α c t l').2 := by rw [ep, part_snd]; nlinarith
  have := M.below
  refine ⟨calm_ray D.n5 D.even hB' hf hof hXY (s := q + γ * (q' - q)) (s' := q') (by nlinarith) (by nlinarith) q0' q1' ?_ r2, by linarith, by linarith⟩
  rw [ep, r2]
  nth_rw 1 [r1]
  exact Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)

/-- **The target of the leader is inside or on its base column**: the way is a part of a ray, or level; it is no dive. -/
theorem Before.way (K : Before r α c e b b' l l' X s t T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (u + 1) T) (M : Midway r α c e b b' l l' X t)
    (su : s ≤ u) (ut : u < t) (hl : r.Looks u l') (e3 : tgt r α c t l' = tgt r α c (u + 1) l')
    (way : ∀ v, u ≤ v → v ≤ t → ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c v l' = partWay (plc r α c u l') (tgt r α c t l') γ) :
    SevenRowGroups.Calm e w.1.col b' X (plc r α c t l') (tgt r α c t l') ∧ X - 1 / 3 ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ X + 1 / 3 := by
  have D := K.opn.duo
  have hn : 6 ≤ w.1.n := by have := K.n8; omega
  obtain ⟨J, -⟩ := K.order u su ut.le
  obtain ⟨J', -⟩ := K.order (u + 1) (by omega) (by omega)
  obtain ⟨γ, g0, g1, ep⟩ := way t ut.le le_rfl
  have F := SevenLooseCut.fan_of (team_le D (J.all D)) D.even hn (D.lead' u).1 D.b0'
  have h := SevenLooseInner.leg_or_out K.opn hn hB0 hR hN hE J J' (K.first u su ut) hl (congrFun (D.look hl).2.1 l')
  rw [← e3] at h
  rcases h with (⟨h1, h2⟩ | ⟨Y, g, hg, q, q', q0, q1, q0', q1', o1, o2, seen, -, h3⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, h3⟩) | ⟨h1, g, hg, q', q0', q1', o2, ⟨-, -, good⟩, -⟩
  · exact way_level' D M g1 ep h2 (by linarith)
  · refine K.ray M su ut way hg q0.le q1 q0' q1' o1 o2 fun j hj => ?_
    rcases seen j hj with h | h | ⟨h4, -, h5⟩
    · exact .inl h
    · exact .inr h
    · exfalso
      obtain ⟨h6, rfl⟩ := F.ray hg hj q0 one_pos o1 h5
      rcases h3 with ⟨h7, -⟩ | ⟨-, h7, -⟩
      · linarith
      · simp only at h7 h4; linarith
  · exact way_level' D M g1 ep h1 (by linarith)
  · have hx : (tgt r α c t l').1 = (plc r α c u l').1 := offs_inj D.b0' (by linarith)
    exact (K.no_dive su ut (fun v a1 a2 => by
      obtain ⟨γ', a3, a4, a5⟩ := way v a1 a2
      rw [a5, part_fst, part_snd, hx]
      exact ⟨by ring, by nlinarith⟩) fun g hg => h3 g (SevenLooseHalves.mem_folls.2 hg)).elim
  · exact K.ray M su ut way hg le_rfl zero_le_one q0' q1' ⟨by rw [h1]; ring, by ring⟩ o2 good

/-- **At a last step with the leader `l'` strictly inside, the way of `l'` is quiet**, wherever it goes: home, to a signal point or a part of the way to it, or level outwards.  `l'` rested at some time `s` with `LooseOrder`,
and `t` is the first last step after `s`. -/
theorem way_of_step (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : LooseOrder r α c b b' l l' s) (h0 : tgt r α c s l' = plc r α c s l') (st : s ≤ t)
    (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (M : Midway r α c e b b' l l' X t) (hin : offs b' (plc r α c t l').1 < 0)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) :
    SevenRowGroups.Calm e w.1.col b' X (plc r α c t l') (tgt r α c t l') ∧ X - 1 / 3 ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ X + 1 / 3 := by
  have D := O.duo
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hN' : H + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)
  rcases leg_or_rest D h0 t st with h | ⟨u, su, ut, hl, e3, way⟩
  · exact way_level D M (by rw [h]) (by rw [h])
  rw [← e3] at way
  have hEu : r.EpochsBetween (N + 2 + 1) (u + 1) T := epochs_earlier (by omega) hE'
  by_cases out : 0 < offs b' (tgt r α c t l').1
  · have L := SevenLooseReturn.loose_on O hB0 hR hN' hE' K.loose fun v h1 h2 h => first v h1 h2 (SevenLooseInner.LastRise.last h)
    obtain ⟨γ, g0, g1, ep⟩ := way t ut.le le_rfl
    exact way_out O hB0 hR hN' hEu (L u su ut.le) hl e3 g0 g1 ep M hin out
  have order := SevenLastPending.order_upto D (by omega) O.frame hH hN O.opn K st first (by rw [M.still, M.home, offs_base D.b0]) (not_lt.1 out) hE
  have B₀ : Before r α c e b b' l l' X s t T := ⟨O, n8, epochs_le hE, order, first, fun i hi => by
    have := M.rows i hi.foll
    unfold gap at this
    rw [SevenSeenService.row_at] at this; linarith, M.high⟩
  exact B₀.way hB0 hR hN' hEu M su ut hl e3 way

/-! ## A last step while a leader is strictly inside, with any target -/

/-- **The start is over in time from the first last step `t` after a rest of `l'`, if `l'` is strictly inside at `t`**, whatever its target is, and at most one follower has an old target. -/
theorem over_of_midway (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' s)
    (h0 : tgt r α c s l' = plc r α c s l') (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t) (hin : offs b' (plc r α c t l').1 < 0)
    (one : ∀ i j, Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → tgt r α c t i ≠ plc r α c t i → tgt r α c t j ≠ plc r α c t j → i = j)
    (hE : r.EpochsBetween (N + 1 + aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨X, M⟩ := midway_of_step D (by omega) St hin
  have tm := M.team
  have rows : ∀ i, Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = 0 := fun i hi => M.rows i hi.foll
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have tT := epochs_le hE
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hEo : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold aloneEpochs SevenLastAlone.absentEpochs SevenLooseReturn.outEpochs; omega)
  obtain ⟨cm, h1, h2⟩ := way_of_step O n8 hH hN K h0 st first M hin hEo
  have loose := SevenLooseReturn.loose_on (N := N) O hB hR (by linarith) (epochs_fewer hEo (by unfold SevenLooseReturn.outEpochs; omega)) K.loose
    (fun v h1 h2 h => first v h1 h2 (SevenLooseInner.LastRise.last h)) t st le_rfl
  obtain ⟨f, hf, rest⟩ : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i := by
    by_cases h : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ tgt r α c t f ≠ plc r α c t f
    · obtain ⟨f, h1, h2⟩ := h
      exact ⟨f, h1, fun i hi hi' => by_contra fun h3 => hi (one i f hi' h1 h3 h2)⟩
    · obtain ⟨f, -, -, -, hf⟩ := SevenHaltSix.foll_ne tm (by omega) D.even l l l
      exact ⟨f, inner_of tm hf, fun i _ hi' => by_contra fun h3 => h ⟨i, hi', h3⟩⟩
  have S : Stroll r α c e b b' l l' f X (plc r α c t) (tgt r α c t f) t :=
    ⟨fun i hi hi' => ⟨rfl, rest i hi hi'⟩, rfl, fun h => (rows f h).le, rim_base D.b0 M.home (by rw [M.still]; exact M.home), loose, hin, cm, M.high, h1, h2⟩
  refine hO (over_of_stroll (J := J) D n8 hF hH hN hJ M.absent tm (D.inner 0 hf) (fun i _ hi' => rows i (D.inner t hi')) ?_ S hE)
  have h3 := SevenLastPending.depth O (D.inner 0 hf) t tT
  have h4 : (plc r α c t f).2 - rowOf w.1.col X f = 0 := rows f hf
  linarith

/-- **`LooseOrder` with a rest as its origin**: at some `s₀ ≤ s` there is `LooseOrder`, all robots rest, and there is no last step from `s₀` to `s`, `s` not counted.  It is `OldRooted` with resting leaders at the root. -/
def RestRooted (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s : ℕ) : Prop :=
  ∃ s₀ ≤ s, LooseOrder r α c b b' l l' s₀ ∧ tgt r α c s₀ = plc r α c s₀ ∧ ∀ v, s₀ ≤ v → v < s → ¬ LastStep r α c v

theorem RestRooted.old (K : RestRooted r α c b b' l l' s) : OldRooted r α c b b' l l' s := by
  obtain ⟨s₀, h1, h2, h3, h4⟩ := K
  exact ⟨s₀, h1, h2, fun i _ => by rw [h3], h4⟩

/-- **A rest with no leader outside** is `RestRooted`. -/
theorem restRooted_rest (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (h0 : tgt r α c s = plc r α c s) (W : offs b (plc r α c s l).1 ≤ 0 ∧ offs b' (plc r α c s l').1 ≤ 0) :
    RestRooted r α c b b' l l' s :=
  ⟨s, le_rfl, SevenLastPending.order_of_rest D hn h0 W, h0, fun _ h1 h2 => absurd h1 (not_le.2 h2)⟩

/-- `RestRooted` lasts up to the first last step, and holds at this step itself. -/
theorem restRooted_upto (K : RestRooted r α c b b' l l' s) (sv : s ≤ v) (first : ∀ u, s ≤ u → u < v → ¬ LastStep r α c u) : RestRooted r α c b b' l l' v := by
  obtain ⟨s₀, h1, h2, h3, h4⟩ := K
  exact ⟨s₀, h1.trans sv, h2, h3, fun u h5 h6 => (lt_or_ge u s).elim (h4 u h5) fun h => first u h h6⟩

/-- **Cases A1 and B with a leader strictly inside, for either leader**: at the first last step `t` after `s` a leader `q` is strictly inside, with any target, and at most one follower has an old target. -/
theorem over_of_inner (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t)
    (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t) {β : ℝ} {q : Fin w.1.n} (hq : Leads (plc r α c t) β q) (hin : offs β (plc r α c t q).1 < 0)
    (one : ∀ i j, Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → tgt r α c t i ≠ plc r α c t i → tgt r α c t j ≠ plc r α c t j → i = j)
    (hE : r.EpochsBetween (N + 1 + aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨s₀, st₀, h2, h3, h4⟩ := restRooted_upto K st first
  rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact over_of_midway D.symm n8 hF hH.symm hN hJ h2.symm (congrFun h3 _) st₀ h4 St hin one hE
  · exact over_of_midway D n8 hF hH hN hJ h2 (congrFun h3 _) st₀ h4 St hin one hE

/-! ## What is left -/

/-- **At a last step no leader is outside**, so if none is strictly inside, all are exactly on their base columns. -/
theorem home_of_step (D : Duo r α c e b b' l l') (St : LastStep r α c t) (h : ∀ β p, Leads (plc r α c t) β p → ¬ offs β (plc r α c t p).1 < 0) :
    ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
  rcases St with ⟨_, _, h1⟩ | ⟨_, _, _, _, _, hS, _⟩
  · exact h1
  · exact fun β p hp => SevenOver.offs_zero (le_antisymm (SevenLooseHalt.inside_of D hS β p hp) (not_lt.1 (h β p hp)))

/-- **What is left at the first last step `t` after `s`**: `SevenLastInsideOld.InsideLeft` holds, with the same `t`, and at `t` two followers have old targets, or all leaders are exactly on their base columns. -/
def OutsideLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  InsideLeft r α c e b b' l l' s T ∧ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧
    ((∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j) ∨
      ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)

/-- `InsideLeft` with a later end. -/
theorem insideLeft_mono {T' : ℕ} (h : InsideLeft r α c e b b' l l' s T) (hT : T ≤ T') : InsideLeft r α c e b b' l l' s T' := by
  obtain ⟨⟨t', a1, a2, a3⟩, t, b1, b2, b3⟩ := h
  exact ⟨⟨t', a1, a2.trans hT, a3⟩, t, b1, b2.trans hT, b3⟩

/-- The number of epochs of `over_or_left_outside`. -/
def outsideEpochs (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ := insideEpochs n κ ρ H J N S + (N + 1 + aloneEpochs J N S)

/-- **From `RestRooted`, without case B for a leader strictly inside**, every even `n ≥ 8`: in time the start is over, or `OutsideLeft` at the first last step after `s`. -/
theorem over_or_left_outside (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (outsideEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ OutsideLeft r α c e b b' l l' s T := by
  have left := fun T' => over_or_left_inside D n8 hF hH hN hJ K.old (T := T')
  have inner := fun t T' => over_of_inner (t := t) (T := T') D n8 hF hH hN hJ K
  unfold outsideEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize insideEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  generalize N + 1 + aloneEpochs J N (SevenStartEnds.size δ w.1) = L₂ at hE inner
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases left T₁ hE₁ with ⟨u, hu, h⟩ | h
  · exact .inl ⟨u, hu.trans T1, h⟩
  obtain ⟨-, t, st, tT, hL, first, -⟩ := id h
  by_cases two : ∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j
  · exact .inr ⟨insideLeft_mono h T1, t, st, tT.trans T1, hL, first, .inl two⟩
  by_cases ins : ∃ β q, Leads (plc r α c t) β q ∧ offs β (plc r α c t q).1 < 0
  · obtain ⟨β, q, hq, hin⟩ := ins
    exact .inl (inner t T st first hL hq hin (fun i j hi hj oi oj => by_contra fun ij => two ⟨i, j, ij, hi, hj, oi, oj⟩) (epochs_earlier tT hE₂))
  · exact .inr ⟨insideLeft_mono h T1, t, st, tT.trans T1, hL, first, .inr (home_of_step D hL fun β p hp h => ins ⟨β, p, hp, h⟩)⟩

/-- **From the start of a run** in a frame with no leader outside: the start is over in time, or at the first last step two followers have old targets or all leaders are exactly on their base columns. -/
theorem start_left_outside (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (outsideEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ OutsideLeft r α c e b b' l l' 0 T := by
  have left := over_or_left_outside D n8 hF hH hN hJ (restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize outsideEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end SevenLastOutsideOld

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
