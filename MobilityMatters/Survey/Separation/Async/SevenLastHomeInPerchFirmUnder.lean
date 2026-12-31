module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInPerchFirmLook

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: the last case of `Perch` ends the start, so case B is reduced without `Perch`

Hub task 8157, after 8140 (`SevenLastHomeInPerchFirmLook.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: `Perch` is removed from the reduction of case B; a foreign colour that is read, and the target of `l'` outside, stay open.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside; `j` is the farthest follower of the half of `l'`, `0` to `1/4` above its row, and `l'` cannot call it down (`PerchFirm`).  *Row* means the row under `X`; a later colour means a lower row.
`PerchFirmLookRest` (8140), the only case that was left: `l` has another colour than `j`, looks at `t` and is under `X`; it has the colour of `l'`, and no follower has this colour.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`perchFirmUnder_ends`**, **`over_of_perchFirmLookRest`**: `Perch` with `PerchFirmLookRest` at a first last step: the start is over within `perchFirmUnderEpochs` epochs.  That `t` is itself a last step is not used, nor `Early`.
* **`over_or_homePerchFirmUnderRest`**: case B with both leaders home, **without `Perch`**: over in time, or `HomePerchFirmUnderRest` for one of the two leaders, that is the target of `l'` is outside (`OutRest`), or it is strictly inside and a foreign colour is read (`Foreign`).  The epochs are those of 8140.
* `HomePerchFirmUnderRest` is part of the old residual (`HomePerchFirmUnderRest.above`), and what is taken out is over in time.

## Why

* **What `l` reads.**  With `l` under `X` no service is seen, so a good view of `l` is a final phase for `X`; the colour of `l'` is on no follower, so `l` goes towards `(b, X)`.  In a view that is not good `l` goes straight down (outwards is excluded by `calm_quiet`).
* **The followers.**  A last signal needs a leader of the colour of the caller, and there is none.  So every follower but `j` rests on its row from `t` on, and `j` can only sink, not under its row (`PerchFirmUnderRun.next`).  How low `l` is does not matter for this, so no follower of a later colour than `j` is needed.
* **The end** (`PerchFirmUnderRun.ends`).  `l'` is not blind for ever (`SevenLastHomeAlone.blind_over`), so it has a good look.  If `l` does not aim lower then, places and targets are in order, an old target of `j` included, and the start is over (`PerchFirmUnderRun.over_up`).
  If `l` sinks, it is not at `X`, so `l'` sees a final phase and all followers rest on their rows.  Until `l` looks, `l'` goes home on its ray or its base column (`PerchFirmUnderWay`), as long as `l` is not under the lowest row.  If `l` looks while it is not under this row, the state is in order, and the start is over.
  Otherwise `l` comes under the lowest row.  From then on neither leader has a good view (`PerchFirmUnderSet.seen`), `l` never rises (`PerchFirmUnderRun.sunk_next`), and `l'` is blind for ever: again the start is over.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot), `hN` and `hJ` (lower bounds for `N` and `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Last* is `St : LastStep` at `t`.
*Run* is `S : PerchFirmUnderRun` at `t`.

For places `x` and targets `y`: *Set* is `C : PerchFirmUnderSet`, *Team* is `tm`, *Order* is `hI : InOrder` for `X`, *Leader* is `hp` (`p` leads the base `β`), *Absent* is `ab` (no follower has the colour of `p`), *Good* is `hS : Snd` (a good view of `p`, or of the leader named), *On its row* is `j0` (`j` is on its row).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchFirmUnderRest`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, Last, Home, `off` (the target of a leader is off its base column), `hE` with `(crestEpochs + (blindEpochs + calmEpochs)) + perchFirmLookTurnEpochs` | PROVED: over in time, or `HomePerchFirmUnderRest` for one of the two leaders |
| `over_or_firmUnderRest` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, `hE` with `perchFirmUnderEpochs`, Home, `h : HomePerchFirmLookRest` | PROVED: over in time, or `HomePerchFirmUnderRest` |
| `HomePerchFirmUnderRest.above` | `h` (the state) | PROVED: `HomePerchFirmLookRest` |
| **`over_of_perchFirmLookRest`** | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, `hE` with `perchFirmUnderEpochs`, Home, Inside, `h : Perch`, `L : PerchFirmLookRest` | PROVED: over by `T` |
| **`perchFirmUnder_ends`** | Open, `8 ≤ n`, Bounds, Rooted, `hE` with `perchFirmUnderEpochs`, Home, Inside, `h : Perch`, `L : PerchFirmLookRest` | PROVED: impossible, so the start is over by `T` |
| **`PerchFirmUnderRun.ends`** | Open, `8 ≤ n`, Bounds, Run, `hE` with `perchFirmUnderEpochs` | PROVED: impossible, so the start is over by `T` |
| **`PerchFirmUnderRun.next`** | Open, `8 ≤ n`, Bounds, Run, `hE` with `tailEpochs` from `t + 1` | PROVED, one event: the state again |
| `PerchFirmUnderRun.over_up` | Duo, Run, `hl` (`l'` looks at `t`), Good for `l'`, `up` (`l` does not aim lower) | PROVED: over at `t` |
| `PerchFirmUnderRun.sink_next` | Duo, Run, `no` (not over at `t`), `h : PerchFirmUnderSink` | PROVED, one event: `PerchFirmUnderSunk`; or `l` does not look, and `PerchFirmUnderSink` again |
| `PerchFirmUnderRun.sunk_next` | Duo, Run, `h : PerchFirmUnderSunk` | PROVED, one event: `PerchFirmUnderSunk` again |
| `PerchFirmUnderRun.rests` | Run, Duo, On its row | PROVED: all followers rest |
| `PerchFirmUnderRun.out`, `PerchFirmUnderRun.set` | Run, Duo | PROVED: no leader is outside; the places are a `PerchFirmUnderSet` |
| `PerchFirmUnderSet.still` | Set, `on` (`l'` is on its base column), `hi` (`i` is a follower), `lvl` (it can read no other level than `X`), `hT : Turn` for `i` | PROVED, one look: `i` keeps its height |
| `PerchFirmUnderSet.goes` | Set, `hH`, `hW`, `hin` (no homecoming, no complete break, no leader outside), `hT : Turn` for `l`, `hz` (its target is on the base column), Good for `l` | PROVED, one look: `l` does not aim over `X`; at `X` it stays |
| `PerchFirmUnderSet.good` | Set, Leader, `h` (`p = l'`, or `j` is on its row), Good | PROVED, one view: in order if all rest |
| `PerchFirmUnderSet.seen` | Set, Leader, Good | PROVED, one view: `l` is not under the lowest row |
| `PerchFirmUnderSet.order` | Set, On its row, `hy` (the followers rest), `lo` (`l` is not under the lowest row), `hl` (its target is on the base column, not lower than its place, not over `X`), `hl' : PerchFirmUnderWay` for `l'` | PROVED: in order |
| `PerchFirmUnderSet.serve_top` | Set, `S : Serve` | PROVED: `l` is at `(b, X)`, and the level is `X` |
| `PerchFirmUnderSet.level` | Set, Leader, `hI : InFinal` for the view of `p` | PROVED: the level is `X` |
| `PerchFirmUnderSet.absent`, `.nl`, `.kj` | Set; `.nl`: Leader; `.kj`: `hf` (`f` is a follower of the half of `l`) | PROVED: no follower has the colour of a leader; no follower is `p`; `f` is not `j` |
| `perchFirmUnder_kind` | Order, Leader, Absent | PROVED: `p` is on a ray with its target, or on its base column, not aiming lower |
| `perchFirmUnder_aim` | Team, Order, Leader, Absent | PROVED: bounds for the height of the target of `p` |
| `PerchFirmUnderWay.rest` | `h : PerchFirmUnderWay` | PROVED: the same with the place as the target |
| `perchFirmUnder_floor` | none | PROVED: the lowest row is at least `3/2` under the level |
| `PerchFirmUnderSet`, `PerchFirmUnderWay`, `PerchFirmUnderRun`, `PerchFirmUnderSink`, `PerchFirmUnderSunk`, `perchFirmUnderEpochs`, `InPerchFirmUnderRest`, `HomePerchFirmUnderRest` | | DEFINED |

No computation and no simulation was made for this file (0 CPU-minutes); all statements are Lean proofs.

## Not covered here

* **A foreign colour is read** (`Foreign`) with the target of `l'` strictly inside: `InPerchFirmUnderRest`, kept as it is in 8140.  Not shown to end, nor to be impossible, and no run that is never over is given.
* **The target of `l'` outside** (`OutRest`), kept as it is.
* **Whether an admitted run reaches `PerchFirmLookRest`, or the states that are left**: not treated.  It is not proved that the state taken out here is not over at `t`, and strictness of the inclusion in `HomePerchFirmLookRest` has no witness in Lean.
* **A leader off its base column at `t`** (with `Drift`); case C; **`n = 6`**; odd teams; case A2.1.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, p. 184 (every colour is on at least two robots), pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeInPerchFirmUnder

/-! ## 1. One state: no follower has the colour of a leader, and only `j` can be off its row -/

section state

open Service (InOrder)
open SevenMixed (Turn Snd)
open SevenSeenInside (seenBy)
open SevenLastHomeInNearCalm (calm_row calm_way_zero calm_seen)

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {a : Fin m} {f g i j k l l' p : Fin n} {b b' β X Ξ ρ : ℝ} {z : ℝ × ℝ}

/-- **What is used of the places.**  No follower has the colour of `l` or that of `l'`.  `l` is on its base column, not over `X`, and it may be as low as it likes; `l'` is between `X - 1/3` and `X`.
`j`, in the half of `l'`, is `0` to `1/4` above its row; every other follower is on its row.  `k` and `g` are two followers of the half of `l`. -/
structure PerchFirmUnderSet (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' j k g : Fin n) (X : ℝ) : Prop where
  team : Team x col e
  even : ¬ Odd n
  lead : Leads x b l
  lead' : Leads x b' l'
  third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')
  ne : b ≠ b'
  base : (x l).1 = b
  low : (x l).2 ≤ X
  high : X - 1 / 3 ≤ (x l').2 ∧ (x l').2 ≤ X
  hj : Foll n (x j).1 ∧ Own b' (x j).1
  hk : Foll n (x k).1 ∧ Own b (x k).1
  hg : Foll n (x g).1 ∧ Own b (x g).1
  gk : g ≠ k
  rows : ∀ f, Foll n (x f).1 → f ≠ j → gap col x X f = 0
  strip : 0 ≤ gap col x X j ∧ gap col x X j ≤ 1 / 4
  ab : ∀ f, Foll n (x f).1 → col f ≠ col l ∧ col f ≠ col l'

/-- **The way of a leader that does not leave**: inwards on the ray to a signal point, or up its base column. -/
def PerchFirmUnderWay (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (X β : ℝ) (p : Fin n) : Prop :=
  (∃ f, Foll n (x f).1 ∧ Own β (x f).1 ∧ ∃ s s' : ℝ, 0 ≤ s' ∧ s' ≤ s ∧ s ≤ 1 ∧ x p = onWay β X (signalFor col x β X f) s ∧ y p = onWay β X (signalFor col x β X f) s') ∨
    ((x p).1 = β ∧ (y p).1 = β ∧ (x p).2 ≤ (y p).2 ∧ (y p).2 ≤ X)

/-- The lowest row is at least `3/2` under the level. -/
theorem perchFirmUnder_floor (col : Fin n → Fin m) (X : ℝ) (i : Fin n) : row X (palette col).card ≤ X - 1 - 1 / 2 :=
  (Service.row_card_le_rowOf col X i).trans (calm_row col X i)

theorem PerchFirmUnderSet.absent (C : PerchFirmUnderSet x col e b b' l l' j k g X) : ∀ β p, Leads x β p → ∀ f, Foll n (x f).1 → col f ≠ col p := fun β p hp f hf => by
  rcases C.third β p hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [(C.ab f hf).1, (C.ab f hf).2]

theorem PerchFirmUnderSet.kj (C : PerchFirmUnderSet x col e b b' l l' j k g X) (hf : Foll n (x f).1 ∧ Own b (x f).1) : f ≠ j := fun h => by
  rw [h] at hf
  exact C.ne (own_unique C.lead.1 C.lead'.1 (C.team.onCol hf.1) hf.2 C.hj.2)

theorem PerchFirmUnderSet.nl (C : PerchFirmUnderSet x col e b b' l l' j k g X) (hp : Leads x β p) : ∀ f, Foll n (x f).1 → f ≠ p := fun _ hf h => C.team.not_foll hp (h ▸ hf)

/-- **In order, a leader whose colour no follower has** is on a ray with its target, outwards only if the follower is off its row; or on its base column, not aiming lower. -/
theorem perchFirmUnder_kind (hI : InOrder col x y X) (hp : Leads x β p) (ab : ∀ f, Foll n (x f).1 → col f ≠ col p) :
    (∃ f, Foll n (x f).1 ∧ Own β (x f).1 ∧ ∃ s s' : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ s' ∧ s' ≤ 1) ∧ x p = onWay β X (signalFor col x β X f) s ∧ y p = onWay β X (signalFor col x β X f) s' ∧
      (s < s' → (x f).2 ≠ rowOf col X f)) ∨ ((x p).1 = β ∧ (y p).1 = β ∧ (x p).2 ≤ (y p).2 ∧ (y p).2 ≤ X) := by
  rcases hI.1 with ⟨S, -⟩ | F
  · obtain ⟨f, hf, of, s, s', s0, s1, t0, t1, ex, ey, up, -⟩ := S.lead β p hp
    exact .inl ⟨f, hf, of, s, s', ⟨s0, s1⟩, ⟨t0, t1⟩, ex, ey, up⟩
  · rcases F.lead β p hp with ⟨⟨f, hf, hc⟩, -⟩ | ⟨h, h'⟩ | ⟨-, -, -, -, -, f, cf, -⟩ | ⟨-, ⟨f, hf, of, s, s', s0, s1, s2, ex, ey⟩ | ⟨-, h1, h2, h3, h4⟩⟩
    · exact absurd hc (ab f hf)
    · exact .inr (by rw [h', h]; exact ⟨rfl, rfl, le_rfl, le_rfl⟩)
    · exact absurd cf.2.1 (ab f cf.1)
    · exact .inl ⟨f, hf, of, s, s', ⟨s0.trans s1, s2⟩, ⟨s0, s1.trans s2⟩, ex, ey, fun h => absurd h (not_lt.2 s1)⟩
    · exact .inr ⟨h1, h2, h3, h4⟩

/-- So its target is between `X - 1/3` and `X` if its place is not under `X - 1/3`; and exactly at `(β, X)` if its place is, and its target is on the base column. -/
theorem perchFirmUnder_aim (tm : Team x col e) (hI : InOrder col x y X) (hp : Leads x β p) (ab : ∀ f, Foll n (x f).1 → col f ≠ col p) :
    (y p).2 ≤ X ∧ (X - 1 / 3 ≤ (x p).2 → X - 1 / 3 ≤ (y p).2) ∧ ((x p).2 = X → (y p).1 = β → (y p).2 = X) := by
  rcases perchFirmUnder_kind hI hp ab with ⟨f, hf, of, s, s', -, ⟨t0, t1⟩, -, ey, -⟩ | ⟨-, -, h1, h2⟩
  · obtain ⟨-, -, h1, h2, -⟩ := tm.way_facts (Ξ := X) hp.1 hf of t0 t1
    rw [ey]
    refine ⟨h1, fun _ => h2.le, fun _ h => ?_⟩
    rw [calm_way_zero tm hp.1 hf of h, onWay_zero]
  · exact ⟨h2, fun h => h.trans h1, fun h _ => le_antisymm h2 (h ▸ h1)⟩

/-- **A final phase that a leader sees has the level `X`.** -/
theorem PerchFirmUnderSet.level (C : PerchFirmUnderSet x col e b b' l l' j k g X) (hp : Leads x β p) (hI : InFinal n (palette col) (seenBy col x p a) Ξ) : Ξ = X := by
  rw [calm_seen] at hI
  have h := SevenLastHomeInPerchFirmHigh.perchFirmHigh_level C.team C.even C.lead C.third (fun f hf => ite_eq_right (C.nl hp f hf)) hI C.gk.symm C.hk C.hg (C.rows k C.hk.1 (C.kj C.hk)) (C.rows g C.hg.1 (C.kj C.hg))
  rwa [add_zero] at h

/-- **In a service `l` is at `(b, X)`**, and the level is `X`. -/
theorem PerchFirmUnderSet.serve_top (C : PerchFirmUnderSet x col e b b' l l' j k g X) (S : Serve col x y Ξ) : x l = (b, X) ∧ Ξ = X := by
  have tm := C.team
  have top : x l = (b, Ξ) := by
    obtain ⟨f, hf, of, s, -, -, -, -, -, ex, -⟩ := S.lead b l C.lead
    have := calm_way_zero tm C.lead.1 hf of (by rw [← ex]; exact C.base)
    rw [ex, this, onWay_zero]
  have le : (x l').2 ≤ Ξ := by
    obtain ⟨f, hf, of, s, -, s0, s1, -, -, ex, -⟩ := S.lead b' l' C.lead'
    rw [ex]; exact (tm.way_facts C.lead'.1 hf of s0 s1).2.2.1
  have lv : Ξ = X := by
    have k0 := C.rows k C.hk.1 (C.kj C.hk)
    have rk' := calm_row col X k
    rcases (S.foll k C.hk.1).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, P, hP, op, h, -⟩
    · unfold gap at k0; linarith [C.high.1]
    · unfold gap rowOf row at k0; unfold rowOf row at h; linarith
    · obtain rfl := own_unique C.lead.1 hP.1 (tm.onCol C.hk.1) C.hk.2 op
      obtain rfl := tm.lead_one C.lead hP
      rw [← onWay_one b Ξ (signalFor col x b Ξ k)] at h
      exact absurd (calm_way_zero tm C.lead.1 C.hk.1 C.hk.2 (by rw [← h]; exact C.base)) one_ne_zero
  exact ⟨by rw [top, lv], lv⟩

/-- **A good view of any leader**: `l` is not under the lowest row. -/
theorem PerchFirmUnderSet.seen (C : PerchFirmUnderSet x col e b b' l l' j k g X) (hp : Leads x β p) (hS : Snd col x p) : row X (palette col).card ≤ (x l).2 := by
  obtain ⟨a, ha, -, Ξ, hI⟩ := hS
  have hI : InService n (palette col) (seenBy col x p a) Ξ ∨ InFinal n (palette col) (seenBy col x p a) Ξ := hI
  rcases hI with hI | hI
  · obtain ⟨S, -⟩ := SevenSeenService.serve_of C.team hp hI
    rw [(C.serve_top S).1]; exact Service.row_card_le X _
  obtain rfl := C.level hp hI
  have hc : (if l = p then a else col l) ∈ palette col := by
    split_ifs
    exacts [ha, mem_palette col l]
  have h0 : row Ξ (palette col).card ≤ row Ξ (rk (palette col) (if l = p then a else col l)) := by
    have : (rk (palette col) (if l = p then a else col l) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    unfold row; linarith
  rcases SevenSeenOver.home_place C.team (C.nl hp) hI C.lead C.base with ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨-, h, -⟩
  · rw [h]; exact h0
  · rw [h]; exact Service.row_card_le Ξ _
  · exact h0.trans h
  · exact h

/-- **All followers rest on their rows**, `l` is not under the lowest row and does not aim lower, `l'` is on its way: in order. -/
theorem PerchFirmUnderSet.order (C : PerchFirmUnderSet x col e b b' l l' j k g X) (j0 : gap col x X j = 0) (hy : ∀ f, Foll n (x f).1 → y f = x f) (lo : row X (palette col).card ≤ (x l).2)
    (hl : (y l).1 = b ∧ (x l).2 ≤ (y l).2 ∧ (y l).2 ≤ X) (hl' : PerchFirmUnderWay col x y X b' l') : InOrder col x y X := by
  have tm := C.team
  have all : ∀ f, Foll n (x f).1 → gap col x X f = 0 := fun f hf => by
    by_cases fj : f = j
    · rw [fj]; exact j0
    · exact C.rows f hf fj
  have ally : ∀ f, Foll n (x f).1 → gap col y X f = 0 := fun f hf => by
    have := all f hf
    unfold gap at this ⊢; rwa [hy f hf]
  have rest : ∀ f, Foll n (x f).1 → (x f).2 = rowOf col X f ∧ y f = x f := fun f hf => ⟨sub_eq_zero.1 (all f hf), hy f hf⟩
  refine ⟨.inr ⟨fun f hf => ?_, fun f hf h => absurd (all f hf) h, fun f hf h => absurd (ally f hf) h, fun f hf h => ?_, fun β p hp => ?_, fun f hf h => ?_⟩, fun β p hp _ hx => ?_⟩
  · rw [all f hf, ally f hf, abs_zero, hy f hf]; exact ⟨rfl, by norm_num, by norm_num⟩
  · rw [all f hf, ally f hf] at h; exact absurd h (by simp)
  · rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inr (.inr ⟨rest, .inr ⟨fun f hf => (C.ab f hf).1, C.base, hl.1, hl.2.1, hl.2.2⟩⟩))
    · refine .inr (.inr (.inr ⟨rest, hl'.imp id fun ⟨h1, h2, h3, h4⟩ => ⟨fun f hf => (C.ab f hf).2, h1, h2, h3, h4⟩⟩))
  · rw [all f hf, ally f hf] at h; exact absurd h (by simp)
  · rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lo
    · linarith [perchFirmUnder_floor col X p, C.high.1]

/-- The way of a leader is that of a leader at rest in its place. -/
theorem PerchFirmUnderWay.rest (h : PerchFirmUnderWay col x y X β p) : PerchFirmUnderWay col x x X β p := by
  rcases h with ⟨f, hf, of, s, s', s0, s1, s2, ex, -⟩ | ⟨h1, -, h3, h4⟩
  · exact .inl ⟨f, hf, of, s, s, s0.trans s1, le_rfl, s2, ex, ex⟩
  · exact .inr ⟨h1, h1, le_rfl, h3.trans h4⟩

/-- **A good look of `l'`, or of `l` with `j` on its row, shows a state that is in order if all rest.** -/
theorem PerchFirmUnderSet.good (C : PerchFirmUnderSet x col e b b' l l' j k g X) (hp : Leads x β p) (h : p = l' ∨ gap col x X j = 0) (hS : Snd col x p) : InOrder col x x X := by
  have tm := C.team
  have lo := C.seen hp hS
  obtain ⟨a, ha, -, Ξ, hI⟩ := hS
  have hI : InService n (palette col) (seenBy col x p a) Ξ ∨ InFinal n (palette col) (seenBy col x p a) Ξ := hI
  rcases hI with hI | hI
  · obtain ⟨S, Or⟩ := SevenSeenService.serve_of tm hp hI
    obtain rfl := (C.serve_top S).2
    exact ⟨.inl ⟨S, Or⟩, SevenSeenService.serve_notLow tm S⟩
  obtain rfl := C.level hp hI
  have j0 : gap col x Ξ j = 0 := by
    refine h.elim (fun h => ?_) id
    subst h
    by_contra j0
    have j0 := lt_of_le_of_ne C.strip.1 (Ne.symm j0)
    have ll : l ≠ p := fun h => C.ne (tm.lead_base C.lead (h ▸ C.lead'))
    rw [calm_seen] at hI
    obtain ⟨-, -, ⟨γ, q, hq, hc, -, tw⟩, -⟩ := SevenLastHomeInTop.calls_of (fun f hf => ite_eq_right (C.nl hp f hf)) hI C.hj.1 (by rw [add_zero]; exact j0.ne')
    rw [add_zero] at tw
    rcases C.third γ q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_right ll] at hc
      exact (C.ab j C.hj.1).1 hc.symm
    · rcases tw with ⟨h, -⟩ | ⟨-, h⟩
      · linarith
      · exact h C.hj.2
  refine C.order j0 (fun _ _ => rfl) lo ⟨C.base, le_rfl, C.low⟩ ?_
  by_cases on : (x l').1 = b'
  · exact .inr ⟨on, on, le_rfl, C.high.2⟩
  · obtain ⟨-, f, hf, of, s, s0, s1, ex⟩ := SevenSeenOver.off_ray hI (C.nl hp) C.lead' on
    exact .inl ⟨f, hf, of, s, s, s0, le_rfl, s1, ex, ex⟩

/-- **A good look of `l`** with its target on the base column: not over `X`; and if `l` is at `X` it stays there. -/
theorem PerchFirmUnderSet.goes (C : PerchFirmUnderSet x col e b b' l l' j k g X) (hH : ¬ ∃ H, SevenOver.HomeX x H) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1)
    (hT : Turn col x l ρ z) (hz : z.1 = b) (hS : Snd col x l) : z.2 ≤ X ∧ ((x l).2 = X → z.2 = X) := by
  have tm := C.team
  obtain ⟨a, ha, -, Ξ, hI⟩ := hS
  have hI : InService n (palette col) (seenBy col x l a) Ξ ∨ InFinal n (palette col) (seenBy col x l a) Ξ := hI
  rcases hI with hI | hI
  · obtain ⟨S, Or⟩ := SevenSeenService.serve_of tm C.lead hI
    obtain rfl := (C.serve_top S).2
    have h := perchFirmUnder_aim tm (SevenLastHeld.order_look tm ⟨.inl ⟨S, Or⟩, SevenSeenService.serve_notLow tm S⟩ hT rfl) C.lead (fun f hf => (C.ab f hf).1)
    rw [Function.update_self] at h
    exact ⟨h.1, fun h1 => h.2.2 h1 hz⟩
  obtain rfl := C.level C.lead hI
  have hex : ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0 := ⟨k, C.hk.1, C.rows k C.hk.1 (C.kj C.hk)⟩
  have hl := C.low
  refine ⟨?_, fun h1 => ?_⟩
  · obtain ⟨zt, γ, c0, c1, ez, -, h⟩ := SevenSeenOver.lead_go tm C.even C.lead hT hH hW hin ha hI hex
    have ht : zt.2 ≤ Ξ := by
      rcases h with ⟨-, h⟩ | ⟨-, -, ⟨f, -, -, h⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩⟩
      · rw [h]
      · linarith [calm_row col Ξ f]
      · rw [h]; exact hl
      · exact h.le
    rw [ez, SevenOver.part_snd]
    nlinarith [mul_nonneg c0 (sub_nonneg.2 ht), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 hl)]
  · obtain ⟨γ, h⟩ := SevenLastHomeInPerchFirmLook.perchFirmLook_absent tm C.even C.lead hT hH hW hin ha hI hex C.lead' C.ne.symm fun f hf => (C.ab f hf).2
    rw [h, SevenOver.part_snd, h1]; simp

/-- **With both leaders on their base columns no follower moves**, if it can read no other level than `X`: a call, given or taken back, needs a leader of its colour. -/
theorem PerchFirmUnderSet.still (C : PerchFirmUnderSet x col e b b' l l' j k g X) (on : (x l').1 = b') (hi : Foll n (x i).1) (lvl : ∀ a Y, SevenLastFalls.Views col x i a Y → Y = X) (hT : Turn col x i ρ z) : z.2 = (x i).2 := by
  rcases SevenLastFalls.look_read C.team C.even hi hT (fun β p hp => by rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [C.base, on]) with h | ⟨a, Y, V, γ, s, -, -, hz, -, hs⟩
  · rw [h]
  obtain rfl := lvl a Y V
  obtain ⟨o1, o2⟩ := V.own
  -- it takes its own colour for its own
  have ha : a = col i := by
    have h1 : 0 ≤ gap col x Y i ∧ gap col x Y i ≤ 1 / 4 := by
      by_cases ij : i = j
      · rw [ij]; exact C.strip
      · rw [C.rows i hi ij]; norm_num
    obtain ⟨j0, j1⟩ := h1
    obtain ⟨u1, u2⟩ := abs_le.1 o1
    unfold gap rowOf at j0 j1
    unfold row at u1 u2 j0 j1
    have v1 : (rk (palette col) a : ℝ) < rk (palette col) (col i) + 1 := by linarith
    have v2 : (rk (palette col) (col i) : ℝ) < rk (palette col) a + 1 := by linarith
    have v1 : rk (palette col) a < rk (palette col) (col i) + 1 := by exact_mod_cast v1
    have v2 : rk (palette col) (col i) < rk (palette col) a + 1 := by exact_mod_cast v2
    exact rk_eq_of_mem V.mem (mem_palette col i) (by omega)
  subst ha
  have s0 : s = 0 := by_contra fun h => by
    obtain ⟨β, p, hp, hc, -⟩ := hs h
    exact C.absent β p hp i hi hc.symm
  have r0 : (x i).2 - row Y (rk (palette col) (col i)) = 0 := by_contra fun h => by
    obtain ⟨β, p, hp, hc, -⟩ := o2 h
    exact C.absent β p hp i hi hc.symm
  rw [hz, s0, show row Y (rk (palette col) (col i)) + 0 - (x i).2 = 0 by linarith, mul_zero, add_zero]

end state
/-! ## 2. One event -/

section event

open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenLastHomeInFallen (Firm)
open SevenLastHomeInStalled (in_team)
open SevenLastHomeInPerchNear (NearCore)
open SevenLastHomeInNearCalm (calm_row calm_quiet calm_col calm_over tailEpochs)
open SevenLastHomeInPerchFirm (perchFirm_step)
open SevenLastHomeInPerchFirmLeft (perchFirmLeft_inn)
open SevenLastHomeInPerchFirmLook (perchFirmLook_foll perchFirmLook_low)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n} {t T N J : ℕ}

/-- **The state that is followed**: `NearCore` for `k`; no follower has the colour of a leader; `l` is on its base column with its target, neither over `X`, and if it is at `X` it rests there; nothing is said about how low it is.
Every follower except `j` rests on its row; `j` is `0` to `1/4` above its row and does not rise; `l'` is not outside, and between `X - 1/3` and `X`, with its target. -/
structure PerchFirmUnderRun (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j k g : Fin w.1.n) (X φ : ℝ) (t : ℕ) : Prop where
  core : NearCore r α c b b' l l' j k True X φ t
  base : (plc r α c t l).1 = b ∧ (tgt r α c t l).1 = b
  low : ((plc r α c t l).2 ≤ X ∧ (tgt r α c t l).2 ≤ X) ∧ ((plc r α c t l).2 = X → (tgt r α c t l).2 = X)
  ab : ∀ f, Inner w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col l ∧ w.1.col f ≠ w.1.col l'
  hg : Inner w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1
  gk : g ≠ k
  rows : ∀ f, Inner w.1.n (plc r α c t f).1 → f ≠ j → gap w.1.col (plc r α c t) X f = 0 ∧ gap w.1.col (tgt r α c t) X f = 0
  strip : 0 ≤ gap w.1.col (tgt r α c t) X j ∧ gap w.1.col (tgt r α c t) X j ≤ gap w.1.col (plc r α c t) X j ∧ gap w.1.col (plc r α c t) X j ≤ 1 / 4
  inn : offs b' (plc r α c t l').1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0
  tall : (X - 1 / 3 ≤ (plc r α c t l').2 ∧ (plc r α c t l').2 ≤ X) ∧ X - 1 / 3 ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ X

theorem PerchFirmUnderRun.out (S : PerchFirmUnderRun r α c b b' l l' j k g X φ t) (D : Duo r α c e b b' l l') : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
  rintro ⟨β, P, hP, h⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [S.base.1, offs_base D.b0] at h; exact lt_irrefl _ h
  · exact absurd h (not_lt.2 S.inn.1)

/-- The places of the state. -/
theorem PerchFirmUnderRun.set (S : PerchFirmUnderRun r α c b b' l l' j k g X φ t) (D : Duo r α c e b b' l l') : PerchFirmUnderSet (plc r α c t) w.1.col e b b' l l' j k g X := by
  have tm := in_team D (S.out D)
  obtain ⟨⟨ij, ik, -, -⟩, -, -⟩ := S.core.pair
  exact ⟨tm, D.even, D.lead t, D.lead' t, fun β p h => D.third h, D.ne, S.base.1, S.low.1.1, S.tall.1, ⟨ij.foll, S.core.oj⟩, ⟨ik.foll, S.core.ok⟩, ⟨S.hg.1.foll, S.hg.2⟩, S.gk,
    fun f hf fj => (S.rows f (inner_of tm hf) fj).1, ⟨S.strip.1.trans S.strip.2.1, S.strip.2.2⟩, fun f hf => S.ab f (inner_of tm hf)⟩

/-- **One event of the state**, if enough epochs are left: the state again. -/
theorem PerchFirmUnderRun.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmUnderRun r α c b b' l l' j k g X φ t) (hE : r.EpochsBetween (tailEpochs J N) (t + 1) T) : PerchFirmUnderRun r α c b b' l l' j k g X φ (t + 1) := by
  have D := O.duo
  have tT := epochs_le hE
  have ht : t ≤ T := by omega
  have C := S.set D
  have tm := C.team
  have K := S.core
  have hHX := K.no_home
  have hW := O.no_wait ht
  obtain ⟨⟨ij, ik, hjk, -⟩, -, -⟩ := K.pair
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have K' : NearCore r α c b b' l l' j k True X φ (t + 1) := (K.next O n8 ht).resolve_right fun ⟨Y, F⟩ => F.ends O hH hN (epochs_fewer hE (by unfold tailEpochs; omega))
  obtain ⟨q1, q2⟩ := calm_quiet O n8 hH hN K' (epochs_fewer hE (by unfold tailEpochs; omega))
  have hin : ∀ β p, Leads (plc r α c t) β p → ¬ Outside β (plc r α c t p).1 := fun β p hp h =>
    SevenHaltSix.not_outside (SevenRowGroups.ne_zero D.n5 D.even hp.1) (not_lt.1 fun h' => S.out D ⟨β, p, hp, h'⟩) h
  have base2 : (tgt r α c (t + 1) l).1 = b := SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 K'.held.2)
  have k0 := (S.rows k ik (C.kj C.hk)).1
  have wk' := calm_row w.1.col X k
  obtain ⟨⟨w1, w2⟩, w3⟩ := S.low
  obtain ⟨j1, j2, j3⟩ := S.strip
  have base : (plc r α c (t + 1) l).1 = b := by
    rcases D.one t l with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_fst, S.base.1, S.base.2]; ring
    · rw [e1]; exact S.base.1
  have low : ((plc r α c (t + 1) l).2 ≤ X ∧ (tgt r α c (t + 1) l).2 ≤ X) ∧ ((plc r α c (t + 1) l).2 = X → (tgt r α c (t + 1) l).2 = X) := by
    rcases D.one t l with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e2, e1, SevenOver.part_snd]
      refine ⟨⟨by nlinarith [mul_nonneg c0 (sub_nonneg.2 w2), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 w1)], w2⟩, fun h => ?_⟩
      by_contra no
      exact absurd h (SevenLastManyEight.mix_lt c0 c1 (lt_of_le_of_ne w1 fun h => no (w3 h)) (lt_of_le_of_ne w2 no)).ne
    rw [e1]
    by_cases hS : Snd w.1.col (plc r α c t) l
    · obtain ⟨h1, h2⟩ := C.goes hHX hW hin hT base2 hS
      exact ⟨⟨w1, h1⟩, h2⟩
    refine ⟨⟨w1, (D.symm.bad_mono hl ⟨hHX, hS⟩).2.trans w1⟩, fun h0 => ?_⟩
    obtain ⟨W, ⟨-, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead t) D.b0 hT (by rw [S.base.1, offs_base D.b0]; norm_num) hHX hW hS
    have wk := hm k ik
    unfold gap at k0
    rcases h with h | ⟨h, -⟩ | ⟨-, -, h⟩
    · linarith
    · rw [h]; exact h0
    · linarith
  have inn : offs b' (plc r α c (t + 1) l').1 ≤ 0 := perchFirmLeft_inn D S.inn
  have out' : ¬ ∃ β P, Leads (plc r α c (t + 1)) β P ∧ 0 < offs β (plc r α c (t + 1) P).1 := by
    rintro ⟨β, P, hP, h⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [base, offs_base D.b0] at h; exact lt_irrefl _ h
    · exact absurd h (not_lt.2 inn)
  have tm' := in_team D out'
  -- a look of a follower: only `j` can move, down and not under its row
  have same : plc r α c (t + 1) = plc r α c t → ∀ i, gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i := fun e1 i => by rw [e1]
  have foll : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ (Own b (plc r α c t i).1 → (tgt r α c (t + 1) i).2 = (plc r α c t i).2) ∧
      (i = j → rowOf w.1.col X j ≤ (tgt r α c (t + 1) i).2) := fun i hi hl => by
    have p0 := j1.trans j2
    unfold gap at p0
    by_cases on : (plc r α c t l').1 = b'
    · have h := C.still on hi.foll (fun a Y V => le_antisymm (K.flat.level D tm n8 V) (K.level_ge V)) (D.look hl).2.2
      exact ⟨h.le, fun _ => h, fun hj => by rw [h, hj]; linarith⟩
    have up : φ ≤ (plc r α c t l').2 := by
      have h := (K.lead'.resolve_right fun h => on (SevenReturns.offs_inj D.b0' (by rw [offs_base D.b0']; exact le_antisymm S.inn.1 h.1))).1.high
      linarith [h.1]
    obtain ⟨h1, h2, h3⟩ := perchFirmLook_foll O n8 ht K tm up on hi hl
    exact ⟨h1, fun o => by rw [h2 o], fun hj => (h3 hj).elim (fun h => by rw [h, hj]; linarith) id⟩
  have strip : 0 ≤ gap w.1.col (tgt r α c (t + 1)) X j ∧ gap w.1.col (tgt r α c (t + 1)) X j ≤ gap w.1.col (plc r α c (t + 1)) X j ∧ gap w.1.col (plc r α c (t + 1)) X j ≤ 1 / 4 := by
    rcases D.one t j with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · obtain ⟨h1, h2⟩ := perchFirm_step (X := X) e1 e2
      rw [h1, h2]
      exact ⟨j1, by nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 j2)], by nlinarith [mul_nonneg c0 (sub_nonneg.2 j2)]⟩
    · rw [same e1]
      obtain ⟨h1, -, h2⟩ := foll j ij hl
      have h2 := h2 rfl
      exact ⟨by unfold gap; linarith, by unfold gap; linarith, j3⟩
  have step : ∀ i, Inner w.1.n (plc r α c t i).1 → i ≠ j → (r.Looks t i → plc r α c (t + 1) = plc r α c t → rowOf w.1.col X i ≤ (tgt r α c (t + 1) i).2) →
      gap w.1.col (plc r α c (t + 1)) X i = 0 ∧ gap w.1.col (tgt r α c (t + 1)) X i = 0 := fun i hi fj h => by
    obtain ⟨h0, h1⟩ := S.rows i hi fj
    rcases D.one t i with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · obtain ⟨h2, h3⟩ := perchFirm_step (X := X) e1 e2
      rw [h2, h3, h0, h1]; constructor <;> ring
    · have a1 := (foll i hi hl).1
      have a2 := h hl e1
      rw [same e1]
      refine ⟨h0, ?_⟩
      unfold gap at h0 ⊢; linarith
  have half : ∀ i, Inner w.1.n (plc r α c t i).1 → Own b (plc r α c t i).1 → gap w.1.col (plc r α c (t + 1)) X i = 0 ∧ gap w.1.col (tgt r α c (t + 1)) X i = 0 := fun i hi o =>
    step i hi (C.kj ⟨hi.foll, o⟩) fun hl _ => by
      have h0 := (S.rows i hi (C.kj ⟨hi.foll, o⟩)).1
      unfold gap at h0
      rw [(foll i hi hl).2.1 o]; linarith
  have ab' : ∀ f, Inner w.1.n (plc r α c (t + 1) f).1 → w.1.col f ≠ w.1.col l ∧ w.1.col f ≠ w.1.col l' := fun f hf => S.ab f (D.inner t hf)
  have firm : ∀ i, Inner w.1.n (plc r α c (t + 1) i).1 → Firm (plc r α c (t + 1)) w.1.col i := fun i hi β P hP hc _ => by
    rcases D.third hP with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [absurd hc.symm (ab' i hi).1, absurd hc.symm (ab' i hi).2]
  have rows : ∀ f, Inner w.1.n (plc r α c (t + 1) f).1 → f ≠ j → gap w.1.col (plc r α c (t + 1)) X f = 0 ∧ gap w.1.col (tgt r α c (t + 1)) X f = 0 := fun f hf' fj => by
    have hf := D.inner t hf'
    rcases SevenLastCaseOne.half_own D (plc r α c t f).1 with o | o
    · exact half f hf o
    refine step f hf fj fun hl e1 => ?_
    have h0 := (S.rows f hf fj).1
    obtain ⟨r1, r2⟩ := half k ik K.ok
    have a1 := strip.1
    have a2 := strip.1.trans strip.2.1
    unfold gap at h0 r1 r2 a1 a2
    obtain ⟨-, h⟩ := perchFirmLook_low O n8 hH hN hJ K' tm' (firm j (D.inner _ ij)) (firm k (D.inner _ ik)) ⟨sub_eq_zero.1 r1, sub_eq_zero.1 r2⟩ ⟨by linarith, by linarith⟩ hf' (by rw [D.column (t + 1) hf]; exact o)
      (by rw [e1]; linarith) (epochs_fewer hE (by unfold tailEpochs; omega))
    exact h.resolve_left fun h => (ab' f hf').2 h.2.1
  have tall : (X - 1 / 3 ≤ (plc r α c (t + 1) l').2 ∧ (plc r α c (t + 1) l').2 ≤ X) ∧ X - 1 / 3 ≤ (tgt r α c (t + 1) l').2 ∧ (tgt r α c (t + 1) l').2 ≤ X := by
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := S.tall
    rcases D.one t l' with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e2, e1, SevenOver.part_snd]
      refine ⟨⟨?_, ?_⟩, u3, u4⟩ <;>
        nlinarith [mul_nonneg c0 (sub_nonneg.2 u3), mul_nonneg c0 (sub_nonneg.2 u4), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 u1), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 u2)]
    rw [e1]
    refine ⟨⟨u1, u2⟩, ?_⟩
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · have h := perchFirmUnder_aim tm (SevenLastHeld.order_look tm (C.good (D.lead' t) (.inl rfl) hS) hT rfl) (D.lead' t) (C.absent b' l' (D.lead' t))
      rw [Function.update_self] at h
      exact ⟨h.2.1 u1, h.1⟩
    · refine ⟨?_, (D.bad_mono hl ⟨hHX, hS⟩).2.trans u2⟩
      obtain ⟨W, ⟨-, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (lt_of_le_of_lt S.inn.1 (by norm_num)) hHX hW hS
      have wk := hm k ik
      unfold gap at k0
      rcases h with h | ⟨h, -⟩ | ⟨-, -, h⟩
      · linarith
      · rw [h]; exact u1
      · linarith
  exact ⟨K', ⟨base, base2⟩, low, ab', ⟨D.inner _ S.hg.1, by rw [D.column (t + 1) S.hg.1]; exact S.hg.2⟩, S.gk, rows, strip, ⟨inn, q2⟩, tall⟩

/-- **`l` sinks, and the rest is in order**: all followers are on their rows, `l` is not under the lowest row and does not aim higher, `l'` is on its way. -/
def PerchFirmUnderSink (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  gap w.1.col (plc r α c t) X j = 0 ∧ row X (palette w.1.col).card ≤ (plc r α c t l).2 ∧ (tgt r α c t l).2 ≤ (plc r α c t l).2 ∧ PerchFirmUnderWay w.1.col (plc r α c t) (tgt r α c t) X b' l'

/-- **`l` is under the lowest row**, with its target. -/
def PerchFirmUnderSunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  (plc r α c t l).2 < row X (palette w.1.col).card ∧ (tgt r α c t l).2 < row X (palette w.1.col).card

/-- With `j` on its row all followers rest. -/
theorem PerchFirmUnderRun.rests (S : PerchFirmUnderRun r α c b b' l l' j k g X φ t) (D : Duo r α c e b b' l l') (j0 : gap w.1.col (plc r α c t) X j = 0) : ∀ f, Foll w.1.n (plc r α c t f).1 → tgt r α c t f = plc r α c t f := fun f hf => by
  have hf := inner_of (S.set D).team hf
  have h : gap w.1.col (plc r α c t) X f = 0 ∧ gap w.1.col (tgt r α c t) X f = 0 := by
    by_cases fj : f = j
    · rw [fj]; exact ⟨j0, le_antisymm (j0 ▸ S.strip.2.1) S.strip.1⟩
    · exact S.rows f hf fj
  obtain ⟨h1, h2⟩ := h
  unfold gap at h1 h2
  exact Prod.ext (calm_col D hf) (by linarith)

/-- **Once `l` is under the lowest row it stays there**: neither leader has a good view. -/
theorem PerchFirmUnderRun.sunk_next (D : Duo r α c e b b' l l') (S : PerchFirmUnderRun r α c b b' l l' j k g X φ t) (h : PerchFirmUnderSunk r α c l X t) : PerchFirmUnderSunk r α c l X (t + 1) := by
  obtain ⟨h1, h2⟩ := h
  rcases D.one t l with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · refine ⟨?_, by rw [e2]; exact h2⟩
    rw [e1, SevenOver.part_snd]; exact SevenLastManyEight.mix_lt c0 c1 h1 h2
  · refine ⟨by rw [e1]; exact h1, lt_of_le_of_lt (D.symm.bad_mono hl ⟨S.core.no_home, fun hS => ?_⟩).2 h1⟩
    exact absurd ((S.set D).seen (D.lead t) hS) (not_le.2 h1)

/-- **One event while `l` sinks**, in a run that is not over: `l` comes under the lowest row; or it does not look, and it sinks on.  If it looks, it rests in its place, and the state is in order. -/
theorem PerchFirmUnderRun.sink_next (D : Duo r α c e b b' l l') (S : PerchFirmUnderRun r α c b b' l l' j k g X φ t) (no : ¬ Over r α c t)
    (h : PerchFirmUnderSink r α c b' l l' j X t) : PerchFirmUnderSunk r α c l X (t + 1) ∨ (¬ r.Looks t l ∧ PerchFirmUnderSink r α c b' l l' j X (t + 1)) := by
  obtain ⟨j0, lo, dn, way⟩ := h
  have C := S.set D
  have tm := C.team
  have rest := S.rests D j0
  have nl : ¬ r.Looks t l := fun hl => no (calm_over D ⟨tm, C.order j0 rest lo (by rw [(D.look hl).1]; exact ⟨C.base, le_rfl, C.low⟩) way⟩)
  obtain ⟨γ, c0, c1, e1, e2⟩ := (D.one t l).resolve_right fun h => nl h.1
  have dn' : (tgt r α c (t + 1) l).2 ≤ (plc r α c (t + 1) l).2 := by
    rw [e2, e1, SevenOver.part_snd]; nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 dn)]
  by_cases lo' : (plc r α c (t + 1) l).2 < row X (palette w.1.col).card
  · exact .inl ⟨lo', dn'.trans_lt lo'⟩
  refine .inr ⟨nl, ?_, not_lt.1 lo', dn', ?_⟩
  · have ej := rest j C.hj.1
    have : plc r α c (t + 1) j = plc r α c t j := by
      rcases D.one t j with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, ej]; unfold partWay; ext <;> simp
      · rw [e1]
    unfold gap at j0 ⊢; rw [this]; exact j0
  -- `l'` goes on on its way, or it looks, and it sees places that are in order
  rcases D.one t l' with ⟨γ, c0, c1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · rcases way with ⟨f, hf, of, s, s', s0, s1, s2, ex, ey⟩ | ⟨h1, h2, h3, h4⟩
    · have ec := D.column (t + 1) (inner_of tm hf)
      refine .inl ⟨f, by rw [ec]; exact hf, by rw [ec]; exact of, s + γ * (s' - s), s', s0, by nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 s1)], by nlinarith [mul_nonneg c0 (sub_nonneg.2 s1)], ?_, ?_⟩
      · rw [e1, ex, ey]
        unfold signalFor partWay onWay
        rw [ec]
        ext <;> simp only <;> ring
      · rw [e2, ey]; unfold signalFor; rw [ec]
    · refine .inr ?_
      rw [e2, e1, SevenOver.part_fst, SevenOver.part_snd, h1, h2]
      exact ⟨by ring, rfl, by nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 h3)], h4⟩
  · have hI := SevenLastHeld.order_look tm (C.order j0 (fun _ _ => rfl) lo ⟨C.base, le_rfl, C.low⟩ way.rest) hT rfl
    rw [e1]
    rcases perchFirmUnder_kind hI (D.lead' t) (C.absent b' l' (D.lead' t)) with ⟨f, hf, of, s, s', ⟨-, s1⟩, ⟨t0, -⟩, ex, ey, up⟩ | h
    · rw [Function.update_self] at ey
      refine .inl ⟨f, hf, of, s, s', t0, not_lt.1 fun h => up h ?_, s1, ex, ey⟩
      by_cases fj : f = j
      · rw [fj]; exact sub_eq_zero.1 j0
      · exact sub_eq_zero.1 (C.rows f hf fj)
    · rw [Function.update_self] at h; exact .inr h

/-- **A good look of `l'` while `l` does not aim lower**: the start is over, an old target of `j` included. -/
theorem PerchFirmUnderRun.over_up (D : Duo r α c e b b' l l') (S : PerchFirmUnderRun r α c b b' l l' j k g X φ t) (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l') (up : (plc r α c t l).2 ≤ (tgt r α c t l).2) : Over r α c t := by
  have C := S.set D
  have tm := C.team
  have hI := C.good (D.lead' t) (.inl rfl) hS
  have lo := C.seen (D.lead' t) hS
  have el := (D.look hl).1
  refine calm_over D (X := X) ⟨tm, ?_⟩
  by_cases j0 : gap w.1.col (plc r α c t) X j = 0
  · refine C.order j0 (S.rests D j0) lo ⟨S.base.2, up, S.low.1.2⟩ ?_
    rcases perchFirmUnder_kind hI (D.lead' t) (C.absent b' l' (D.lead' t)) with ⟨f, hf, of, s, s', ⟨s0, s1⟩, -, ex, -, -⟩ | ⟨h1, -, -, h2⟩
    · exact .inl ⟨f, hf, of, s, s, s0, le_rfl, s1, ex, by rw [el]; exact ex⟩
    · exact .inr (by rw [el]; exact ⟨h1, h1, le_rfl, h2⟩)
  refine ⟨?_, hI.2⟩
  rcases hI.1 with ⟨Q, Or⟩ | F
  swap
  · obtain ⟨β, p, hp, cl, -⟩ := F.back j C.hj.1 j0
    exact absurd cl.2.1 (C.absent β p hp j C.hj.1)
  have top := (C.serve_top Q).1
  have tl : tgt r α c t l = plc r α c t l := by
    rw [top]; exact Prod.ext S.base.2 (S.low.2 (by rw [top]))
  have lead : ∀ β p, Leads (plc r α c t) β p → tgt r α c t p = plc r α c t p := fun β p hp => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  refine .inl ⟨⟨Q.two, fun f hf => ?_, fun β p hp => ?_⟩, fun β p hp => by rw [lead β p hp]; exact Or β p hp⟩
  · by_cases fj : f = j
    · subst fj
      refine ⟨calm_col D (inner_of tm hf), .inr ?_⟩
      have rf := calm_row w.1.col X f
      obtain ⟨j1, j2, j3⟩ := S.strip
      unfold gap at j0 j1 j2 j3
      rcases (Q.foll f hf).2 with ⟨-, h | h⟩ | ⟨-, -, h3, β, P, hP, op, h, -⟩
      · linarith
      · exact absurd (sub_eq_zero.2 h) j0
      · exact ⟨by linarith, by linarith, h3, β, P, hP, op, h, lead β P hP⟩
    · obtain ⟨h1, h2⟩ := S.rows f (inner_of tm hf) fj
      unfold gap at h1 h2
      have : tgt r α c t f = plc r α c t f := Prod.ext (calm_col D (inner_of tm hf)) (by linarith)
      exact ⟨by rw [this], .inl ⟨this, .inr (by linarith)⟩⟩
  · rw [lead β p hp]; exact Q.lead β p hp

end event

/-! ## 3. The run, and the state at `t` -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInPerch (InPerchMany)
open SevenLastHomeInMarks (deep)
open SevenLastHomeInStalled (perch_places)
open SevenLastHomeInNearCalm (calm_row tailEpochs blindEpochs calmEpochs)
open SevenLastHomeInPerchClear (PerchFirm)
open SevenLastHomeInPerchFirmHighTop (perchFirmHighTop_core)
open SevenLastHomeInPerchFirmLook (PerchFirmLookRest InPerchFirmLookRest HomePerchFirmLookRest perchFirmLookTurnEpochs over_or_homePerchFirmLookRest)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g j k : Fin w.1.n} {s t T N J : ℕ}

/-- The epochs from the state to the end of the start. -/
def perchFirmUnderEpochs (J N : ℕ) : ℕ := (blindEpochs J N + (1 + blindEpochs J N)) + tailEpochs J N

/-- **The state `PerchFirmUnderRun` does not last.**  `l'` is not blind for ever, so it has a good look.  If `l` does not aim lower then, the start is over.  If it does, it is under the lowest row after its next look at the latest, and from then on `l'` is blind for ever. -/
theorem PerchFirmUnderRun.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmUnderRun r α c b b' l l' j k g X φ t) (hE : r.EpochsBetween (perchFirmUnderEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨T₀, A, B⟩ := epochs_add _ hE
  obtain ⟨u₁, A₁, A⟩ := epochs_add _ A
  obtain ⟨u₂, A₂, A₃⟩ := epochs_add _ A
  have l1 := epochs_le A₁
  have l2 := epochs_le A₂
  have l3 := epochs_le A₃
  have tT := epochs_le B
  have R : ∀ τ, t ≤ τ → τ ≤ T₀ → PerchFirmUnderRun r α c b b' l l' j k g X φ τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun hT => (ih (by omega)).next O n8 hH hN hJ (epochs_earlier hT B)
  have mid : ∀ {T'}, T' ≤ T₀ → Opn r α c e b b' l l' T' := fun h => ⟨O.duo, O.frame, fun v hv => O.opn v (by omega)⟩
  have ik : Inner w.1.n (plc r α c t k).1 := S.core.pair.1.2.1
  have krest : ∀ τ, t ≤ τ → τ ≤ T₀ → (plc r α c τ k).2 = rowOf w.1.col X k ∧ (tgt r α c τ k).2 = rowOf w.1.col X k := fun τ h1 h2 => by
    have C := (R τ h1 h2).set D
    obtain ⟨a1, a2⟩ := (R τ h1 h2).rows k (D.inner τ ik) (C.kj C.hk)
    exact ⟨sub_eq_zero.1 a1, sub_eq_zero.1 a2⟩
  refine SevenLastHomeAlone.blind_over (g := k) (y := rowOf w.1.col X k) (v := t) (mid (T' := u₁) (by omega)) hH hN hJ (D.inner 0 ik) (fun σ h3 h4 => (R σ h3 (by omega)).core.no_home) (fun σ h3 h4 hl hS => ?_) (fun σ h3 h4 => krest σ h3 (by omega)) A₁
  have Q := R σ h3 (by omega)
  have C := Q.set D
  have no : ∀ τ, τ ≤ T₀ → ¬ Over r α c τ := fun τ h => O.opn τ (by omega)
  have dn : (tgt r α c σ l).2 < (plc r α c σ l).2 := not_le.1 fun h => no σ (by omega) (Q.over_up D hl hS h)
  -- `l` is not at `X`, so what `l'` sees is a final phase, and `j` is on its row
  have hI := C.good (D.lead' σ) (.inl rfl) hS
  have j0 : gap w.1.col (plc r α c σ) X j = 0 := by_contra fun j0 => by
    rcases hI.1 with ⟨S', -⟩ | F
    · have top : (plc r α c σ l).2 = X := by rw [(C.serve_top S').1]
      rw [Q.low.2 top, top] at dn; exact lt_irrefl _ dn
    · obtain ⟨β, p, hp, cl, -⟩ := F.back j C.hj.1 j0
      exact C.absent β p hp j C.hj.1 cl.2.1
  have way : PerchFirmUnderWay w.1.col (plc r α c σ) (tgt r α c σ) X b' l' := by
    rcases perchFirmUnder_kind hI (D.lead' σ) (C.absent b' l' (D.lead' σ)) with ⟨f, hf, of, s, s', ⟨s0, s1⟩, -, ex, -, -⟩ | ⟨h1, -, -, h2⟩
    · exact .inl ⟨f, hf, of, s, s, s0, le_rfl, s1, ex, by rw [(D.look hl).1]; exact ex⟩
    · exact .inr (by rw [(D.look hl).1]; exact ⟨h1, h1, le_rfl, h2⟩)
  -- `l` sinks until it is under the lowest row
  have go : ∀ τ, σ ≤ τ → τ ≤ T₀ → PerchFirmUnderSunk r α c l X τ ∨ (PerchFirmUnderSink r α c b' l l' j X τ ∧ ∀ v, σ ≤ v → v < τ → ¬ r.Looks v l) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => .inr ⟨⟨j0, C.seen (D.lead' σ) hS, dn.le, way⟩, fun v h1 h2 => absurd h1 (not_le.2 h2)⟩
    | succ τ hτ ih =>
      intro hT
      rcases ih (by omega) with h | ⟨h, nl⟩
      · exact .inl ((R τ (by omega) (by omega)).sunk_next D h)
      · refine ((R τ (by omega) (by omega)).sink_next D (no τ (by omega)) h).imp id fun ⟨h1, h2⟩ => ⟨h2, fun v h5 h6 => ?_⟩
        rcases (Nat.lt_succ_iff.1 h6).lt_or_eq with h7 | rfl
        exacts [nl v h5 h7, h1]
  have sunk : ∀ τ, u₂ ≤ τ → τ ≤ T₀ → PerchFirmUnderSunk r α c l X τ := fun τ h1 h2 => by
    obtain ⟨u, E, hu⟩ := A₂
    have hu : u ≤ u₂ := hu
    obtain ⟨v, v1, v2, hv, -⟩ := SevenLooseCut.next_look D E l
    exact (go τ (by omega) h2).resolve_right fun h => h.2 v (by omega) (by omega) hv
  exact SevenLastHomeAlone.blind_over (g := k) (y := rowOf w.1.col X k) (v := u₂) (mid le_rfl) hH hN hJ (D.inner 0 ik) (fun τ h5 h6 => (R τ (by omega) h6).core.no_home)
    (fun τ h5 h6 _ hS' => absurd (((R τ (by omega) h6).set D).seen (D.lead' τ) hS') (not_le.2 (sunk τ h5 h6).1)) (fun τ h5 h6 => krest τ (by omega) h6) A₃

/-- **`Perch` with `PerchFirm`, `l` under `X` with the colour of `l'`, and no follower of this colour: impossible in a run that is not over up to `T`.** -/
theorem perchFirmUnder_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (perchFirmUnderEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (L : PerchFirmLookRest r α c b b' l l' j X t) : False := by
  have D := O.duo
  obtain ⟨P, hue, hl, lo, same, none⟩ := L
  have hE1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold perchFirmUnderEpochs blindEpochs tailEpochs SevenLooseReturn.outEpochs; omega)
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨sink, low, -, -⟩ := perch_places O n8 hH hN K st first hE1 h
  have Z := P.1.2.2
  obtain ⟨j1, j2, j3⟩ := h.up
  have eT : tgt r α c t l = plc r α c t l := (D.look hl).1
  have ab : ∀ f, Inner w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col l ∧ w.1.col f ≠ w.1.col l' := fun f hf => ⟨by rw [same]; exact none f hf, none f hf⟩
  -- nobody has a call to give, so nobody aims under its row
  have rows : ∀ f, Inner w.1.n (plc r α c t f).1 → f ≠ j → gap w.1.col (plc r α c t) X f = 0 ∧ gap w.1.col (tgt r α c t) X f = 0 := fun f hf fj => by
    have a1 := sink f hf
    have a2 := low f hf fj
    have a3 : rowOf w.1.col X f ≤ (tgt r α c t f).2 := by
      rcases SevenLastCaseOne.half_own D (plc r α c t f).1 with o | o
      · exact Z.2 f b l hf ⟨D.lead t, o, (ab f hf).1.symm⟩
      · exact Z.2 f b' l' hf ⟨D.lead' t, o, (ab f hf).2.symm⟩
    unfold gap
    constructor <;> linarith
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  obtain ⟨k, hk, g, hg, ne⟩ := Finset.one_lt_card.1 (show 1 < (halfOf (plc r α c t) b).card by omega)
  obtain ⟨fk, ok⟩ := mem_half.1 hk
  obtain ⟨fg, og⟩ := mem_half.1 hg
  have kj : k ≠ j := fun h' => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol fk) ok (h' ▸ (mem_half.1 h.mem).2))
  have zk : rowOf w.1.col X k ≤ (tgt r α c t k).2 := (sub_eq_zero.1 (rows k (inner_of tm fk) kj).2).ge
  have K₀ := perchFirmHighTop_core O n8 hH hN K st first hE1 home home' inw h P hue hk zk
  obtain ⟨Up', -⟩ := K₀.lead'.resolve_right fun H' => absurd H'.2 (not_le.2 inw)
  have hφ := K₀.high
  have top' := ((SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE1 (by unfold SevenLooseReturn.outEpochs; omega))).2 home' inw).1
  rw [h.level] at top'
  have S : PerchFirmUnderRun r α c b b' l l' j k g X (X - deep (plc r α c t) w.1.col b' j) t :=
    ⟨K₀, ⟨home, by rw [eT]; exact home⟩, ⟨⟨lo.le, by rw [eT]; exact lo.le⟩, fun h' => absurd h' lo.ne⟩, ab, ⟨inner_of tm fg, og⟩, ne.symm, rows, ⟨j1.le, j2, j3⟩, ⟨by rw [home', offs_base D.b0'], inw.le⟩,
      ⟨⟨by linarith [h.level], h.level.le⟩, by linarith [Up'.high.2], top'.le⟩⟩
  exact S.ends O n8 hH hN hJ hE

/-! ## 4. Case B without `Perch` -/

/-- **`PerchFirmLookRest` at a first last step: the start is over in time**, every even `n ≥ 8`, any number of colours. -/
theorem over_of_perchFirmLookRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (perchFirmUnderEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (L : PerchFirmLookRest r α c b b' l l' j X t) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  exact perchFirmUnder_ends ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hH hN hJ K st first hE home home' inw h L

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read.  `Perch` is gone. -/
def InPerchFirmUnderRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  InPerchMany r α c b b' l l' X t ∧ Foreign r α c X t

/-- **The residual of this file**, for the leader `l'` whose target is off its base column; a condition on the state at `t`: the target of `l'` is outside (`OutRest`), or it is strictly inside and a foreign colour is read. -/
def HomePerchFirmUnderRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchFirmUnderRest r α c b b' l l' X t)

/-- It is part of `HomePerchFirmLookRest`. -/
theorem HomePerchFirmUnderRest.above (h : HomePerchFirmUnderRest r α c b b' l l' t) : HomePerchFirmLookRest r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩]

/-- `HomePerchFirmLookRest` at the first last step: over in time or `HomePerchFirmUnderRest`. -/
theorem over_or_firmUnderRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (perchFirmUnderEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchFirmLookRest r α c b b' l l' t) : (∃ v ≤ T, Over r α c v) ∨ HomePerchFirmUnderRest r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨-, -, -, -, j, hP, h5⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, h1⟩⟩
  · exact .inl (over_of_perchFirmLookRest D n8 hF hH hN hJ K st first hE home home' h.old.old.old.old.old.old.old.old.old.inw hP h5)

/-- **Case B with both leaders home, without `Perch`**: over in time; or the target of a leader is outside (`OutRest`); or it is strictly inside and a foreign colour is read.  The epochs are those of 8140. -/
theorem over_or_homePerchFirmUnderRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween ((crestEpochs J N (SevenStartEnds.size δ w.1) + (blindEpochs J N + calmEpochs J N)) + perchFirmLookTurnEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomePerchFirmUnderRest r α c b b' l l' t ∨ HomePerchFirmUnderRest r α c b' b l' l t := by
  have E2 : r.EpochsBetween (perchFirmUnderEpochs J N) t T := epochs_fewer hE (by unfold perchFirmUnderEpochs calmEpochs; omega)
  rcases over_or_homePerchFirmLookRest D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_firmUnderRest D n8 hF hH hN hJ K st first E2 home home' h).imp id .inl
  · exact (over_or_firmUnderRest D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E2 home' home h).imp id .inr

end time

end SevenLastHomeInPerchFirmUnder

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
