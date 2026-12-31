module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInPerchFirmHighTop

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: of what 8125 leaves of `Perch`, only the case with `l` under `X` and its colour on no follower remains

Hub task 8140, after 8125 (`SevenLastHomeInPerchFirmHighTop.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: three of the four cases of `PerchFirmHighTopRest` are closed in full; the fourth is open, so `Perch` is **not** removed.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside; `j` is the farthest follower of the half of `l'`, `0` to `1/4` above its row, and `l'` cannot call it down (`PerchFirm`).  *Row* means the row under `X`; a later colour means a lower row.
`Early`: no follower of the half of `l'` has the last colour, and some follower of the half of `l` has not the last colour either.
`PerchFirmHighTopRest` (8125) has four cases: (1) `l` has another colour than `j` and is at `X`, `j` exactly `1/4` above its row; (2) `l` has another colour than `j`, it is under `X`, it has the colour of `l'`, and no follower has this colour; (3) `l` has the colour of `j` and rests at `X`; (4) both leaders have the colour of `j`, and `l` is strictly between the row of `j` and `X`.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`perchFirmLook_other_ends`**: case (1).  `l` has another colour than `j` and is at `X`: the start is over within `perchFirmLookTurnEpochs` epochs.
* **`perchFirmLook_ends`**: cases (3) and (4).  `l` has the colour of `j`, and its target is not under the row of `j`: the start is over within `perchFirmLookEpochs` epochs, wherever `l` is and whatever the colour of `l'` is.  No service has to be excluded for this.
* **`perchFirmLook_call`**: in case (1) some follower has the colour of `l'`.
* **`PerchFirmLookRest`**, `HomePerchFirmLookRest`: what is left, a condition on the state at `t`; it is case (2) alone.  It is part of the old residual (`PerchFirmLookRest.above`, `HomePerchFirmLookRest.above`), and what is taken out is over in time.
* **`over_or_homePerchFirmLookRest`** puts it into the residual of case B; the epochs are those of 8125 and `perchFirmLookTurnEpochs`.

## Why

* **`l` of the colour of `j`** (`PerchFirmLookRun`).  A follower is off its row only as a true caller, by at most `1/4`; `j` is the caller of `l`.  So a good look of `l` with `l'` home goes to `X` or to the row of `j`, never outside these; with `l'` off its base column `l` stays.
  `l'` cannot come back to its base column, for then all are on their rows or true callers and `SevenHaltSix.over_of_fit` ends the start.
* **`l` of another colour** (`PerchFirmLookTurn`).  With `l'` home and `j` above its row, `l'` is blind (`PerchFirmLookSet.blind`) and no follower moves (`PerchFirmLookSet.frozen`).  With `l'` off, the followers of the half of `l` stay, and those of the other half do not rise.
  If `l'` comes home when `j` is on its row, `over_of_fit` ends the start.  If `l'` is home after its first look, its target is there too, it stays, and it is blind for ever.
* **The end, both times**: `l'` is off its base column.  After one more look of each robot `l` rests and no follower rises.  A follower except `j` that is off its row then stays off it, and `l'` is blind; so all these rest on their rows.  A good look of `l'` then shows a state in order, old targets included (`PerchFirmLookSet.pending`), so the start is over; without one `l'` is blind for ever (`SevenLastHomeAlone.blind_over`).
* **Some follower has the colour of `l'` in case (1)**: otherwise a final phase sends `l` to `(b, X)` (`perchFirmLook_absent`), where it is, so it would make no last step.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot), `hN` and `hJ` (lower bounds for `N` and `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Last* is `St : LastStep` at `t`.
*Run* is `S : PerchFirmLookRun` at `t`, *Turn* is `S : PerchFirmLookTurn` at `t`.  *Step* is `hE` with `perchFirmLookStepEpochs` from `t + 1` to `T`.

For places `x`: *Set* is `C : PerchFirmLookSet`, *At* is `C : PerchFirmLookAt`.  *Calm* are `hH`, `hW`, `hin` (no homecoming, no complete break, no leader outside).  *Goes* are `hT : Turn` and `hS : Snd` (a good look of `l`).  *On* is `on` (`l'` is on its base column), *Off* is `off'` (it is not).  *Hue* is `hue` (`l` has another colour than `j`), *Above* is `j0` (`j` is above its row).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchFirmLookRest`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, Last, Home, `off` (the target of a leader is off its base column), `hE` with `(crestEpochs + (blindEpochs + calmEpochs)) + perchFirmLookTurnEpochs` | PROVED: over in time, or `HomePerchFirmLookRest` for one of the two leaders |
| `over_or_firmLookRest` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Last, `hE` with `perchFirmLookTurnEpochs`, Home, `h : HomePerchFirmHighTopRest` | PROVED: over in time, or `HomePerchFirmLookRest` |
| `over_or_perchFirmLookRest` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Last, `hE` with `perchFirmLookTurnEpochs`, Home, Inside, `h : Perch`, `E : Early`, `P : PerchFirmHighTopRest` | PROVED: over in time, or `PerchFirmLookRest` |
| `HomePerchFirmLookRest.above`, `PerchFirmLookRest.above` | `h` (the state) | PROVED: `HomePerchFirmHighTopRest`, `PerchFirmHighTopRest` |
| **`perchFirmLook_other_ends`** | Open, `8 ≤ n`, Bounds, Rooted, Last, `hE` with `perchFirmLookTurnEpochs`, Home, Inside, `h : Perch`, `P : PerchFirm`, `E : Early`, Hue, `top` (`l` is at `X`) | PROVED: impossible, so the start is over by `T` |
| **`perchFirmLook_ends`** | Open, `8 ≤ n`, Bounds, Rooted, `hE` with `perchFirmLookEpochs`, Home, Inside, `h : Perch`, `P : PerchFirm`, `E : Early`, `hue` (here: `l` has the colour of `j`), `aim₂` (the target of `l` is not under the row of `j`) | PROVED: impossible, so the start is over by `T` |
| **`perchFirmLook_call`** | Open, `8 ≤ n`, `ht : t ≤ T`, Home, Last, `h : Perch`, Hue, `top`, `near` (all followers are at most `1/4` off their rows) | PROVED: some follower has the colour of `l'` |
| **`PerchFirmLookRun.ends`** | Open, `8 ≤ n`, Bounds, Run, `hE` with `perchFirmLookEpochs` | PROVED: impossible, so the start is over by `T` |
| **`PerchFirmLookTurn.ends`** | Open, `8 ≤ n`, Bounds, Turn, `hE` with `perchFirmLookTurnEpochs` | PROVED: impossible, so the start is over by `T` |
| **`PerchFirmLookRun.next`** | Open, `8 ≤ n`, Bounds, Run, Step | PROVED, one event: the state again |
| **`PerchFirmLookTurn.next`** | Open, `8 ≤ n`, Bounds, Turn, Step | PROVED, one event: the state again; and a look of `l` with `l'` off its base column does not move it |
| `PerchFirmLookRun.calm_next`, `PerchFirmLookTurn.calm_next` | Open, `8 ≤ n`, Bounds, Run or Turn, Step, Off, `h` (`i` looks at `t`, or `PerchFirmLookCalm` holds for it) | PROVED: `PerchFirmLookCalm` for `i` at `t + 1` |
| `PerchFirmLookRun.lead_look` | Open, `8 ≤ n`, Bounds, Run, `hl` (`l` looks at `t`), Step | PROVED, one look of `l` |
| `PerchFirmLookRun.fit_next` | Open, `8 ≤ n`, Bounds, Run, `K' : NearCore` and `tm' : Team` at `t + 1`, `E1` with `1 + restEpochs` from `t + 1` | PROVED: the heights of the followers at `t + 1` |
| `PerchFirmLookRun.off_next` | Duo, Run at `t` (`S`) and `t + 1` (`S'`), Off | PROVED: `l'` stays off its base column |
| `PerchFirmLookTurn.side_next` | Duo, Turn at `t` (`S`) and `t + 1` (`S'`), `h` (`l'` looks, or it is off its base column, or its target is on it) | PROVED: at `t + 1` `l'` is off its base column, or its target is on it |
| `PerchFirmLookTurn.home_next` | Duo, Turn at `t` (`S`) and `t + 1` (`S'`), `h` (`l'` and its target are on the base column) | PROVED: again at `t + 1` |
| `PerchFirmLookRun.foll`, `PerchFirmLookTurn.foll` | Open, `8 ≤ n`, `ht : t ≤ T`, Run (with Off) or Turn, `hi` (`i` is a follower), `hl` (it looks at `t`) | PROVED, one look of a follower |
| `perchFirmLook_foll` | Open, `8 ≤ n`, `ht`, `K : NearCore`, `tm : Team`, `up` (`l'` is at `φ` or higher), Off, `hi`, `hl` | PROVED, one look of a follower |
| `perchFirmLook_low` | Open, `8 ≤ n`, Bounds, `K : NearCore`, `tm`, `F`, `Fk` (`j` and `k` are `Firm`), `yk` (`k` rests on its row), `hj` (`j` and its target are not under its row), `ig`, `og`, `hy` (`g` is a follower of the half of `l'`, not above its row), `hE` with `1 + restEpochs` | PROVED: `g` aims at most `1/4` under its row, and under it only as the caller of `l'` |
| `PerchFirmLookRun.out`, `PerchFirmLookTurn.out`, `PerchFirmLookRun.at_`, `PerchFirmLookTurn.set` | Run or Turn, Duo | PROVED: no leader is outside; the places are a `PerchFirmLookAt`, a `PerchFirmLookSet` |
| `PerchFirmLookRun.up`, `PerchFirmLookTurn.up` | Run; Turn, Duo, Off | PROVED: `l'` is at `φ` or higher |
| `PerchFirmLookSet.frozen` | Set, On, Hue, Above, `hi` (`i` is a follower), `lvl` (it can read no other level than `X`), `hT : Turn` for `i` | PROVED, one look: `i` does not move |
| `PerchFirmLookSet.blind` | Set, On, Hue, Above | PROVED, one view: `l'` is blind |
| `PerchFirmLookSet.goes` | Set, Calm, On, `only` (in a final phase for `X` only `j` can call `l`), Goes | PROVED, one look: `l` aims between the row of `j` and `X` |
| `PerchFirmLookSet.stays` | Set, Calm, Off, Goes | PROVED, one look: `l` stays |
| `PerchFirmLookSet.only` | Set, Above, `hI : InFinal` for `l`, `hf` (`f` is a follower), `h` (`f` is off its row on the calling side) | PROVED: `f = j` |
| `PerchFirmLookSet.sound` | Set, `hS : Snd` for `l'`, Off | PROVED, one view: the places are in order, and only `j` can be off its row |
| `PerchFirmLookSet.pending` | Set, `hI : InOrder` for the places, Off, `hy`, `yj` (only `j` has another target `y`, between its row and its place) | PROVED: in order with the targets |
| `PerchFirmLookSet.level`, `PerchFirmLookSet.served` | Set, `hp` (`p` is a leader), `hI` (it sees a final phase; a service) | PROVED, one view: the level is `X`; for a service also: `l` is at `(b, X)`, the places are in order, only `j` can be off its row |
| `PerchFirmLookSet.present`, `PerchFirmLookSet.nl` | Set, `ha` (a colour of the team); Set, `hp` (`p` is a leader) | PROVED: a follower has the colour; no follower is `p` |
| `PerchFirmLookAt.idle`, `.side`, `.only`, `.zero`, `.set` | At; `.idle`: `hf` (`f` is a follower of the half of `l`), `no` (it is not the caller of `l'`); `.side`: `hf` (`f` is a follower), `F : Fit`, `h` (the height is not `0`); `.only`: `hf`, `h` (`f` is off its row on the calling side) | PROVED: who can be off its row; `k` and `g` are on theirs; the state is a `PerchFirmLookSet` |
| `perchFirmLook_absent` | `tm : Team`, `ho` (`n` is even), `hl` (`i` leads `b`), `hT : Turn`, Calm, `ha`, `hI : InFinal` for `i`, `hex` (a follower is on its row), `hP`, `ne` (`p` leads another base), `ab` (no follower has the colour of `p`) | PROVED, one look: `i` goes towards `(b, Ξ)` |
| `perchFirmLook_top` | `tm`, `hI : InOrder`, `hp` (`p` is a leader) | PROVED: its target is not above the level |
| `perchFirmLook_flat` | `hF : Finish`, `hl'`, Off | PROVED: all followers rest on their rows |
| `PerchFirmLookSet`, `PerchFirmLookAt`, `PerchFirmLookRun`, `PerchFirmLookTurn`, `PerchFirmLookCalm`, `perchFirmLookStepEpochs`, `perchFirmLookEpochs`, `perchFirmLookTurnEpochs`, `PerchFirmLookRest`, `InPerchFirmLookRest`, `HomePerchFirmLookRest` | | DEFINED |

No computation and no simulation was made for this file (0 CPU-minutes); all statements are Lean proofs.

## Not covered here

* **`PerchFirmLookRest`**, that is case (2): *`l` has another colour than `j` and looks at `t`, it is under `X`, it has the colour of `l'`, and no follower has this colour*.  Not shown to end, nor to be impossible, and no run that is never over is given.
  The proofs here do not reach it: `over_of_fit` needs a follower of the colour of each leader, and `late` (a follower of a later colour than `j`), which keeps a blind `l` from sinking under the row of `j`, can fail if the colour of the leaders is the only later one.
* In `HomePerchFirmLookRest` this state comes with `n = 8`, three colours or more and `Early`; the other cases there are **a foreign colour is read** (`Foreign`) and **the target of `l'` outside** (`OutRest`), kept as they are.
* **Whether an admitted run reaches `PerchFirmLookRest`, or the states that are taken out here**: not treated.  It is not proved that a state taken out here is not over at `t`, and strictness of the inclusion in `HomePerchFirmHighTopRest` has no witness in Lean.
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

namespace SevenLastHomeInPerchFirmLook

/-! ## 1. One state: only true callers are off their rows, `j` can call `l` -/

section state

open Service (InOrder)
open SevenMixed (Turn Snd)
open SevenOver (HomeX WaitX)
open SevenSeenInside (seenBy)
open SevenHaltSix (Fit)
open SevenLastHomeInNearCalm (calm_row calm_way_zero calm_seen)

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {a : Fin m} {f g i j k l l' p : Fin n} {b b' β v X Ξ ρ : ℝ} {z : ℝ × ℝ}

/-- **What is used of the places**, whatever the colour of `l` is.  `l` is on its base column, between the row of `j` and `X`; `l'` is at `X - 1/3` or higher.  All followers are at most `1/4` off their rows.  `j` is in the half of `l'`, and no other one of this half is above its row.
Two followers `k` and `g` of the half of `l` are on their rows.  Followers have the colours of both leaders; none of the half of `l` has the colour of `j`. -/
structure PerchFirmLookSet (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' j k g : Fin n) (X : ℝ) : Prop where
  team : Team x col e
  even : ¬ Odd n
  lead : Leads x b l
  lead' : Leads x b' l'
  third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')
  ne : b ≠ b'
  base : (x l).1 = b
  way : rowOf col X j ≤ (x l).2 ∧ (x l).2 ≤ X
  high : X - 1 / 3 ≤ (x l').2
  hj : Foll n (x j).1 ∧ Own b' (x j).1
  own : ∀ f, Foll n (x f).1 → Own b (x f).1 → col f ≠ col j
  hk : Foll n (x k).1 ∧ Own b (x k).1
  hg : Foll n (x g).1 ∧ Own b (x g).1
  gk : g ≠ k
  zero : gap col x X k = 0 ∧ gap col x X g = 0
  close : ∀ f, Foll n (x f).1 → |gap col x X f| ≤ 1 / 4
  sit : ∀ f, Foll n (x f).1 → f ≠ j → Own b' (x f).1 → gap col x X f ≤ 0
  mate : ∃ f, Foll n (x f).1 ∧ col f = col l
  call : ∃ f, Foll n (x f).1 ∧ col f = col l'

/-- **The places that are followed.**  `l` is on its base column, between the row of `j`, whose colour it has, and `X`; `l'` is at `X - 1/3` or higher.  `j`, in the half of `l'`, is the caller of `l` and not that of `l'`.
Each follower is on its row, or a true caller of a leader at most `1/4` off it (`SevenHaltSix.Fit`).  `k` and `g`, in the half of `l`, call nobody. -/
structure PerchFirmLookAt (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' j k g : Fin n) (X : ℝ) : Prop where
  team : Team x col e
  even : ¬ Odd n
  lead : Leads x b l
  lead' : Leads x b' l'
  third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')
  ne : b ≠ b'
  base : (x l).1 = b
  way : rowOf col X j ≤ (x l).2 ∧ (x l).2 ≤ X
  high : X - 1 / 3 ≤ (x l').2
  hue : col l = col j
  hj : Foll n (x j).1 ∧ Own b' (x j).1
  near : Caller col x b l j
  firm : ¬ Caller col x b' l' j
  own : ∀ f, Foll n (x f).1 → Own b (x f).1 → col f ≠ col j
  hk : Foll n (x k).1 ∧ Own b (x k).1
  hg : Foll n (x g).1 ∧ Own b (x g).1
  gk : g ≠ k
  nk : ¬ Caller col x b' l' k
  ng : ¬ Caller col x b' l' g
  fit : ∀ f, Foll n (x f).1 → Fit col x f (gap col x X f)
  call : ∃ f, Foll n (x f).1 ∧ col f = col l'

theorem PerchFirmLookAt.idle (C : PerchFirmLookAt x col e b b' l l' j k g X) (hf : Foll n (x f).1 ∧ Own b (x f).1) (no : ¬ Caller col x b' l' f) : ∀ β p, Leads x β p → ¬ Caller col x β p f := fun β p hp h => by
  rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact C.own f hf.1 hf.2 (h.2.1.trans C.hue)
  · exact no h

theorem PerchFirmLookAt.zero (C : PerchFirmLookAt x col e b b' l l' j k g X) : gap col x X k = 0 ∧ gap col x X g = 0 :=
  ⟨(C.fit k C.hk.1).free (C.idle C.hk C.nk), (C.fit g C.hg.1).free (C.idle C.hg C.ng)⟩

/-- **A height that is allowed and not the row**: `j` is above its row; or it is the caller of `l'`, under its row in the half of `l'`, above it in the other half. -/
theorem PerchFirmLookAt.side (C : PerchFirmLookAt x col e b b' l l' j k g X) (hf : Foll n (x f).1) (F : Fit col x f v) (h : v ≠ 0) :
    (f = j ∧ 0 < v) ∨ (f ≠ j ∧ Caller col x b' l' f ∧ ((Own b' (x f).1 ∧ v < 0) ∨ (Own b (x f).1 ∧ 0 < v))) := by
  obtain ⟨β, p, hp, cl, tw⟩ := F.2 h
  rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have fj : f = j := SevenHaltSix.only_one C.team C.even hp.1 hf C.hj.1 (cl.2.2 j C.near.1 C.near.2.1) (C.near.2.2 f hf cl.2.1)
    subst fj
    rcases tw with ⟨-, o⟩ | ⟨h, -⟩
    · exact absurd (own_unique hp.1 C.lead'.1 (C.team.onCol hf) o C.hj.2) C.ne
    · exact .inl ⟨rfl, h⟩
  · refine .inr ⟨fun h' => C.firm (h' ▸ cl), cl, ?_⟩
    rcases tw with ⟨h, o⟩ | ⟨h, o⟩
    · exact .inl ⟨o, h⟩
    · exact .inr ⟨(SevenLastHomeFew.own_or (SevenLastHomeWide.bases C.even C.lead.1 C.lead'.1 C.ne) _).resolve_right o, h⟩

/-- Only `j` can call `l`. -/
theorem PerchFirmLookAt.only (C : PerchFirmLookAt x col e b b' l l' j k g X) (hf : Foll n (x f).1) (h : SevenSeenOver.Full col x b X f) : f = j := by
  by_contra fj
  have g0 : gap col x X f ≠ 0 := by rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
  rcases (C.side hf (C.fit f hf) g0).resolve_left fun h => fj h.1 with ⟨-, -, ⟨o, h1⟩ | ⟨o, h1⟩⟩ <;> rcases h with ⟨o', h2⟩ | ⟨o', h2⟩
  · exact C.ne (own_unique C.lead.1 C.lead'.1 (C.team.onCol hf) o' o)
  · linarith
  · linarith
  · exact o' o

/-- The state is a `PerchFirmLookSet`. -/
theorem PerchFirmLookAt.set (C : PerchFirmLookAt x col e b b' l l' j k g X) : PerchFirmLookSet x col e b b' l l' j k g X :=
  ⟨C.team, C.even, C.lead, C.lead', C.third, C.ne, C.base, C.way, C.high, C.hj, C.own, C.hk, C.hg, C.gk, C.zero, fun f hf => (C.fit f hf).1, fun f hf fj o => not_lt.1 fun h => by
    rcases C.side hf (C.fit f hf) h.ne' with ⟨h', -⟩ | ⟨-, -, ⟨-, h'⟩ | ⟨o', -⟩⟩
    exacts [fj h', lt_asymm h h', C.ne (own_unique C.lead.1 C.lead'.1 (C.team.onCol hf) o' o)], ⟨j, C.hj.1, C.hue.symm⟩, C.call⟩

/-- Some robot has each colour, so some follower. -/
theorem PerchFirmLookSet.present (C : PerchFirmLookSet x col e b b' l l' j k g X) (ha : a ∈ palette col) : ∃ f, Foll n (x f).1 ∧ col f = a := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  rcases C.team.foll_or i with h | ⟨β, h⟩
  · exact ⟨i, h, rfl⟩
  · rcases C.third β i h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [C.mate, C.call]

theorem PerchFirmLookSet.nl (C : PerchFirmLookSet x col e b b' l l' j k g X) (hp : Leads x β p) : ∀ f, Foll n (x f).1 → f ≠ p := fun _ hf h => C.team.not_foll hp (h ▸ hf)

/-- **A final phase that a leader sees has the level `X`.** -/
theorem PerchFirmLookSet.level (C : PerchFirmLookSet x col e b b' l l' j k g X) (hp : Leads x β p) (hI : InFinal n (palette col) (seenBy col x p a) Ξ) : Ξ = X := by
  rw [calm_seen] at hI
  have h := SevenLastHomeInPerchFirmHigh.perchFirmHigh_level C.team C.even C.lead C.third (fun f hf => ite_eq_right (C.nl hp f hf)) hI C.gk.symm C.hk C.hg C.zero.1 C.zero.2
  rwa [add_zero] at h

/-- **A service that a leader sees**: its level is `X`, `l` is at `(b, X)`, the state at rest is in order, and only `j` can be off its row. -/
theorem PerchFirmLookSet.served (C : PerchFirmLookSet x col e b b' l l' j k g X) (hp : Leads x β p) (hI : InService n (palette col) (seenBy col x p a) Ξ) :
    x l = (b, X) ∧ InOrder col x x X ∧ ∀ f, Foll n (x f).1 → f ≠ j → gap col x X f = 0 := by
  have tm := C.team
  obtain ⟨S, Or⟩ := SevenSeenService.serve_of tm hp hI
  have top : x l = (b, Ξ) := by
    obtain ⟨f, hf, of, s, -, -, -, -, -, ex, -⟩ := S.lead b l C.lead
    have := calm_way_zero tm C.lead.1 hf of (by rw [← ex]; exact C.base)
    rw [ex, this, onWay_zero]
  have le : (x l').2 ≤ Ξ := by
    obtain ⟨f, hf, of, s, -, s0, s1, -, -, ex, -⟩ := S.lead b' l' C.lead'
    rw [ex]; exact (tm.way_facts C.lead'.1 hf of s0 s1).2.2.1
  have hh := C.high
  -- nobody of the half of `l` is served
  have noray : ∀ f, Foll n (x f).1 → Own b (x f).1 → x l ≠ signalFor col x b Ξ f := fun f hf of h => by
    rw [← onWay_one b Ξ (signalFor col x b Ξ f)] at h
    exact one_ne_zero (calm_way_zero tm C.lead.1 hf of (by rw [← h]; exact C.base))
  have lv : Ξ = X := by
    have k0 := C.zero.1
    have rk' := calm_row col X k
    rcases (S.foll k C.hk.1).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, P, hP, op, h, -⟩
    · unfold gap at k0; linarith
    · unfold gap rowOf row at k0; unfold rowOf row at h; linarith
    · obtain rfl := own_unique C.lead.1 hP.1 (tm.onCol C.hk.1) C.hk.2 op
      obtain rfl := tm.lead_one C.lead hP
      exact absurd h (noray k C.hk.1 C.hk.2)
  subst lv
  refine ⟨top, ⟨.inl ⟨S, Or⟩, SevenSeenService.serve_notLow tm S⟩, fun f hf fj => by_contra fun h0 => ?_⟩
  have rf := calm_row col Ξ f
  obtain ⟨f1, f2⟩ := abs_le.1 (C.close f hf)
  rcases (S.foll f hf).2 with ⟨-, h | h⟩ | ⟨h1, -, -, β, P, hP, op, h, -⟩
  · unfold gap at f2; linarith
  · exact h0 (sub_eq_zero.2 h)
  · rcases C.third β P hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact noray f hf op h
    · have h2 := lt_of_le_of_ne (C.sit f hf fj op) h0
      unfold gap at h2; linarith

/-- **A good look of `l'` off its base column shows a state that is in order if all rest**, and only `j` can be off its row. -/
theorem PerchFirmLookSet.sound (C : PerchFirmLookSet x col e b b' l l' j k g X) (hS : Snd col x l') (off' : (x l').1 ≠ b') : InOrder col x x X ∧ ∀ f, Foll n (x f).1 → f ≠ j → gap col x X f = 0 := by
  have tm := C.team
  have ll : l ≠ l' := fun h => C.ne (tm.lead_base C.lead (h ▸ C.lead'))
  obtain ⟨a, ha, -, Ξ, hI⟩ := hS
  have hI : InService n (palette col) (seenBy col x l' a) Ξ ∨ InFinal n (palette col) (seenBy col x l' a) Ξ := hI
  rcases hI with hI | hI
  · exact (C.served C.lead' hI).2
  obtain rfl := C.level C.lead' hI
  obtain ⟨all, f₀, hf₀, of₀, s, s0, s1, ex⟩ := SevenSeenOver.off_ray hI (C.nl C.lead') C.lead' off'
  refine ⟨⟨.inr ⟨fun f hf => ?_, fun f hf h => absurd (all f hf) h, fun f hf h => absurd (all f hf) h, fun f hf h => ?_, fun β p hp => ?_, fun f hf h => ?_⟩, fun β p hp h => ?_⟩, fun f hf _ => all f hf⟩
  · rw [all f hf, abs_zero]; exact ⟨rfl, by norm_num, by norm_num⟩
  · rw [all f hf] at h; exact absurd h (by simp)
  · rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases SevenSeenOver.home_place tm (C.nl C.lead') hI C.lead C.base with ⟨h, -⟩ | h | ⟨-, -, f, hf, -, -, hg⟩ | ⟨h, -⟩
      · rw [ite_eq_right ll] at h
        exact .inl ⟨C.mate, Prod.ext C.base h, rfl⟩
      · exact .inr (.inl ⟨Prod.ext C.base h, rfl⟩)
      · exfalso
        have eo : off (palette col) Ξ (x f, col f) = gap col x Ξ f := by unfold off gap rowOf; rfl
        rw [ite_eq_right (C.nl C.lead' f hf), eo, all f hf, abs_zero] at hg
        norm_num at hg
      · obtain ⟨f, hf, hc⟩ := C.mate
        exact absurd (by rw [ite_eq_right (C.nl C.lead' f hf), ite_eq_right ll]; exact hc) (h f hf)
    · exact .inr (.inr (.inr ⟨fun f hf => ⟨sub_eq_zero.1 (all f hf), rfl⟩, .inl ⟨f₀, hf₀, of₀, s, s, s0, le_rfl, s1, ex, ex⟩⟩))
  · rw [all f hf] at h; exact absurd h (by simp)
  · rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨f, hf, h'⟩ := C.mate
      exact absurd h' (h f hf)
    · obtain ⟨f, hf, h'⟩ := C.call
      exact absurd h' (h f hf)

/-- In a final phase with `l'` off its base column all followers are on their rows. -/
theorem perchFirmLook_flat (hF : Finish col x y X) (hl' : Leads x b' l') (off' : (x l').1 ≠ b') : ∀ f, Foll n (x f).1 → (x f).2 = rowOf col X f ∧ y f = x f := by
  rcases hF.lead b' l' hl' with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd (congrArg Prod.fst h) off'
  · exact absurd (congrArg Prod.fst h) off'
  · exact absurd h off'
  · exact h

/-- **The order with an old target of `j`** between its row and its place. -/
theorem PerchFirmLookSet.pending (C : PerchFirmLookSet x col e b b' l l' j k g X) (hI : InOrder col x x X) (off' : (x l').1 ≠ b') (hy : ∀ i, i ≠ j → y i = x i)
    (yj : (y j).1 = (x j).1 ∧ rowOf col X j ≤ (y j).2 ∧ (y j).2 ≤ (x j).2) : InOrder col x y X := by
  have tm := C.team
  by_cases j0 : (x j).2 = rowOf col X j
  · have : y = x := funext fun i => by
      by_cases h : i = j
      · rw [h]; exact Prod.ext yj.1 (by linarith [yj.2.1, yj.2.2])
      · exact hy i h
    rwa [this]
  have lead : ∀ β p, Leads x β p → y p = x p := fun β p hp => hy p fun h => tm.not_foll hp (h ▸ C.hj.1)
  refine ⟨?_, hI.2⟩
  rcases hI.1 with ⟨S, Or⟩ | F
  swap
  · exact absurd (perchFirmLook_flat F C.lead' off' j C.hj.1).1 j0
  refine .inl ⟨⟨S.two, fun f hf => ?_, fun β p hp => ?_⟩, fun β p hp => by rw [lead β p hp]; exact Or β p hp⟩
  · by_cases fj : f = j
    · subst fj
      refine ⟨yj.1, .inr ?_⟩
      have rf := calm_row col X f
      have f2 := (abs_le.1 (C.close f hf)).2
      unfold gap at f2
      rcases (S.foll f hf).2 with ⟨-, h | h⟩ | ⟨-, -, h3, β, P, hP, op, h, -⟩
      · linarith
      · exact absurd h j0
      · exact ⟨yj.2.1, yj.2.2, h3, β, P, hP, op, h, lead β P hP⟩
    · rw [hy f fj]
      obtain ⟨u1, u2⟩ := S.foll f hf
      exact ⟨u1, u2.imp id fun ⟨v1, v2, v3, β, P, hP, op, h, _⟩ => ⟨v1, v2, v3, β, P, hP, op, h, lead β P hP⟩⟩
  · rw [lead β p hp]; exact S.lead β p hp

/-- In order no leader has a target above the level. -/
theorem perchFirmLook_top (tm : Team x col e) (hI : InOrder col x y Ξ) (hp : Leads x β p) : (y p).2 ≤ Ξ := by
  have r1 := calm_row col Ξ p
  rcases hI.1 with ⟨S, -⟩ | F
  · obtain ⟨f, hf, of, -, s, -, -, s0, s1, -, ex, -⟩ := S.lead β p hp
    rw [ex]; exact (tm.way_facts hp.1 hf of s0 s1).2.2.1
  · rcases F.lead β p hp with ⟨-, h, h'⟩ | ⟨h, h'⟩ | ⟨-, -, -, h, h', -⟩ | ⟨-, ⟨f, hf, of, s, s', s0, s1, s2, -, ex⟩ | ⟨-, -, -, -, h⟩⟩
    · rw [h', h]; simp only; linarith
    · rw [h', h]
    · linarith
    · rw [ex]; exact (tm.way_facts hp.1 hf of s0 (s1.trans s2)).2.2.1
    · exact h

/-- **A good look of `l` while `l'` is off its base column: it stays.** -/
theorem PerchFirmLookSet.stays (C : PerchFirmLookSet x col e b b' l l' j k g X) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1)
    (off' : (x l').1 ≠ b') (hT : Turn col x l ρ z) (hS : Snd col x l) : z = x l := by
  have tm := C.team
  have ll : l' ≠ l := fun h => C.ne (tm.lead_base C.lead (h ▸ C.lead'))
  obtain ⟨a, ha, -, Ξ, hI⟩ := hS
  have hI : InService n (palette col) (seenBy col x l a) Ξ ∨ InFinal n (palette col) (seenBy col x l a) Ξ := hI
  rcases hI with hI | hI
  · obtain ⟨top, Or, rows⟩ := C.served C.lead hI
    have key := SevenLastHeld.order_look tm Or hT rfl
    have yl : Function.update x l z l = z := Function.update_self ..
    rcases key.1 with ⟨S, -⟩ | F
    · obtain ⟨f, hf, of, s, s', s0, s1, t0, t1, ex, ey, up, -⟩ := S.lead b l C.lead
      have e0 := calm_way_zero tm C.lead.1 hf of (by rw [← ex]; exact C.base)
      rw [yl] at ey
      rcases t0.eq_or_lt with h | h
      · rw [ey, ← h, onWay_zero, top]
      · have fj : f ≠ j := fun h => C.own f hf of (by rw [h])
        exact absurd (sub_eq_zero.1 (rows f hf fj)) (up (by rw [e0]; exact h))
    · have all := perchFirmLook_flat F C.lead' off'
      rcases F.lead b l C.lead with ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, -, f, cf, -, h, -⟩ | ⟨-, ⟨f, hf, of, s, s', s0, s1, -, ex, ey⟩ | ⟨h, -⟩⟩
      · rwa [yl] at h
      · rwa [yl] at h
      · rw [show gap col x X f = 0 from sub_eq_zero.2 (all f cf.1).1, abs_zero] at h; norm_num at h
      · have e0 := calm_way_zero tm C.lead.1 hf of (by rw [← ex]; exact C.base)
        have : s' = 0 := le_antisymm (by linarith) s0
        rw [yl] at ey
        rw [ey, this, onWay_zero, top]
      · obtain ⟨f, hf, h'⟩ := C.mate
        exact absurd h' (h f hf)
  obtain rfl := C.level C.lead hI
  obtain ⟨all, -⟩ := SevenSeenOver.off_ray hI (C.nl C.lead) C.lead' off'
  obtain ⟨zt, γ, -, -, ez, -, h⟩ := SevenSeenOver.lead_go tm C.even C.lead hT hH hW hin ha hI ⟨k, C.hk.1, C.zero.1⟩
  have stay : zt = x l → z = x l := fun h => by rw [ez, h]; unfold partWay; ext <;> simp
  rcases h with ⟨h | ⟨β, P, hP, hb, h⟩, -⟩ | ⟨-, z1, ⟨f, hf, h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨z2, h⟩⟩⟩
  · exact absurd C.base h
  · obtain ⟨-, rfl⟩ := (C.third β P hP).resolve_left fun h => hb h.1
    obtain ⟨f, hf, h'⟩ := C.call
    exact absurd h' (h f hf)
  · exfalso
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [all f hf] at h <;> norm_num at h
  · exact stay h
  · rcases SevenSeenOver.home_place tm (C.nl C.lead) hI C.lead C.base with ⟨h', -⟩ | h' | ⟨-, -, f, hf, -, -, hg⟩ | ⟨h', -⟩
    · rw [ite_eq_left rfl] at h'
      exact absurd h' (h _ (rk_pos ha) (rk_le _ _))
    · exact stay (Prod.ext (z1.trans C.base.symm) (z2.trans h'.symm))
    · exfalso
      have eo : off (palette col) Ξ (x f, col f) = gap col x Ξ f := by unfold off gap rowOf; rfl
      rw [ite_eq_right (C.nl C.lead f hf), eo, all f hf, abs_zero] at hg
      norm_num at hg
    · obtain ⟨f, hf, hc⟩ := C.present ha
      exact absurd (by rw [ite_eq_right (C.nl C.lead f hf), ite_eq_left rfl]; exact hc) (h' f hf)

/-- **A good look of `l` while `l'` is on its base column**: `l` does not aim over `X`, nor under the row of `j`, if only `j` can call it (`only`). -/
theorem PerchFirmLookSet.goes (C : PerchFirmLookSet x col e b b' l l' j k g X) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1)
    (on : (x l').1 = b') (only : ∀ a f, InFinal n (palette col) (seenBy col x l a) X → Foll n (x f).1 → SevenSeenOver.Full col x b X f → f = j) (hT : Turn col x l ρ z) (hS : Snd col x l) : rowOf col X j ≤ z.2 ∧ z.2 ≤ X := by
  have tm := C.team
  have home : ∀ β p, Leads x β p → (x p).1 = β := fun β p hp => by
    rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [C.base, on]
  obtain ⟨a, ha, Ξ, hI⟩ := SevenHaltSix.final_of_good tm home C.close C.lead hS
  obtain rfl := C.level C.lead hI
  obtain ⟨zt, γ, c0, c1, ez, -, h⟩ := SevenSeenOver.lead_go tm C.even C.lead hT hH hW hin ha hI ⟨k, C.hk.1, C.zero.1⟩
  obtain ⟨w1, w2⟩ := C.way
  have go : rowOf col Ξ j ≤ zt.2 → zt.2 ≤ Ξ → rowOf col Ξ j ≤ z.2 ∧ z.2 ≤ Ξ := fun h1 h2 => by
    rw [ez, SevenOver.part_snd]
    constructor <;> nlinarith [mul_nonneg c0 (sub_nonneg.2 h1), mul_nonneg c0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 w1), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 w2)]
  have rj := calm_row col Ξ j
  rcases h with ⟨-, h⟩ | ⟨-, -, ⟨f, hf, h, z2⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩⟩
  · rw [h] at go; exact go (by simp only; linarith) le_rfl
  · have fj := only a f hI hf h
    rw [fj] at z2
    exact go z2.ge (by linarith)
  · rw [h] at go; exact go w1 w2
  · exact go (by linarith) h.le

/-- **No follower moves while both leaders are on their base columns**, if `j` is above its row, `l` has another colour than `j`, and no other level than `X` can be read: `SevenLastHomeInPerchFirmHighTop.perchFirmHighTop_shut` with `l` at `X` allowed; the proof is the one given there. -/
theorem PerchFirmLookSet.frozen (C : PerchFirmLookSet x col e b b' l l' j k g X) (on : (x l').1 = b') (hue : col l ≠ col j) (j0 : 0 < gap col x X j) (hi : Foll n (x i).1) (lvl : ∀ a Y, SevenLastFalls.Views col x i a Y → Y = X) (hT : Turn col x i ρ z) : z = x i := by
  have j1 := (abs_le.1 (C.close j C.hj.1)).2
  refine (SevenLastFalls.look_read C.team C.even hi hT fun β p hp => by rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [C.base, on]).resolve_right ?_
  rintro ⟨a, Y, V, -⟩
  obtain rfl := lvl a Y V
  have key : ∀ β p, Leads x β p → col p = col j → Towards x β j (gap col x Y j) → False := fun β p hp hc tw => by
    rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hue hc
    · rcases tw with ⟨h, -⟩ | ⟨-, h⟩
      · linarith
      · exact h C.hj.2
  by_cases ij : j = i
  · subst ij
    obtain ⟨o1, o2⟩ := V.own
    have ha : a = col j := by
      obtain ⟨u1, u2⟩ := abs_le.1 o1
      unfold gap rowOf at j0 j1
      unfold row at u1 u2 j0 j1
      have v1 : (rk (palette col) a : ℝ) < rk (palette col) (col j) + 1 := by linarith
      have v2 : (rk (palette col) (col j) : ℝ) < rk (palette col) a + 1 := by linarith
      have v1 : rk (palette col) a < rk (palette col) (col j) + 1 := by exact_mod_cast v1
      have v2 : rk (palette col) (col j) < rk (palette col) a + 1 := by exact_mod_cast v2
      exact rk_eq_of_mem V.mem (mem_palette col j) (by omega)
    subst ha
    obtain ⟨β, p, hp, hc, tw, -⟩ := o2 j0.ne'
    exact key β p hp hc tw
  · obtain ⟨β, p, hp, hc, tw, -⟩ := (V.others j ij C.hj.1).2 j0.ne'
    exact key β p hp hc tw

/-- **`l'` on its base column is blind**, if `j` is above its row and `l` has another colour than `j`. -/
theorem PerchFirmLookSet.blind (C : PerchFirmLookSet x col e b b' l l' j k g X) (on : (x l').1 = b') (hue : col l ≠ col j) (j0 : 0 < gap col x X j) : ¬ Snd col x l' := fun hS => by
  have tm := C.team
  obtain ⟨a, ha, Ξ, hI⟩ := SevenHaltSix.final_of_good tm (fun β p hp => by rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [C.base, on]) C.close C.lead' hS
  obtain rfl := C.level C.lead' hI
  rw [calm_seen] at hI
  obtain ⟨-, -, ⟨β, p, hp, hc, -, tw⟩, -⟩ := SevenLastHomeInTop.calls_of (fun f hf => ite_eq_right (C.nl C.lead' f hf)) hI C.hj.1 (by rw [add_zero]; exact j0.ne')
  rw [add_zero] at tw
  have ll : l ≠ l' := fun h => C.ne (tm.lead_base C.lead (h ▸ C.lead'))
  rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_right ll] at hc
    exact hue hc
  · rcases tw with ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    · exact h C.hj.2

/-- Only `j` can call `l`, if `j` is above its row: all callers have one colour, and none of the half of `l` has the colour of `j`. -/
theorem PerchFirmLookSet.only (C : PerchFirmLookSet x col e b b' l l' j k g X) (j0 : 0 < gap col x X j) (hI : InFinal n (palette col) (seenBy col x l a) X) (hf : Foll n (x f).1) (h : SevenSeenOver.Full col x b X f) : f = j := by
  by_contra fj
  rcases h with ⟨o, h⟩ | ⟨o, h⟩
  · rw [calm_seen] at hI
    have := (SevenLastHomeInTop.calls_of (fun f hf => ite_eq_right (C.nl C.lead f hf)) hI C.hj.1 (by rw [add_zero]; exact j0.ne')).2.1 f hf (by rw [add_zero, h]; norm_num)
    exact C.own f hf o this
  · have := C.sit f hf fj ((SevenLastHomeFew.own_or (SevenLastHomeWide.bases C.even C.lead.1 C.lead'.1 C.ne) _).resolve_left o)
    linarith

/-- **A leader that sees a final phase goes to `(b, Ξ)` if no follower has the colour of the other leader** (`SevenSeenOver.lead_go` does not say that its other cases need such a follower; the proof is the one given there). -/
theorem perchFirmLook_absent (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b i) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1)
    (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x i a) Ξ) (hex : ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0)
    (hP : Leads x β p) (ne : β ≠ b) (ab : ∀ f, Foll n (x f).1 → col f ≠ col p) : ∃ γ : ℝ, z = partWay (x i) (b, Ξ) γ := by
  obtain ⟨Q, σ, γ, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨⟨H, hH'⟩, -⟩ | ⟨-, ⟨⟨H, hW'⟩, -⟩ | ⟨-, ⟨hu', -⟩ | ⟨-, b₁, hb', hw', hs⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  · exact absurd hl.2 (hu' b hl.1)
  obtain rfl := wide_unique tm.n5 hb' hl.1 hw' hl.2
  have hN : ∀ q ∈ seenBy col x i a, ∀ b, Base n b → Wide q.1.1 b → Near q.1.1 b ∧ ¬ Outside b q.1.1 := by
    intro q hq b hb hw
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨tm.lead_near ⟨hb, hw⟩, hin b l ⟨hb, hw⟩⟩
  rcases hs with ⟨-, ht⟩ | ⟨hno, -⟩
  swap
  · refine absurd ⟨a, ha, ?_⟩ hno
    rw [Length.sight_insert _ hQ rfl]
    exact Length.sound_down _ ⟨fun b hb q hq hw => hN q hq b hb hw, Ξ, .inr hI⟩
  have hI' := SevenSeenOver.final_down (x i).2 hI
  rw [SevenSeenOver.seenBy_down] at hI'
  have hC := SevenSeenOver.lead_call (i := i) (b := b₁) (x := lower (x i).2 x) (Service.team_shift tm _) ho hQ (sub_self _) hl hin hI' (by
    obtain ⟨f, hf, hg⟩ := hex
    exact ⟨f, hf, by rw [SevenSeenOver.gap_lower]; exact hg⟩) ht
  have ip : p ≠ i := fun h => ne (tm.lead_base hP (h ▸ hl))
  rcases hC with ⟨-, rfl⟩ | ⟨hnc, -⟩
  · exact ⟨γ, by rw [hz]; congr 1; exact Prod.ext rfl (sub_add_cancel _ _)⟩
  · refine absurd (.inr ⟨β, hP.1, ne, _, hQ.mem ip, tm.lead_near hP, fun q hq hf => ?_⟩) hnc
    obtain ⟨f, -, rfl⟩ := (hQ q).1 hq
    exact ab f hf

end state

/-! ## 2. One event -/

section event

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenHaltSix (Fit haltEpochs)
open SevenLastManyEightRest (restEpochs)
open SevenLastHomeInFallen (Firm firm_at firm_other)
open SevenLastHomeInUnmarked (look_called look_beside)
open SevenLastHomeInStalled (in_team Lost)
open SevenLastHomeInPerchUnclear (unclear_home)
open SevenLastHomeInPerchNear (NearCore near_comes_back)
open SevenLastHomeInNearCalm (calm_row calm_quiet calm_stout calm_col calm_over tailEpochs blindEpochs calmEpochs)
open SevenLastHomeInPerchFirm (perchFirm_caller perchFirm_not_caller perchFirm_extra perchFirm_step)
open SevenLastHomeInPerchFirmLeft (PerchFirmLeftDive perchFirmLeft_inn)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n} {t t' T N J : ℕ}

/-- **The state that is followed**: `NearCore` for `k`; `l`, of the colour of `j`, is on its base column with its target, both between the row of `j` and `X`; `l'` is not outside and not over `X`, and it is strictly inside, or its target is (`side`);
each follower and its target are on its row, or it is a true caller at most `1/4` off it. -/
structure PerchFirmLookRun (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j k g : Fin w.1.n) (X φ : ℝ) (t : ℕ) : Prop where
  core : NearCore r α c b b' l l' j k False X φ t
  base : (plc r α c t l).1 = b ∧ (tgt r α c t l).1 = b
  way : (rowOf w.1.col X j ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ X) ∧ rowOf w.1.col X j ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ X
  hue : w.1.col l = w.1.col j
  firm : Firm (plc r α c t) w.1.col j
  near : Caller w.1.col (plc r α c t) b l j
  own : ∀ f, Inner w.1.n (plc r α c t f).1 → Own b (plc r α c t f).1 → w.1.col f ≠ w.1.col j
  hg : Inner w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1
  gk : g ≠ k
  ck : w.1.col k ≠ w.1.col l'
  ng : ¬ Caller w.1.col (plc r α c t) b' l' g
  fit : ∀ f, Inner w.1.n (plc r α c t f).1 → Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) X f) ∧ Fit w.1.col (plc r α c t) f (gap w.1.col (tgt r α c t) X f)
  late : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col j < w.1.col f
  call : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l'
  inn : offs b' (plc r α c t l').1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0
  top : (plc r α c t l').2 ≤ X ∧ (tgt r α c t l').2 ≤ X
  side : offs b' (plc r α c t l').1 < 0 ∨ offs b' (tgt r α c t l').1 < 0

theorem PerchFirmLookRun.out (S : PerchFirmLookRun r α c b b' l l' j k g X φ t) (D : Duo r α c e b b' l l') : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
  rintro ⟨β, P, hP, h⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [S.base.1, offs_base D.b0] at h; exact lt_irrefl _ h
  · exact absurd h (not_lt.2 S.inn.1)

/-- `l'` and its target are at `φ` or higher. -/
theorem PerchFirmLookRun.up (S : PerchFirmLookRun r α c b b' l l' j k g X φ t) : φ ≤ (plc r α c t l').2 ∧ φ ≤ (tgt r α c t l').2 := by
  have h := (S.core.lead'.resolve_right fun h => S.side.elim (fun h' => absurd h.1 (not_le.2 h')) fun h' => absurd h.2 (not_le.2 h')).1.high
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The places of the state. -/
theorem PerchFirmLookRun.at_ (S : PerchFirmLookRun r α c b b' l l' j k g X φ t) (D : Duo r α c e b b' l l') : PerchFirmLookAt (plc r α c t) w.1.col e b b' l l' j k g X := by
  have tm := in_team D (S.out D)
  obtain ⟨⟨ij, ik, -, -⟩, -, -⟩ := S.core.pair
  obtain ⟨f, hf, hc⟩ := S.call
  exact ⟨tm, D.even, D.lead t, D.lead' t, fun β p h => D.third h, D.ne, S.base.1, S.way.1, S.core.high.trans S.up.1, S.hue, ⟨ij.foll, S.core.oj⟩, S.near, perchFirm_not_caller (D.lead' t) S.firm S.core.oj,
    fun f hf => S.own f (inner_of tm hf), ⟨ik.foll, S.core.ok⟩, ⟨S.hg.1.foll, S.hg.2⟩, S.gk, fun h => S.ck h.2.1, S.ng, fun f hf => (S.fit f (inner_of tm hf)).1, f, hf.foll, hc⟩

/-- **No companion of `j` aims lower than a call of `l'` allows**, if enough epochs are left: `SevenLastHomeInPerchFirm.perchFirm_low`, with nothing said about the way of `j` or the colour of `l`; `k` is firm and rests on its row.
A companion of another colour than `l'` with a target under its row at all would end the start (`SevenLastHomeInPerchClose.Alien.ends`), one of its colour too (`SevenLastHomeInStalled.Lost.ends`), unless it is the caller of `l'` and at most `1/4` low. -/
theorem perchFirmLook_low {q : Prop} (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : NearCore r α c b b' l l' j k q X φ t) (tm : Team (plc r α c t) w.1.col e) (F : Firm (plc r α c t) w.1.col j) (Fk : Firm (plc r α c t) w.1.col k)
    (yk : (plc r α c t k).2 = rowOf w.1.col X k ∧ (tgt r α c t k).2 = rowOf w.1.col X k)
    (hj : rowOf w.1.col X j ≤ (tgt r α c t j).2 ∧ rowOf w.1.col X j ≤ (plc r α c t j).2) (ig : Inner w.1.n (plc r α c t g).1) (og : Own b' (plc r α c t g).1)
    (hy : (plc r α c t g).2 ≤ rowOf w.1.col X g) (hE : r.EpochsBetween (1 + restEpochs J N) t T) :
    rowOf w.1.col X g - 1 / 4 ≤ (tgt r α c t g).2 ∧ (Caller w.1.col (plc r α c t) b' l' g ∨ rowOf w.1.col X g ≤ (tgt r α c t g).2) := by
  have D := O.duo
  obtain ⟨⟨ij, ik, hjk, -⟩, ⟨sj, sj'⟩, -⟩ := K.pair
  have rises : SevenLastHomeInMarks.Rises r α c b b' l l' j k X φ t ∨ SevenLastHomeInPerchThree.Held r α c b' l' t := K.lead'.imp (fun ⟨h1, h2⟩ => ⟨h1, K.high, h2, K.ok, .inr ⟨K.oj, K.depth⟩⟩) id
  have mj : SevenLastHomeInFallen.Mark r α c X j t := ⟨ij, ⟨hj.2, sj.2⟩, ⟨hj.1, sj'.2⟩, F⟩
  have mk : SevenLastHomeInFallen.Mark r α c X k t := ⟨ik, ⟨yk.1.ge, by linarith [yk.1]⟩, ⟨yk.2.ge, by linarith [yk.2]⟩, Fk⟩
  by_cases cg : w.1.col l' = w.1.col g
  swap
  · have h : rowOf w.1.col X g ≤ (tgt r α c t g).2 := not_lt.1 fun lg => by
      have A : SevenLastHomeInPerchClose.Alien r α c b b' l l' j g j k b' l' X φ t := ⟨K.flat, ig, ⟨D.lead' t, og, cg⟩, ⟨hy, lg⟩, K.held, rises, mj, mk, hjk, .inl rfl, K.ok⟩
      exact A.ends O n8 hH hN hJ tm hE
    exact ⟨by linarith, .inr h⟩
  have lost : ∀ {k' d}, SevenLastHomeInStalled.Bar (plc r α c t) w.1.col g k' d → ¬ (tgt r α c t g).2 < rowOf w.1.col X g - d := fun {k' d} B lo => by
    obtain ⟨f, hf, f1, f2, f3, f4⟩ := perchFirm_extra D tm n8 j k g k'
    have L : Lost r α c b b' l l' j g k' j k X φ d t := ⟨K.flat, ig, B, ⟨hy, lo⟩, K.held, rises, mj, mk, hjk, .inl rfl, K.ok⟩
    exact L.ends O n8 hH hN hJ hf f1 f2 f3 f4 hE
  refine ⟨not_lt.1 (lost (k' := g) (.inl rfl)), or_iff_not_imp_left.2 fun no => ?_⟩
  obtain ⟨k', ik', c', lt⟩ : ∃ k', Foll w.1.n (plc r α c t k').1 ∧ w.1.col k' = w.1.col l' ∧ |(plc r α c t k').1 - b'| < |(plc r α c t g).1 - b'| := by
    by_contra h
    push Not at h
    exact no ⟨ig.foll, cg.symm, h⟩
  have := not_lt.1 (lost (k' := k') (.inr ⟨rfl, inner_of tm ik', c'.trans cg, fun β hβ o => by
    obtain rfl := own_unique (D.lead' t).1 hβ (tm.onCol ig.foll) og o
    exact lt⟩))
  linarith

/-- **A look of a follower while `l'` is off its base column**, at `φ` or higher, and no leader is outside: `j` stays, or it sinks, not under its row; a companion of `j` does not rise; a follower of the other half stays. -/
theorem perchFirmLook_foll {q : Prop} (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (K : NearCore r α c b b' l l' j k q X φ t) (tm : Team (plc r α c t) w.1.col e) (up : φ ≤ (plc r α c t l').2) (off' : (plc r α c t l').1 ≠ b')
    (hi : Inner w.1.n (plc r α c t i).1) (hl : r.Looks t i) : (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ (Own b (plc r α c t i).1 → tgt r α c (t + 1) i = plc r α c t i) ∧
      (i = j → tgt r α c (t + 1) i = plc r α c t i ∨ rowOf w.1.col X j ≤ (tgt r α c (t + 1) i).2) := by
  have D := O.duo
  have hHX := K.no_home
  have hW := O.no_wait ht
  obtain ⟨⟨ij, ik, hjk, -⟩, -, sk⟩ := K.pair
  obtain ⟨-, -, hT⟩ := D.look hl
  refine ⟨?_, fun o => look_beside tm D.even hW hHX (D.lead t) (D.lead' t) K.held.1 off' ⟨hi.foll, o⟩ hT, fun h => ?_⟩
  · rcases SevenSeenService.foll_look tm hW hHX hi.foll hT with h | home | ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩
    · rw [h]
    · exact absurd (home b' l' (D.lead' t)) off'
    · exact h
  · subst h
    obtain ⟨f, fj, hf, lf⟩ := K.flat.mate D tm n8
    exact (look_called tm D.even hW hHX (D.lead t) (D.lead' t) K.held.1 up K.high off' hf fj lf ⟨ij.foll, K.oj⟩ K.depth ⟨ik.foll, K.ok⟩ (fun h => hjk (by rw [h])) sk hT).imp id And.left

theorem PerchFirmLookRun.foll (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : PerchFirmLookRun r α c b b' l l' j k g X φ t) (off' : (plc r α c t l').1 ≠ b')
    (hi : Inner w.1.n (plc r α c t i).1) (hl : r.Looks t i) : (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ (Own b (plc r α c t i).1 → tgt r α c (t + 1) i = plc r α c t i) ∧
      (i = j → tgt r α c (t + 1) i = plc r α c t i ∨ rowOf w.1.col X j ≤ (tgt r α c (t + 1) i).2) :=
  perchFirmLook_foll O n8 ht S.core (in_team O.duo (S.out O.duo)) S.up.1 off' hi hl

/-- **The followers after one event.** -/
theorem PerchFirmLookRun.fit_next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmLookRun r α c b b' l l' j k g X φ t) (K' : NearCore r α c b b' l l' j k False X φ (t + 1)) (tm' : Team (plc r α c (t + 1)) w.1.col e)
    (E1 : r.EpochsBetween (1 + restEpochs J N) (t + 1) T) : ∀ f, Inner w.1.n (plc r α c (t + 1) f).1 →
      Fit w.1.col (plc r α c (t + 1)) f (gap w.1.col (plc r α c (t + 1)) X f) ∧ Fit w.1.col (plc r α c (t + 1)) f (gap w.1.col (tgt r α c (t + 1)) X f) := by
  have ht : t ≤ T := by have := epochs_le E1; omega
  have D := O.duo
  have C := S.at_ D
  have tm := C.team
  obtain ⟨⟨ij, ik, hjk, -⟩, -, -⟩ := S.core.pair
  have moved : ∀ f, Inner w.1.n (plc r α c t f).1 → ¬ r.Looks t f → Fit w.1.col (plc r α c (t + 1)) f (gap w.1.col (plc r α c (t + 1)) X f) ∧ Fit w.1.col (plc r α c (t + 1)) f (gap w.1.col (tgt r α c (t + 1)) X f) := fun f hf nl => by
    obtain ⟨F1, F2⟩ := S.fit f hf
    obtain ⟨γ, c0, c1, e1, e2⟩ := (D.one t f).resolve_right fun h => nl h.1
    obtain ⟨h1, h2⟩ := perchFirm_step (X := X) e1 e2
    rw [h1, h2]
    exact ⟨(F1.mix F2 c0 c1).same tm tm', F2.same tm tm'⟩
  have looked : ∀ f, Inner w.1.n (plc r α c t f).1 → r.Looks t f → Fit w.1.col (plc r α c t) f (gap w.1.col (tgt r α c (t + 1)) X f) →
      Fit w.1.col (plc r α c (t + 1)) f (gap w.1.col (plc r α c (t + 1)) X f) ∧ Fit w.1.col (plc r α c (t + 1)) f (gap w.1.col (tgt r α c (t + 1)) X f) := fun f hf hl F => by
    obtain ⟨-, e1, -⟩ := D.look hl
    refine ⟨?_, F.same tm tm'⟩
    have : gap w.1.col (plc r α c (t + 1)) X f = gap w.1.col (plc r α c t) X f := by unfold gap; rw [e1]
    rw [this]; exact (S.fit f hf).1.same tm tm'
  by_cases on : (plc r α c t l').1 = b'
  · intro f hf'
    have hf := D.inner t hf'
    by_cases hl : r.Looks t f
    swap
    · exact moved f hf hl
    have V : SevenHaltSix.Held w.1.col e X (Fit w.1.col (plc r α c t)) := SevenHaltSix.held_fit tm (D.cells t) (by omega) D.even ⟨j, k, ij.foll, ik.foll, hjk⟩
    exact looked f hf hl (V.look ⟨tm, D.cells t, unclear_home D S.core.held.1 on (S.out D), C.fit⟩ hf.foll (D.look hl).2.2)
  -- `l'` is off its base column
  have pos : ∀ {v}, Fit w.1.col (plc r α c t) j v → 0 ≤ v := fun {v} F => by
    by_contra h
    rcases C.side ij.foll F (fun h' => h h'.ge) with ⟨-, h'⟩ | ⟨h', -⟩
    exacts [h h'.le, h' rfl]
  have hj' : Fit w.1.col (plc r α c (t + 1)) j (gap w.1.col (plc r α c (t + 1)) X j) ∧ Fit w.1.col (plc r α c (t + 1)) j (gap w.1.col (tgt r α c (t + 1)) X j) := by
    by_cases hl : r.Looks t j
    swap
    · exact moved j ij hl
    refine looked j ij hl ?_
    obtain ⟨F1, -⟩ := S.fit j ij
    obtain ⟨h1, -, h2⟩ := S.foll O n8 ht on ij hl
    rcases h2 rfl with h | h
    · unfold gap at F1 ⊢; rw [h]; exact F1
    · have p0 := pos F1
      have f1 := (abs_le.1 F1.1).2
      unfold gap at p0 f1 ⊢
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun hv => ⟨b, l, D.lead t, S.near, .inr ⟨lt_of_le_of_ne (by linarith) (Ne.symm hv), fun o => C.own j ij.foll o rfl⟩⟩⟩
  have pos' : ∀ {v}, Fit w.1.col (plc r α c (t + 1)) j v → 0 ≤ v := fun F => pos (F.same tm' tm)
  intro f hf'
  have hf := D.inner t hf'
  by_cases hl : r.Looks t f
  swap
  · exact moved f hf hl
  by_cases fj : f = j
  · rw [fj]; exact hj'
  refine looked f hf hl ?_
  obtain ⟨F1, -⟩ := S.fit f hf
  obtain ⟨h1, h2, -⟩ := S.foll O n8 ht on hf hl
  rcases SevenLastCaseOne.half_own D (plc r α c t f).1 with o | o
  · have h := h2 o
    unfold gap at F1 ⊢; rw [h]; exact F1
  have neg : gap w.1.col (plc r α c t) X f ≤ 0 := by
    by_contra h
    rcases C.side hf.foll F1 (fun h' => h h'.le) with ⟨h', -⟩ | ⟨-, -, ⟨-, h'⟩ | ⟨o', -⟩⟩
    exacts [fj h', h h'.le, D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hf.foll) o' o)]
  have a1 := pos' hj'.1
  have a2 := pos' hj'.2
  unfold gap at neg a1 a2
  have ck : w.1.col k ≠ w.1.col l := by rw [S.hue]; exact C.own k C.hk.1 C.hk.2
  have yk : (plc r α c (t + 1) k).2 = rowOf w.1.col X k ∧ (tgt r α c (t + 1) k).2 = rowOf w.1.col X k := by
    obtain ⟨F2, F3⟩ := S.fit k ik
    have y1 : (plc r α c t k).2 = rowOf w.1.col X k := sub_eq_zero.1 (F2.free (C.idle C.hk C.nk))
    have y2 : (tgt r α c t k).2 = rowOf w.1.col X k := sub_eq_zero.1 (F3.free (C.idle C.hk C.nk))
    by_cases hk : r.Looks t k
    · rw [(D.look hk).2.1, (S.foll O n8 ht on ik hk).2.1 S.core.ok]; exact ⟨y1, y1⟩
    · obtain ⟨γ, -, -, e1, e2⟩ := (D.one t k).resolve_right fun h => hk h.1
      rw [e1, e2, SevenOver.part_snd, y1, y2]; exact ⟨by ring, rfl⟩
  obtain ⟨l1, l2⟩ := perchFirmLook_low O n8 hH hN hJ K' tm' (firm_at D ij S.firm (t + 1)) (firm_at D ik (firm_other D tm ik.foll S.core.ok ck) (t + 1)) yk ⟨by linarith, by linarith⟩ hf' (by rw [D.column (t + 1) hf]; exact o)
    (by rw [(D.look hl).2.1]; linarith) E1
  unfold gap
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun hv => ?_⟩
  have lt : (tgt r α c (t + 1) f).2 - rowOf w.1.col X f < 0 := lt_of_le_of_ne (by linarith) hv
  exact ⟨b', l', D.lead' t, perchFirm_caller D tm' tm (l2.resolve_right fun h => by linarith), .inl ⟨lt, o⟩⟩

/-- The epochs that must be left for one more event: `haltEpochs` for followers that are off their rows only as true callers (7549), and the dive of `l` (8091). -/
def perchFirmLookStepEpochs (J N S : ℕ) : ℕ := haltEpochs J N S + ((1 + blindEpochs J N) + tailEpochs J N)

/-- **`l` after a look**: it stays, or `l'` is on its base column. -/
theorem PerchFirmLookRun.lead_look (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmLookRun r α c b b' l l' j k g X φ t) (hl : r.Looks t l) (hE : r.EpochsBetween (perchFirmLookStepEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) :
    (tgt r α c (t + 1) l).1 = b ∧ (rowOf w.1.col X j ≤ (tgt r α c (t + 1) l).2 ∧ (tgt r α c (t + 1) l).2 ≤ X) ∧ ((plc r α c t l').1 ≠ b' → tgt r α c (t + 1) l = plc r α c t l) := by
  have D := O.duo
  have tT := epochs_le hE
  have ht : t ≤ T := by omega
  have C := S.at_ D
  have tm := C.team
  have K := S.core
  have hHX := K.no_home
  have hW := O.no_wait ht
  obtain ⟨⟨ij, ik, hjk, -⟩, -, -⟩ := K.pair
  have K' : NearCore r α c b b' l l' j k False X φ (t + 1) := (K.next O n8 ht).resolve_right fun ⟨Y, F⟩ => F.ends O hH hN (epochs_fewer hE (by unfold perchFirmLookStepEpochs tailEpochs; omega))
  obtain ⟨q1, q2⟩ := calm_quiet O n8 hH hN K' (epochs_fewer hE (by unfold perchFirmLookStepEpochs tailEpochs; omega))
  have base : (tgt r α c (t + 1) l).1 = b := SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 K'.held.2)
  have hin : ∀ β p, Leads (plc r α c t) β p → ¬ Outside β (plc r α c t p).1 := fun β p hp h =>
    SevenHaltSix.not_outside (SevenRowGroups.ne_zero D.n5 D.even hp.1) (not_lt.1 fun h' => S.out D ⟨β, p, hp, h'⟩) h
  obtain ⟨-, e1, hT⟩ := D.look hl
  obtain ⟨w1, w2⟩ := S.way.1
  refine ⟨base, ?_⟩
  have stay : tgt r α c (t + 1) l = plc r α c t l → (rowOf w.1.col X j ≤ (tgt r α c (t + 1) l).2 ∧ (tgt r α c (t + 1) l).2 ≤ X) ∧ ((plc r α c t l').1 ≠ b' → tgt r α c (t + 1) l = plc r α c t l) := fun h =>
    ⟨by rw [h]; exact ⟨w1, w2⟩, fun _ => h⟩
  by_cases hS : Snd w.1.col (plc r α c t) l
  · by_cases on : (plc r α c t l').1 = b'
    · exact ⟨C.set.goes hHX hW hin on (fun _ _ _ => C.only) hT hS, fun h => absurd on h⟩
    · exact stay (C.set.stays hHX hW hin on hT hS)
  -- a blind look: level, so it stays; or straight down, and then no follower is more than `3/4` lower
  refine stay ?_
  obtain ⟨W, ⟨-, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead t) D.b0 hT (by rw [S.base.1, offs_base D.b0]; norm_num) hHX hW hS
  have below : ∀ {f}, w.1.col j < w.1.col f → rowOf w.1.col X f ≤ rowOf w.1.col X j - 1 := fun {f} h => by
    have : (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_lt (mem_palette w.1.col f) h
    unfold rowOf row; linarith
  obtain ⟨k0, g0⟩ := C.zero
  unfold gap at k0 g0
  have wk := hm k ik
  have wg := hm g S.hg.1
  rcases h with h | ⟨h, -⟩ | ⟨-, h1, h⟩
  · exfalso
    have : (rk (palette w.1.col) (w.1.col j) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    have rk' := calm_row w.1.col X k
    have : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    unfold rowOf row at w1; linarith
  · exact Prod.ext (base.trans S.base.1.symm) h
  · refine Prod.ext (base.trans S.base.1.symm) (le_antisymm h1 (not_lt.1 fun lt => ?_))
    obtain ⟨f, hf, hc⟩ := S.late
    have f1 := (abs_le.1 (S.fit f hf).1.1).2
    have wf := hm f hf
    have r1 := below hc
    unfold gap at f1
    have low : (tgt r α c (t + 1) l).2 < rowOf w.1.col X j := by linarith
    have up : w.1.col k < w.1.col j ∨ w.1.col g < w.1.col j := by
      by_contra no
      push Not at no
      have := below (lt_of_le_of_ne no.1 (S.own k ik K.ok).symm)
      linarith
    have base1 : (plc r α c (t + 1) l).1 = b := by rw [e1]; exact S.base.1
    have inn : offs b' (plc r α c (t + 1) l').1 ≤ 0 := perchFirmLeft_inn D S.inn
    have out' : ¬ ∃ β P, Leads (plc r α c (t + 1)) β P ∧ 0 < offs β (plc r α c (t + 1) P).1 := by
      rintro ⟨β, P, hP, h₂⟩
      rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [base1, offs_base D.b0] at h₂; exact lt_irrefl _ h₂
      · exact absurd h₂ (not_lt.2 inn)
    have tm' := in_team D out'
    have F' := S.fit_next O n8 hH hN hJ K' tm' (epochs_fewer hE (by unfold perchFirmLookStepEpochs tailEpochs; omega))
    have ig' := D.inner (t + 1) S.hg.1
    have ng' : ¬ Caller w.1.col (plc r α c (t + 1)) b' l' g := fun h => S.ng (perchFirm_caller D tm' tm h)
    have idle : ∀ {f}, Inner w.1.n (plc r α c t f).1 → Own b (plc r α c t f).1 → ¬ Caller w.1.col (plc r α c (t + 1)) b' l' f → ∀ β p, Leads (plc r α c (t + 1)) β p → ¬ Caller w.1.col (plc r α c (t + 1)) β p f := fun {f} hf o no β p hp h₂ => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact S.own f hf o (h₂.2.1.trans S.hue)
      · exact no h₂
    have rk' := idle ik K.ok fun h => S.ck h.2.1
    have rg' := idle S.hg.1 S.hg.2 ng'
    obtain ⟨F1, F2⟩ := F' k (D.inner _ ik)
    obtain ⟨F3, F4⟩ := F' g ig'
    obtain ⟨f, hf, hc⟩ := S.call
    have V : PerchFirmLeftDive r α c b b' l l' j k g X φ (t + 1) := ⟨K', ⟨base1, base⟩, low, S.hue, S.gk, ig', by rw [D.column (t + 1) S.hg.1]; exact S.hg.2, ⟨sub_eq_zero.1 (F1.free rk'), sub_eq_zero.1 (F2.free rk')⟩,
      ⟨sub_eq_zero.1 (F3.free rg'), sub_eq_zero.1 (F4.free rg')⟩, ⟨S.own k ik K.ok, S.ck⟩, ⟨S.own g S.hg.1 S.hg.2, ng'⟩, up, ⟨f, D.inner _ hf, hc⟩, inn, q2⟩
    exact V.ends O n8 hH hN hJ (epochs_fewer hE (by unfold perchFirmLookStepEpochs; omega))

/-- **One event of the state**, if enough epochs are left: the state again.  `l'` cannot come back to its base column: then all followers are on their rows or true callers, and the start is over (`SevenHaltSix.over_of_fit`). -/
theorem PerchFirmLookRun.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmLookRun r α c b b' l l' j k g X φ t) (hE : r.EpochsBetween (perchFirmLookStepEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) :
    PerchFirmLookRun r α c b b' l l' j k g X φ (t + 1) := by
  have D := O.duo
  have tT := epochs_le hE
  have ht : t ≤ T := by omega
  have C := S.at_ D
  have tm := C.team
  have K := S.core
  have hHX := K.no_home
  have hW := O.no_wait ht
  obtain ⟨⟨ij, ik, hjk, -⟩, -, -⟩ := K.pair
  have K' : NearCore r α c b b' l l' j k False X φ (t + 1) := (K.next O n8 ht).resolve_right fun ⟨Y, F⟩ => F.ends O hH hN (epochs_fewer hE (by unfold perchFirmLookStepEpochs tailEpochs; omega))
  obtain ⟨q1, q2⟩ := calm_quiet O n8 hH hN K' (epochs_fewer hE (by unfold perchFirmLookStepEpochs tailEpochs; omega))
  have hin : ∀ β p, Leads (plc r α c t) β p → ¬ Outside β (plc r α c t p).1 := fun β p hp h =>
    SevenHaltSix.not_outside (SevenRowGroups.ne_zero D.n5 D.even hp.1) (not_lt.1 fun h' => S.out D ⟨β, p, hp, h'⟩) h
  obtain ⟨⟨w1, w2⟩, w3, w4⟩ := S.way
  have lpart : ((plc r α c (t + 1) l).1 = b ∧ (tgt r α c (t + 1) l).1 = b) ∧ (rowOf w.1.col X j ≤ (plc r α c (t + 1) l).2 ∧ (plc r α c (t + 1) l).2 ≤ X) ∧ rowOf w.1.col X j ≤ (tgt r α c (t + 1) l).2 ∧ (tgt r α c (t + 1) l).2 ≤ X := by
    rcases D.one t l with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1, SevenOver.part_fst, SevenOver.part_snd, S.base.1, S.base.2]
      refine ⟨⟨by ring, rfl⟩, ⟨?_, ?_⟩, w3, w4⟩ <;>
        nlinarith [mul_nonneg c0 (sub_nonneg.2 w3), mul_nonneg c0 (sub_nonneg.2 w4), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 w1), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 w2)]
    · obtain ⟨h1, h2, -⟩ := S.lead_look O n8 hH hN hJ hl hE
      rw [e1]; exact ⟨⟨S.base.1, h1⟩, ⟨w1, w2⟩, h2⟩
  have inn : offs b' (plc r α c (t + 1) l').1 ≤ 0 := perchFirmLeft_inn D S.inn
  have out' : ¬ ∃ β P, Leads (plc r α c (t + 1)) β P ∧ 0 < offs β (plc r α c (t + 1) P).1 := by
    rintro ⟨β, P, hP, h⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [lpart.1.1, offs_base D.b0] at h; exact lt_irrefl _ h
    · exact absurd h (not_lt.2 inn)
  have tm' := in_team D out'
  have F' := S.fit_next O n8 hH hN hJ K' tm' (epochs_fewer hE (by unfold perchFirmLookStepEpochs tailEpochs; omega))
  have top : (plc r α c (t + 1) l').2 ≤ X ∧ (tgt r α c (t + 1) l').2 ≤ X := by
    obtain ⟨u1, u2⟩ := S.top
    rcases D.one t l' with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e2, e1, SevenOver.part_snd]
      exact ⟨by nlinarith [mul_nonneg c0 (sub_nonneg.2 u2), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 u1)], u2⟩
    rw [e1]
    refine ⟨u1, ?_⟩
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · by_cases on : (plc r α c t l').1 = b'
      · have home := unclear_home D K.held.1 on (S.out D)
        obtain ⟨a, ha, Ξ, hI⟩ := SevenHaltSix.final_of_good tm home (fun f hf => (C.fit f hf).1) (D.lead' t) hS
        obtain rfl := C.set.level (D.lead' t) hI
        refine ((SevenHaltSix.final_look tm D.even (D.lead' t) home hT hW ha hI ⟨k, C.hk.1, C.zero.1⟩).2 fun β p hp => ?_).trans u1
        exact C.set.present (mem_palette _ p)
      · have h := perchFirmLook_top tm (SevenLastHeld.order_look tm (C.set.sound hS on).1 hT rfl) (D.lead' t)
        rwa [Function.update_self] at h
    · exact (D.bad_mono hl ⟨hHX, hS⟩).2.trans u1
  have side : offs b' (plc r α c (t + 1) l').1 < 0 ∨ offs b' (tgt r α c (t + 1) l').1 < 0 := by
    by_contra no
    push Not at no
    have at0 : ∀ {u : ℝ}, offs b' u ≤ 0 → 0 ≤ offs b' u → u = b' := fun h1 h2 => SevenReturns.offs_inj D.b0' (by rw [offs_base D.b0']; exact le_antisymm h1 h2)
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    obtain ⟨u, hu, h⟩ := SevenHaltSix.over_of_fit (Ξ := X) (R := 0) (J := J) D (by omega) O.frame hH hN (by linarith [hH.1])
      (fun p hp => by
        rcases hp with rfl | rfl
        · exact ⟨j, D.inner 0 ij, S.hue.symm⟩
        · obtain ⟨f, hf, hc⟩ := S.call
          exact ⟨f, D.inner 0 hf, hc⟩)
      (fun β p hp => by
        rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨lpart.1.1, lpart.1.2, by linarith [lpart.2.2.2]⟩
        · exact ⟨at0 inn no.1, at0 q2 no.2, by linarith [top.2]⟩)
      F' (epochs_fewer hE (by unfold perchFirmLookStepEpochs; omega))
    exact O.opn u hu h
  obtain ⟨f, hf, hc⟩ := S.late
  obtain ⟨f₂, hf₂, hc₂⟩ := S.call
  exact ⟨K', lpart.1, lpart.2, S.hue, firm_at D ij S.firm (t + 1), perchFirm_caller D tm tm' S.near, fun f hf o => S.own f (D.inner t hf) (by rw [← D.column (t + 1) (D.inner t hf)]; exact o), ⟨D.inner _ S.hg.1, by rw [D.column (t + 1) S.hg.1]; exact S.hg.2⟩, S.gk, S.ck,
    fun h => S.ng (perchFirm_caller D tm' tm h), F', ⟨f, D.inner _ hf, hc⟩, ⟨f₂, D.inner _ hf₂, hc₂⟩, ⟨inn, q2⟩, top, side⟩

/-- **Once `l'` has left its base column it stays off it.** -/
theorem PerchFirmLookRun.off_next (D : Duo r α c e b b' l l') (S : PerchFirmLookRun r α c b b' l l' j k g X φ t) (S' : PerchFirmLookRun r α c b b' l l' j k g X φ (t + 1)) (off' : (plc r α c t l').1 ≠ b') : (plc r α c (t + 1) l').1 ≠ b' := fun h => by
  have h1 := near_comes_back D S.inn.1 off' h
  rcases S'.side with h2 | h2
  exacts [absurd h1.1 (not_le.2 h2), absurd h1.2 (not_le.2 h2)]

end event

/-! ## 3. One event, `l` of another colour than `j` -/

section other

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenHaltSix (Fit haltEpochs)
open SevenLastHomeInFallen (Firm firm_at)
open SevenLastHomeInStalled (in_team)
open SevenLastHomeInPerchUnclear (unclear_home)
open SevenLastHomeInPerchNear (NearCore near_comes_back)
open SevenLastHomeInNearCalm (calm_row calm_quiet tailEpochs)
open SevenLastHomeInPerchFirm (perchFirm_caller perchFirm_step)
open SevenLastHomeInPerchFirmLeft (perchFirmLeft_inn)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n} {t t' T N J : ℕ}

/-- **The state that is followed if `l` has another colour than `j`**: `NearCore` for `k`; `l` is on its base column with its target, both between the row of `j` and `X`; `l'` is not outside, not over `X` and not under `X - 1/3`.
`j` is `0` to `1/4` above its row and does not rise, and it is above it while `l'` is on its base column.  Each other follower is on its row or under it, there only as a true caller, at most `1/4`; `k` and `g`, in the half of `l`, rest on their rows. -/
structure PerchFirmLookTurn (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j k g : Fin w.1.n) (X φ : ℝ) (t : ℕ) : Prop where
  core : NearCore r α c b b' l l' j k True X φ t
  base : (plc r α c t l).1 = b ∧ (tgt r α c t l).1 = b
  way : (rowOf w.1.col X j ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ X) ∧ rowOf w.1.col X j ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ X
  hue : w.1.col l ≠ w.1.col j
  firm : Firm (plc r α c t) w.1.col j ∧ Firm (plc r α c t) w.1.col k
  own : ∀ f, Inner w.1.n (plc r α c t f).1 → Own b (plc r α c t f).1 → w.1.col f ≠ w.1.col j
  hg : Inner w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1
  gk : g ≠ k
  rest : (gap w.1.col (plc r α c t) X k = 0 ∧ gap w.1.col (tgt r α c t) X k = 0) ∧ gap w.1.col (plc r α c t) X g = 0 ∧ gap w.1.col (tgt r α c t) X g = 0
  strip : 0 ≤ gap w.1.col (tgt r α c t) X j ∧ gap w.1.col (tgt r α c t) X j ≤ gap w.1.col (plc r α c t) X j ∧ gap w.1.col (plc r α c t) X j ≤ 1 / 4
  mates : ∀ f, Inner w.1.n (plc r α c t f).1 → f ≠ j → (Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) X f) ∧ gap w.1.col (plc r α c t) X f ≤ 0) ∧
    Fit w.1.col (plc r α c t) f (gap w.1.col (tgt r α c t) X f) ∧ gap w.1.col (tgt r α c t) X f ≤ 0
  mate : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l
  call : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l'
  late : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col j < w.1.col f
  inn : offs b' (plc r α c t l').1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0
  tall : (X - 1 / 3 ≤ (plc r α c t l').2 ∧ (plc r α c t l').2 ≤ X) ∧ X - 1 / 3 ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ X
  above : (plc r α c t l').1 = b' → 0 < gap w.1.col (plc r α c t) X j

theorem PerchFirmLookTurn.out (S : PerchFirmLookTurn r α c b b' l l' j k g X φ t) (D : Duo r α c e b b' l l') : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
  rintro ⟨β, P, hP, h⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [S.base.1, offs_base D.b0] at h; exact lt_irrefl _ h
  · exact absurd h (not_lt.2 S.inn.1)

theorem PerchFirmLookTurn.set (S : PerchFirmLookTurn r α c b b' l l' j k g X φ t) (D : Duo r α c e b b' l l') : PerchFirmLookSet (plc r α c t) w.1.col e b b' l l' j k g X := by
  have tm := in_team D (S.out D)
  obtain ⟨⟨ij, ik, -, -⟩, -, -⟩ := S.core.pair
  obtain ⟨f, hf, hc⟩ := S.mate
  obtain ⟨f', hf', hc'⟩ := S.call
  obtain ⟨j1, j2, j3⟩ := S.strip
  exact ⟨tm, D.even, D.lead t, D.lead' t, fun β p h => D.third h, D.ne, S.base.1, S.way.1, S.tall.1.1, ⟨ij.foll, S.core.oj⟩, fun f hf => S.own f (inner_of tm hf), ⟨ik.foll, S.core.ok⟩, ⟨S.hg.1.foll, S.hg.2⟩, S.gk, ⟨S.rest.1.1, S.rest.2.1⟩,
    fun f hf => by
      by_cases fj : f = j
      · rw [fj]; exact abs_le.2 ⟨by linarith, j3⟩
      · exact (S.mates f (inner_of tm hf) fj).1.1.1,
    fun f hf fj _ => (S.mates f (inner_of tm hf) fj).1.2, ⟨f, hf.foll, hc⟩, f', hf'.foll, hc'⟩

/-- `l'` off its base column is at `φ` or higher. -/
theorem PerchFirmLookTurn.up (S : PerchFirmLookTurn r α c b b' l l' j k g X φ t) (D : Duo r α c e b b' l l') (off' : (plc r α c t l').1 ≠ b') : φ ≤ (plc r α c t l').2 := by
  have h := (S.core.lead'.resolve_right fun h => off' (SevenReturns.offs_inj D.b0' (by rw [offs_base D.b0']; exact le_antisymm S.inn.1 h.1))).1.high
  linarith [h.1]

/-- **A look of a follower**: it stays; or `l'` is off its base column and the follower is in its half, and it sinks, `j` not under its row. -/
theorem PerchFirmLookTurn.foll (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : PerchFirmLookTurn r α c b b' l l' j k g X φ t) (hi : Inner w.1.n (plc r α c t i).1) (hl : r.Looks t i) :
    tgt r α c (t + 1) i = plc r α c t i ∨ (Own b' (plc r α c t i).1 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ (i = j → rowOf w.1.col X j ≤ (tgt r α c (t + 1) i).2)) := by
  have D := O.duo
  have C := S.set D
  by_cases on : (plc r α c t l').1 = b'
  · exact .inl (C.frozen on S.hue (S.above on) hi.foll (fun a Y V => le_antisymm (S.core.flat.level D C.team n8 V) (S.core.level_ge V)) (D.look hl).2.2)
  obtain ⟨h1, h2, h3⟩ := perchFirmLook_foll O n8 ht S.core C.team (S.up D on) on hi hl
  rcases SevenLastCaseOne.half_own D (plc r α c t i).1 with o | o
  · exact .inl (h2 o)
  · by_cases st : tgt r α c (t + 1) i = plc r α c t i
    · exact .inl st
    · exact .inr ⟨o, h1, fun h => (h3 h).resolve_left st⟩

set_option maxHeartbeats 400000 in
/-- **One event of the state**, if enough epochs are left: the state again.  If `l'` comes to its base column with `j` on its row, then all followers are on their rows or true callers, and the start is over. -/
theorem PerchFirmLookTurn.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmLookTurn r α c b b' l l' j k g X φ t) (hE : r.EpochsBetween (perchFirmLookStepEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) :
    PerchFirmLookTurn r α c b b' l l' j k g X φ (t + 1) ∧ (r.Looks t l → (plc r α c t l').1 ≠ b' → tgt r α c (t + 1) l = plc r α c t l) := by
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
  have K' : NearCore r α c b b' l l' j k True X φ (t + 1) := (K.next O n8 ht).resolve_right fun ⟨Y, F⟩ => F.ends O hH hN (epochs_fewer hE (by unfold perchFirmLookStepEpochs tailEpochs; omega))
  obtain ⟨q1, q2⟩ := calm_quiet O n8 hH hN K' (epochs_fewer hE (by unfold perchFirmLookStepEpochs tailEpochs; omega))
  have hin : ∀ β p, Leads (plc r α c t) β p → ¬ Outside β (plc r α c t p).1 := fun β p hp h =>
    SevenHaltSix.not_outside (SevenRowGroups.ne_zero D.n5 D.even hp.1) (not_lt.1 fun h' => S.out D ⟨β, p, hp, h'⟩) h
  have base2 : (tgt r α c (t + 1) l).1 = b := SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 K'.held.2)
  obtain ⟨⟨w1, w2⟩, w3, w4⟩ := S.way
  obtain ⟨⟨k0, k1⟩, g0, g1⟩ := S.rest
  obtain ⟨j1, j2, j3⟩ := S.strip
  -- `l`
  have look : r.Looks t l → (rowOf w.1.col X j ≤ (tgt r α c (t + 1) l).2 ∧ (tgt r α c (t + 1) l).2 ≤ X) ∧ ((plc r α c t l').1 ≠ b' → tgt r α c (t + 1) l = plc r α c t l) := fun hl => by
    have hT := (D.look hl).2.2
    have stay : tgt r α c (t + 1) l = plc r α c t l → (rowOf w.1.col X j ≤ (tgt r α c (t + 1) l).2 ∧ (tgt r α c (t + 1) l).2 ≤ X) ∧ ((plc r α c t l').1 ≠ b' → tgt r α c (t + 1) l = plc r α c t l) := fun h =>
      ⟨by rw [h]; exact ⟨w1, w2⟩, fun _ => h⟩
    by_cases hS : Snd w.1.col (plc r α c t) l
    · by_cases on : (plc r α c t l').1 = b'
      · exact ⟨C.goes hHX hW hin on (fun _ _ hI hf h => C.only (S.above on) hI hf h) hT hS, fun h => absurd on h⟩
      · exact stay (C.stays hHX hW hin on hT hS)
    refine stay ?_
    obtain ⟨W, ⟨-, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead t) D.b0 hT (by rw [S.base.1, offs_base D.b0]; norm_num) hHX hW hS
    obtain ⟨f, hf, hc⟩ := S.late
    have wf := hm f hf
    have fg := (S.mates f hf fun h => hc.ne' (by rw [h])).1.2
    have r1 : rowOf w.1.col X f ≤ rowOf w.1.col X j - 1 := by
      have : (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_lt (mem_palette w.1.col f) hc
      unfold rowOf row; linarith
    unfold gap at fg
    rcases h with h | ⟨h, -⟩ | ⟨-, -, h⟩
    · linarith
    · exact Prod.ext (base2.trans S.base.1.symm) h
    · linarith
  refine ⟨?_, fun hl => (look hl).2⟩
  have lpart : ((plc r α c (t + 1) l).1 = b ∧ (tgt r α c (t + 1) l).1 = b) ∧ (rowOf w.1.col X j ≤ (plc r α c (t + 1) l).2 ∧ (plc r α c (t + 1) l).2 ≤ X) ∧ rowOf w.1.col X j ≤ (tgt r α c (t + 1) l).2 ∧ (tgt r α c (t + 1) l).2 ≤ X := by
    rcases D.one t l with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1, SevenOver.part_fst, SevenOver.part_snd, S.base.1, S.base.2]
      refine ⟨⟨by ring, rfl⟩, ⟨?_, ?_⟩, w3, w4⟩ <;>
        nlinarith [mul_nonneg c0 (sub_nonneg.2 w3), mul_nonneg c0 (sub_nonneg.2 w4), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 w1), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 w2)]
    · rw [e1]; exact ⟨⟨S.base.1, base2⟩, ⟨w1, w2⟩, (look hl).1⟩
  have inn : offs b' (plc r α c (t + 1) l').1 ≤ 0 := perchFirmLeft_inn D S.inn
  have out' : ¬ ∃ β P, Leads (plc r α c (t + 1)) β P ∧ 0 < offs β (plc r α c (t + 1) P).1 := by
    rintro ⟨β, P, hP, h⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [lpart.1.1, offs_base D.b0] at h; exact lt_irrefl _ h
    · exact absurd h (not_lt.2 inn)
  have tm' := in_team D out'
  -- the followers
  have same : plc r α c (t + 1) = plc r α c t → ∀ i, gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i := fun e1 i => by rw [e1]
  have still : ∀ i, Inner w.1.n (plc r α c t i).1 → Own b (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = 0 → gap w.1.col (tgt r α c t) X i = 0 → gap w.1.col (plc r α c (t + 1)) X i = 0 ∧ gap w.1.col (tgt r α c (t + 1)) X i = 0 := fun i ii oi h0 h1 => by
    rcases D.one t i with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · obtain ⟨h2, h3⟩ := perchFirm_step (X := X) e1 e2
      rw [h2, h3, h0, h1]; constructor <;> ring
    · have h := (S.foll O n8 ht ii hl).resolve_right fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol ii.foll) oi h.1)
      rw [same e1]
      unfold gap at h0 ⊢
      rw [h]; exact ⟨h0, h0⟩
  have rest := And.intro (still k ik K.ok k0 k1) (still g S.hg.1 S.hg.2 g0 g1)
  have strip : 0 ≤ gap w.1.col (tgt r α c (t + 1)) X j ∧ gap w.1.col (tgt r α c (t + 1)) X j ≤ gap w.1.col (plc r α c (t + 1)) X j ∧ gap w.1.col (plc r α c (t + 1)) X j ≤ 1 / 4 := by
    rcases D.one t j with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · obtain ⟨h1, h2⟩ := perchFirm_step (X := X) e1 e2
      rw [h1, h2]
      exact ⟨j1, by nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 j2)], by nlinarith [mul_nonneg c0 (sub_nonneg.2 j2)]⟩
    · rw [same e1]
      have p0 := j1.trans j2
      rcases S.foll O n8 ht ij hl with h | ⟨-, h1, h2⟩
      · have : gap w.1.col (tgt r α c (t + 1)) X j = gap w.1.col (plc r α c t) X j := by unfold gap; rw [h]
        rw [this]; exact ⟨p0, le_rfl, j3⟩
      · have h2 := h2 rfl
        exact ⟨by unfold gap; linarith, by unfold gap; linarith, j3⟩
  have mates : ∀ f, Inner w.1.n (plc r α c (t + 1) f).1 → f ≠ j → (Fit w.1.col (plc r α c (t + 1)) f (gap w.1.col (plc r α c (t + 1)) X f) ∧ gap w.1.col (plc r α c (t + 1)) X f ≤ 0) ∧
      Fit w.1.col (plc r α c (t + 1)) f (gap w.1.col (tgt r α c (t + 1)) X f) ∧ gap w.1.col (tgt r α c (t + 1)) X f ≤ 0 := fun f hf' fj => by
    have hf := D.inner t hf'
    obtain ⟨⟨F1, n1⟩, F2, n2⟩ := S.mates f hf fj
    rcases D.one t f with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · obtain ⟨h1, h2⟩ := perchFirm_step (X := X) e1 e2
      rw [h1, h2]
      exact ⟨⟨(F1.mix F2 c0 c1).same tm tm', by nlinarith [mul_nonneg c0 (neg_nonneg.2 n2), mul_nonneg (sub_nonneg.2 c1) (neg_nonneg.2 n1)]⟩, F2.same tm tm', n2⟩
    have e3 := same e1 f
    rw [e3]
    refine ⟨⟨F1.same tm tm', n1⟩, ?_⟩
    rcases S.foll O n8 ht hf hl with h | ⟨o, h1, -⟩
    · have : gap w.1.col (tgt r α c (t + 1)) X f = gap w.1.col (plc r α c t) X f := by unfold gap; rw [h]
      rw [this]; exact ⟨F1.same tm tm', n1⟩
    have n3 : gap w.1.col (tgt r α c (t + 1)) X f ≤ 0 := by unfold gap at n1 ⊢; linarith
    refine ⟨?_, n3⟩
    have a1 := strip.1
    have a2 := strip.1.trans strip.2.1
    obtain ⟨r1, r2⟩ := rest.1
    unfold gap at a1 a2 r1 r2 n1 n3
    obtain ⟨l1, l2⟩ := perchFirmLook_low O n8 hH hN hJ K' tm' (firm_at D ij S.firm.1 (t + 1)) (firm_at D ik S.firm.2 (t + 1)) ⟨sub_eq_zero.1 r1, sub_eq_zero.1 r2⟩ ⟨by linarith, by linarith⟩ hf' (by rw [D.column (t + 1) hf]; exact o)
      (by rw [e1]; linarith) (epochs_fewer hE (by unfold perchFirmLookStepEpochs tailEpochs; omega))
    unfold gap
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun hv => ?_⟩
    have lt : (tgt r α c (t + 1) f).2 - rowOf w.1.col X f < 0 := lt_of_le_of_ne n3 hv
    exact ⟨b', l', D.lead' _, l2.resolve_right fun h => by linarith, .inl ⟨lt, by rw [D.column (t + 1) hf]; exact o⟩⟩
  -- `l'`
  have tall : (X - 1 / 3 ≤ (plc r α c (t + 1) l').2 ∧ (plc r α c (t + 1) l').2 ≤ X) ∧ X - 1 / 3 ≤ (tgt r α c (t + 1) l').2 ∧ (tgt r α c (t + 1) l').2 ≤ X := by
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := S.tall
    rcases D.one t l' with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e2, e1, SevenOver.part_snd]
      refine ⟨⟨?_, ?_⟩, u3, u4⟩ <;>
        nlinarith [mul_nonneg c0 (sub_nonneg.2 u3), mul_nonneg c0 (sub_nonneg.2 u4), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 u1), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 u2)]
    rw [e1]
    refine ⟨⟨u1, u2⟩, ?_⟩
    by_cases on : (plc r α c t l').1 = b'
    · have hS := C.blind on S.hue (S.above on)
      refine ⟨?_, (D.bad_mono hl ⟨hHX, hS⟩).2.trans u2⟩
      obtain ⟨W, ⟨-, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (lt_of_le_of_lt S.inn.1 (by norm_num)) hHX hW hS
      have wk := hm k ik
      have rk' := calm_row w.1.col X k
      unfold gap at k0
      rcases h with h | ⟨h, -⟩ | ⟨-, -, h⟩
      · linarith
      · rw [h]; exact u1
      · linarith
    · have lt : offs b' (plc r α c t l').1 < 0 := lt_of_le_of_ne S.inn.1 fun h => on (SevenReturns.offs_inj D.b0' (by rw [h, offs_base D.b0']))
      have h1 := (K'.lead'.resolve_right fun h => absurd h.1 (not_le.2 (by rw [e1]; exact lt))).1.high
      have h2 := K'.high
      refine ⟨by linarith [h1.2], ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · have h := perchFirmLook_top tm (SevenLastHeld.order_look tm (C.sound hS on).1 hT rfl) (D.lead' t)
        rwa [Function.update_self] at h
      · exact (D.bad_mono hl ⟨hHX, hS⟩).2.trans u2
  have above : (plc r α c (t + 1) l').1 = b' → 0 < gap w.1.col (plc r α c (t + 1)) X j := fun on => by
    by_contra no
    have p0 : gap w.1.col (plc r α c (t + 1)) X j = 0 := le_antisymm (not_lt.1 no) (strip.1.trans strip.2.1)
    have t0 : gap w.1.col (tgt r α c (t + 1)) X j = 0 := le_antisymm (strip.2.1.trans p0.le) strip.1
    have held : SevenLastHomeInPerchThree.Held r α c b' l' (t + 1) := by
      obtain ⟨-, -, h⟩ := K'.tied.resolve_right fun h => h.1 trivial
      refine h.resolve_right fun h => ?_
      have := (h.2 on).1
      unfold gap at p0; linarith
    have on2 : (tgt r α c (t + 1) l').1 = b' := SevenReturns.offs_inj D.b0' (by rw [offs_base D.b0']; exact le_antisymm q2 held.2)
    obtain ⟨u, hu, h⟩ := SevenHaltSix.over_of_fit (Ξ := X) (R := 0) (J := J) D (by omega) O.frame hH hN (by linarith [hH.1])
      (fun p hp => by
        rcases hp with rfl | rfl
        · obtain ⟨f, hf, hc⟩ := S.mate
          exact ⟨f, D.inner 0 hf, hc⟩
        · obtain ⟨f, hf, hc⟩ := S.call
          exact ⟨f, D.inner 0 hf, hc⟩)
      (fun β p hp => by
        rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨lpart.1.1, lpart.1.2, by linarith [lpart.2.2.2]⟩
        · exact ⟨on, on2, by linarith [tall.2.2]⟩)
      (fun f hf => by
        by_cases fj : f = j
        · subst fj
          show Fit w.1.col _ f (gap w.1.col _ X f) ∧ Fit w.1.col _ f (gap w.1.col (tgt r α c (t + 1)) X f)
          rw [p0, t0]; exact ⟨.zero, .zero⟩
        · exact ⟨(mates f hf fj).1.1, (mates f hf fj).2.1⟩) (epochs_fewer hE (by unfold perchFirmLookStepEpochs; omega))
    exact O.opn u hu h
  obtain ⟨f₁, hf₁, hc₁⟩ := S.mate
  obtain ⟨f₂, hf₂, hc₂⟩ := S.call
  obtain ⟨f₃, hf₃, hc₃⟩ := S.late
  exact ⟨K', lpart.1, lpart.2, S.hue, ⟨firm_at D ij S.firm.1 _, firm_at D ik S.firm.2 _⟩, fun f hf o => S.own f (D.inner t hf) (by rw [← D.column (t + 1) (D.inner t hf)]; exact o), ⟨D.inner _ S.hg.1, by rw [D.column (t + 1) S.hg.1]; exact S.hg.2⟩, S.gk,
    rest, strip, mates, ⟨f₁, D.inner _ hf₁, hc₁⟩, ⟨f₂, D.inner _ hf₂, hc₂⟩, ⟨f₃, D.inner _ hf₃, hc₃⟩, ⟨inn, q2⟩, tall, above⟩

/-- **`l'` is off its base column, or it rests on it, up to its height, with its target there too**: kept, and true after a look of `l'` on its base column. -/
theorem PerchFirmLookTurn.side_next (D : Duo r α c e b b' l l') (S : PerchFirmLookTurn r α c b b' l l' j k g X φ t) (S' : PerchFirmLookTurn r α c b b' l l' j k g X φ (t + 1))
    (h : r.Looks t l' ∨ (plc r α c t l').1 ≠ b' ∨ (tgt r α c t l').1 = b') : (plc r α c (t + 1) l').1 ≠ b' ∨ (tgt r α c (t + 1) l').1 = b' := by
  refine or_iff_not_imp_left.2 fun on' => ?_
  have on' := not_not.1 on'
  have key : 0 ≤ offs b' (tgt r α c (t + 1) l').1 → (tgt r α c (t + 1) l').1 = b' := fun h => SevenReturns.offs_inj D.b0' (by rw [offs_base D.b0']; exact le_antisymm S'.inn.2 h)
  by_cases on : (plc r α c t l').1 = b'
  swap
  · exact key (near_comes_back D S.inn.1 on on').2
  by_cases hl : r.Looks t l'
  · have h1 := (D.bad_mono hl ⟨S.core.no_home, (S.set D).blind on S.hue (S.above on)⟩).1
    rw [on, offs_base D.b0'] at h1
    exact key ((le_min (by norm_num) le_rfl).trans h1)
  · obtain ⟨γ, -, -, -, e2⟩ := (D.one t l').resolve_right fun h => hl h.1
    rw [e2]
    exact (h.resolve_left hl).resolve_left fun h => h on

/-- Once `l'` rests on its base column it stays there. -/
theorem PerchFirmLookTurn.home_next (D : Duo r α c e b b' l l') (S : PerchFirmLookTurn r α c b b' l l' j k g X φ t) (S' : PerchFirmLookTurn r α c b b' l l' j k g X φ (t + 1))
    (h : (plc r α c t l').1 = b' ∧ (tgt r α c t l').1 = b') : (plc r α c (t + 1) l').1 = b' ∧ (tgt r α c (t + 1) l').1 = b' := by
  have h1 : (plc r α c (t + 1) l').1 = b' := by
    rcases D.one t l' with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_fst, h.1, h.2]; ring
    · rw [e1]; exact h.1
  exact ⟨h1, (S.side_next D S' (.inr (.inr h.2))).resolve_left fun h' => h' h1⟩

end other

/-! ## 4. The run, `l` of the colour of `j` -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenHaltSix (Fit haltEpochs)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInPerch (Early InPerchMany)
open SevenLastHomeInMarks (deep)
open SevenLastHomeInStalled (perch_places)
open SevenLastHomeInPerchClose (snug_rest)
open SevenLastHomeInNearCalm (calm_row calm_quiet calm_lead calm_col calm_over tailEpochs blindEpochs calmEpochs)
open SevenLastHomeInPerchClear (PerchFirm)
open SevenLastHomeInPerchFirm (perchFirm_core perchFirm_late perchFirm_step)
open SevenLastHomeInPerchFirmLeft (perchFirmLeft_call perchFirmLeft_other)
open SevenLastHomeInPerchFirmHigh (perchFirmHigh_near)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n} {s t T N J : ℕ}

/-- **What a robot has done at its first look with `l'` off its base column**: no follower aims higher than its place, and `l` and the followers of its half rest. -/
def PerchFirmLookCalm (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l i : Fin w.1.n) (t : ℕ) : Prop :=
  (Inner w.1.n (plc r α c t i).1 → (tgt r α c t i).2 ≤ (plc r α c t i).2 ∧ (Own b (plc r α c t i).1 → tgt r α c t i = plc r α c t i)) ∧ (i = l → tgt r α c t i = plc r α c t i)

/-- It holds after a look, and it is kept. -/
theorem PerchFirmLookRun.calm_next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmLookRun r α c b b' l l' j k g X φ t) (hE : r.EpochsBetween (perchFirmLookStepEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T)
    (off' : (plc r α c t l').1 ≠ b') (h : r.Looks t i ∨ PerchFirmLookCalm r α c b l i t) : PerchFirmLookCalm r α c b l i (t + 1) := by
  have D := O.duo
  have ht : t ≤ T := by have := epochs_le hE; omega
  rcases D.one t i with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · by_cases hl : r.Looks t i
    · obtain ⟨-, e1, -⟩ := D.look hl
      refine ⟨fun hi => ?_, fun hi => ?_⟩
      · obtain ⟨h1, h2, -⟩ := S.foll O n8 ht off' (D.inner t hi) hl
        rw [e1]; exact ⟨h1, h2⟩
      · subst hi; rw [e1]; exact (S.lead_look O n8 hH hN hJ hl hE).2.2 off'
    obtain ⟨h1, h2⟩ := h.resolve_left hl
    have rest : tgt r α c t i = plc r α c t i → tgt r α c (t + 1) i = plc r α c (t + 1) i := fun h => by rw [e2, e1, h]; unfold partWay; ext <;> simp
    refine ⟨fun hi => ?_, fun hi => rest (h2 hi)⟩
    have hi' := D.inner t hi
    obtain ⟨h3, h4⟩ := h1 hi'
    refine ⟨?_, fun o => rest (h4 (by rw [← D.column (t + 1) hi']; exact o))⟩
    rw [e2, e1, SevenOver.part_snd]; nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 h3)]
  · refine ⟨fun hi => ?_, fun hi => ?_⟩
    · obtain ⟨h1, h2, -⟩ := S.foll O n8 ht off' (D.inner t hi) hl
      rw [e1]; exact ⟨h1, h2⟩
    · subst hi; rw [e1]; exact (S.lead_look O n8 hH hN hJ hl hE).2.2 off'

/-- The epochs from the state `PerchFirmLookRun` to the end of the start. -/
def perchFirmLookEpochs (J N S : ℕ) : ℕ := (1 + (1 + (blindEpochs J N + (1 + blindEpochs J N)))) + perchFirmLookStepEpochs J N S

/-- **The state `PerchFirmLookRun` does not last.**  Within an epoch `l'` is strictly inside, and stays there.  An epoch later `l` rests, and no follower rises.  A companion of `j`, or a follower of the other half, that is off its row then stays off it, and `l'` is blind for ever; so all of them rest on their rows.
Then a good look of `l'` shows a state in order, with the targets; without one `l'` is blind for ever. -/
theorem PerchFirmLookRun.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmLookRun r α c b b' l l' j k g X φ t) (hE : r.EpochsBetween (perchFirmLookEpochs J N (SevenStartEnds.size δ w.1)) t T) : False := by
  have D := O.duo
  obtain ⟨T₀, A, B⟩ := epochs_add _ hE
  obtain ⟨u₁, A₁, A⟩ := epochs_add _ A
  obtain ⟨u₂, A₂, A⟩ := epochs_add _ A
  obtain ⟨u₃, A₃, A⟩ := epochs_add _ A
  obtain ⟨u₄, A₄, A₅⟩ := epochs_add _ A
  have l1 := epochs_le A₁
  have l2 := epochs_le A₂
  have l3 := epochs_le A₃
  have l4 := epochs_le A₄
  have l5 := epochs_le A₅
  have tT := epochs_le B
  have tail : ∀ {τ}, τ < T₀ → r.EpochsBetween (perchFirmLookStepEpochs J N (SevenStartEnds.size δ w.1)) (τ + 1) T := fun h => epochs_earlier (by omega) B
  have R : ∀ τ, t ≤ τ → τ ≤ T₀ → PerchFirmLookRun r α c b b' l l' j k g X φ τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun hT => (ih (by omega)).next O n8 hH hN hJ (tail (by omega))
  obtain ⟨⟨ij, ik, hjk, -⟩, -, -⟩ := S.core.pair
  have inn : ∀ {f} τ, Inner w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c τ f).1 := fun τ h => D.inner τ h
  -- `l'` is off its base column from `u₁` on
  have off : ∀ τ, u₁ ≤ τ → τ ≤ T₀ → (plc r α c τ l').1 ≠ b' := by
    obtain ⟨u, E, hu⟩ := A₁
    have hu : u ≤ u₁ := hu
    obtain ⟨v, v1, v2, hl, -⟩ := SevenLooseCut.next_look D E l'
    have start : (plc r α c v l').1 ≠ b' := fun h => by
      have h1 := (R v v1 (by omega)).side
      rw [(D.look hl).1, or_self, h, offs_base D.b0'] at h1
      exact lt_irrefl _ h1
    have go : ∀ τ, v ≤ τ → τ ≤ T₀ → (plc r α c τ l').1 ≠ b' := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => start
      | succ τ hτ ih => exact fun hT => (R τ (by omega) (by omega)).off_next D (R (τ + 1) (by omega) hT) (ih (by omega))
    exact fun τ h1 h2 => go τ (by omega) h2
  -- from `u₂` on all are calm
  have calm : ∀ i τ, u₂ ≤ τ → τ ≤ T₀ → PerchFirmLookCalm r α c b l i τ := fun i => by
    obtain ⟨u, E, hu⟩ := A₂
    have hu : u ≤ u₂ := hu
    obtain ⟨v, v1, v2, hl, -⟩ := SevenLooseCut.next_look D E i
    have go : ∀ τ, v + 1 ≤ τ → τ ≤ T₀ → PerchFirmLookCalm r α c b l i τ := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun hT => (R v (by omega) (by omega)).calm_next O n8 hH hN hJ (tail (by omega)) (off v v1 (by omega)) (.inl hl)
      | succ τ hτ ih => exact fun hT => (R τ (by omega) (by omega)).calm_next O n8 hH hN hJ (tail (by omega)) (off τ (by omega) (by omega)) (.inr (ih (by omega)))
    exact fun τ h1 h2 => go τ (by omega) h2
  have mid : ∀ {T'}, T' ≤ T₀ → Opn r α c e b b' l l' T' := fun h => ⟨O.duo, O.frame, fun v hv => O.opn v (by omega)⟩
  -- a companion of `j` is not above its row
  have neg : ∀ {f} τ, u₂ ≤ τ → τ ≤ T₀ → Inner w.1.n (plc r α c t f).1 → f ≠ j → Own b' (plc r α c τ f).1 → gap w.1.col (plc r α c τ) X f ≤ 0 := fun {f} τ h1 h2 hf fj o => by
    have Q := R τ (by omega) h2
    have C := Q.at_ D
    by_contra h
    rcases C.side (inn τ hf).foll (Q.fit f (inn τ hf)).1 (fun h' => h h'.le) with ⟨h', -⟩ | ⟨-, -, ⟨-, h'⟩ | ⟨o', -⟩⟩
    exacts [fj h', h h'.le, D.ne (own_unique (D.lead τ).1 (D.lead' τ).1 (C.team.onCol (inn τ hf).foll) o' o)]
  -- who is off its row stays off it
  have stuck : ∀ {f}, Inner w.1.n (plc r α c t f).1 → f ≠ j → ∀ τ, u₂ ≤ τ → gap w.1.col (plc r α c τ) X f ≠ 0 → ∀ σ, τ ≤ σ → σ ≤ T₀ → gap w.1.col (plc r α c σ) X f ≠ 0 := fun {f} hf fj τ hτ h0 σ hσ => by
    induction σ, hσ using Nat.le_induction with
    | base => exact fun _ => h0
    | succ σ hσ ih =>
      intro hT
      have h := ih (by omega)
      rcases D.one σ f with ⟨γ, c0, c1, e1, e2⟩ | ⟨-, -, e1, -⟩
      swap
      · unfold gap at h ⊢; rw [e1]; exact h
      obtain ⟨a1, a2⟩ := (calm f σ (by omega) (by omega)).1 (inn σ hf)
      rcases SevenLastCaseOne.half_own D (plc r α c σ f).1 with o | o
      · have : plc r α c (σ + 1) f = plc r α c σ f := by rw [e1, a2 o]; unfold partWay; ext <;> simp
        unfold gap at h ⊢; rw [this]; exact h
      · have h1 := lt_of_le_of_ne (neg σ (by omega) (by omega) hf fj o) h
        have h2 : gap w.1.col (tgt r α c σ) X f ≤ gap w.1.col (plc r α c σ) X f := by unfold gap; linarith
        rw [(perchFirm_step (X := X) e1 e2).1]
        exact (by nlinarith [mul_nonneg c0 (sub_nonneg.2 h2)] : _ < (0 : ℝ)).ne
  have krest : ∀ τ, t ≤ τ → τ ≤ T₀ → (plc r α c τ k).2 = rowOf w.1.col X k ∧ (tgt r α c τ k).2 = rowOf w.1.col X k := fun τ h1 h2 => by
    have Q := R τ h1 h2
    have C := Q.at_ D
    obtain ⟨F1, F2⟩ := Q.fit k (inn τ ik)
    exact ⟨sub_eq_zero.1 (F1.free (C.idle C.hk C.nk)), sub_eq_zero.1 (F2.free (C.idle C.hk C.nk))⟩
  -- so nobody but `j` is off its row up to `u₄`
  have rows : ∀ {f}, Inner w.1.n (plc r α c t f).1 → f ≠ j → ∀ τ, u₂ ≤ τ → τ ≤ u₄ → gap w.1.col (plc r α c τ) X f = 0 := fun {f} hf fj τ h1 h2 => by_contra fun h0 => by
    refine SevenLastHomeAlone.blind_over (g := k) (y := rowOf w.1.col X k) (v := u₄) (mid le_rfl) hH hN hJ (D.inner 0 ik) (fun σ h3 h4 => (R σ (by omega) h4).core.no_home) (fun σ h3 h4 _ hS => ?_) (fun σ h3 h4 => krest σ (by omega) h4) A₅
    exact stuck hf fj τ h1 h0 σ (by omega) h4 ((((R σ (by omega) h4).at_ D).set.sound hS (off σ (by omega) h4)).2 f (inn σ hf).foll fj)
  -- nor has a target off it up to `u₃`
  have aims : ∀ {f}, Inner w.1.n (plc r α c t f).1 → f ≠ j → ∀ τ, u₂ ≤ τ → τ ≤ u₃ → tgt r α c τ f = plc r α c τ f := fun {f} hf fj τ h1 h2 => by
    obtain ⟨u, E, hu⟩ := epochs_earlier (a := 1) h2 A₄
    have hu : u ≤ u₄ := hu
    obtain ⟨v, v1, v2, -, ev, -⟩ := SevenLooseCut.next_look D E f
    have h3 := rows hf fj v (by omega) (by omega)
    have h4 := rows hf fj τ h1 (by omega)
    unfold gap at h3 h4
    rw [ev] at h3
    exact Prod.ext (calm_col D (inn τ hf)) (by linarith)
  -- a good look of `l'` shows a state in order
  refine SevenLastHomeAlone.blind_over (g := k) (y := rowOf w.1.col X k) (v := u₂) (mid (T' := u₃) (by omega)) hH hN hJ (D.inner 0 ik) (fun σ h3 h4 => (R σ (by omega) (by omega)).core.no_home) (fun σ h3 h4 hl hS => ?_) (fun σ h3 h4 => krest σ (by omega) (by omega)) A₃
  have Q := R σ (by omega) (by omega)
  have C := Q.at_ D
  have tm := C.team
  have off' := off σ (by omega) (by omega)
  refine O.opn σ (by omega) (calm_over D ⟨tm, C.set.pending (C.set.sound hS off').1 off' (fun i hi => ?_) ⟨calm_col D (inn σ ij), ?_, ((calm j σ h3 (by omega)).1 (inn σ ij)).1⟩⟩)
  · rcases tm.foll_or i with h | ⟨β, h⟩
    · exact aims (D.inner t (inner_of tm h)) hi σ h3 h4
    · rcases D.third h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [(calm i σ h3 (by omega)).2 rfl, (D.look hl).1]
  · by_contra h
    have h1 : gap w.1.col (tgt r α c σ) X j < 0 := by unfold gap; linarith [not_le.1 h]
    rcases C.side C.hj.1 (Q.fit j (inn σ ij)).2 h1.ne with ⟨-, h2⟩ | ⟨h2, -⟩
    exacts [lt_asymm h1 h2, h2 rfl]

/-- **`Perch` with `PerchFirm` and `Early`, `l` of the colour of `j`, its target not under the row of `j`: impossible in a run that is not over up to `T`**, wherever `l` is and whatever the colour of `l'` is. -/
theorem perchFirmLook_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (perchFirmLookEpochs J N (SevenStartEnds.size δ w.1)) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (P : PerchFirm r α c b b' j X t) (E : Early r α c b b' t) (hue : w.1.col l = w.1.col j)
    (aim₂ : rowOf w.1.col X j ≤ (tgt r α c t l).2) : False := by
  have D := O.duo
  have hE1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold perchFirmLookEpochs blindEpochs perchFirmLookStepEpochs tailEpochs SevenLooseReturn.outEpochs; omega)
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨sink, low, -, -⟩ := perch_places O n8 hH hN K st first hE1 h
  have Z := P.1.2.2
  obtain ⟨fj, oj⟩ := mem_half.1 h.mem
  have half : ∀ g ∈ halfOf (plc r α c t) b, (plc r α c t g).2 = rowOf w.1.col X g ∧ (tgt r α c t g).2 = rowOf w.1.col X g := fun g hg => snug_rest O n8 hH hN K st first hE1 home home' h Z hue hg
  obtain ⟨k, hk, kl⟩ := perchFirmLeft_other D tm h E hue
  have call := perchFirmLeft_call D tm fj hue
  have late : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col j < w.1.col f := by
    by_cases last : rk (palette w.1.col) (w.1.col l') < (palette w.1.col).card
    · obtain ⟨f, hf, -, h1⟩ := perchFirm_late D tm h E hue last
      exact ⟨f, inner_of tm (mem_half.1 hf).1, h1⟩
    · obtain ⟨f, hf, hc⟩ := call
      refine ⟨f, hf, not_le.1 fun h1 => ?_⟩
      have h2 := E.half' j h.mem
      rw [← hc] at last
      rcases h1.lt_or_eq with h1 | h1
      · exact last ((rk_lt (mem_palette w.1.col j) h1).trans h2)
      · exact last (by rw [h1]; exact h2)
  -- another follower of the half of `l` that does not call `l'`
  obtain ⟨g, gk, hg, ng⟩ : ∃ g, g ≠ k ∧ g ∈ halfOf (plc r α c t) b ∧ ¬ Caller w.1.col (plc r α c t) b' l' g := by
    have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
    have h2 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b) (a := k)
    obtain ⟨g, m1, g', m2, ne⟩ := Finset.one_lt_card.1 (show 1 < ((halfOf (plc r α c t) b).erase k).card by omega)
    obtain ⟨a1, a2⟩ := Finset.mem_erase.1 m1
    obtain ⟨a3, a4⟩ := Finset.mem_erase.1 m2
    by_cases h' : Caller w.1.col (plc r α c t) b' l' g
    · refine ⟨g', a3, a4, fun h'' => ne ?_⟩
      exact SevenLastManyLeader.closest_one tm D.even (D.lead' t).1 h'.1 h''.1 (h'.2.2 g' h''.1 h''.2.1) (h''.2.2 g h'.1 h'.2.1)
    · exact ⟨g, a1, a2, h'⟩
  have K₀ := perchFirm_core O n8 hH hN K st first hE1 home home' inw h hue hk kl (half k hk).2.ge
  obtain ⟨q1, -⟩ := calm_quiet O n8 hH hN K₀ (epochs_fewer hE (by unfold perchFirmLookEpochs blindEpochs perchFirmLookStepEpochs tailEpochs; omega))
  have aim : (tgt r α c t l).1 = b := SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 h.aim)
  have down := calm_lead O.symm n8 hH.symm hN (SevenLastHomeInside.rooted_symm K) st first hE1 home aim
  have top := ((SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE1 (by unfold SevenLooseReturn.outEpochs; omega))).2 home' inw).1
  rw [h.level] at top
  obtain ⟨j1, j2, j3⟩ := h.up
  have rj := calm_row w.1.col X j
  have way : rowOf w.1.col X j ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ X := by
    rcases h.lead with h4 | h4 | ⟨-, h4, h5⟩
    exacts [⟨by linarith, h4.le⟩, ⟨h4.ge, by linarith⟩, ⟨h4, h5⟩]
  -- `j` is the caller of `l`: the followers of its half are closer to `b'`, those of the other half have other colours
  have near : Caller w.1.col (plc r α c t) b l j := ⟨fj, hue.symm, fun f hf hc => by
    by_cases fj' : f = j
    · rw [fj']
    rcases SevenLastCaseOne.half_own D (plc r α c t f).1 with o | o
    · exact absurd (hc.trans hue) (h.rows f (mem_half.2 ⟨hf, o⟩)).2
    · exact perchFirmHigh_near tm D.even (D.lead t).1 (D.lead' t).1 D.ne hf fj (h.last f (mem_half.2 ⟨hf, o⟩) fj').le⟩
  have jb : ¬ Own b (plc r α c t j).1 := fun o => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol fj) o oj)
  have fit : ∀ f, Inner w.1.n (plc r α c t f).1 → Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) X f) ∧ Fit w.1.col (plc r α c t) f (gap w.1.col (tgt r α c t) X f) := fun f hf => by
    rcases SevenLastCaseOne.half_own D (plc r α c t f).1 with o | o
    · obtain ⟨a1, a2⟩ := half f (mem_half.2 ⟨hf.foll, o⟩)
      have b1 : gap w.1.col (plc r α c t) X f = 0 := sub_eq_zero.2 a1
      have b2 : gap w.1.col (tgt r α c t) X f = 0 := sub_eq_zero.2 a2
      rw [b1, b2]; exact ⟨.zero, .zero⟩
    by_cases gj : f = j
    · subst gj
      have key : ∀ {v : ℝ}, 0 < v → v ≤ 1 / 4 → Fit w.1.col (plc r α c t) f v := fun h1 h2 => ⟨abs_le.2 ⟨by linarith, h2⟩, fun _ => ⟨b, l, D.lead t, near, .inr ⟨h1, jb⟩⟩⟩
      exact ⟨key (j1.trans_le j2) j3, key j1 (j2.trans j3)⟩
    have a1 := sink f hf
    have a2 := low f hf gj
    obtain ⟨a3, a4⟩ := Z.1 f hf
    have cl : (tgt r α c t f).2 < rowOf w.1.col X f → Caller w.1.col (plc r α c t) b' l' f := fun lt => by_contra fun no => by
      by_cases cg : w.1.col l' = w.1.col f
      · obtain ⟨k', fk', c', lt'⟩ : ∃ k', Foll w.1.n (plc r α c t k').1 ∧ w.1.col k' = w.1.col l' ∧ |(plc r α c t k').1 - b'| < |(plc r α c t f).1 - b'| := by
          by_contra h
          push Not at h
          exact no ⟨hf.foll, cg.symm, h⟩
        exact absurd (a4 k' ⟨inner_of tm fk', c'.trans cg, fun β hβ o' => by
          obtain rfl := own_unique (D.lead' t).1 hβ (tm.onCol hf.foll) o o'
          exact lt'⟩) (not_le.2 lt)
      · exact absurd (Z.2 f b' l' hf ⟨D.lead' t, o, cg⟩) (not_le.2 lt)
    have key : ∀ {v : ℝ}, v ≤ 0 → (tgt r α c t f).2 - rowOf w.1.col X f ≤ v → Fit w.1.col (plc r α c t) f v := fun {v} h1 h2 => ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun hv => by
      have h3 := lt_of_le_of_ne h1 hv
      exact ⟨b', l', D.lead' t, cl (by linarith), .inl ⟨h3, o⟩⟩⟩
    exact ⟨key (by unfold gap; linarith) (by unfold gap; linarith), key (by unfold gap; linarith) le_rfl⟩
  have S : PerchFirmLookRun r α c b b' l l' j k g X (X - deep (plc r α c t) w.1.col b' j) t :=
    ⟨K₀, ⟨home, aim⟩, ⟨way, aim₂, by rcases down with h1 | ⟨h1, -⟩ <;> linarith [way.2]⟩, hue, P.2, near, fun f _ o => (h.rows f (mem_half.2 ⟨Inner.foll ‹_›, o⟩)).2, ⟨inner_of tm (mem_half.1 hg).1, (mem_half.1 hg).2⟩, gk, kl, ng, fit, late, call,
      ⟨by rw [home', offs_base D.b0'], inw.le⟩, ⟨h.level.le, top.le⟩, .inr inw⟩
  exact S.ends O n8 hH hN hJ hE

end time

/-! ## 5. `l` of another colour than `j`, at `X` -/

section turn

open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenHaltSix (Fit haltEpochs)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInPerch (Early InPerchMany)
open SevenLastHomeInMarks (deep)
open SevenLastHomeInStalled (perch_places)
open SevenLastHomeInNearCalm (calm_row calm_seen calm_col calm_over tailEpochs blindEpochs calmEpochs)
open SevenLastHomeInPerchClear (PerchFirm)
open SevenLastHomeInPerchFirm (perchFirm_step)
open SevenLastHomeInPerchFirmHighTop (PerchFirmHighTopRest InPerchFirmHighTopRest HomePerchFirmHighTopRest perchFirmHighTop_core perchFirmHighTop_called perchFirmHighTop_hues over_or_homePerchFirmHighTopRest)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n} {s t T N J : ℕ}

/-- `PerchFirmLookCalm` holds after a look with `l'` off its base column, and it is kept. -/
theorem PerchFirmLookTurn.calm_next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmLookTurn r α c b b' l l' j k g X φ t) (hE : r.EpochsBetween (perchFirmLookStepEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T)
    (off' : (plc r α c t l').1 ≠ b') (h : r.Looks t i ∨ PerchFirmLookCalm r α c b l i t) : PerchFirmLookCalm r α c b l i (t + 1) := by
  have D := O.duo
  have ht : t ≤ T := by have := epochs_le hE; omega
  have tm := (S.set D).team
  have look : r.Looks t i → Inner w.1.n (plc r α c t i).1 → (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ (Own b (plc r α c t i).1 → tgt r α c (t + 1) i = plc r α c t i) := fun hl hi => by
    rcases S.foll O n8 ht hi hl with h | ⟨o, h, -⟩
    · exact ⟨by rw [h], fun _ => h⟩
    · exact ⟨h, fun o' => absurd (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hi.foll) o' o) D.ne⟩
  rcases D.one t i with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · by_cases hl : r.Looks t i
    · obtain ⟨-, e1, -⟩ := D.look hl
      refine ⟨fun hi => ?_, fun hi => ?_⟩
      · rw [e1]; exact look hl (D.inner t hi)
      · subst hi; rw [e1]; exact (S.next O n8 hH hN hJ hE).2 hl off'
    obtain ⟨h1, h2⟩ := h.resolve_left hl
    have rest : tgt r α c t i = plc r α c t i → tgt r α c (t + 1) i = plc r α c (t + 1) i := fun h => by rw [e2, e1, h]; unfold partWay; ext <;> simp
    refine ⟨fun hi => ?_, fun hi => rest (h2 hi)⟩
    have hi' := D.inner t hi
    obtain ⟨h3, h4⟩ := h1 hi'
    refine ⟨?_, fun o => rest (h4 (by rw [← D.column (t + 1) hi']; exact o))⟩
    rw [e2, e1, SevenOver.part_snd]; nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 h3)]
  · refine ⟨fun hi => ?_, fun hi => ?_⟩
    · rw [e1]; exact look hl (D.inner t hi)
    · subst hi; rw [e1]; exact (S.next O n8 hH hN hJ hE).2 hl off'

/-- The epochs from the state `PerchFirmLookTurn` to the end of the start. -/
def perchFirmLookTurnEpochs (J N S : ℕ) : ℕ := (1 + (1 + (blindEpochs J N + (1 + (blindEpochs J N + blindEpochs J N))))) + perchFirmLookStepEpochs J N S

/-- **The state `PerchFirmLookTurn` does not last.**  Within an epoch `l'` has looked.  If it is on its base column after that, its target is there too, it stays there, and it is blind for ever.  So it is off its base column, and the end is that of `PerchFirmLookRun.ends`. -/
theorem PerchFirmLookTurn.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmLookTurn r α c b b' l l' j k g X φ t) (hE : r.EpochsBetween (perchFirmLookTurnEpochs J N (SevenStartEnds.size δ w.1)) t T) : False := by
  have D := O.duo
  obtain ⟨T₀, A, B⟩ := epochs_add _ hE
  obtain ⟨u₁, A₁, A⟩ := epochs_add _ A
  obtain ⟨u₂, A₂, A⟩ := epochs_add _ A
  obtain ⟨u₃, A₃, A⟩ := epochs_add _ A
  obtain ⟨u₄, A₄, A⟩ := epochs_add _ A
  obtain ⟨u₅, A₅, A₆⟩ := epochs_add _ A
  have l1 := epochs_le A₁
  have l2 := epochs_le A₂
  have l3 := epochs_le A₃
  have l4 := epochs_le A₄
  have l5 := epochs_le A₅
  have l6 := epochs_le A₆
  have tT := epochs_le B
  have tail : ∀ {τ}, τ < T₀ → r.EpochsBetween (perchFirmLookStepEpochs J N (SevenStartEnds.size δ w.1)) (τ + 1) T := fun h => epochs_earlier (by omega) B
  have R : ∀ τ, t ≤ τ → τ ≤ T₀ → PerchFirmLookTurn r α c b b' l l' j k g X φ τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun hT => ((ih (by omega)).next O n8 hH hN hJ (tail (by omega))).1
  obtain ⟨⟨ij, ik, hjk, -⟩, -, -⟩ := S.core.pair
  have inn : ∀ {f} τ, Inner w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c τ f).1 := fun τ h => D.inner τ h
  have mid : ∀ {T'}, T' ≤ T₀ → Opn r α c e b b' l l' T' := fun h => ⟨O.duo, O.frame, fun v hv => O.opn v (by omega)⟩
  have krest : ∀ τ, t ≤ τ → τ ≤ T₀ → (plc r α c τ k).2 = rowOf w.1.col X k ∧ (tgt r α c τ k).2 = rowOf w.1.col X k := fun τ h1 h2 =>
    ⟨sub_eq_zero.1 (R τ h1 h2).rest.1.1, sub_eq_zero.1 (R τ h1 h2).rest.1.2⟩
  -- `l'` is off its base column from `u₁` to `u₅`
  have off : ∀ τ, u₁ ≤ τ → τ ≤ u₅ → (plc r α c τ l').1 ≠ b' := by
    obtain ⟨u, E, hu⟩ := A₁
    have hu : u ≤ u₁ := hu
    obtain ⟨v, v1, v2, hl, -⟩ := SevenLooseCut.next_look D E l'
    have side : ∀ τ, v + 1 ≤ τ → τ ≤ T₀ → (plc r α c τ l').1 ≠ b' ∨ (tgt r α c τ l').1 = b' := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun hT => (R v v1 (by omega)).side_next D (R (v + 1) (by omega) hT) (.inl hl)
      | succ τ hτ ih => exact fun hT => (R τ (by omega) (by omega)).side_next D (R (τ + 1) (by omega) hT) (.inr (ih (by omega)))
    intro τ h1 h2 on
    have home : ∀ σ, τ ≤ σ → σ ≤ T₀ → (plc r α c σ l').1 = b' ∧ (tgt r α c σ l').1 = b' := by
      intro σ hσ
      induction σ, hσ using Nat.le_induction with
      | base => exact fun _ => ⟨on, (side τ (by omega) (by omega)).resolve_left fun h => h on⟩
      | succ σ hσ ih => exact fun hT => (R σ (by omega) (by omega)).home_next D (R (σ + 1) (by omega) hT) (ih (by omega))
    exact SevenLastHomeAlone.blind_over (g := k) (y := rowOf w.1.col X k) (v := u₅) (mid le_rfl) hH hN hJ (D.inner 0 ik) (fun σ h3 h4 => (R σ (by omega) h4).core.no_home)
      (fun σ h3 h4 _ => have Q := R σ (by omega) h4; have on := (home σ (by omega) h4).1; (Q.set D).blind on Q.hue (Q.above on)) (fun σ h3 h4 => krest σ (by omega) h4) A₆
  -- from `u₂` on all are calm
  have calm : ∀ i τ, u₂ ≤ τ → τ ≤ u₅ → PerchFirmLookCalm r α c b l i τ := fun i => by
    obtain ⟨u, E, hu⟩ := A₂
    have hu : u ≤ u₂ := hu
    obtain ⟨v, v1, v2, hl, -⟩ := SevenLooseCut.next_look D E i
    have go : ∀ τ, v + 1 ≤ τ → τ ≤ u₅ → PerchFirmLookCalm r α c b l i τ := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun hT => (R v (by omega) (by omega)).calm_next O n8 hH hN hJ (tail (by omega)) (off v v1 (by omega)) (.inl hl)
      | succ τ hτ ih => exact fun hT => (R τ (by omega) (by omega)).calm_next O n8 hH hN hJ (tail (by omega)) (off τ (by omega) (by omega)) (.inr (ih (by omega)))
    exact fun τ h1 h2 => go τ (by omega) h2
  -- who is off its row stays off it
  have stuck : ∀ {f}, Inner w.1.n (plc r α c t f).1 → f ≠ j → ∀ τ, u₂ ≤ τ → gap w.1.col (plc r α c τ) X f ≠ 0 → ∀ σ, τ ≤ σ → σ ≤ u₅ → gap w.1.col (plc r α c σ) X f ≠ 0 := fun {f} hf fj τ hτ h0 σ hσ => by
    induction σ, hσ using Nat.le_induction with
    | base => exact fun _ => h0
    | succ σ hσ ih =>
      intro hT
      have h := ih (by omega)
      rcases D.one σ f with ⟨γ, c0, c1, e1, e2⟩ | ⟨-, -, e1, -⟩
      swap
      · unfold gap at h ⊢; rw [e1]; exact h
      have a1 := ((calm f σ (by omega) (by omega)).1 (inn σ hf)).1
      have h1 := lt_of_le_of_ne ((R σ (by omega) (by omega)).mates f (inn σ hf) fj).1.2 h
      have h2 : gap w.1.col (tgt r α c σ) X f ≤ gap w.1.col (plc r α c σ) X f := by unfold gap; linarith
      rw [(perchFirm_step (X := X) e1 e2).1]
      exact (by nlinarith [mul_nonneg c0 (sub_nonneg.2 h2)] : _ < (0 : ℝ)).ne
  -- so nobody but `j` is off its row up to `u₄`
  have rows : ∀ {f}, Inner w.1.n (plc r α c t f).1 → f ≠ j → ∀ τ, u₂ ≤ τ → τ ≤ u₄ → gap w.1.col (plc r α c τ) X f = 0 := fun {f} hf fj τ h1 h2 => by_contra fun h0 => by
    refine SevenLastHomeAlone.blind_over (g := k) (y := rowOf w.1.col X k) (v := u₄) (mid l6) hH hN hJ (D.inner 0 ik) (fun σ h3 h4 => (R σ (by omega) (by omega)).core.no_home) (fun σ h3 h4 _ hS => ?_) (fun σ h3 h4 => krest σ (by omega) (by omega)) A₅
    exact stuck hf fj τ h1 h0 σ (by omega) h4 ((((R σ (by omega) (by omega)).set D).sound hS (off σ (by omega) h4)).2 f (inn σ hf).foll fj)
  -- nor has a target off it up to `u₃`
  have aims : ∀ {f}, Inner w.1.n (plc r α c t f).1 → f ≠ j → ∀ τ, u₂ ≤ τ → τ ≤ u₃ → tgt r α c τ f = plc r α c τ f := fun {f} hf fj τ h1 h2 => by
    obtain ⟨u, E, hu⟩ := epochs_earlier (a := 1) h2 A₄
    have hu : u ≤ u₄ := hu
    obtain ⟨v, v1, v2, -, ev, -⟩ := SevenLooseCut.next_look D E f
    have h3 := rows hf fj v (by omega) (by omega)
    have h4 := rows hf fj τ h1 (by omega)
    unfold gap at h3 h4
    rw [ev] at h3
    exact Prod.ext (calm_col D (inn τ hf)) (by linarith)
  -- a good look of `l'` shows a state in order
  refine SevenLastHomeAlone.blind_over (g := k) (y := rowOf w.1.col X k) (v := u₂) (mid (T' := u₃) (by omega)) hH hN hJ (D.inner 0 ik) (fun σ h3 h4 => (R σ (by omega) (by omega)).core.no_home) (fun σ h3 h4 hl hS => ?_) (fun σ h3 h4 => krest σ (by omega) (by omega)) A₃
  have Q := R σ (by omega) (by omega)
  have C := Q.set D
  have tm := C.team
  have off' := off σ (by omega) (by omega)
  refine O.opn σ (by omega) (calm_over D ⟨tm, C.pending (C.sound hS off').1 off' (fun i hi => ?_) ⟨calm_col D (inn σ ij), sub_nonneg.1 Q.strip.1, ((calm j σ h3 (by omega)).1 (inn σ ij)).1⟩⟩)
  rcases tm.foll_or i with h | ⟨β, h⟩
  · exact aims (D.inner t (inner_of tm h)) hi σ h3 h4
  · rcases D.third h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [(calm i σ h3 (by omega)).2 rfl, (D.look hl).1]

/-- **`l` at `X`, of another colour than `j`, with a last step at `t`: some follower has the colour of `l'`.**  Otherwise `l` goes to `(b, X)`, where it is. -/
theorem perchFirmLook_call (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (St : LastStep r α c t)
    (h : Perch r α c b b' l l' j X t) (hue : w.1.col l ≠ w.1.col j) (top : (plc r α c t l).2 = X) (near : ∀ f, Foll w.1.n (plc r α c t f).1 → |gap w.1.col (plc r α c t) X f| ≤ 1 / 4) :
    ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l' := by
  by_contra none
  push Not at none
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have hl := h.hue.resolve_left hue
  have homes : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hS : Snd w.1.col (plc r α c t) l := by
    have only : ∀ i, r.Looks t i → i = l := fun i hi => by
      have h1 := hi.1.symm.trans hl.1
      injection h1
    rcases St with ⟨g, ⟨ig, hg, -⟩, -⟩ | ⟨β, p, -, -, hp, h1, -, -⟩
    · rw [only g hg] at ig
      exact absurd ig.foll (tm.not_foll (D.lead t))
    · rw [only p hp] at h1; exact h1
  have hHX : ¬ ∃ H, SevenOver.HomeX (plc r α c t) H := by
    rintro ⟨H, -, -, β, p, hp, hne⟩
    exact hne (homes β p hp)
  have hin : ∀ β p, Leads (plc r α c t) β p → ¬ Outside β (plc r α c t p).1 := fun β p hp hO => by
    rw [homes β p hp] at hO
    unfold Outside at hO
    rw [ite_eq_right (SevenRowGroups.ne_zero D.n5 D.even hp.1), sub_self, mul_zero] at hO
    exact lt_irrefl _ hO
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  obtain ⟨k, hk, g, hg, ne⟩ := Finset.one_lt_card.1 (show 1 < (halfOf (plc r α c t) b).card by omega)
  have k0 := (h.rows k hk).1
  obtain ⟨a, ha, Ξ, hI⟩ := SevenHaltSix.final_of_good tm homes near (D.lead t) hS
  have lv : Ξ = X := by
    have hI' := hI
    rw [calm_seen] at hI'
    have := SevenLastHomeInPerchFirmHigh.perchFirmHigh_level tm D.even (D.lead t) (fun β p h => D.third h) (fun f hf => ite_eq_right fun h' : f = l => tm.not_foll (D.lead t) (h' ▸ hf)) hI' ne (mem_half.1 hk) (mem_half.1 hg) k0 (h.rows g hg).1
    rwa [add_zero] at this
  subst lv
  obtain ⟨γ, hz⟩ := perchFirmLook_absent tm D.even (D.lead t) (D.look hl).2.2 hHX (O.no_wait ht) hin ha hI ⟨k, (mem_half.1 hk).1, k0⟩ (D.lead' t) D.ne.symm fun f hf => none f (inner_of tm hf)
  have lt := (perchFirmHighTop_called O n8 ht home home' St h hue top).2.2
  rw [hz, SevenOver.part_snd, top] at lt
  linarith

/-- **`Perch` with `PerchFirm` and `Early`, `l` at `X`, of another colour than `j`, a last step at `t`: impossible in a run that is not over up to `T`.** -/
theorem perchFirmLook_other_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (hE : r.EpochsBetween (perchFirmLookTurnEpochs J N (SevenStartEnds.size δ w.1)) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (P : PerchFirm r α c b b' j X t) (E : Early r α c b b' t) (hue : w.1.col l ≠ w.1.col j) (top : (plc r α c t l).2 = X) : False := by
  have D := O.duo
  have hE1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold perchFirmLookTurnEpochs blindEpochs perchFirmLookStepEpochs tailEpochs SevenLooseReturn.outEpochs; omega)
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨sink, low, -, -⟩ := perch_places O n8 hH hN K st first hE1 h
  have Z := P.1.2.2
  obtain ⟨fj, oj⟩ := mem_half.1 h.mem
  obtain ⟨j1, j2, j3⟩ := h.up
  have rj := calm_row w.1.col X j
  have eT : tgt r α c t l = plc r α c t l := (D.look (h.hue.resolve_left hue)).1
  -- a follower that aims under its row is the caller of its leader
  have cl : ∀ {β P f}, Leads (plc r α c t) β P → Inner w.1.n (plc r α c t f).1 → Own β (plc r α c t f).1 → (tgt r α c t f).2 < rowOf w.1.col X f → Caller w.1.col (plc r α c t) β P f := fun {β P f} hP hf o lt => by_contra fun no => by
    by_cases cg : w.1.col P = w.1.col f
    · obtain ⟨k', fk', c', lt'⟩ : ∃ k', Foll w.1.n (plc r α c t k').1 ∧ w.1.col k' = w.1.col P ∧ |(plc r α c t k').1 - β| < |(plc r α c t f).1 - β| := by
        by_contra h
        push Not at h
        exact no ⟨hf.foll, cg.symm, h⟩
      exact absurd ((Z.1 f hf).2 k' ⟨inner_of tm fk', c'.trans cg, fun β₂ hβ o' => by
        obtain rfl := own_unique hP.1 hβ (tm.onCol hf.foll) o o'
        exact lt'⟩) (not_le.2 lt)
    · exact absurd (Z.2 f β P hf ⟨hP, o, cg⟩) (not_le.2 lt)
  have mates : ∀ f, Inner w.1.n (plc r α c t f).1 → f ≠ j → (Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) X f) ∧ gap w.1.col (plc r α c t) X f ≤ 0) ∧
      Fit w.1.col (plc r α c t) f (gap w.1.col (tgt r α c t) X f) ∧ gap w.1.col (tgt r α c t) X f ≤ 0 := fun f hf fj' => by
    have a1 := sink f hf
    have a2 := low f hf fj'
    have a3 := (Z.1 f hf).1
    have key : ∀ {v : ℝ}, v ≤ 0 → (tgt r α c t f).2 - rowOf w.1.col X f ≤ v → Fit w.1.col (plc r α c t) f v := fun {v} h1 h2 => ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun hv => by
      have h3 := lt_of_le_of_ne h1 hv
      rcases SevenLastCaseOne.half_own D (plc r α c t f).1 with o | o
      · exact ⟨b, l, D.lead t, cl (D.lead t) hf o (by linarith), .inl ⟨h3, o⟩⟩
      · exact ⟨b', l', D.lead' t, cl (D.lead' t) hf o (by linarith), .inl ⟨h3, o⟩⟩⟩
    have n1 : gap w.1.col (plc r α c t) X f ≤ 0 := by unfold gap; linarith
    have n2 : gap w.1.col (tgt r α c t) X f ≤ 0 := by unfold gap; linarith
    exact ⟨⟨key n1 (by unfold gap; linarith), n1⟩, key n2 le_rfl, n2⟩
  have call := perchFirmLook_call O n8 (epochs_le hE) home home' St h hue top fun f hf => by
    by_cases fj' : f = j
    · rw [fj']; exact abs_le.2 ⟨by linarith, j3⟩
    · exact (mates f (inner_of tm hf) fj').1.1.1
  have hues := perchFirmHighTop_hues D tm call
  obtain ⟨m, fm, hm⟩ := hues b l (D.lead t)
  -- two followers of the half of `l` that do not call it: they rest on their rows
  obtain ⟨k, hk, g, hg, gk, nk, ng⟩ : ∃ k ∈ halfOf (plc r α c t) b, ∃ g ∈ halfOf (plc r α c t) b, g ≠ k ∧ ¬ Caller w.1.col (plc r α c t) b l k ∧ ¬ Caller w.1.col (plc r α c t) b l g := by
    have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
    have one : ((halfOf (plc r α c t) b).filter fun f => Caller w.1.col (plc r α c t) b l f).card ≤ 1 := Finset.card_le_one.2 fun f hf f' hf' => by
      have a := (Finset.mem_filter.1 hf).2
      have a' := (Finset.mem_filter.1 hf').2
      exact SevenLastManyLeader.closest_one tm D.even (D.lead t).1 a.1 a'.1 (a.2.2 f' a'.1 a'.2.1) (a'.2.2 f a.1 a.2.1)
    have sum := Finset.card_filter_add_card_filter_not (s := halfOf (plc r α c t) b) fun f => Caller w.1.col (plc r α c t) b l f
    obtain ⟨k, hk, g, hg, ne⟩ := Finset.one_lt_card.1 (show 1 < ((halfOf (plc r α c t) b).filter fun f => ¬ Caller w.1.col (plc r α c t) b l f).card by omega)
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hk
    obtain ⟨a3, a4⟩ := Finset.mem_filter.1 hg
    exact ⟨k, a1, g, a3, ne.symm, a2, a4⟩
  have rest : ∀ f ∈ halfOf (plc r α c t) b, ¬ Caller w.1.col (plc r α c t) b l f → rowOf w.1.col X f ≤ (tgt r α c t f).2 ∧ gap w.1.col (plc r α c t) X f = 0 ∧ gap w.1.col (tgt r α c t) X f = 0 := fun f hf nc => by
    obtain ⟨ff, o⟩ := mem_half.1 hf
    have h1 := (h.rows f hf).1
    have h2 := sink f (inner_of tm ff)
    have h3 := not_lt.1 fun lt => nc (cl (D.lead t) (inner_of tm ff) o lt)
    refine ⟨h3, h1, ?_⟩
    unfold gap at h1 ⊢
    linarith
  obtain ⟨zk, k0⟩ := rest k hk nk
  obtain ⟨-, g0⟩ := rest g hg ng
  have K₀ := perchFirmHighTop_core O n8 hH hN K st first hE1 home home' inw h P hue hk zk
  obtain ⟨Up', -⟩ := K₀.lead'.resolve_right fun H' => absurd H'.2 (not_le.2 inw)
  have hφ := K₀.high
  have top' := ((SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE1 (by unfold SevenLooseReturn.outEpochs; omega))).2 home' inw).1
  rw [h.level] at top'
  have late : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col j < w.1.col f := by
    by_contra none
    push Not at none
    have all : ∀ i, w.1.col i ≤ w.1.col j := fun i => by
      rcases tm.foll_or i with hi | ⟨β, hi⟩
      · exact none i (inner_of tm hi)
      · obtain ⟨f, hf, hc⟩ := hues β i hi
        rw [← hc]; exact none f (inner_of tm hf)
    have h1 := E.half' j h.mem
    unfold rk at h1
    rw [Finset.filter_true_of_mem fun c hc => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
      exact all i] at h1
    exact lt_irrefl _ h1
  have firmk : SevenLastHomeInFallen.Firm (plc r α c t) w.1.col k := fun β Q hQ hc o => by
    rcases D.third hQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    swap
    · exact absurd (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 hk).1) (mem_half.1 hk).2 o) D.ne
    by_contra h
    push Not at h
    exact nk ⟨(mem_half.1 hk).1, hc.symm, fun f hf hc' => h f (inner_of tm hf) (hc'.trans hc)⟩
  have S : PerchFirmLookTurn r α c b b' l l' j k g X (X - deep (plc r α c t) w.1.col b' j) t :=
    ⟨K₀, ⟨home, by rw [eT]; exact home⟩, ⟨⟨by linarith, top.le⟩, by rw [eT]; exact ⟨by linarith, top.le⟩⟩, hue, ⟨P.2, firmk⟩, fun f _ o => (h.rows f (mem_half.2 ⟨Inner.foll ‹_›, o⟩)).2,
      ⟨inner_of tm (mem_half.1 hg).1, (mem_half.1 hg).2⟩, gk, ⟨k0, g0⟩, ⟨j1.le, j2, j3⟩, mates, ⟨m, inner_of tm fm, hm⟩, call, late, ⟨by rw [home', offs_base D.b0'], inw.le⟩,
      ⟨⟨by linarith [h.level], h.level.le⟩, by linarith [Up'.high.2], top'.le⟩, fun _ => j1.trans_le j2⟩
  exact S.ends O n8 hH hN hJ hE

/-! ## 6. What is left -/

/-- **What is left of `Perch`, a condition on the state at `t` only**: `PerchFirm`; `l` has another colour than `j`, looks at `t`, and is under `X`; it has the colour of `l'`, and no follower has this colour. -/
def PerchFirmLookRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  PerchFirm r α c b b' j X t ∧ w.1.col l ≠ w.1.col j ∧ r.Looks t l ∧ (plc r α c t l).2 < X ∧ w.1.col l = w.1.col l' ∧ ∀ f, Inner w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col l'

/-- **It is part of the residual of 8125.** -/
theorem PerchFirmLookRest.above (h : PerchFirmLookRest r α c b b' l l' j X t) : PerchFirmHighTopRest r α c b b' l l' j X t :=
  ⟨h.1, .inl ⟨h.2.1, h.2.2.1, .inr h.2.2.2⟩⟩

/-- **`PerchFirmHighTopRest` at a first last step, with `Early`: over in time or `PerchFirmLookRest`**, every even `n ≥ 8`, any number of colours. -/
theorem over_or_perchFirmLookRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t) (hE : r.EpochsBetween (perchFirmLookTurnEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (E : Early r α c b b' t) (P : PerchFirmHighTopRest r α c b b' l l' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchFirmLookRest r α c b b' l l' j X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have E' : r.EpochsBetween (perchFirmLookEpochs J N (SevenStartEnds.size δ w.1)) t T := epochs_fewer hE (by unfold perchFirmLookTurnEpochs perchFirmLookEpochs; omega)
  obtain ⟨P₁, ⟨h1, h2, ⟨top, -⟩ | h3⟩ | ⟨h1, top, rest⟩ | ⟨⟨h1, -⟩, ⟨-, -, h2⟩, -⟩⟩ := P
  · exact (perchFirmLook_other_ends O n8 hH hN hJ K st first St hE home home' inw h P₁ E h1 top).elim
  · exact .inr ⟨P₁, h1, h2, h3⟩
  · have := calm_row w.1.col X j
    exact (perchFirmLook_ends O n8 hH hN hJ K st first E' home home' inw h P₁ E h1 (by rw [rest]; linarith)).elim
  · exact (perchFirmLook_ends O n8 hH hN hJ K st first E' home home' inw h P₁ E h1 h2).elim

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, `Early` holds, and the state is `Perch` with `PerchFirmLookRest`. -/
structure InPerchFirmLookRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchFirmLookRest r α c b b' l l' j X t)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column; a condition on the state at `t`. -/
def HomePerchFirmLookRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchFirmLookRest r α c b b' l l' X t)

/-- It is part of `HomePerchFirmHighTopRest`. -/
theorem HomePerchFirmLookRest.above (h : HomePerchFirmLookRest r α c b b' l l' t) : HomePerchFirmHighTopRest r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.above⟩⟩⟩]

/-- `HomePerchFirmHighTopRest` at the first last step: over in time or `HomePerchFirmLookRest`. -/
theorem over_or_firmLookRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t) (hE : r.EpochsBetween (perchFirmLookTurnEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchFirmHighTopRest r α c b b' l l' t) : (∃ v ≤ T, Over r α c v) ∨ HomePerchFirmLookRest r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchFirmLookRest D n8 hF hH hN hJ K st first St hE home home' h.old.old.old.old.old.old.old.old.old.inw hP h4 h5).imp id fun h6 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h6⟩⟩⟩

/-- **Case B with both leaders home, reduced to `PerchFirmLookRest`**: the epochs of 8125 and `perchFirmLookTurnEpochs`. -/
theorem over_or_homePerchFirmLookRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween ((crestEpochs J N (SevenStartEnds.size δ w.1) + (blindEpochs J N + calmEpochs J N)) + perchFirmLookTurnEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomePerchFirmLookRest r α c b b' l l' t ∨ HomePerchFirmLookRest r α c b' b l' l t := by
  have E2 : r.EpochsBetween (perchFirmLookTurnEpochs J N (SevenStartEnds.size δ w.1)) t T := epochs_fewer hE (by omega)
  rcases over_or_homePerchFirmHighTopRest D n8 hF hH hN hJ K st first St home home' off (epochs_fewer hE (by omega)) with h | h | h
  · exact .inl h
  · exact (over_or_firmLookRest D n8 hF hH hN hJ K st first St E2 home home' h).imp id .inl
  · exact (over_or_firmLookRest D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first St E2 home' home h).imp id .inr

end turn

end SevenLastHomeInPerchFirmLook

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
