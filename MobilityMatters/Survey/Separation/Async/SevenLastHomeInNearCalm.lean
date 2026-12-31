module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInPerchNear

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Perch` with `NearCalm` is over in time, unless `l` is still sinking under the row of `j`

Hub task 8009, after 7986 (`SevenLastHomeInPerchNear.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1) of the task but for one kind of state, and nothing on item (2).  `Perch` is **not** removed.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside; `j` is the farthest follower of the half of `l'`, `0` to `1/4` above its row, and the others of this half are its *companions*.  *Row* means the row under `X`; a later rank means a lower row.
7986 left `PerchNear`: some companion is shallow, and `Clear` with `Snug`, or **`NearCalm`**: `l` and `l'` have the colour of `j`, no other follower has it, every follower but `j` is at rest exactly on its row, the target of `j` is not under its row, and the half of `l` has one colour.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`calm_ends`**: `Perch` at `t` and `Clear` fails (so `NearCalm`): the start is over within `calmEpochs J N` epochs, or the state at `t` is `CalmSinking`.
* **`CalmSinking`**, a condition on the state at `t`: `NearCalm`, **and** `l` is still sinking on its base column from an old look, from a place under `X` that is not under the row of `j` to a target under this row, **and** some companion of `j` has a later rank than `j`.
* **`PerchSinking`**, `HomePerchSinking`: the residual of 7986 with `CalmSinking` in the place of `NearCalm`.  It is part of the old one (`PerchSinking.near`, `HomePerchSinking.near`), and what is taken out is over in time.
* **`over_or_homePerchSinking`** puts it into the residual of case B, with `crestEpochs + calmEpochs` epochs.

## Why

* **`l` at `t`** (`calm_lead`).  If its target is on its base column, `l` rests, or it sinks from a look at which its whole half was at most `3/4` lower than `l`; nobody of this half is called while `l` is on its base column, so all but one of its targets are still that high.  In `NearCalm` they are the rows themselves.  So a sinking `l` is under `X`, and no follower of its own half has a later rank than `j`, unless `l` sinks to the row of `j` or higher.
* **What is followed** (`CalmRun`, one event: `CalmRun.next`).  Every follower but `j` rests on its row for ever; `l` never rises; `l'` stays up, and `j` does not rise.
  * *A follower other than `j`* has a colour that no leader has, so nobody calls it up (`calm_read`), and if a companion of `j` left its row, `l` would be blind for ever (`calm_stout`, by `SevenLastHomeInPerchNear.near_run`).
  * *`l`* stays at each good look while it rests (`CalmAt.stays`).  Once it aims under the row of `j`, and no follower has a later rank, it has no good look any more (`CalmAt.sunk`).
  * *A good look of `l'`* shows an orderly state, and then the start is over at that moment, unless `l'` is off its base column and `j` aims under its row (`CalmRun.good`).
* **The end** (`CalmRun.ends`).  Either `l` is blind for ever, or `l'` is, once `j` has arrived under its row; or `l'` has no good look at all for long enough.  In each case a blind leader ends the start (`SevenLastHomeAlone.blind_over`).
* **What is missing.**  If a companion of `j` has a later rank and `l` sinks under the row of `j`, `l` may have a good look on its way, and `CalmRun` does not hold.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), and `ht` is `t ≤ T`.  *Bounds'* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hJ` (a lower bound for `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).
*Team* is `tm : Team` (in `calm_look_why` it is `h`), *Even* is `ho` (`n` even).  *Places* is `C : CalmAt`.  *Pair* is `hk`, `hk'`, `ne` (two followers of the half of `l`).  *`l` home* is `hl` (`l` is on its base column), *High* is `high` (`l'` is not lower than `X - 1/3`), *Off* is `off` or `off'` (`l'` is off its base column).
*In order* is `hI : InOrder` (for the places alone, where they stand twice).  *Look* is `hT : Turn` (what the robot does), *Good* is `hS : Snd` (its view is good).  *Run* is `S : CalmRun`, *Core* is `S : NearCore`, and `hq` is `¬ q` (`j` is not firm).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchSinking`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs + calmEpochs` | PROVED: over in time, or `HomePerchSinking` for one of the two leaders |
| `over_or_sinking` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, `hE` with `calmEpochs`, Home, `h : HomePerchNear` | PROVED: over in time, or `HomePerchSinking` |
| `over_or_perchSinking` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, `hE` with `calmEpochs`, Home, Inside, `h : Perch`, `h' : PerchNear` | PROVED: over in time, or `PerchSinking` |
| `HomePerchSinking.near`, `PerchSinking.near` | `h` (the state) | PROVED: `HomePerchNear`, `PerchNear` |
| **`calm_ends`** | Open, `8 ≤ n`, Bounds, Rooted, `hE` with `calmEpochs`, Home, Inside, `h : Perch`, `no` (not `Clear`) | PROVED: `CalmSinking` |
| **`calm_lead`** (names for `l'`; used for `l`) | Open, `8 ≤ n`, Bounds', Rooted, `hE` with `SevenLooseReturn.outEpochs N`, `home'`, `aim` (place and target of the leader are on its base column) | PROVED: it rests; or it does not rise, and all targets of its half but one are at most `3/4` under it |
| **`CalmRun.ends`** | Open, `8 ≤ n`, Bounds, `hq`, Run, `hE` with `calmEpochs` | PROVED: impossible, so the start is over by `T` |
| **`CalmRun.next`** | Open, `8 ≤ n`, Bounds, `hq`, Run, `hE` with `tailEpochs` from `t + 1` | PROVED, one event: the state again |
| `CalmRun.good` | Open, `8 ≤ n`, `ht`, Run, `up` (`l` does not aim under the row of `j`), `hl` (`l'` looks), Good | PROVED: `l'` is off its base column, the places are in order, and `j` aims under its row from there or above |
| `CalmRun.at_`, `CalmRun.two`; `CalmRun.out` | Run, Duo, and `8 ≤ n` for the first two | PROVED: `CalmAt`, two followers in the half of `l`; no leader is outside |
| `calm_stout` | Open, `8 ≤ n`, Bounds, `hq`, Core, `gj` (`g` is not `j`), `hg`, `og` (`g` is in the half of `l'`), `hc` (`l'` has another colour), `hy` (`g` is not above its row), `hE` with `1 + restEpochs J N` | PROVED: the target of `g` is not under its row |
| `calm_quiet` | Open, `8 ≤ n`, Bounds', Core, `hE` with `1 + (N + 2)` | PROVED: no leader has its target outside |
| `calm_fall` | Duo, `h` (the robot does not aim over its place at `t + 1`), `lo` (its target at `t` is under `R`) | PROVED, one event: target under `R`, and the place too if it was |
| `calm_col` | Duo, `hg` (`g` is a follower) | PROVED: its target is in its column |
| `calm_over` | Duo, `h` (Team, and In order with the targets) | PROVED: over at `t` |
| `CalmAt.stays` | Places, Team, `hc : Cells`, `6 ≤ n`, Even, `hH`, `hW` (no `HomeX`, no `WaitX` at any height), Pair, `l` home, High, Look and Good for `l` | PROVED, one look: `l` stays |
| `CalmAt.look` | Places, Team, `l` home, `hl'` (`l'` is above its row), In order, Look for `l` | PROVED, one look: `l` stays, at `X` or at its row |
| `CalmAt.back` | Places, Team, Off, In order, Look for `l'` | PROVED, one look: `l'` stays, or goes back and not down while `j` is exactly on its row |
| `CalmAt.sinks` | Places, Team, Even, `home` (each leader is on its base column), `high` (`l'` is above its row), `hY` (`j` reads the level `X` only), Look for `j` | PROVED, one look: `j` does not rise |
| `calm_read` | `R : Reading`, `hY` (`g` reads no level under `X`), `hg` (`g` is exactly on its row), `no` (no leader has its colour) | PROVED, one look: `g` does not rise |
| **`CalmAt.sunk`** | Places, Team, Even, Pair, `l` home, `lo` (`l` is under the row of `j`), `last` (no follower has a later rank than `j`) | PROVED, one state: `l` has no good view |
| `CalmAt.good_off` | Places, Team, Even, Pair, `l` home, High, Off, Good for `l'` | PROVED, one state: In order |
| `CalmAt.good_on` | Places, Team, Even, Pair, `l` home, High, `hl'` (`l'` is on its base column), `low` (`l'` is under `X` if `j` is above its row), Good for `l'` | PROVED, one state: where `l`, `l'` and `j` are |
| `CalmAt.reads` | Places, Team, Even, Pair, `l` home, High, `hp` (`p` is a leader), Good for `p` | PROVED, one view: a service in order, or a final phase, for the level `X` |
| `CalmAt.final_level` | Places, Team, Even, Pair, `cf` (followers are shown with their own colours), `hI : InFinal` | PROVED, one view: the level is `X` |
| `CalmAt.place` | Places, Team, `hp`, `ha` (`a` is a present colour), `hI : InFinal` as `p` sees it, `hq`, `hx` (the leader `q` is on its base column) | PROVED, one view: where `q` is |
| `CalmAt.turn` | Places, `cf`, `hI : InFinal`, `cl'` (`l'` is shown with the colour of `j`), `up` (`j` is above its row) | PROVED, one view: `l'` is on its row |
| `CalmAt.final` | Places, Team, `l` home, `pl` (`l` is at `X` or at its row), `hl'`, `rest` (all but `j` rest), `hj`, `aj`, `pl'` (where `j` and `l'` are) | PROVED, one state: in order with the targets |
| `CalmAt.ready` | Places, Team, `l` home, Off, In order, `rest`, `hj`, `aim` (`j` rests, or sinks to its row or above it) | PROVED, one state: in order with the targets |
| `CalmAt.inside` | Places, Team, `l` home, Off, In order | PROVED, one state: where `l`, `l'` and `j` are |
| `CalmAt.level` | Places, Team, `l` home, High, In order for the level `Ξ` | PROVED, one state: `Ξ = X` |
| `CalmAt.own`, `CalmAt.other` | Places, Team | PROVED: `j` is not in the half of `l`; that half has a follower |
| `CalmAt.colour` | Places, Team, `ha` | PROVED: some follower has this colour |
| `calm_look_why` | Team, Even, `hi` (`i` is a follower), Look for `i`, `home` (each leader is on its base column) | PROVED, one look: `i` stays, or it aims at its row, `1/4` under or `1/4` above, and why |
| `calm_way_zero` | Team, `hb : Base`, `hf`, `ho` (`f` is a follower of this half), `h` (a point of the way is on the base column) | PROVED: it is the start of the way |
| `calm_seen`, `calm_row` | none | PROVED: the colours a robot is shown; a row is at least `3/2` under `X` |
| `calm_whole` | `h` (the row of `g` is at most `3/4` under that of `f`) | PROVED: it is not lower |
| `CalmAt`, `CalmRun`, `CalmSinking`, `PerchSinking`, `InPerchSinking`, `HomePerchSinking`, `tailEpochs`, `blindEpochs`, `calmEpochs` | | DEFINED |

No computation and no simulation was made for this file (0 CPU-minutes).  Repeated here: `calm_look_why` is the proof of `SevenLastDown.look_why` with a sharper case `1/4` above the row; `calm_over` is the short proof of `SevenLastManyEightParted.parted_over_of_order`, whose file is not imported; `calm_stout` follows `SevenLastHomeInPerchNear.near_ends`.

## Not covered here

* **`PerchSinking`**: not shown to end, nor to be impossible, and no run that is never over is given.  Its two cases are open:
  * *`CalmSinking`*, what is left of item (1).
  * *`Clear` with `Snug`*, item (2) of the task, exactly as 7957 and 7986 left it: nothing is proved here for it.
* **Whether an admitted run reaches `PerchSinking`, or a state that is taken out here**: not treated.  It is not proved that a state taken out here is not over at `t`, and strictness of the inclusion in `HomePerchNear` has no witness in Lean.
* **A foreign colour is read** (`Foreign`), and **the target of `l'` outside** (`OutRest`): kept in `HomePerchSinking` as they are.
* **A leader off its base column at `t`** (with `Drift`); case C; **`n = 6`**; odd teams; case A2.1.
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

namespace SevenLastHomeInNearCalm

/-! ## 1. One state -/

section state

open Service (InOrder)
open SevenMixed (Turn)

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {f g i j k l l' : Fin n} {b b' p v X Ξ ρ : ℝ} {z : ℝ × ℝ}

/-- **The places of the calm state**: `l` with base `b` and `l'` with base `b'` have the colour of `j`, no other follower has it, and every follower but `j` is exactly on its row under `X`; `j`, in the half of `l'`, is within `1/4` of its row. -/
structure CalmAt (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b b' : ℝ) (l l' j : Fin n) (X : ℝ) : Prop where
  lead : Leads x b l
  lead' : Leads x b' l'
  third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')
  ne : b ≠ b'
  hue : col l = col j ∧ col l' = col j
  fj : Foll n (x j).1 ∧ Own b' (x j).1
  rows : ∀ k, Foll n (x k).1 → k ≠ j → col k ≠ col j ∧ (x k).2 = rowOf col X k
  strip : rowOf col X j - 1 / 4 ≤ (x j).2 ∧ (x j).2 ≤ rowOf col X j + 1 / 4

theorem calm_row (col : Fin n → Fin m) (X : ℝ) (k : Fin n) : rowOf col X k ≤ X - 1 - 1 / 2 := by
  have : (1 : ℝ) ≤ rk (palette col) (col k) := by exact_mod_cast rk_pos (mem_palette col k)
  unfold rowOf row; linarith

theorem CalmAt.own (C : CalmAt x col b b' l l' j X) (tm : Team x col e) : ¬ Own b (x j).1 := fun h =>
  C.ne (own_unique C.lead.1 C.lead'.1 (tm.onCol C.fj.1) h C.fj.2)

/-- A follower of the half of `l`. -/
theorem CalmAt.other (C : CalmAt x col b b' l l' j X) (tm : Team x col e) : ∃ k, Foll n (x k).1 ∧ Own b (x k).1 ∧ k ≠ j := by
  obtain ⟨g, -, hg, -, og, -⟩ := tm.served_two C.lead.1
  exact ⟨g, hg, og, fun h => C.own tm (h ▸ og)⟩

/-- On its base column a leader of a ray is at the fraction `0`. -/
theorem calm_way_zero (tm : Team x col e) (hb : Base n b) (hf : Foll n (x f).1) (ho : Own b (x f).1) {s : ℝ} (h : (onWay b Ξ (signalFor col x b Ξ f) s).1 = b) : s = 0 := by
  have off := SevenMixed.sig_off (Ξ := Ξ) hb (tm.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le (palette col) (col f))
  have h3 : b + s * ((signalFor col x b Ξ f).1 - b) = b := h
  rcases mul_eq_zero.1 (add_eq_left.1 h3) with h | h
  · exact h
  · exact absurd (sub_eq_zero.1 h) off

/-- **The level of an orderly state is `X`**, if `l` is on its base column and `l'` not lower than `X - 1/3`. -/
theorem CalmAt.level (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (hl : (x l).1 = b) (high : X - 1 / 3 ≤ (x l').2) (hI : InOrder col x y Ξ) : Ξ = X := by
  obtain ⟨k, fk, ok, kj⟩ := C.other tm
  obtain ⟨ck, rk⟩ := C.rows k fk kj
  have r1 := calm_row col Ξ k
  have r2 := calm_row col X k
  have e1 : rowOf col Ξ k = rowOf col X k + (Ξ - X) := by unfold rowOf row; ring
  rcases hI.1 with ⟨S, -⟩ | F
  · have top : (x l').2 ≤ Ξ := by
      obtain ⟨f, hf, of, s, -, s0, s1, -, -, ex, -⟩ := S.lead b' l' C.lead'
      rw [ex]; exact (tm.way_facts C.lead'.1 hf of s0 s1).2.2.1
    rcases (S.foll k fk).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, P, hP, op, h, -⟩
    · linarith
    · linarith
    · exfalso
      obtain rfl := own_unique C.lead.1 hP.1 (tm.onCol fk) ok op
      obtain rfl := tm.lead_one C.lead hP
      rw [← onWay_one b Ξ (signalFor col x b Ξ k)] at h
      rw [h] at hl
      exact one_ne_zero (calm_way_zero tm hP.1 fk ok hl)
  · by_contra ne
    have hk : gap col x Ξ k ≠ 0 := fun h => ne (by unfold gap at h; linarith)
    obtain ⟨β, P, hP, hc, -⟩ := F.back k fk hk
    refine ck (hc.2.1.trans ?_)
    rcases C.third β P hP with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    exacts [C.hue.1, C.hue.2]

/-- **`l'` strictly inside in an orderly state**: `l` is at `(b, X)` or at its row; `j` is exactly on its row, or it is above it and `l'` holds its signal. -/
theorem CalmAt.inside (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (hl : (x l).1 = b) (off : (x l').1 ≠ b') (hI : InOrder col x x X) :
    ((x l).2 = X ∨ (x l).2 = rowOf col X j) ∧ ((x j).2 = rowOf col X j ∨ (rowOf col X j ≤ (x j).2 ∧ x l' = signalFor col x b' X j)) := by
  have r := calm_row col X j
  have zero : ∀ {f s}, Foll n (x f).1 → Own b (x f).1 → x l = onWay b X (signalFor col x b X f) s → (x l).2 = X := fun {f s} hf of ex => by
    have := calm_way_zero tm C.lead.1 hf of (by rw [← ex]; exact hl)
    rw [ex, this, onWay_zero]
  rcases hI.1 with ⟨S, -⟩ | F
  · refine ⟨.inl ?_, ?_⟩
    · obtain ⟨f, hf, of, s, -, s0, s1, -, -, ex, -⟩ := S.lead b l C.lead
      exact zero hf of ex
    · rcases (S.foll j C.fj.1).2 with ⟨-, h | h⟩ | ⟨h, -, -, β, P, hP, op, h', -⟩
      · linarith [C.strip.2]
      · exact .inl h
      · obtain rfl := own_unique C.lead'.1 hP.1 (tm.onCol C.fj.1) C.fj.2 op
        obtain rfl := tm.lead_one C.lead' hP
        exact .inr ⟨h, h'⟩
  have all : ∀ f, Foll n (x f).1 → (x f).2 = rowOf col X f := by
    rcases F.lead b' l' C.lead' with h | h | h | ⟨h, -⟩
    · exact absurd (congrArg Prod.fst h.2.1) off
    · exact absurd (congrArg Prod.fst h.1) off
    · exact absurd h.1 off
    · exact fun f hf => (h f hf).1
  refine ⟨?_, .inl (all j C.fj.1)⟩
  rcases F.lead b l C.lead with h | h | ⟨-, -, -, -, -, f, hc, -, h, -⟩ | ⟨-, ⟨f, hf, of, s, -, -, -, -, ex, -⟩ | ⟨h, -⟩⟩
  · right; rw [h.2.1]; unfold rowOf; rw [C.hue.1]
  · left; rw [h.1]
  · exfalso
    unfold gap at h
    rw [all f hc.1] at h; norm_num at h
  · exact .inl (zero hf of ex)
  · exact absurd C.hue.1.symm (h j C.fj.1)

/-- **All rest but `j`, which sinks, but not under its row, and `l'` is strictly inside**: if the places are orderly, so is the state with the targets. -/
theorem CalmAt.ready (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (hl : (x l).1 = b) (off : (x l').1 ≠ b') (hI : InOrder col x x X) (rest : ∀ i, i ≠ j → y i = x i) (hj : (y j).1 = (x j).1)
    (aim : y j = x j ∨ (rowOf col X j ≤ (y j).2 ∧ (y j).2 ≤ (x j).2)) : InOrder col x y X := by
  by_cases h : y j = x j
  · have : y = x := funext fun i => by by_cases ij : i = j; exacts [by rw [ij, h], rest i ij]
    rw [this]; exact hI
  obtain ⟨a1, a2⟩ := aim.resolve_left h
  have up : (x j).2 ≠ rowOf col X j := fun e' => h (Prod.ext hj (by linarith))
  have sg := ((C.inside tm hl off hI).2.resolve_left up)
  have nl : ∀ {β p}, Leads x β p → p ≠ j := fun hp h => tm.not_foll hp (h ▸ C.fj.1)
  refine ⟨.inl ?_, hI.2⟩
  rcases hI.1 with ⟨S, O⟩ | F
  · refine ⟨⟨S.two, fun f hf => ?_, fun β p hp => ?_⟩, fun β p hp => ?_⟩
    · by_cases fj : f = j
      · subst fj
        exact ⟨hj, .inr ⟨a1, a2, by linarith [C.strip.2, calm_row col X f], b', l', C.lead', C.fj.2, sg.2, rest l' (nl C.lead')⟩⟩
      · obtain ⟨-, h⟩ := S.foll f hf
        rw [rest f fj]
        refine ⟨rfl, h.imp id fun ⟨h1, h2, h3, β, P, hP, op, h4, _⟩ => ⟨h1, h2, h3, β, P, hP, op, h4, rest P (nl hP)⟩⟩
    · rw [rest p (nl hp)]; exact S.lead β p hp
    · rw [rest p (nl hp)]; exact O β p hp
  · exfalso
    rcases F.lead b' l' C.lead' with h | h | h | ⟨h, -⟩
    · exact off (congrArg Prod.fst h.2.1)
    · exact off (congrArg Prod.fst h.1)
    · exact off h.1
    · exact up (h j C.fj.1).1

/-- **Both leaders on their base columns and `j` at its row or at most `1/4` under it: a final phase.**  `l` is at `(b, X)` or at its row; `l'` is at `(b', X)`, or between it and its row while `j` rests exactly `1/4` under its row. -/
theorem CalmAt.final (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (hl : (x l).1 = b) (pl : (x l).2 = X ∨ (x l).2 = rowOf col X j) (hl' : (x l').1 = b') (rest : ∀ i, i ≠ j → y i = x i) (hj : (y j).1 = (x j).1)
    (aj : rowOf col X j - 1 / 4 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ rowOf col X j)
    (pl' : (x l').2 = X ∨ (rowOf col X j ≤ (x l').2 ∧ (x l').2 ≤ X ∧ (x j).2 = rowOf col X j - 1 / 4)) : InOrder col x y X := by
  obtain ⟨a1, a2, a3⟩ := aj
  have nl : ∀ {β p}, Leads x β p → p ≠ j := fun hp h => tm.not_foll hp (h ▸ C.fj.1)
  have ry : ∀ {β p}, Leads x β p → y p = x p := fun hp => rest _ (nl hp)
  have el : rowOf col X l = rowOf col X j := by unfold rowOf; rw [C.hue.1]
  have el' : rowOf col X l' = rowOf col X j := by unfold rowOf; rw [C.hue.2]
  have g0 : ∀ {f}, Foll n (x f).1 → f ≠ j → gap col x X f = 0 ∧ gap col y X f = 0 := fun hf fj => by
    unfold gap; rw [rest _ fj, (C.rows _ hf fj).2]; exact ⟨sub_self _, sub_self _⟩
  have gx : gap col x X j ≤ 0 ∧ -(1 / 4) ≤ gap col x X j := by unfold gap; constructor <;> linarith
  have gy : gap col y X j ≤ gap col x X j ∧ -(1 / 4) ≤ gap col y X j := by unfold gap; constructor <;> linarith
  have only : ∀ {f}, Foll n (x f).1 → (gap col x X f ≠ 0 ∨ gap col y X f ≠ 0) → f = j := fun hf h => by
    by_contra fj; obtain ⟨h1, h2⟩ := g0 hf fj; exact h.elim (fun h => h h1) fun h => h h2
  have caller : ∀ β p, Leads x β p → Caller col x β p j := fun β p hp => ⟨C.fj.1, by rcases C.third β p hp with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [C.hue.1.symm, C.hue.2.symm], fun f hf hc => by
    by_cases fj : f = j
    · rw [fj]
    · refine absurd (hc.trans ?_) (C.rows f hf fj).1
      rcases C.third β p hp with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [C.hue.1, C.hue.2]⟩
  have wl : LeadDone col x y X b l ∨ LeadWaits x y X b l := by
    rcases pl with h | h
    · exact .inr ⟨Prod.ext hl h, ry C.lead⟩
    · exact .inl ⟨⟨j, C.fj.1, C.hue.1.symm⟩, Prod.ext hl (h.trans el.symm), ry C.lead⟩
  have wl' : gap col x X j = -(1 / 4) ∨ LeadWaits x y X b' l' := by
    rcases pl' with h | ⟨-, -, h⟩
    · exact .inr ⟨Prod.ext hl' h, ry C.lead'⟩
    · left; unfold gap; linarith
  refine ⟨.inr ⟨fun f hf => ?_, fun f hf h => ?_, fun f hf h => ?_, fun f hf h => ?_, fun β p hp => ?_, fun f hf h => ?_⟩, fun β p hp h => ?_⟩
  · by_cases fj : f = j
    · subst fj; exact ⟨hj, abs_le.2 ⟨gx.2, by linarith [gx.1]⟩, abs_le.2 ⟨gy.2, by linarith [gx.1, gy.1]⟩⟩
    · obtain ⟨h1, h2⟩ := g0 hf fj
      rw [h1, h2, rest f fj]; norm_num
  · obtain rfl := only hf (.inl h)
    have neg := lt_of_le_of_ne gx.1 h
    refine ⟨b', l', C.lead', caller _ _ C.lead', .inl ⟨neg, C.fj.2⟩, fun h' => ?_⟩
    nlinarith [gy.1]
  · obtain rfl := only hf (.inr h)
    have neg : gap col y X f < 0 := lt_of_le_of_ne (gy.1.trans gx.1) h
    refine ⟨b', l', C.lead', caller _ _ C.lead', .inl ⟨neg, C.fj.2⟩, fun h' => .inr ?_⟩
    refine wl'.resolve_left fun h1 => ?_
    have : gap col y X f = gap col x X f := by linarith [gy.1, gy.2]
    rw [this] at h'; nlinarith
  · obtain rfl := only hf (h.imp ne_of_gt ne_of_gt)
    exact absurd h (by push Not; exact ⟨gx.1, gy.1.trans gx.1⟩)
  · rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact wl.imp id .inl
    · rcases pl' with h | ⟨h1, h2, h3⟩
      · exact .inr (.inl ⟨Prod.ext hl' h, ry hp⟩)
      · have g : gap col x X j = -(1 / 4) := by unfold gap; linarith
        have yj : y j = x j := Prod.ext hj (by linarith)
        refine .inr (.inr (.inl ⟨hl', by rw [ry hp]; exact hl', by rw [ry hp, el']; exact h1, by rw [ry hp], h2, j, caller _ _ hp, yj, by rw [g, abs_neg]; norm_num, .inl ⟨by rw [g]; norm_num, C.fj.2⟩⟩))
  · obtain rfl := only hf h
    refine ⟨fun f' hf' h' => by rw [only hf' h'], fun β p hp => ?_⟩
    have : col p = col f := by rcases C.third β p hp with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [C.hue.1, C.hue.2]
    rw [this]; exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · refine absurd ?_ (h j C.fj.1)
    rcases C.third β p hp with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [C.hue.1.symm, C.hue.2.symm]

/-- **One good look of `l`**, on its base column, while `l'` is higher than its row: it stays. -/
theorem CalmAt.look (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (hl : (x l).1 = b) (hl' : rowOf col X j < (x l').2) (hI : InOrder col x x X) (hT : Turn col x l ρ z) :
    z = x l ∧ ((x l).2 = X ∨ (x l).2 = rowOf col X j) := by
  have h := SevenLastHeld.order_look tm hI hT rfl
  have up : Function.update x l z l = z := Function.update_self ..
  have ej : rowOf col X l = rowOf col X j := by unfold rowOf; rw [C.hue.1]
  have ej' : rowOf col X l' = rowOf col X j := by unfold rowOf; rw [C.hue.2]
  have base : ∀ {f s}, Foll n (x f).1 → Own b (x f).1 → x l = onWay b X (signalFor col x b X f) s → s = 0 ∧ x l = (b, X) := fun {f s} hf of ex => by
    have := calm_way_zero tm C.lead.1 hf of (by rw [← ex]; exact hl)
    rw [ex, this, onWay_zero]; exact ⟨rfl, rfl⟩
  rcases h.1 with ⟨S, -⟩ | F
  · obtain ⟨f, hf, of, s, s', -, -, s0, -, ex, ey, out, -⟩ := S.lead b l C.lead
    obtain ⟨h0, h1⟩ := base hf of ex
    rw [up] at ey
    have : s' = 0 := by
      by_contra h2
      exact out (by rw [h0]; exact lt_of_le_of_ne s0 (Ne.symm h2)) (C.rows f hf fun h => C.own tm (h ▸ of)).2
    rw [this, onWay_zero] at ey
    exact ⟨ey.trans h1.symm, .inl (by rw [h1])⟩
  · rcases F.lead b l C.lead with h | h | ⟨-, -, -, -, -, f, hc, -, h, tw⟩ | ⟨-, ⟨f, hf, of, s, s', s0, s1, -, ex, ey⟩ | ⟨h, -⟩⟩
    · rw [LeadDone, up] at h
      exact ⟨h.2.2, .inr (by rw [h.2.1, ← ej])⟩
    · rw [LeadWaits, up] at h
      exact ⟨h.2, .inl (by rw [h.1])⟩
    · exfalso
      obtain rfl : f = j := by
        by_contra fj
        exact (C.rows f hc.1 fj).1 (hc.2.1.trans C.hue.1)
      have pos : 0 < gap col x X f := tw.elim (fun h => absurd h.2 (C.own tm)) And.left
      have hd := F.own f C.fj.1 (.inl pos) b' l' C.lead' C.fj.2 ⟨C.fj.1, C.hue.2.symm, fun f' hf' hc' => by
        by_cases h : f' = f
        · rw [h]
        · exact absurd (hc'.trans C.hue.2) (C.rows f' hf' h).1⟩
      have := congrArg Prod.snd hd.2.1
      rw [ej'] at this; exact hl'.ne' this
    · obtain ⟨h0, h1⟩ := base hf of ex
      rw [up] at ey
      rw [show s' = 0 by linarith, onWay_zero] at ey
      exact ⟨ey.trans h1.symm, .inl (by rw [h1])⟩
    · exact absurd C.hue.1.symm (h j C.fj.1)

/-- **One good look of `l'`, strictly inside**: it stays, or `j` is exactly on its row and `l'` goes back on its way: not lower, and to `(b', X)` if it reaches its base column. -/
theorem CalmAt.back (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (off : (x l').1 ≠ b') (hI : InOrder col x x X) (hT : Turn col x l' ρ z) :
    z = x l' ∨ ((x j).2 = rowOf col X j ∧ (x l').2 ≤ z.2 ∧ z.2 ≤ X ∧ (z.1 = b' ↔ z.2 = X)) := by
  have h := SevenLastHeld.order_look tm hI hT rfl
  have up : Function.update x l' z l' = z := Function.update_self ..
  have rise : ∀ {f s s'}, Foll n (x f).1 → Own b' (x f).1 → 0 ≤ s' → s' ≤ s → s ≤ 1 → x l' = onWay b' X (signalFor col x b' X f) s → z = onWay b' X (signalFor col x b' X f) s' →
      (x l').2 ≤ z.2 ∧ z.2 ≤ X ∧ (z.1 = b' ↔ z.2 = X) := fun {f s s'} hf of s0 s1 s2 ex ey => by
    have low : (signalFor col x b' X f).2 ≤ X := by
      have := (tm.way_facts (col := col) (Ξ := X) C.lead'.1 hf of zero_le_one le_rfl).2.2.1
      rwa [onWay_one] at this
    refine ⟨?_, ?_, fun h1 => ?_, fun h1 => ?_⟩
    · rw [ex, ey]; unfold onWay; simp only; nlinarith
    · rw [ey]; exact (tm.way_facts C.lead'.1 hf of s0 (s1.trans s2)).2.2.1
    · rw [ey] at h1 ⊢
      rw [calm_way_zero tm C.lead'.1 hf of h1, onWay_zero]
    · rw [ey] at h1 ⊢
      rw [(tm.way_facts C.lead'.1 hf of s0 (s1.trans s2)).2.2.2.2.2.2 h1, onWay_zero]
  have hj := (show (x j).2 = rowOf col X j ∨ (rowOf col X j ≤ (x j).2 ∧ x l' = signalFor col x b' X j) from ?_)
  · rcases h.1 with ⟨S, -⟩ | F
    · obtain ⟨f, hf, of, s, s', t0, t1, s0, s1, ex, ey, out, back⟩ := S.lead b' l' C.lead'
      rw [up] at ey
      have pos : 0 < s := lt_of_le_of_ne t0 fun h => off (by rw [ex, ← h, onWay_zero])
      have one : x l' = signalFor col x b' X j → s = 1 ∧ f = j := fun h1 => by
        rw [ex, ← onWay_one b' X (signalFor col x b' X j)] at h1
        exact ray_one tm C.lead'.1 hf of C.fj.1 C.fj.2 pos t1 zero_le_one le_rfl h1
      rcases lt_trichotomy s s' with h1 | h1 | h1
      · exfalso
        have h2 := out h1
        obtain rfl : f = j := by_contra fun fj => h2 (C.rows f hf fj).2
        have := (one (hj.resolve_left h2).2).1
        linarith
      · exact .inl (by rw [ey, ← h1, ex])
      · refine .inr ⟨?_, rise hf of s0 h1.le t1 ex ey⟩
        rcases hj with h2 | ⟨-, h2⟩
        · exact h2
        · rw [← (one h2).2]; exact back h1
    · rcases F.lead b' l' C.lead' with h | h | h | ⟨hr, ⟨f, hf, of, s, s', s0, s1, s2, ex, ey⟩ | ⟨h, -⟩⟩
      · exact absurd (congrArg Prod.fst h.2.1) off
      · exact absurd (congrArg Prod.fst h.1) off
      · exact absurd h.1 off
      · rw [up] at ey
        exact .inr ⟨(hr j C.fj.1).1, rise hf of s0 s1 s2 ex ey⟩
      · exact absurd C.hue.2.symm (h j C.fj.1)
  · rcases hI.1 with ⟨S, -⟩ | F
    · rcases (S.foll j C.fj.1).2 with ⟨-, h | h⟩ | ⟨h, -, -, β, P, hP, op, h', -⟩
      · linarith [C.strip.2, calm_row col X j]
      · exact .inl h
      · obtain rfl := own_unique C.lead'.1 hP.1 (tm.onCol C.fj.1) C.fj.2 op
        obtain rfl := tm.lead_one C.lead' hP
        exact .inr ⟨h, h'⟩
    · rcases F.lead b' l' C.lead' with h | h | h | ⟨h, -⟩
      · exact absurd (congrArg Prod.fst h.2.1) off
      · exact absurd (congrArg Prod.fst h.1) off
      · exact absurd h.1 off
      · exact .inl (h j C.fj.1).1

end state

section why

open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenOver (HomeX WaitX)
open SevenLastFalls (Views)
open SevenLooseHalt (inner_of)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β ρ : ℝ} {i : Fin n} {z : ℝ × ℝ}

/-- **One look of a follower, with its reason**: `SevenLastDown.look_why`, saying more of the case `1/4` above the row, namely that a called leader of the own half is on its row.  The proof is the one given there. -/
theorem calm_look_why (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) a) + s - (x i).2) ∧
      ((s = -(1 / 4) ∧ (∃ β p, Leads x β p ∧ col p = a ∧ Own β (x i).1 ∧ (x p).2 ≠ row X (rk (palette col) a) ∧ SevenLastDown.Closest x col a i β) ∧
          ∀ β q, Leads x β q → col q < a → (x q).2 = row X (rk (palette col) (col q))) ∨
        (s = 1 / 4 ∧ ∀ β p, Leads x β p → col p = a → Own β (x i).1 → SevenLastDown.Closest x col a i β → (x p).2 = row X (rk (palette col) a)) ∨
        (s = 0 ∧ ((∃ β q, Leads x β q ∧ col q < a ∧ (x q).2 ≠ row X (rk (palette col) (col q))) ∨
          ∀ β p, Leads x β p → col p = a → SevenLastDown.Closest x col a i β → (x p).2 = row X (rk (palette col) a)))) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := inner_of h hi
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  obtain ⟨b₀, hb₀⟩ := Team.base_ex n
  obtain ⟨l₀, hl₀⟩ := h.lead_ex hb₀
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu', -⟩⟩ | ⟨-, ⟨-, H, hW, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact .inl (stay ht)
  · exact absurd hu hu'
  · exfalso
    have := (((SevenOver.waitAt_iff hA).1 hW).1 b₀ l₀ hl₀).1
    rw [home b₀ l₀ hl₀, SevenOver.offs_self] at this
    norm_num at this
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, a, ha, X, hRd, hS⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨b', hb', q, hq, hn, X, k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    have h1 := home b' l' ⟨hb', wide_of_near hn⟩
    have hs1 : lower (x i).2 x l' = _ := hs1
    have hs1 := congrArg Prod.fst hs1
    exact SevenMixed.sig_off hb' (h.onCol hg) hog hg k1 k2 (hs1.symm.trans h1)
  · exact .inl (stay ht)
  swap
  · exact .inl (stay ht)
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), a) Q := ⟨_, rfl⟩
  rw [← hWd] at hRd hS
  obtain ⟨⟨⟨-, hP, -⟩, -⟩, -, -⟩ := hRd
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ W := fun hf => by
    rw [hWd]; exact Finset.mem_insert_of_mem (hQ.mem hf)
  have own : (((x i).1, (0 : ℝ)), a) ∈ W := by rw [hWd]; exact Finset.mem_insert_self _ _
  have offs : ∀ f, off (palette col) X (lower (x i).2 x f, col f) = gap col x (X + (x i).2) f := fun f => by
    unfold off gap rowOf row lower; ring
  have offi : off (palette col) X (((x i).1, (0 : ℝ)), a) = (x i).2 - row (X + (x i).2) (rk (palette col) a) := by
    unfold off row; ring
  have needs : ∀ β, Needs n (palette col) W X (x i).1 a β → ∃ p, Leads x β p ∧ col p = a ∧ (x p).2 ≠ row (X + (x i).2) (rk (palette col) a) ∧
      ∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β| := by
    rintro β ⟨hβ, hcl, q, hq, q1, q2, q3⟩
    have hq' := hq
    rw [hWd] at hq'
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · have q1 : (x i).1 = β := q1
      exact absurd (by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num) (hi β hβ)
    · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq'
      have q1 : (x p).1 = β := q1
      have q3 : (x p).2 - (x i).2 ≠ row X (rk (palette col) a) := q3
      exact ⟨p, ⟨hβ, by rw [q1]; exact wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)⟩, q2, fun h => q3 (by rw [h]; unfold row; ring),
        fun k hk hf hc => hcl _ (mem hk) hf hc⟩
  have back : ∀ β p, Leads x β p → col p = a → (x p).2 ≠ row (X + (x i).2) (rk (palette col) a) → (∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) →
      Needs n (palette col) W X (x i).1 a β := fun β p hp hc hne hk => by
    have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
    refine ⟨hp.1, fun q hq hf hqc => ?_, _, mem hpi, home β p hp, hc, fun h => hne ?_⟩
    · rw [hWd] at hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact le_rfl
      · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
        by_cases ji : j = i
        · subst ji; exact le_rfl
        · exact hk j ji hf hqc
    · have h : (x p).2 - (x i).2 = row X (rk (palette col) a) := h
      unfold row at h ⊢; linarith
  have low : LowerOff n (palette col) W X a ↔ ∃ β q, Leads x β q ∧ col q < a ∧ (x q).2 ≠ row (X + (x i).2) (rk (palette col) (col q)) := by
    constructor
    · rintro ⟨β, hβ, q, hq, q1, q2, q3⟩
      rw [hWd] at hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact absurd q1 (hi β hβ)
      · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq
        have q3 : (x p).2 - (x i).2 ≠ row X (rk (palette col) (col p)) := q3
        exact ⟨β, p, ⟨hβ, wide_of_near q1⟩, q2, fun h => q3 (by rw [h]; unfold row; ring)⟩
    · rintro ⟨β, p, hp, q2, q3⟩
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      refine ⟨β, hp.1, _, mem hpi, h.lead_near hp, q2, fun h => q3 ?_⟩
      have h : (x p).2 - (x i).2 = row X (rk (palette col) (col p)) := h
      unfold row at h ⊢; linarith
  have aim : ∀ s, t.2 = row X (rk (palette col) a) + s → z.2 = (x i).2 + β * (row (X + (x i).2) (rk (palette col) a) + s - (x i).2) := by
    intro s hd
    rw [hz]
    show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _
    rw [hd]
    unfold row; ring
  rcases hS with ⟨-, ht⟩ | ⟨hLg, hS⟩
  · exact .inl (stay ht)
  have hLg : Legit n (palette col) W X := by_contra fun h => hLg ⟨ho, h⟩
  have V : Views col x i a (X + (x i).2) := by
    refine ⟨ha, fun f hfi hf => ?_, ?_⟩
    · have h1 := hP _ (mem hfi) hf
      rw [offs f] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = col f := hLg _ (mem hfi) hf β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offs f] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc, fun hc => hC.2.1 _ own hi hc⟩
    · have h1 := hP _ own hi
      rw [offi] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = a := hLg _ own hi β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offi] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc⟩
  rcases hS with ⟨⟨⟨β', hN⟩, nL⟩, ⟨-, ⟨⟨β'', hN', hO⟩, ht⟩ | ⟨nO, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨nN, ht⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := needs β'' hN'
    exact .inr ⟨a, _, V, β, -(1 / 4), b0, b1, aim _ (by rw [ht]; ring), .inl ⟨rfl, ⟨β'', p, h1, h2, hO, h3, h4⟩, fun β q hq hc => by_contra fun h => nL (low.2 ⟨β, q, hq, hc, h⟩)⟩⟩
  · exact .inr ⟨a, _, V, β, 1 / 4, b0, b1, aim _ (by rw [ht]), .inr (.inl ⟨rfl, fun β p hp hc hw hk => by_contra fun h => nO ⟨β, back β p hp hc h hk, hw⟩⟩)⟩
  · exact .inl (stay ht)
  · refine .inr ⟨a, _, V, β, 0, b0, b1, aim _ (by rw [ht, add_zero]), .inr (.inr ⟨rfl, ?_⟩)⟩
    by_cases hL : LowerOff n (palette col) W X a
    · exact .inl (low.1 hL)
    · exact .inr fun β p hp hc hk => by_contra fun h => nN ⟨⟨β, back β p hp hc h hk⟩, hL⟩

end why

/-! ## 2. One good view of a leader, whatever own colour it takes -/

section view

open Service (InOrder)
open SevenMixed (Turn Snd)
open SevenOver (HomeX WaitX)
open SevenLastBadInside (Shown)
open SevenSeenInside (seenBy)
open SevenLastFalls (Views)

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {a : Fin m} {f g i j k k' l l' p q : Fin n} {b b' β γ X Ξ ρ : ℝ} {z : ℝ × ℝ}

theorem calm_seen (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (p : Fin n) (a : Fin m) : seenBy col x p a = Shown x (fun j => if j = p then a else col j) 0 := by
  unfold Shown
  refine Finset.image_congr fun j _ => ?_
  simp only [sub_zero]

/-- **The level of a final phase is `X`**: two followers of the half of `l` are exactly on their rows under `X`. -/
theorem CalmAt.final_level (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (ho : ¬ Odd n) (hk : Foll n (x k).1 ∧ Own b (x k).1) (hk' : Foll n (x k').1 ∧ Own b (x k').1) (ne : k ≠ k')
    (cf : ∀ f, Foll n (x f).1 → c f = col f) (hI : InFinal n (palette col) (Shown x c 0) Ξ) : Ξ = X := by
  have kj : ∀ {k}, Own b (x k).1 → k ≠ j := fun ok h => C.own tm (h ▸ ok)
  have r := (C.rows k hk.1 (kj hk.2)).2
  have r' := (C.rows k' hk'.1 (kj hk'.2)).2
  rcases lt_trichotomy Ξ X with h | h | h
  · refine absurd hI (SevenLastHomeInPerchNear.near_pair_shut (X := X) tm ho (by linarith) cf ne hk.1 hk'.1 r.ge r'.ge fun β P β' P' hP hP' w w' => ?_)
    rcases C.third β P hP with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd (h ▸ hk.2) w
    rcases C.third β' P' hP' with ⟨h', -⟩ | ⟨h', -⟩
    · exact absurd (h' ▸ hk'.2) w'
    · rw [h, h']
  · exact h
  · have low : ∀ {k}, (x k).2 = rowOf col X k → (x k).2 < rowOf col Ξ k := fun e' => by rw [e']; unfold rowOf row; linarith
    exact absurd (.inr hI) (SevenLastHomeInPerchNear.near_two_shut (X := Ξ) tm ho (by linarith) cf C.lead.1 ne hk hk' (low r) (low r'))

/-- What a final phase says of `j` off its row: `l'` is done if `j` is above it. -/
theorem CalmAt.turn (C : CalmAt x col b b' l l' j X) (cf : ∀ f, Foll n (x f).1 → c f = col f) (hI : InFinal n (palette col) (Shown x c 0) X) (cl' : c l' = col j) (up : 0 < gap col x X j) : (x l').2 = rowOf col X j := by
  have h0 : gap col x (X + 0) j = gap col x X j := by rw [add_zero]
  obtain ⟨h1, h2⟩ := hI.1 _ (Shown.mem j) C.fj.1
  have ho : off (palette col) X (((x j).1, (x j).2 - 0), c j) = gap col x X j := by
    unfold off gap rowOf; rw [cf j C.fj.1]; simp only [sub_zero]
  obtain ⟨-, -, turn⟩ := h2 (by rw [ho]; exact up.ne')
  have := (turn b' C.lead'.1 _ (Shown.mem l') C.lead'.2).1 (by rw [ho]; exact up) C.fj.2 (by simp only [cf j C.fj.1, cl']) ?_
  · have h : (x l').2 - 0 = X - ((rk (palette col) (c l') : ℝ) + 1 / 2) := this.2.2
    rw [cl'] at h
    unfold rowOf row; linarith
  · intro q hq hf hc
    obtain ⟨g, rfl⟩ := Shown.ex hq
    simp only [cf j C.fj.1, cf g hf] at hc
    by_cases gj : g = j
    · rw [gj]
    · exact absurd hc (C.rows g hf gj).1

/-- Each present colour is the colour of a follower. -/
theorem CalmAt.colour (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (ha : a ∈ palette col) : ∃ f, Foll n (x f).1 ∧ col f = a := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  rcases tm.foll_or i with h | ⟨β, h⟩
  · exact ⟨i, h, rfl⟩
  · refine ⟨j, C.fj.1, ?_⟩
    rcases C.third β i h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [C.hue.1.symm, C.hue.2.symm]

/-- **The level of a good view of either leader `p` is `X`**, if `l` is on its base column and `l'` not lower than `X - 1/3`: the places are those of a service, or `p` sees a final phase. -/
theorem CalmAt.reads (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (ho : ¬ Odd n) (hk : Foll n (x k).1 ∧ Own b (x k).1) (hk' : Foll n (x k').1 ∧ Own b (x k').1) (ne : k ≠ k')
    (hl : (x l).1 = b) (high : X - 1 / 3 ≤ (x l').2) (hp : Leads x β p) (hS : Snd col x p) :
    (Serve col x x X ∧ InOrder col x x X) ∨ ∃ a ∈ palette col, InFinal n (palette col) (seenBy col x p a) X := by
  have nl : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf h => tm.not_foll hp (h ▸ hf)
  obtain ⟨a, ha, -, Ξ, hI⟩ := id hS
  have hI : InService n (palette col) (seenBy col x p a) Ξ ∨ InFinal n (palette col) (seenBy col x p a) Ξ := hI
  rcases hI with hI | hI
  · obtain ⟨S, Or⟩ := SevenSeenService.serve_of tm hp hI
    have hO : InOrder col x x Ξ := ⟨.inl ⟨S, Or⟩, SevenSeenService.serve_notLow tm S⟩
    obtain rfl := C.level tm hl high hO
    exact .inl ⟨S, hO⟩
  · have hI' := hI
    rw [calm_seen] at hI'
    obtain rfl := C.final_level tm ho hk hk' ne (fun f hf => ite_eq_right (nl hf)) hI'
    exact .inr ⟨a, ha, hI⟩

/-- **The place of a leader `q` on its base column in a final phase that `p` sees**, `q` being shown with the colour `d`: on the row of `d`, at `X`, or called by `j`. -/
theorem CalmAt.place (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (hp : Leads x β p) (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x p a) X) (hq : Leads x γ q) (hx : (x q).1 = γ) :
    (∃ f, Foll n (x f).1 ∧ col f = (if q = p then a else col q) ∧ (x q).2 = rowOf col X f) ∨ (x q).2 = X ∨
      ((rowOf col X j ≤ (x q).2 ∧ (x q).2 ≤ X) ∧ col j = (if q = p then a else col q) ∧ ((Own γ (x j).1 ∧ gap col x X j = -(1 / 4)) ∨ (¬ Own γ (x j).1 ∧ gap col x X j = 1 / 4))) := by
  have nl : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf h => tm.not_foll hp (h ▸ hf)
  rcases SevenSeenOver.home_place tm (fun f hf => nl hf) hI hq hx with ⟨h, f, hf, hc⟩ | h | ⟨h1, h2, f, hf, hc, hC, hg⟩ | ⟨h, -⟩
  · rw [ite_eq_right (nl hf)] at hc
    exact .inl ⟨f, hf, hc, by rw [h, ← hc]; rfl⟩
  · exact .inr (.inl h)
  · rw [ite_eq_right (nl hf)] at hc hC hg
    have eo : off (palette col) X (x f, col f) = gap col x X f := by unfold off gap rowOf; rfl
    have hC := hC.2.2
    rw [eo] at hg hC
    obtain rfl : f = j := by
      by_contra fj
      unfold gap at hg; rw [(C.rows f hf fj).2] at hg; norm_num at hg
    refine .inr (.inr ⟨⟨by rw [← hc] at h1; exact h1, h2⟩, hc, ?_⟩)
    rcases hC with ⟨h, o⟩ | ⟨h, o⟩
    · exact .inl ⟨o, by rw [abs_of_neg h] at hg; linarith⟩
    · exact .inr ⟨o, by rwa [abs_of_pos h] at hg⟩
  · exfalso
    obtain ⟨f, hf, hc⟩ := C.colour tm (a := if q = p then a else col q) (by split_ifs; exacts [ha, mem_palette col q])
    exact h f hf (by rw [ite_eq_right (nl hf)]; exact hc)

/-- **A good look of `l`, resting on its base column while `l'` is higher than its row: it stays.** -/
theorem CalmAt.stays (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (hc : Settle.Cells x e) (n6 : 6 ≤ n) (ho : ¬ Odd n) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H)
    (hk : Foll n (x k).1 ∧ Own b (x k).1) (hk' : Foll n (x k').1 ∧ Own b (x k').1) (ne : k ≠ k') (hl : (x l).1 = b) (high : X - 1 / 3 ≤ (x l').2) (hT : Turn col x l ρ z) (hS : Snd col x l) :
    z = x l := by
  have r := calm_row col X j
  have ll : l' ≠ l := fun h => C.ne (tm.lead_base C.lead (h ▸ C.lead'))
  have nl : ∀ {f}, Foll n (x f).1 → f ≠ l := fun hf h => tm.not_foll C.lead (h ▸ hf)
  rcases C.reads tm ho hk hk' ne hl high C.lead hS with ⟨-, hO⟩ | ⟨a, ha, hI⟩
  · exact (C.look tm hl (by linarith) hO hT).1
  have hex := SevenLooseInner.row_ex tm hc n6 ho C.lead hI
  have hI' := hI
  rw [calm_seen] at hI'
  obtain ⟨d, hd, hN, -⟩ := id hS
  have noj : a = col j → gap col x X j ≠ 1 / 4 := fun e1 g1 => by
    have := C.turn (fun f hf => ite_eq_right (nl hf)) hI' ((ite_eq_right ll).trans C.hue.2) (by rw [g1]; norm_num)
    linarith
  obtain ⟨zt, γ, -, -, ez, -, h⟩ := SevenSeenOver.lead_go tm ho C.lead hT hH hW (fun b l hl => (hN b hl.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) hl.2).2) ha hI hex
  have stay : zt = x l → z = x l := fun h => by rw [ez, h]; unfold partWay; ext <;> simp
  rcases h with ⟨h | ⟨β, P, hP, hb, h⟩, -⟩ | ⟨-, z1, ⟨f, hf, h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨h, h'⟩⟩⟩
  · exact absurd hl h
  · obtain ⟨-, rfl⟩ := (C.third β P hP).resolve_left fun h => hb h.1
    exact absurd C.hue.2.symm (h j C.fj.1)
  · exfalso
    obtain rfl : f = j := by
      by_contra fj
      have g0 : gap col x X f = 0 := by unfold gap; rw [(C.rows f hf fj).2]; ring
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [g0] at h <;> norm_num at h
    have g1 := (h.resolve_left fun h => C.own tm h.1).2
    have := C.turn (fun f hf => ite_eq_right (nl hf)) hI' ((ite_eq_right ll).trans C.hue.2) (by rw [g1]; norm_num)
    linarith
  · exact stay h
  · rcases C.place tm C.lead ha hI C.lead hl with ⟨f, hf, -, h1⟩ | h1 | ⟨-, h1, h2⟩
    · exact absurd h1 (h' _ (rk_pos (mem_palette col f)) (rk_le _ _))
    · exact stay (Prod.ext (z1.trans hl.symm) (h.trans h1.symm))
    · rw [ite_eq_left rfl] at h1
      exact absurd (h2.resolve_left fun h => C.own tm h.1).2 (noj h1.symm)

/-- **A good look of `l'` off its base column: the places are orderly.** -/
theorem CalmAt.good_off (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (ho : ¬ Odd n) (hk : Foll n (x k).1 ∧ Own b (x k).1) (hk' : Foll n (x k').1 ∧ Own b (x k').1) (ne : k ≠ k')
    (hl : (x l).1 = b) (high : X - 1 / 3 ≤ (x l').2) (off' : (x l').1 ≠ b') (hS : Snd col x l') : InOrder col x x X := by
  have nl : ∀ {f}, Foll n (x f).1 → f ≠ l' := fun hf h => tm.not_foll C.lead' (h ▸ hf)
  have ll : l ≠ l' := fun h => C.ne (tm.lead_base C.lead (h ▸ C.lead'))
  rcases C.reads tm ho hk hk' ne hl high C.lead' hS with ⟨-, h⟩ | ⟨a, ha, hI⟩
  · exact h
  have mem : ∀ j, (x j, if j = l' then a else col j) ∈ seenBy col x l' a := fun j => Finset.mem_image_of_mem (fun i => (x i, if i = l' then a else col i)) (Finset.mem_univ j)
  obtain ⟨all, R⟩ : (∀ q ∈ seenBy col x l' a, Foll n q.1.1 → Right (palette col) X q) ∧ Reach n (palette col) (seenBy col x l' a) b' X (x l') := by
    rcases hI.2 b' C.lead'.1 _ (mem l') C.lead'.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, h1 | ⟨-, h1, -⟩⟩
    · exact absurd h off'
    · exact absurd (congrArg Prod.fst h) off'
    · exact absurd h off'
    · exact ⟨h, h1⟩
    · exact absurd h1 off'
  have g0 : ∀ f, Foll n (x f).1 → gap col x X f = 0 := fun f hf => by
    have h : (x f).2 = row X (rk (palette col) (if f = l' then a else col f)) := all _ (mem f) hf
    rw [ite_eq_right (nl hf)] at h
    unfold gap rowOf; rw [h]; ring
  have way : ∃ f, Foll n (x f).1 ∧ Own b' (x f).1 ∧ ∃ s s' : ℝ, 0 ≤ s' ∧ s' ≤ s ∧ s ≤ 1 ∧ x l' = onWay b' X (signalFor col x b' X f) s ∧ x l' = onWay b' X (signalFor col x b' X f) s' := by
    rcases R with h | ⟨q, hq, hf, hw, ⟨s, s0, s1, e1, e2⟩, -⟩
    · exact absurd (congrArg Prod.fst h) off'
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq
      have hf : Foll n (x f).1 := hf
      have eq : sigOf n (palette col) b' X (x f, if f = l' then a else col f) = signalFor col x b' X f := by rw [ite_eq_right (nl hf)]; rfl
      have e1 : (x l').1 - b' = s * ((sigOf n (palette col) b' X (x f, if f = l' then a else col f)).1 - b') := e1
      have e2 : (x l').2 - X = s * ((sigOf n (palette col) b' X (x f, if f = l' then a else col f)).2 - X) := e2
      rw [eq] at e1 e2
      have h : x l' = onWay b' X (signalFor col x b' X f) s := Prod.ext (by unfold onWay; simp only; linarith) (by unfold onWay; simp only; linarith)
      exact ⟨f, hf, hw, s, s, s0, le_rfl, s1, h, h⟩
  have pl : LeadDone col x x X b l ∨ LeadWaits x x X b l := by
    have el : rowOf col X l = rowOf col X j := by unfold rowOf; rw [C.hue.1]
    rcases C.place tm C.lead' ha hI C.lead hl with ⟨f, hf, hc, h⟩ | h | ⟨-, -, ⟨-, h⟩ | ⟨-, h⟩⟩
    · rw [ite_eq_right ll] at hc
      exact .inl ⟨⟨f, hf, hc⟩, Prod.ext hl (by rw [h]; unfold rowOf; rw [hc]), rfl⟩
    · exact .inr ⟨Prod.ext hl h, rfl⟩
    · rw [g0 j C.fj.1] at h; norm_num at h
    · rw [g0 j C.fj.1] at h; norm_num at h
  refine ⟨.inr ⟨fun f hf => ⟨rfl, by rw [g0 f hf]; norm_num, by rw [g0 f hf]; norm_num⟩, fun f hf h => absurd (g0 f hf) h, fun f hf h => absurd (g0 f hf) h,
    fun f hf h => absurd h (by rw [g0 f hf]; simp), fun β p hp => ?_, fun f hf h => absurd h (by rw [g0 f hf]; simp)⟩, fun β p hp h => ?_⟩
  · rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact pl.imp id .inl
    · exact .inr (.inr (.inr ⟨fun f hf => ⟨by have := g0 f hf; unfold gap at this; linarith, rfl⟩, .inl way⟩))
  · refine absurd ?_ (h j C.fj.1)
    rcases C.third β p hp with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [C.hue.1.symm, C.hue.2.symm]

/-- **A good look of `l'` on its base column**, not lower than `X - 1/3`, and not at `X` if `j` is above its row: it is at `X`, or `j` is exactly `1/4` under its row; and `l` is at `X` or at its row. -/
theorem CalmAt.good_on (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (ho : ¬ Odd n) (hk : Foll n (x k).1 ∧ Own b (x k).1) (hk' : Foll n (x k').1 ∧ Own b (x k').1) (ne : k ≠ k')
    (hl : (x l).1 = b) (high : X - 1 / 3 ≤ (x l').2) (hl' : (x l').1 = b') (low : rowOf col X j < (x j).2 → (x l').2 < X) (hS : Snd col x l') :
    ((x l).2 = X ∨ (x l).2 = rowOf col X j) ∧ (x j).2 ≤ rowOf col X j ∧ ((x l').2 = X ∨ (rowOf col X j ≤ (x l').2 ∧ (x l').2 ≤ X ∧ (x j).2 = rowOf col X j - 1 / 4)) := by
  have ll : l ≠ l' := fun h => C.ne (tm.lead_base C.lead (h ▸ C.lead'))
  have top : (x l').2 = X → (x j).2 ≤ rowOf col X j := fun h => not_lt.1 fun h' => (low h').ne h
  rcases C.reads tm ho hk hk' ne hl high C.lead' hS with ⟨S, -⟩ | ⟨a, ha, hI⟩
  · have at_top : ∀ {β p}, Leads x β p → (x p).1 = β → (x p).2 = X := fun {β p} hp h => by
      obtain ⟨f, hf, of, s, -, -, -, -, -, ex, -⟩ := S.lead β p hp
      have := calm_way_zero tm hp.1 hf of (by rw [← ex]; exact h)
      rw [ex, this, onWay_zero]
    exact ⟨.inl (at_top C.lead hl), top (at_top C.lead' hl'), .inl (at_top C.lead' hl')⟩
  have pl' : (x l').2 = X ∨ (rowOf col X j ≤ (x l').2 ∧ (x l').2 ≤ X ∧ (x j).2 = rowOf col X j - 1 / 4) := by
    rcases C.place tm C.lead' ha hI C.lead' hl' with ⟨f, -, -, h⟩ | h | ⟨h, -, ⟨-, g⟩ | ⟨h', -⟩⟩
    · have := calm_row col X f; linarith
    · exact .inl h
    · exact .inr ⟨h.1, h.2, by unfold gap at g; linarith⟩
    · exact absurd C.fj.2 h'
  have hj : (x j).2 ≤ rowOf col X j := pl'.elim top fun h => by linarith [h.2.2]
  refine ⟨?_, hj, pl'⟩
  rcases C.place tm C.lead' ha hI C.lead hl with ⟨f, hf, hc, h⟩ | h | ⟨-, -, ⟨h, -⟩ | ⟨-, g⟩⟩
  · rw [ite_eq_right ll] at hc
    exact .inr (by rw [h]; unfold rowOf; rw [hc, C.hue.1])
  · exact .inl h
  · exact absurd h (C.own tm)
  · unfold gap at g; linarith

/-- **`l` on its base column under the row of `j`, and no follower has a later rank: `l` has no good view**, wherever `l'` is. -/
theorem CalmAt.sunk (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (ho : ¬ Odd n) (hk : Foll n (x k).1 ∧ Own b (x k).1) (hk' : Foll n (x k').1 ∧ Own b (x k').1) (ne : k ≠ k')
    (hl : (x l).1 = b) (lo : (x l).2 < rowOf col X j) (last : ∀ f, Foll n (x f).1 → f ≠ j → rowOf col X j ≤ rowOf col X f) : ¬ Snd col x l := by
  intro hS
  have nl : ∀ {f}, Foll n (x f).1 → f ≠ l := fun hf h => tm.not_foll C.lead (h ▸ hf)
  have last' : ∀ f, Foll n (x f).1 → rowOf col X j ≤ rowOf col X f := fun f hf => by
    by_cases fj : f = j
    · rw [fj]
    · exact last f hf fj
  obtain ⟨a, ha, -, Ξ, hI⟩ := hS
  have hI : InService n (palette col) (seenBy col x l a) Ξ ∨ InFinal n (palette col) (seenBy col x l a) Ξ := hI
  rcases hI with hI | hI
  · obtain ⟨S, -⟩ := SevenSeenService.serve_of tm C.lead hI
    have top : (x l).2 = Ξ := by
      obtain ⟨f, hf, of, s, -, -, -, -, -, ex, -⟩ := S.lead b l C.lead
      have := calm_way_zero tm C.lead.1 hf of (by rw [← ex]; exact hl)
      rw [ex, this, onWay_zero]
    have kj : k ≠ j := fun h => C.own tm (h ▸ hk.2)
    have r := (C.rows k hk.1 kj).2
    have r1 := last k hk.1 kj
    rcases (S.foll k hk.1).2 with ⟨-, h | h⟩ | ⟨-, -, h, -⟩
    · linarith
    · have := calm_row col Ξ k; linarith
    · linarith
  · have hI' := hI
    rw [calm_seen] at hI'
    obtain rfl := C.final_level tm ho hk hk' ne (fun f hf => ite_eq_right (nl hf)) hI'
    have r := calm_row col Ξ j
    rcases C.place tm C.lead ha hI C.lead hl with ⟨f, hf, -, h⟩ | h | ⟨h, -⟩
    · linarith [last' f hf]
    · linarith
    · linarith [h.1]

/-- **One look of `j` with both leaders on their base columns**, `l'` not on its row: it does not rise. -/
theorem CalmAt.sinks (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (high : rowOf col X j < (x l').2) (hY : ∀ a Y, Views col x j a Y → Y = X)
    (hT : Turn col x j ρ z) : z.2 ≤ (x j).2 := by
  rcases calm_look_why tm ho C.fj.1 hT home with h | ⟨a, Y, V, β, s, g0, g1, ez, hs⟩
  · rw [h]
  obtain rfl := hY a Y V
  obtain rfl := SevenLastHomeInUnmarked.own_colour V.mem C.strip V.own.1
  have cl : SevenLastDown.Closest x col (col j) j b' := fun f fj hf hc => absurd hc (C.rows f hf fj).1
  have ez : z.2 = (x j).2 + β * (rowOf col Y j + s - (x j).2) := ez
  have no : (x l').2 ≠ row Y (rk (palette col) (col j)) := high.ne'
  rcases hs with ⟨rfl, -⟩ | ⟨-, h⟩ | ⟨-, ⟨β', q, hq, hc, -⟩ | h⟩
  · rw [ez]; nlinarith [mul_nonneg g0 (by linarith [C.strip.1] : 0 ≤ (x j).2 - (rowOf col Y j + -(1 / 4)))]
  · exact absurd (h b' l' C.lead' C.hue.2 C.fj.2 cl) no
  · rcases C.third β' q hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd C.hue.1 hc.ne
    · exact absurd C.hue.2 hc.ne
  · exact absurd (h b' l' C.lead' C.hue.2 cl) no

/-- A follower exactly on its row that reads the level `X`, while no leader has its colour, does not rise. -/
theorem calm_read (R : SevenLastHomeInMarks.Reading x col g X z) (hY : ∀ a Y, Views col x g a Y → X ≤ Y) (hg : (x g).2 = rowOf col X g) (no : ∀ β P, Leads x β P → col P ≠ col g) : z.2 ≤ (x g).2 := by
  obtain ⟨a, Y, γ, s, V, ⟨-, h1⟩, ⟨g0, -⟩, ez, -, hs⟩ := R
  obtain rfl := le_antisymm h1 (hY a Y V)
  obtain rfl := SevenLastHomeInUnmarked.own_colour V.mem ⟨by linarith, by linarith⟩ V.own.1
  have s0 : s ≤ 0 := not_lt.1 fun h => by
    obtain ⟨β, p, hp, hc, -⟩ := hs h
    exact no β p hp hc
  have ez : z.2 = (x g).2 + γ * (rowOf col Y g + s - (x g).2) := ez
  rw [ez, hg]; nlinarith [mul_nonneg g0 (neg_nonneg.2 s0)]

end view

/-! ## 3. One event -/

section event

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLastFalls (Views)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenLastManyEightRest (Off restEpochs)
open SevenLastHomeInPerchThree (Up Held row_deep)
open SevenLastHomeInUnmarked (look_called)
open SevenLastHomeInStalled (in_team)
open SevenLastHomeInPerchUnclear (unclear_home)
open SevenLastHomeInPerchNear (NearCore NearLow near_run near_above_shut)
open SevenLastHomeInPerchClose (Strange strange_shut strange_at)
open SevenLastBadInside (Shown)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ R : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k k' : Fin w.1.n} {q : Prop} {t T N J : ℕ}

/-- **A state in order is over** (the proof of `SevenLastManyEightParted.parted_over_of_order`, whose file is not imported here). -/
theorem calm_over (D : Duo r α c e b b' l l') (h : Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (tgt r α c t) X) : Over r α c t :=
  .inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β q hq =>
    ((Five.orderly_sound h.1 h.2.1).1 β hq.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)) hq.2).1, X, h.2⟩)

/-- A follower's target is in its column. -/
theorem calm_col (D : Duo r α c e b b' l l') (hg : Inner w.1.n (plc r α c t g).1) : (tgt r α c t g).1 = (plc r α c t g).1 := by
  have hc : Settle.Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
  rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells t) hc hg), Settle.inner_at D.n5 (D.cells t) hg]

/-- **The state that is followed.**  Every follower but `j` rests exactly on its row; `l` and its target are on its base column, `l` does not rise, and it rests, or it sinks from below `X` and no follower has a later rank than `j` (`last`);
and `l` aims under the row of `j`, or `l'` is up, `j` does not rise, and as long as `j` is above its row the target of `l'` is under `X`. -/
structure CalmRun (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (q : Prop) (X φ : ℝ) (t : ℕ) : Prop where
  core : ∀ k, Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → NearCore r α c b b' l l' j k q X φ t
  hue : w.1.col l = w.1.col j ∧ w.1.col l' = w.1.col j
  rows : ∀ g, Inner w.1.n (plc r α c t g).1 → g ≠ j → w.1.col g ≠ w.1.col j ∧ (plc r α c t g).2 = rowOf w.1.col X g ∧ (tgt r α c t g).2 = rowOf w.1.col X g
  base : (plc r α c t l).1 = b ∧ (tgt r α c t l).1 = b
  inn : offs b' (plc r α c t l').1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0
  sink : (tgt r α c t l).2 ≤ (plc r α c t l).2 ∧ (tgt r α c t l = plc r α c t l ∨ (plc r α c t l).2 < X)
  last : rowOf w.1.col X j ≤ (tgt r α c t l).2 ∨ ∀ g, Inner w.1.n (plc r α c t g).1 → g ≠ j → rowOf w.1.col X j ≤ rowOf w.1.col X g
  mode : (tgt r α c t l).2 < rowOf w.1.col X j ∨ ((X - 1 / 3 ≤ (plc r α c t l').2 ∧ X - 1 / 3 ≤ (tgt r α c t l').2) ∧ φ ≤ (plc r α c t l').2 ∧ φ ≤ (tgt r α c t l').2) ∧
    (tgt r α c t j).2 ≤ (plc r α c t j).2 ∧ (rowOf w.1.col X j < (plc r α c t j).2 → (tgt r α c t l').2 < X)

theorem CalmRun.out (S : CalmRun r α c b b' l l' j q X φ t) (D : Duo r α c e b b' l l') : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
  rintro ⟨β, P, hP, h⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [S.base.1, offs_base D.b0] at h; exact lt_irrefl _ h
  · exact absurd h (not_lt.2 S.inn.1)

/-- Two followers of the half of `l`. -/
theorem CalmRun.two (S : CalmRun r α c b b' l l' j q X φ t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) :
    ∃ k k', k ≠ k' ∧ (Foll w.1.n (plc r α c t k).1 ∧ Own b (plc r α c t k).1) ∧ (Foll w.1.n (plc r α c t k').1 ∧ Own b (plc r α c t k').1) := by
  have h1 := SevenLateSignals.half_three (in_team D (S.out D)) D.even n8 (D.lead t).1
  obtain ⟨k, hk, k', hk', ne⟩ := Finset.one_lt_card.1 (show 1 < (halfOf (plc r α c t) b).card by omega)
  exact ⟨k, k', ne, mem_half.1 hk, mem_half.1 hk'⟩

theorem CalmRun.at_ (S : CalmRun r α c b b' l l' j q X φ t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : CalmAt (plc r α c t) w.1.col b b' l l' j X := by
  have tm := in_team D (S.out D)
  obtain ⟨k, -, -, hk, -⟩ := S.two D n8
  have K := S.core k (inner_of tm hk.1) hk.2
  obtain ⟨⟨ij, -, -, -⟩, ⟨sj, -⟩, -⟩ := K.pair
  exact ⟨D.lead t, D.lead' t, fun β p h => D.third h, D.ne, S.hue, ⟨ij.foll, K.oj⟩, fun k hk kj => ⟨(S.rows k (inner_of tm hk) kj).1, (S.rows k (inner_of tm hk) kj).2.1⟩, sj⟩

/-- **A good look of `l'` while it is up, in a run that is not over**: `l` aims under the row of `j`, or `l'` is off its base column and `j`, not yet under its row, aims under it. -/
theorem CalmRun.good (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : CalmRun r α c b b' l l' j q X φ t) (up : rowOf w.1.col X j ≤ (tgt r α c t l).2) (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l') :
    (plc r α c t l').1 ≠ b' ∧ Service.InOrder w.1.col (plc r α c t) (plc r α c t) X ∧ rowOf w.1.col X j ≤ (plc r α c t j).2 ∧ (tgt r α c t j).2 < rowOf w.1.col X j := by
  have D := O.duo
  have tm := in_team D (S.out D)
  have C := S.at_ D n8
  obtain ⟨k, k', ne, hk, hk'⟩ := S.two D n8
  obtain ⟨⟨⟨h1, -⟩, -⟩, h2, h3⟩ := S.mode.resolve_left (not_lt.2 up)
  have K := S.core k (inner_of tm hk.1) hk.2
  obtain ⟨⟨ij, -, -, -⟩, ⟨-, sj⟩, -⟩ := K.pair
  have el' := (D.look hl).1
  have lrest : ((plc r α c t l).2 = X ∨ (plc r α c t l).2 = rowOf w.1.col X j) → tgt r α c t l = plc r α c t l := fun h => by
    rcases S.sink.2 with h' | h'
    · exact h'
    · have h := h.resolve_left h'.ne
      exact Prod.ext (S.base.2.trans S.base.1.symm) (le_antisymm S.sink.1 (by linarith))
  have rest : tgt r α c t l = plc r α c t l → ∀ i, i ≠ j → tgt r α c t i = plc r α c t i := fun h i ij => by
    rcases tm.foll_or i with hf | ⟨β, hp⟩
    · have hi := inner_of tm hf
      obtain ⟨-, h4, h5⟩ := S.rows i hi ij
      exact Prod.ext (calm_col D hi) (h5.trans h4.symm)
    · rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [h, el']
  by_cases off' : (plc r α c t l').1 = b'
  · exfalso
    obtain ⟨a1, a2, a3⟩ := C.good_on tm D.even hk hk' ne S.base.1 h1 off' (fun h => by rw [← el']; exact h3 h) hS
    exact O.opn t ht (calm_over D ⟨tm, C.final tm S.base.1 a1 off' (rest (lrest a1)) (calm_col D ij) ⟨sj.1, h2, a2⟩ a3⟩)
  · have hI := C.good_off tm D.even hk hk' ne S.base.1 h1 off' hS
    obtain ⟨a1, a2⟩ := C.inside tm S.base.1 off' hI
    have a3 : rowOf w.1.col X j ≤ (plc r α c t j).2 := a2.elim (fun h => h.ge) And.left
    refine ⟨off', hI, a3, not_le.1 fun h => O.opn t ht (calm_over (X := X) D ⟨tm, ?_⟩)⟩
    exact C.ready tm S.base.1 off' hI (rest (lrest a1)) (calm_col D ij) (.inr ⟨h, h2⟩)

/-- **One event**: a target under `R` stays so if the robot does not aim over its place after it; and so does the place. -/
theorem calm_fall (D : Duo r α c e b b' l l') (h : (tgt r α c (t + 1) i).2 ≤ (plc r α c (t + 1) i).2) (lo : (tgt r α c t i).2 < R) :
    (tgt r α c (t + 1) i).2 < R ∧ ((plc r α c t i).2 < R → (plc r α c (t + 1) i).2 < R) := by
  rcases D.one t i with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, e0, e1, -⟩
  · refine ⟨by rw [e2]; exact lo, fun h' => ?_⟩
    rw [e1, SevenOver.part_snd]; exact SevenLastManyEight.mix_lt g0 g1 h' lo
  · rw [e1] at h ⊢
    exact ⟨by rw [e0] at lo; exact h.trans_lt lo, id⟩

/-- **While the state `NearCore` holds and enough epochs are left, no leader has its target outside.** -/
theorem calm_quiet (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (S : NearCore r α c b b' l l' j k q X φ t) (hE : r.EpochsBetween (1 + (N + 2)) t T) : offs b (tgt r α c t l).1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0 := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have main : ∀ τ, t ≤ τ → τ ≤ T → NearCore r α c b b' l l' j k q X φ τ ∨ ∃ Y, Off r α c b b' Y l l' j τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => .inl S
    | succ τ hτ ih =>
      intro hT
      rcases ih (by omega) with h | ⟨Y, h⟩
      · exact h.next O n8 (by omega)
      · exact .inr ⟨Y, h.next O (by omega)⟩
  have calm : ∀ τ, t ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ h1 h2 => (main τ h1 h2).elim (fun h => h.no_home) fun ⟨_, h⟩ => h.no_home O h2
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨hB, hR⟩ := O.rels hH
  constructor
  · by_contra h
    obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E l
    have h := not_le.1 h
    exact O.symm.outside_end hB (fun τ h => (hR τ h).symm) (N := N) (s := v) ⟨by rw [v4]; exact h, by rw [v5]; exact h⟩ (fun τ h1 h2 => calm τ (by omega) h2) (by linarith) (epochs_earlier (by omega) hE)
  · by_contra h
    obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E l'
    have h := not_le.1 h
    exact O.outside_end hB hR (N := N) (s := v) ⟨by rw [v4]; exact h, by rw [v5]; exact h⟩ (fun τ h1 h2 => calm τ (by omega) h2) (by linarith) (epochs_earlier (by omega) hE)

/-- **No companion of `j` leaves its row**, if enough epochs are left: `l` would be blind for ever (as in `SevenLastHomeInPerchNear.near_ends`). -/
theorem calm_stout (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hq : ¬ q) (S : NearCore r α c b b' l l' j k q X φ t) (gj : g ≠ j) (hg : Inner w.1.n (plc r α c t g).1) (og : Own b' (plc r α c t g).1)
    (hc : w.1.col l' ≠ w.1.col g) (hy : (plc r α c t g).2 ≤ rowOf w.1.col X g) (hE : r.EpochsBetween (1 + restEpochs J N) t T) : rowOf w.1.col X g ≤ (tgt r α c t g).2 := by
  by_contra lg
  have lg := not_le.1 lg
  have D := O.duo
  have S₁ : Strange (plc r α c t) w.1.col g b' l' := ⟨D.lead' t, og, hc⟩
  refine near_run O n8 hH hN hJ (G := {g}) (g := g) (o := l) (.inl rfl) S S (fun f hf => ?_) rfl (fun τ R _ L => ?_) hE
  · obtain rfl : f = g := hf
    exact ⟨gj, hg, .inl ⟨_, _, S₁⟩, hy, lg⟩
  have ig' := D.inner τ hg
  refine R.blind D ig' (L g rfl) (.inl rfl) (fun tm' h1 hf cf Ξ hX => ?_) fun tm' h1 hf cf Ξ hX => ?_
  · have ll : l' ≠ l := fun h => D.ne (tm'.lead_base (D.lead τ) (h ▸ D.lead' τ))
    exact strange_shut tm' hX ig'.foll (cf g ig'.foll) (hf l' ll) (strange_at D hg S₁ τ) (L g rfl)
  · obtain ⟨-, T', yk⟩ := R.tied.resolve_left fun h => hq h.1
    refine near_above_shut hX cf T'.ip.foll yk.ge fun β P hP hw => ?_
    have : P ≠ l := fun h' => by
      rcases D.third hP with ⟨h, -⟩ | ⟨-, h⟩
      · rw [h] at hw; exact hw R.ok
      · exact D.ne (tm'.lead_base (D.lead τ) (by rw [← h', h]; exact D.lead' τ))
    rw [hf P this]
    exact T'.opp β P hP hw

/-- The epochs that must be left for one more event. -/
def tailEpochs (J N : ℕ) : ℕ := (1 + restEpochs J N) + (1 + (N + 2))

/-- **One event of the state**, if enough epochs are left. -/
theorem CalmRun.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hq : ¬ q) (S : CalmRun r α c b b' l l' j q X φ t) (hE : r.EpochsBetween (tailEpochs J N) (t + 1) T) : CalmRun r α c b b' l l' j q X φ (t + 1) := by
  have D := O.duo
  have tT : t + 1 ≤ T := epochs_le hE
  have ht : t ≤ T := by omega
  have E1 : r.EpochsBetween (1 + restEpochs J N) (t + 1) T := epochs_fewer hE (by unfold tailEpochs; omega)
  have E2 : r.EpochsBetween (1 + (N + 2)) (t + 1) T := epochs_fewer hE (by unfold tailEpochs; omega)
  have E3 : r.EpochsBetween (N + 2) (t + 1) T := epochs_fewer hE (by unfold tailEpochs; omega)
  have tm := in_team D (S.out D)
  have C := S.at_ D n8
  obtain ⟨k, k', ne, hk, hk'⟩ := S.two D n8
  have K := S.core k (inner_of tm hk.1) hk.2
  have hHX := K.no_home
  have hW := O.no_wait ht
  obtain ⟨⟨ij, ik, hjk, -⟩, ⟨sj, sj'⟩, sk⟩ := K.pair
  have kj : k ≠ j := fun h => hjk (by rw [h])
  have rj := calm_row w.1.col X j
  have core : ∀ k, Inner w.1.n (plc r α c (t + 1) k).1 → Own b (plc r α c (t + 1) k).1 → NearCore r α c b b' l l' j k q X φ (t + 1) := fun k hk ok => by
    have h := D.column t hk
    exact ((S.core k (D.inner _ hk) (by rw [h]; exact ok)).next O n8 ht).resolve_right fun ⟨Y, F⟩ => F.ends O hH hN E3
  have K' := core k (D.inner _ ik) (by rw [D.column (t + 1) ik]; exact hk.2)
  obtain ⟨q1, q2⟩ := calm_quiet O n8 hH hN K' E2
  -- what is read
  have lvl : ∀ i a Y, Views w.1.col (plc r α c t) i a Y → Y = X := fun i a Y V => le_antisymm (K.flat.level D tm n8 V) (K.level_ge V)
  -- `l`
  have base : (plc r α c (t + 1) l).1 = b ∧ (tgt r α c (t + 1) l).1 = b := by
    refine ⟨?_, SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 K'.held.2)⟩
    rcases D.one t l with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_fst, S.base.1, S.base.2]; ring
    · rw [e1]; exact S.base.1
  have rows' : ∀ g, Inner w.1.n (plc r α c (t + 1) g).1 → g ≠ j → w.1.col g ≠ w.1.col j ∧ (plc r α c (t + 1) g).2 = rowOf w.1.col X g ∧ (tgt r α c (t + 1) g).2 = rowOf w.1.col X g := fun g hg' gj => by
    have hg : Inner w.1.n (plc r α c t g).1 := D.inner _ hg'
    obtain ⟨c1, y1, y2⟩ := S.rows g hg gj
    have pl : (plc r α c (t + 1) g).2 = rowOf w.1.col X g := by
      rcases D.one t g with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, SevenOver.part_snd, y1, y2]; ring
      · rw [e1]; exact y1
    refine ⟨c1, pl, ?_⟩
    rcases SevenLastCaseOne.half_own D (plc r α c (t + 1) g).1 with og | og
    · obtain ⟨-, T', -⟩ := (core g hg' og).tied.resolve_left fun h => hq h.1
      exact le_antisymm (T'.aim.2.trans pl.le) T'.aim.1
    · refine le_antisymm ?_ (calm_stout O n8 hH hN hJ hq K' gj hg' og (by rw [S.hue.2]; exact c1.symm) pl.le E1)
      rcases D.one t g with ⟨γ, -, -, -, e2⟩ | ⟨hl, -, -, -⟩
      · rw [e2]; exact y2.le
      · rw [← y1]
        rcases K.flat.read D n8 hg hl (K.sees O n8 ht g hg hl) with h | R
        · exact h
        · refine calm_read R (fun a Y V => K.level_ge V) y1 fun β P hP => ?_
          rcases D.third hP with ⟨-, rfl⟩ | ⟨-, rfl⟩
          exacts [by rw [S.hue.1]; exact c1.symm, by rw [S.hue.2]; exact c1.symm]
  have lowrow : (∀ g, Inner w.1.n (plc r α c t g).1 → g ≠ j → rowOf w.1.col X j ≤ rowOf w.1.col X g) → ∀ g, Inner w.1.n (plc r α c (t + 1) g).1 → g ≠ j → rowOf w.1.col X j ≤ rowOf w.1.col X g := fun h g hg gj => h g (D.inner _ hg) gj
  have lpart : ((tgt r α c (t + 1) l).2 ≤ (plc r α c (t + 1) l).2 ∧ (tgt r α c (t + 1) l = plc r α c (t + 1) l ∨ (plc r α c (t + 1) l).2 < X)) ∧
      (rowOf w.1.col X j ≤ (tgt r α c (t + 1) l).2 ∨ ∀ g, Inner w.1.n (plc r α c (t + 1) g).1 → g ≠ j → rowOf w.1.col X j ≤ rowOf w.1.col X g) := by
    obtain ⟨s1, s2⟩ := S.sink
    rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · have x2 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + γ * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1, SevenOver.part_snd]
      have x3 : (plc r α c (t + 1) l).2 ≤ (plc r α c t l).2 := by rw [x2]; nlinarith [mul_nonneg g0 (sub_nonneg.2 s1)]
      refine ⟨⟨by rw [e2, x2]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 s1)], s2.imp (fun h => ?_) fun h => x3.trans_lt h⟩, by rw [e2]; exact S.last.imp id lowrow⟩
      rw [e2, e1, h]; unfold partWay; ext <;> simp
    have same : tgt r α c (t + 1) l = plc r α c t l → _ := fun h => (⟨⟨by rw [h, e1], .inl (by rw [h, e1])⟩, by rw [h, ← e0]; exact S.last.imp id lowrow⟩ :
      ((tgt r α c (t + 1) l).2 ≤ (plc r α c (t + 1) l).2 ∧ (tgt r α c (t + 1) l = plc r α c (t + 1) l ∨ (plc r α c (t + 1) l).2 < X)) ∧
      (rowOf w.1.col X j ≤ (tgt r α c (t + 1) l).2 ∨ ∀ g, Inner w.1.n (plc r α c (t + 1) g).1 → g ≠ j → rowOf w.1.col X j ≤ rowOf w.1.col X g))
    by_cases hS : Snd w.1.col (plc r α c t) l
    · refine same ?_
      by_cases lo : (tgt r α c t l).2 < rowOf w.1.col X j
      · have la := S.last.resolve_left (not_le.2 lo)
        exact absurd hS (C.sunk tm D.even hk hk' ne S.base.1 (by rw [← e0]; exact lo) fun f hf fj => la f (inner_of tm hf) fj)
      · exact C.stays tm (D.cells t) (by omega) D.even hHX hW hk hk' ne S.base.1 (S.mode.resolve_left lo).1.1.1 hT hS
    · have mono : (tgt r α c (t + 1) l).2 ≤ (plc r α c t l).2 := (D.symm.bad_mono hl ⟨hHX, hS⟩).2
      have h0 : offs b (plc r α c t l).1 = 0 := by rw [S.base.1, offs_base D.b0]
      obtain ⟨W, ⟨-, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead t) D.b0 hT (by rw [h0]; norm_num) hHX hW hS
      have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
      have wj := hm j ij
      rcases h with h | ⟨h, -⟩ | ⟨-, -, h⟩
      · have lo : (plc r α c t l).2 < rowOf w.1.col X j := by linarith [sj.2]
        refine ⟨⟨by rw [e1]; exact mono, .inr (by rw [e1]; linarith)⟩, .inr (lowrow (S.last.resolve_left (by rw [e0]; exact not_le.2 lo)))⟩
      · exact same (Prod.ext (base.2.trans S.base.1.symm) h)
      · refine ⟨⟨by rw [e1]; exact mono, .inr (by rw [e1]; linarith [sj.2])⟩, .inr ?_⟩
        by_cases lo : rowOf w.1.col X j ≤ (plc r α c t l).2
        · intro g hg' gj
          have hg : Inner w.1.n (plc r α c t g).1 := D.inner _ hg'
          have h1 := hm g hg
          rw [(S.rows g hg gj).2.1] at h1
          unfold rowOf row at lo h1 ⊢
          have h2 : (rk (palette w.1.col) (w.1.col g) : ℝ) < rk (palette w.1.col) (w.1.col j) + 1 := by linarith
          have h2 : rk (palette w.1.col) (w.1.col g) < rk (palette w.1.col) (w.1.col j) + 1 := by exact_mod_cast h2
          have h3 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast Nat.lt_succ_iff.1 h2
          linarith
        · exact lowrow (S.last.resolve_left (by rw [e0]; exact lo))
  have inn : offs b' (plc r α c (t + 1) l').1 ≤ 0 := by
    rcases D.one t l' with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_fst, SevenReturns.offs_mix D.b0']
      nlinarith [mul_nonneg (sub_nonneg.2 g1) (neg_nonneg.2 S.inn.1), mul_nonneg g0 (neg_nonneg.2 S.inn.2)]
    · rw [e1]; exact S.inn.1
  refine ⟨core, S.hue, rows', base, ⟨inn, q2⟩, lpart.1, lpart.2, ?_⟩
  by_cases lo : (tgt r α c t l).2 < rowOf w.1.col X j
  · exact .inl (calm_fall D lpart.1.1 lo).1
  have up := not_lt.1 lo
  obtain ⟨⟨⟨u1, u2⟩, v1, v2⟩, dj, tj⟩ := S.mode.resolve_left lo
  -- `j`
  have jpart : (tgt r α c (t + 1) j).2 ≤ (plc r α c (t + 1) j).2 ∧ (plc r α c (t + 1) j).2 ≤ (plc r α c t j).2 := by
    rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e2, e1, SevenOver.part_snd]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 dj)]
      · nlinarith [mul_nonneg g0 (sub_nonneg.2 dj)]
    · rw [e1]
      refine ⟨?_, le_rfl⟩
      by_cases h' : (plc r α c t l').1 = b'
      · exact C.sinks tm D.even (unclear_home D K.held.1 h' (S.out D)) (by linarith) (fun a Y V => lvl j a Y V) hT
      · obtain ⟨f, fj, hf, lf⟩ := K.flat.mate D tm n8
        rcases look_called tm D.even hW hHX (D.lead t) (D.lead' t) K.held.1 v1 K.high h' hf fj lf ⟨ij.foll, K.oj⟩ K.depth ⟨ik.foll, K.ok⟩ kj sk hT with h | h
        · rw [h]
        · exact h.2
  -- `l'`
  have lead : ((X - 1 / 3 ≤ (plc r α c (t + 1) l').2 ∧ X - 1 / 3 ≤ (tgt r α c (t + 1) l').2) ∧ φ ≤ (plc r α c (t + 1) l').2 ∧ φ ≤ (tgt r α c (t + 1) l').2) ∧
      (rowOf w.1.col X j < (plc r α c (t + 1) j).2 → (tgt r α c (t + 1) l').2 < X) := by
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · have mix : ∀ {B}, B ≤ (plc r α c t l').2 → B ≤ (tgt r α c t l').2 → B ≤ (plc r α c (t + 1) l').2 := fun h1 h2 => by
        rw [e1, SevenOver.part_snd]; nlinarith [mul_nonneg g0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)]
      exact ⟨⟨⟨mix u1 u2, by rw [e2]; exact u2⟩, mix v1 v2, by rw [e2]; exact v2⟩, fun h => by rw [e2]; exact tj (h.trans_le jpart.2)⟩
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · obtain ⟨off', hI, -, -⟩ := S.good O n8 ht up hl hS
      rcases C.back tm off' hI hT with h | ⟨h1, h2, -, -⟩
      · rw [e1, h]
        exact ⟨⟨⟨u1, u1⟩, v1, v1⟩, fun h => by rw [← e0]; exact tj h⟩
      · rw [e1]
        exact ⟨⟨⟨u1, u1.trans h2⟩, v1, v1.trans h2⟩, fun h => absurd h1 h.ne'⟩
    · obtain ⟨W, ⟨-, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (lt_of_le_of_lt S.inn.1 (by norm_num)) hHX hW hS
      have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
      have wj := hm j ij
      have wk := hm k ik
      rw [(S.rows k ik kj).2.1] at wk
      have rk := calm_row w.1.col X k
      have h : (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := by
        rcases h with h | ⟨h, -⟩ | ⟨-, -, h⟩
        · linarith
        · exact h
        · linarith
      rw [e1, h]
      exact ⟨⟨⟨u1, u1⟩, v1, v1⟩, fun h => by rw [← e0]; exact tj h⟩
  exact .inr ⟨lead.1, jpart.1, lead.2⟩

end event

/-! ## 4. The run -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenSeenService (halfOf mem_half far)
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
open SevenLastHomeInPerch (Early InPerchMany)
open SevenLastManyEightRest (restEpochs)
open SevenLastHomeInPerchThree (Up Shallow)
open SevenLastHomeInFallen (Firm)
open SevenLastHomeInMarks (deep)
open SevenLastHomeInRest (Past)
open SevenLastHomeInStalled (perch_places in_team)
open SevenLastHomeInAllOld (perch_not_allOld)
open SevenLastHomeInPerchClose (Snug)
open SevenLastHomeInPerchNear (NearCore NearCalm PerchNear InPerchNear HomePerchNear near_core_of_perch near_firm_ends near_calm_of over_or_perchNear over_or_homePerchNear)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j : Fin w.1.n} {q : Prop} {s t T N J : ℕ}

/-- The epochs in which a blind leader ends the start (`SevenLastHomeAlone.blind_over`). -/
def blindEpochs (J N : ℕ) : ℕ := J + (N + 2 + 1) + 1

/-- The epochs from the calm state to the end of the start. -/
def calmEpochs (J N : ℕ) : ℕ := (blindEpochs J N + (1 + blindEpochs J N)) + ((1 + blindEpochs J N) + tailEpochs J N)

/-- **The state `CalmRun` does not last**: `calmEpochs` epochs, and the start is over. -/
theorem CalmRun.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hq : ¬ q) (S : CalmRun r α c b b' l l' j q X φ t) (hE : r.EpochsBetween (calmEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨T₁, hE, hE'⟩ := epochs_add _ hE
  obtain ⟨T₀, E₀, E₃⟩ := epochs_add _ hE'
  have t1 := epochs_le hE
  have t0 := epochs_le E₀
  have tT := epochs_le E₃
  have R : ∀ τ, t ≤ τ → τ ≤ T₀ → CalmRun r α c b b' l l' j q X φ τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun hT => (ih (by omega)).next O n8 hH hN hJ hq (epochs_earlier hT E₃)
  obtain ⟨k, -, -, hk, -⟩ := S.two D n8
  have ik := inner_of (in_team D (S.out D)) hk.1
  have ij := (S.core k ik hk.2).pair.1.1
  have kj : k ≠ j := fun h => (S.core k ik hk.2).pair.1.2.2.1 (by rw [h])
  have rest : ∀ τ, t ≤ τ → τ ≤ T₀ → (plc r α c τ k).2 = rowOf w.1.col X k ∧ (tgt r α c τ k).2 = rowOf w.1.col X k := fun τ h1 h2 => ((R τ h1 h2).rows k (D.inner _ ik) kj).2
  have calm : ∀ τ, t ≤ τ → τ ≤ T₀ → ¬ ∃ H, SevenOver.HomeX (plc r α c τ) H := fun τ h1 h2 =>
    ((R τ h1 h2).core k (D.inner _ ik) (by rw [D.column τ ik]; exact hk.2)).no_home
  have open_ : ∀ {T'}, T' ≤ T₀ → Opn r α c e b b' l l' T' := fun h => ⟨O.duo, O.frame, fun v hv => O.opn v (by omega)⟩
  -- `l` does not aim under the row of `j` up to `T₁`: else it would be blind for ever
  have up : ∀ τ, t ≤ τ → τ ≤ T₁ → rowOf w.1.col X j ≤ (tgt r α c τ l).2 := fun τ h1 h2 => by
    by_contra lo
    have lo := not_le.1 lo
    obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 (epochs_earlier h2 E₀)
    have hu : u' ≤ u := hu
    have uT := epochs_le hE
    obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E l
    have low : ∀ σ, v ≤ σ → σ ≤ T₀ → (plc r α c σ l).2 < rowOf w.1.col X j ∧ (tgt r α c σ l).2 < rowOf w.1.col X j := by
      intro σ hσ
      induction σ, hσ using Nat.le_induction with
      | base => exact fun _ => ⟨by rw [v4]; exact lo, by rw [v5]; exact lo⟩
      | succ σ hσ ih =>
        intro hT
        obtain ⟨h3, h4⟩ := ih (by omega)
        obtain ⟨h5, h6⟩ := calm_fall D (R (σ + 1) (by omega) hT).sink.1 h4
        exact ⟨h6 h3, h5⟩
    refine SevenLastHomeAlone.blind_over (g := k) (v := v) (open_ le_rfl).symm hH.symm hN hJ (D.inner 0 ik) (fun σ h3 h4 => calm σ (by omega) h4) (fun σ h3 h4 _ => ?_)
      (fun σ h3 h4 => rest σ (by omega) h4) (epochs_earlier (by omega) hE)
    have S' := R σ (by omega) h4
    have tm := in_team D (S'.out D)
    obtain ⟨k₁, k₂, ne, h5, h6⟩ := S'.two D n8
    obtain ⟨h7, h8⟩ := low σ h3 h4
    exact (S'.at_ D n8).sunk tm D.even h5 h6 ne S'.base.1 h7 fun f hf fj => S'.last.resolve_left (not_le.2 h8) f (inner_of tm hf) fj
  have good : ∀ τ, t ≤ τ → τ ≤ T₁ → r.Looks τ l' → Snd w.1.col (plc r α c τ) l' → rowOf w.1.col X j ≤ (plc r α c τ j).2 ∧ (tgt r α c τ j).2 < rowOf w.1.col X j := fun τ h1 h2 hl hS =>
    ((R τ h1 (by omega)).good (open_ le_rfl) n8 (by omega) (up τ h1 h2) hl hS).2.2
  obtain ⟨u₁, A₁, hE⟩ := epochs_add _ hE
  obtain ⟨u₂, ⟨u', E, hu⟩, A₂⟩ := epochs_add 1 hE
  have hu : u' ≤ u₂ := hu
  have a1 := epochs_le A₁
  have a2 := epochs_le A₂
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E j
  obtain ⟨τ, h1, h2, hl, hS⟩ : ∃ τ, t ≤ τ ∧ τ ≤ u₁ ∧ r.Looks τ l' ∧ Snd w.1.col (plc r α c τ) l' := by
    by_contra no
    exact SevenLastHomeAlone.blind_over (g := k) (v := t) (open_ (by omega)) hH hN hJ (D.inner 0 ik) (fun σ h3 h4 => calm σ h3 (by omega)) (fun σ h3 h4 hl hS => no ⟨σ, h3, h4, hl, hS⟩)
      (fun σ h3 h4 => rest σ h3 (by omega)) A₁
  have lo := (good τ h1 (by omega) hl hS).2
  have fall : ∀ σ, t ≤ σ → σ + 1 ≤ T₁ → (tgt r α c σ j).2 < rowOf w.1.col X j → (tgt r α c (σ + 1) j).2 < rowOf w.1.col X j ∧ ((plc r α c σ j).2 < rowOf w.1.col X j → (plc r α c (σ + 1) j).2 < rowOf w.1.col X j) :=
    fun σ h3 h4 h5 => calm_fall D ((R (σ + 1) (by omega) (by omega)).mode.resolve_left (not_lt.2 (up (σ + 1) (by omega) h4))).2.1 h5
  have aims : ∀ σ, τ ≤ σ → σ ≤ T₁ → (tgt r α c σ j).2 < rowOf w.1.col X j := by
    intro σ hσ
    induction σ, hσ using Nat.le_induction with
    | base => exact fun _ => lo
    | succ σ hσ ih => exact fun hT => (fall σ (by omega) hT (ih (by omega))).1
  have under : ∀ σ, v ≤ σ → σ ≤ T₁ → (plc r α c σ j).2 < rowOf w.1.col X j := by
    intro σ hσ
    induction σ, hσ using Nat.le_induction with
    | base => exact fun _ => by rw [v4]; exact aims u₁ h2 (by omega)
    | succ σ hσ ih => exact fun hT => (fall σ (by omega) hT (aims σ (by omega) (by omega))).2 (ih (by omega))
  exact SevenLastHomeAlone.blind_over (g := k) (v := v) (open_ (by omega)) hH hN hJ (D.inner 0 ik) (fun σ h3 h4 => calm σ (by omega) (by omega))
    (fun σ h3 h4 hl hS => absurd (good σ (by omega) h4 hl hS).1 (not_le.2 (under σ h3 h4))) (fun σ h3 h4 => rest σ (by omega) (by omega)) (epochs_earlier (by omega) A₂)

/-- **At the first last step a leader on its base column, with its target there too, rests, or it sinks from an old look**; then every follower of its half but one, `ν`, has a target at most `3/4` under it.
For at that look the whole half was not lower than that, so the half was not yet served beyond `ν`; and nobody of it is called while the leader is on its base column. -/
theorem calm_lead (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home' : (plc r α c t l').1 = b') (aim : (tgt r α c t l').1 = b') : (tgt r α c t l').2 = (plc r α c t l').2 ∨
      ((tgt r α c t l').2 ≤ (plc r α c t l').2 ∧ ∃ ν, ∀ g ∈ halfOf (plc r α c t) b', g ≠ ν → (plc r α c t l').2 - 3 / 4 ≤ (tgt r α c t g).2) := by
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have tm₀ := P.team D le_rfl P.le
  have tmt := P.team D P.le le_rfl
  have hh : ∀ {g}, g ∈ halfOf (plc r α c t) b' ↔ g ∈ halfOf (plc r α c s₀) b' := fun {g} => by rw [SevenSeenService.same_half tm₀ tmt, mem_half]
  have R := SevenLastHomeInside.raw_of (N := N) O n6 (O.rels hH).1 (O.rels hH).2 (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead' s₀).1
  have F := R.flow V.mem V.min hq
  have p0 : -offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0', neg_zero]
  have p1 : -offs b' (tgt r α c t l').1 = 0 := by rw [aim, offs_base D.b0', neg_zero]
  rcases F.leg P.le le_rfl with ⟨⟨-, h⟩, -⟩ | ⟨w₀, w1, w2, -, mv, way⟩
  · exact .inl h
  obtain ⟨γ, c0, c1, e1, e2, -⟩ := way t w2.le le_rfl
  rw [p0, p1] at e1
  rcases mv with ⟨-, h⟩ | ⟨X₁, g, hg, σ, σ', s0, s1, s0', s1', ⟨a1, a2⟩, ⟨a3, a4⟩, -⟩ | ⟨h, -⟩ | ⟨h0, h, hu⟩
  · left; rw [h] at e2 ⊢; linarith
  · left
    obtain ⟨A0, d0, -, -⟩ := F.sg.nums hg
    rw [p1] at a3
    have e3 : σ' = 0 := (mul_eq_zero.1 a3.symm).resolve_right A0.ne'
    rw [a1] at e1
    have e4 : (1 - γ) * σ = 0 := (mul_eq_zero.1 (show (1 - γ) * σ * SevenLooseCut.inA w.1.col (plc r α c s₀) b' g = 0 by linarith)).resolve_right A0.ne'
    have e5 : (plc r α c t l').2 = X₁ := by
      rw [e2, a4, a2, e3]
      linear_combination (-SevenSeenService.sigD w.1.col (plc r α c s₀) b' g) * e4
    rw [e5, a4, e3]; linarith
  · left; rw [h] at e2 ⊢; linarith
  · right
    have top : (plc r α c t l').2 ≤ (plc r α c w₀ l').2 := by nlinarith [mul_nonneg c0 (sub_nonneg.2 h)]
    refine ⟨by nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 h)], ν, fun g hg gν => ?_⟩
    have hg := hh.1 hg
    rw [p1] at h0
    have zero : ∀ v, w₀ ≤ v → v ≤ t → -offs b' (plc r α c v l').1 = 0 := fun v h1 h2 => by
      obtain ⟨γ', -, -, e3, -⟩ := way v h1 h2
      rw [p1, ← h0] at e3; linarith
    have const : ∀ v, w₀ ≤ v → v ≤ t → (tgt r α c v g).2 = (tgt r α c w₀ g).2 := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ v hv ih =>
        intro h2
        rcases F.foll v (by omega) (by omega) g hg with h | ⟨_, k, k1, k2, h, -⟩
        · exact h.trans (ih (by omega))
        · rw [zero v hv (by omega)] at h
          exact absurd h (F.sg.pos g hg k k1 k2).1.ne
    rw [const t w2.le le_rfl]
    obtain ⟨_, -, -, ⟨-, h1⟩ | ⟨h1, -⟩⟩ := F.half w₀ w1 w2.le
    · rw [h1 g hg gν]
      linarith [hu g (F.sub hg)]
    · exfalso
      have h2 := hu ν (F.sub F.mem)
      have h3 := F.sg.row ν F.mem
      have h4 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col ν) := by exact_mod_cast F.sg.rk1 ν F.mem
      rw [h3] at h1
      linarith

/-- **What is left of `NearCalm`, a condition on the state at `t`**: `l` is still sinking on its base column from an old look, from its own row or above it to a target under this row; and some companion of `j` has a later rank than `j`. -/
structure CalmSinking (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  calm : NearCalm r α c b l l' j X t
  aim : (tgt r α c t l).1 = b
  sinks : (tgt r α c t l).2 < rowOf w.1.col X j ∧ rowOf w.1.col X j ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 < X
  mate : ∃ g ∈ halfOf (plc r α c t) b', g ≠ j ∧ rowOf w.1.col X g < rowOf w.1.col X j

/-- Rows are at whole distances. -/
theorem calm_whole {n m : ℕ} {col : Fin n → Fin m} {f g : Fin n} (h : rowOf col X f - 3 / 4 ≤ rowOf col X g) : rowOf col X f ≤ rowOf col X g := by
  unfold rowOf row at h ⊢
  have h2 : (rk (palette col) (col g) : ℝ) < rk (palette col) (col f) + 1 := by linarith
  have h2 : rk (palette col) (col g) < rk (palette col) (col f) + 1 := by exact_mod_cast h2
  have h3 : (rk (palette col) (col g) : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast Nat.lt_succ_iff.1 h2
  linarith

/-- **`Perch` without `Clear`, so with `NearCalm`: impossible in a run that is not over up to `T`, unless it is `CalmSinking`.** -/
theorem calm_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (calmEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (no : ¬ SevenLastHomeInShallow.Clear r α c b j X t) : CalmSinking r α c b b' l l' j X t := by
  have D := O.duo
  have hE1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs SevenLooseReturn.outEpochs; omega)
  have hE2 : r.EpochsBetween (1 + restEpochs J N) t T := epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs; omega)
  have M := near_calm_of O n8 hH hN hJ K st first hE1 hE2 home home' inw h no
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have F : ¬ Firm (plc r α c t) w.1.col j := fun F => near_firm_ends O n8 hH hN hJ K st first hE1 hE2 home home' inw h no F
  obtain ⟨sink, low, j1, j2⟩ := perch_places O n8 hH hN K st first hE1 h
  have ij := inner_of tm (mem_half.1 h.mem).1
  have jb : ∀ k, Own b (plc r α c t k).1 → k ≠ j := fun k ok hk => by
    rw [hk] at ok; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol ij.foll) ok (mem_half.1 h.mem).2)
  have core : ∀ k, Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → NearCore r α c b b' l l' j k (Firm (plc r α c t) w.1.col j) X (X - deep (plc r α c t) w.1.col b' j) t := fun k ik ok =>
    (near_core_of_perch O n8 hH hN K st first hE1 home home' inw h no (mem_half.2 ⟨ik.foll, ok⟩) (M.rest k ik (jb k ok)).2.2.ge).1
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  obtain ⟨k, hk⟩ : (halfOf (plc r α c t) b).Nonempty := Finset.card_pos.1 (by omega)
  have K₀ := core k (inner_of tm (mem_half.1 hk).1) (mem_half.1 hk).2
  obtain ⟨q1, q2⟩ := calm_quiet O n8 hH hN K₀ (epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs; omega))
  have aim : (tgt r α c t l).1 = b := SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 h.aim)
  have rj := calm_row w.1.col X j
  have lj : rowOf w.1.col X j ≤ (plc r α c t l).2 := by
    rcases h.lead with h | h | ⟨-, h, -⟩
    · linarith
    · exact h.ge
    · exact h
  have old := calm_lead O.symm n8 hH.symm hN (SevenLastHomeInside.rooted_symm K) st first hE1 home aim
  have down : (tgt r α c t l).2 ≤ (plc r α c t l).2 := old.elim (fun h => h.le) And.left
  -- while `l` sinks, the half of `l` is at most `3/4` under it
  have near : (tgt r α c t l).2 = (plc r α c t l).2 ∨ ∀ k ∈ halfOf (plc r α c t) b, (plc r α c t l).2 - 3 / 4 ≤ rowOf w.1.col X k := by
    refine old.imp id fun ⟨_, ν, hν⟩ k hk => ?_
    obtain ⟨g, hg, gν⟩ := Finset.exists_mem_ne (show 1 < (halfOf (plc r α c t) b).card by omega) ν
    obtain ⟨fg, og⟩ := mem_half.1 hg
    have h1 := hν g hg gν
    rw [(M.rest g (inner_of tm fg) (jb g og)).2.2] at h1
    have h2 := M.one g hg k hk
    unfold rowOf at h1 ⊢; rwa [← h2]
  have below : (tgt r α c t l).2 = (plc r α c t l).2 ∨ (plc r α c t l).2 < X := near.imp id fun h1 => by
    linarith [h1 k hk, calm_row w.1.col X k]
  have key : ¬ (rowOf w.1.col X j ≤ (tgt r α c t l).2 ∨ ∀ g, Inner w.1.n (plc r α c t g).1 → g ≠ j → rowOf w.1.col X j ≤ rowOf w.1.col X g) := fun la => by
    obtain ⟨Up', -⟩ := K₀.lead'.resolve_right fun H' => absurd H'.2 (not_le.2 inw)
    obtain ⟨u1, u2⟩ := Up'.high
    have hφ := K₀.high
    have top := (SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE1 (by unfold SevenLooseReturn.outEpochs; omega))).2 home' inw
    have S : CalmRun r α c b b' l l' j (Firm (plc r α c t) w.1.col j) X (X - deep (plc r α c t) w.1.col b' j) t :=
      ⟨core, M.hue, M.rest, ⟨home, aim⟩, ⟨by rw [home', offs_base D.b0'], inw.le⟩, ⟨down, below.imp (fun eq => Prod.ext (aim.trans home.symm) eq) id⟩, la,
        .inr ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, sink j ij, fun _ => by rw [← h.level]; exact top.1⟩⟩
    exact S.ends O n8 hH hN hJ F hE
  push Not at key
  obtain ⟨lo, g, ig, gj, hg⟩ := key
  have ne : (tgt r α c t l).2 ≠ (plc r α c t l).2 := ne_of_lt (lo.trans_le lj)
  refine ⟨M, aim, ⟨lo, lj, below.resolve_left ne⟩, g, mem_half.2 ⟨ig.foll, ?_⟩, gj, hg⟩
  refine (SevenLastCaseOne.half_own D (plc r α c t g).1).resolve_left fun og => ?_
  have h1 := near.resolve_left ne g (mem_half.2 ⟨ig.foll, og⟩)
  exact absurd (calm_whole (by linarith : rowOf w.1.col X j - 3 / 4 ≤ rowOf w.1.col X g)) (not_le.2 hg)

/-! ## 5. What is left -/

/-- **What is left of `Perch`, a condition on the state at `t` only**: some companion of `j` is shallow, and `Clear` with `Snug`, or `CalmSinking`. -/
def PerchSinking (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  Shallow r α c b' j X t ∧ ((SevenLastHomeInShallow.Clear r α c b j X t ∧ Snug r α c X t) ∨ CalmSinking r α c b b' l l' j X t)

/-- **It is part of the residual of 7986.** -/
theorem PerchSinking.near (h : PerchSinking r α c b b' l l' j X t) : PerchNear r α c b b' l l' j X t := ⟨h.1, h.2.imp id CalmSinking.calm⟩

/-- **`PerchNear` at a first last step: over in time or `PerchSinking`**, every even `n ≥ 8`, any number of colours. -/
theorem over_or_perchSinking (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (calmEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (h' : PerchNear r α c b b' l l' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchSinking r α c b b' l l' j X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  refine .inr ⟨h'.1, ?_⟩
  by_cases cl : SevenLastHomeInShallow.Clear r α c b j X t
  · exact .inl ⟨cl, h'.snug⟩
  · exact .inr (calm_ends ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hH hN hJ K st first hE home home' inw h cl)

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, and the state is `Perch` with `PerchSinking`. -/
structure InPerchSinking (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchSinking r α c b b' l l' j X t)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column; a condition on the state at `t`. -/
def HomePerchSinking (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchSinking r α c b b' l l' X t)

/-- It is part of `HomePerchNear`. -/
theorem HomePerchSinking.near (h : HomePerchSinking r α c b b' l l' t) : HomePerchNear r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.near⟩⟩⟩]

/-- `HomePerchNear` at the first last step: over in time or `HomePerchSinking`. -/
theorem over_or_sinking (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (calmEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchNear r α c b b' l l' t) : (∃ v ≤ T, Over r α c v) ∨ HomePerchSinking r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchSinking D n8 hF hH hN hJ K st first hE home home' h.old.old.old.old.old.old.old.old.old.inw hP h5).imp id fun h6 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h6⟩⟩⟩

/-- **Case B with both leaders home, reduced to `PerchSinking`**: `crestEpochs + calmEpochs` epochs. -/
theorem over_or_homePerchSinking (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1) + calmEpochs J N) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchSinking r α c b b' l l' t ∨ HomePerchSinking r α c b' b l' l t := by
  have E1 : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T := epochs_fewer hE (by omega)
  have E2 : r.EpochsBetween (calmEpochs J N) t T := epochs_fewer hE (by omega)
  rcases over_or_homePerchNear D n8 hF hH hN hJ K st first St home home' off E1 with h | h | h
  · exact .inl h
  · exact (over_or_sinking D n8 hF hH hN hJ K st first E2 home home' h).imp id .inl
  · exact (over_or_sinking D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E2 home' home h).imp id .inr

end time

end SevenLastHomeInNearCalm

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
