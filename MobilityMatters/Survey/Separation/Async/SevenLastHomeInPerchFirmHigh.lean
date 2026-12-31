module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInPerchFirmLeft

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Perch` is over in time if `l` has the colour of `j`, `l'` has not, and `l` is strictly between the row of `j` and `X`

Hub task 8109, after 8091 (`SevenLastHomeInPerchFirmLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: a part of the third of the three open cases of `PerchFirmHigh`, the one in which `l'` has another colour than `j`.  `Perch` is **not** removed.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside; `j` is the farthest follower of the half of `l'`, `0` to `1/4` above its row, and `l'` cannot call it down (`PerchFirm`).  *Row* means the row under `X`; a later colour means a lower row.
`Early`: no follower of the half of `l'` has the last colour, and some follower of the half of `l` has not the last colour either.
`PerchFirmHigh` (8091): `l` has another colour than `j`, or it is above the row of `j` and its target is not under it.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`perchFirmHigh_between_ends`**: `Perch` with `PerchFirm` and `Early`, `l` has the colour of `j` and `l'` has not, `l` is under `X` and its target is not under the row of `j`: the start is over within `blindEpochs J N + calmEpochs J N` epochs.
* **`PerchFirmHighTop`**, `HomePerchFirmHighTop`: what is left, a condition on the state at `t`: `l` has another colour than `j`; or it is above the row of `j`, its target is not under it, and `l` is at `X` or `l'` has the colour of `j` too.  It is part of the old residual (`PerchFirmHighTop.above`, `HomePerchFirmHighTop.above`), and what is taken out is over in time.
* **`over_or_homePerchFirmHighTop`** puts it into the residual of case B, with `crestEpochs + (blindEpochs + calmEpochs)` epochs, `blindEpochs` more than in 8091.

## Why

* **No service is seen** (`perchFirmHigh_unserved`).  In a service for a level `Ξ` a leader on its base column is at the height `Ξ`, so the level would be the height of `l`.  A follower of the half of `l` that is on its row for `X` makes the level `X`, since `l'` is at `X - 1/3` or higher; but `l` is under `X`.
* **`l'` is blind until `l` has come down** (`perchFirmHigh_blind`).  In a final phase the level is `X`, and all followers that are off their rows have one colour.  If `l` is above the row of `j`, it is there because of a follower of its own colour that is off its row; if it is on this row, `j` itself is off its row.  So the one colour is that of `j`.
  `l'` is under `X`, so it is there because of its own caller, whose colour is that of `l'`; and off its base column it would see all followers on their rows.  The two colours differ, so neither is possible.
* **`l` only goes down** (`perchFirmHigh_lead`): a good look sends it to the row of `j` at the lowest, a blind one leaves it, or takes it lower on its base column; under the row of `j` this is the dive of 8091 (`PerchFirmLeftDive`), which ends.
* **`j` and the others keep their places** (`perchFirmHigh_mark`, `perchFirmHigh_mate`, `perchFirmHigh_shut`, `perchFirmHigh_still`): `j` is the caller of `l`, so it rises if its colour is not after that of `l'`, else it goes down to its row; another follower is on its row, or it is the caller of `l'`.
* **Three ends** (`PerchFirmHighRun.ends`).  Within `blindEpochs` epochs `l` is on the row of `j` and `j` does not rise, and then the run of 8072 holds (`PerchFirmHighRun.run`, `perchFirmHigh_run_ends`); or `l` dives; or `l'` is blind all the time (`SevenLastHomeAlone.blind_over`).

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), and `ht` is `t ≤ T`.  *Bounds'* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hJ` (a lower bound for `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Hue* is `hue` (`l` has the colour of `j`), *Hue'* is `hue'` (`l'` has not).
*State* is `S : PerchFirmHighRun` at `t`, *Not ready* is `R : ¬ PerchFirmHighReady` at `t`.  *Core'* is `K' : NearCore` at `t + 1`.

For places `x`: *Team* is `tm`, *Even* is `ho` (`n` is even).  *Leaders* are `hl`, `hl'` (`l` leads `b`, `l'` leads `b'`), *Only* is `third` (there is no other leader), `nb` is `b ≠ b'`.
*Under* is `hx`, `lo` (`l` is on its base column, under `X`), *High* is `high` (`l'` is at `X - 1/3` or higher).  *Two* are `ne` or `gk`, and `hq`, `hq'`, `q0`, `q0'` or `hk`, `hg`, `k0`, `g0` (two followers of the half of `l` on their rows); *Idle* are `nk`, `ng` (they call no leader).
*Quiet* is `hH`, `hW` (no homecoming, no complete break), *In* is `hin` (no leader is outside), *Bases* is `home` (every leader is on its base column), *Look* is `hT : Turn` (a look with its new target), *Good* is `hS : Snd` (the view is good).  *Shown* is `hc` (the colours that a view shows are in the palette).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchFirmHighTop`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs + (blindEpochs + calmEpochs)` | PROVED: over in time, or `HomePerchFirmHighTop` for one of the two leaders |
| `over_or_firmHighTop` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, `hE` with `blindEpochs + calmEpochs`, Home, `h : HomePerchFirmHigh` | PROVED: over in time, or `HomePerchFirmHighTop` |
| `over_or_perchFirmHighTop` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, `hE` with `blindEpochs + calmEpochs`, Home, Inside, `h : Perch`, `E : Early`, `P : PerchFirmHigh` | PROVED: over in time, or `PerchFirmHighTop` |
| `HomePerchFirmHighTop.above`, `PerchFirmHighTop.above` | `h` (the state) | PROVED: `HomePerchFirmHigh`, `PerchFirmHigh` |
| `PerchFirmHighTop.cases` | `h : Perch`, `S : PerchFirmHighTop` | PROVED, the state at `t`: the cases that are left |
| **`perchFirmHigh_between_ends`** | Open, `8 ≤ n`, Bounds, Rooted, `hE` with `blindEpochs + calmEpochs`, Home, Inside, `h : Perch`, `P : PerchFirm`, `E : Early`, Hue, Hue', `lo` (`l` is under `X`), `aim₂` (its target is not under the row of `j`) | PROVED: impossible, so the start is over by `T` |
| **`PerchFirmHighRun.ends`** | Open, `8 ≤ n`, Bounds, State, `tu` (the colour of `j` is not after that of `l'`, or that of `k` is after that of `j`), `hE` with `blindEpochs + calmEpochs` | PROVED: impossible, so the start is over by `T` |
| `perchFirmHigh_run_ends` | Open, `8 ≤ n`, Bounds, `S : PerchFirmRun` at `t` (8072), `tu`, `hE` with `calmEpochs` | PROVED: impossible, so the start is over by `T` |
| **`PerchFirmHighRun.next`** | Open, `8 ≤ n`, Bounds, State, Not ready, `hE` with `tailEpochs` from `t + 1` | PROVED, one event: the state again, or the dive of 8091 |
| `PerchFirmHighRun.mates_next` | Open, `8 ≤ n`, Bounds, State, Not ready, Core', `tm'` (`Team` at `t + 1`), `E1` (`1 + restEpochs` from `t + 1`) | PROVED, one event: the other followers |
| `PerchFirmHighRun.last_next`, `PerchFirmHighRun.other_next` | Open, `8 ≤ n`, `ht`, State, Not ready | PROVED, one event: `j`; `l'` |
| `PerchFirmHighRun.lead_next` | Open, `8 ≤ n`, `ht`, State, Core', `q1` (the target of `l` at `t + 1` is not outside) | PROVED, one event: `l` |
| `PerchFirmHighRun.blind` | State, Duo, `8 ≤ n`, Not ready, `hl` (`l'` looks at `t`) | PROVED, one look: `l'` is blind |
| `PerchFirmHighRun.two` | State, Duo, `tm`, `8 ≤ n` | PROVED: `k` and another follower of the half of `l` rest on their rows and call nobody |
| `PerchFirmHighRun.run` | State, Duo, `R : PerchFirmHighReady` | PROVED: `PerchFirmRun` (8072) |
| `PerchFirmHighRun.out` | State, Duo | PROVED: no leader is outside |
| **`perchFirmHigh_blind`** | Team, Even, Leaders, `nb`, Under, `ge` (`l` is not under the row of `j`), High, `lo'` (`l'` is under `X`), Two, Idle, Hue, Hue', `hj`, `j0` (`j` is a follower of the half of `l'`, not under its row), `mates` (another follower off its row is the caller of `l'`), `call` (some follower has the colour of `l'`), `up` (`l` is above the row of `j`, or `j` is) | PROVED, one view: `l'` is blind |
| `perchFirmHigh_lead` | Team, Even, Quiet, In, Only, `nb`, Leaders, Under, `ge`, High, Two, Idle, Hue, `hj`, `sides` (the other followers are not above their rows in the half of `l'`, not under them in that of `l`), `call`, Look and Good for `l` | PROVED, one look: `l` aims between the row of `j` and its place |
| `perchFirmHigh_mark` | Team, Even, Bases, Only, `nb`, Leaders, Hue, `hj`, `firm` (`j` does not call `l'`), `near` (it calls `l`), `up` (`l` is above the row of `j`), `high` (`l'` is not on its row), `kj`, `hk`, `k0`, `nk` (`k` is another follower, on its row, and calls nobody), `j0`, `j1` (`j` is `0` to `1/4` above its row), Look for `j` | PROVED, one look: where `j` goes |
| `perchFirmHigh_mate` | Team, Even, Quiet, Bases, Only, `nb`, Leaders, `lo`, High, Hue, Hue', `hj`, `near`, `j0` (if `j` is on its row, its colour is after that of `l'`), Two, Idle, `hi`, `ij` (`i` is another follower), `sh`, `cl` (it is on its row, or it is the caller of `l'` on its calling side), Look for `i` | PROVED, one look: where `i` goes |
| `perchFirmHigh_still` | Team, Even, Quiet, Leaders, Only, Under, High, Two, `hj`, `j0` (`j` is off its row), `hi`, `i0`, `i1` (`i` is off its row by at most `1/4`), `ij` (their colours differ), Look for `i` | PROVED, one look: `i` does not move |
| `perchFirmHigh_shut` | Team, Even, Quiet, Leaders, Under, High, Two, `off'` (`l'` is off its base column), `hj`, `j0`, `j1` (`j` is above its row by at most `1/4`), `hi`, Look for `i` | PROVED, one look: the follower `i` does not move |
| `perchFirmHigh_level` | Team, Even, `hl`, Only, `hc` (the followers are shown with their colours), `F : InFinal`, Two | PROVED, one view: the level is `X` |
| **`perchFirmHigh_unserved`** | Team, Even, Leaders, Under, High, `hq`, `q0` (a follower of the half of `l` on its row), `cq` (shown with its colour), Shown | PROVED, one view: it is no service |
| `perchFirmHigh_near` | Team, Even, `hb`, `hb'`, `ne` (two different bases), `hf`, `hj` (two followers), `h` (`f` is not farther from `b'` than `j`) | PROVED: `j` is not farther from `b` than `f` |
| `PerchFirmHighRun`, `PerchFirmHighReady`, `PerchFirmHighTop`, `InPerchFirmHighTop`, `HomePerchFirmHighTop` | | DEFINED |

No computation and no simulation was made for this file (0 CPU-minutes); all statements are Lean proofs.

## Not covered here

* **`PerchFirmHighTop`**: not shown to end, nor to be impossible, and no run that is never over is given.  By `PerchFirmHighTop.cases` its cases are, all open:
  * *`l` has not the colour of `j`*: it looks at `t`; this look is not followed here;
  * *`l` has the colour of `j`, it is at `X`, and its target is not under the row of `j`*.  Here a service for the level `X` is not excluded: `perchFirmHigh_unserved` needs `l` under `X`;
  * *both leaders have the colour of `j`, `l` is strictly between this row and `X`, its target is not under the row, and `j` is exactly `1/4` above its row*.  Here the colours do not show that `l'` is blind: both leaders may be under way because of callers of one colour.
* **Whether an admitted run reaches `PerchFirmHighTop`, or the state that is taken out here**: not treated.  It is not proved that a state taken out here is not over at `t`, and strictness of the inclusion in `HomePerchFirmHigh` has no witness in Lean.
* **A foreign colour is read** (`Foreign`), and **the target of `l'` outside** (`OutRest`): kept in `HomePerchFirmHighTop` as they are.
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

namespace SevenLastHomeInPerchFirmHigh

/-! ## 1. One state: `l` on its base column, on the row of `j` or above it, but under `X` -/

section state

open SevenMixed (Turn Snd)
open SevenOver (HomeX WaitX)
open SevenLastBadInside (Shown svc_foll)
open SevenSeenInside (seenBy)
open SevenRowGroups (offs_base sig_point)
open SevenLastHomeInFallen (Firm)
open SevenLastHomeInPerchThree (lead_le)
open SevenLastHomeInNearCalm (calm_row calm_seen)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {f g i j k l l' q q' : Fin n} {b b' β v X Z Ξ ρ : ℝ} {z : ℝ × ℝ}

/-- Of two followers of the half of `b'` the one farther from `b'` is the closer one to `b`. -/
theorem perchFirmHigh_near (tm : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (hb' : Base n b') (ne : b ≠ b') (hf : Foll n (x f).1) (hj : Foll n (x j).1)
    (h : |(x f).1 - b'| ≤ |(x j).1 - b'|) : |(x j).1 - b| ≤ |(x f).1 - b| := by
  obtain ⟨u1, u2⟩ := abs_le.1 (onCol_abs (tm.onCol hf))
  obtain ⟨u3, u4⟩ := abs_le.1 (onCol_abs (tm.onCol hj))
  have bb := SevenLastHomeWide.bases ho hb hb' ne
  rcases (base_even ho).1 hb' with h4 | h4
  · have h5 : b = -half n := by linarith
    rw [h4, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h
    rw [h5, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have h5 : b = half n := by linarith
    rw [h4, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h
    rw [h5, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- **No service is seen, whatever colours are shown**: `l` is on its base column under `X`, `l'` is at `X - 1/3` or higher, and a follower `q` of the half of `l`, shown with its colour, is on its row for `X`. -/
theorem perchFirmHigh_unserved (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (hl' : Leads x b' l') (hx : (x l).1 = b) (lo : (x l).2 < X) (high : X - 1 / 3 ≤ (x l').2)
    (hq : Foll n (x q).1 ∧ Own b (x q).1) (q0 : gap col x X q = 0) (cq : c q = col q) (hc : ∀ i, c i ∈ palette col) : ¬ InService n (palette col) (Shown x c v) Ξ := fun hI => by
  have b0 := SevenRowGroups.ne_zero tm.n5 ho hl.1
  have l1 := lead_le tm ho hl' hc (.inl hI)
  have r1 := calm_row col X q
  have e1 : (x q).2 = rowOf col X q := sub_eq_zero.1 q0
  rcases svc_foll cq hq.1 hI with h | h | ⟨β, p, hp, op, h, -⟩
  · linarith
  · have lv : Ξ + v = X := by rw [e1] at h; unfold rowOf row at h; linarith
    rcases hI.2.2 b hl.1 _ (Shown.mem l) hl.2 with h1 | ⟨q₀, hq₀, hf, ow, ⟨s, -, -, h1, h2⟩, -⟩
    · have h1 : (x l).2 - v = Ξ := congrArg Prod.snd h1
      linarith
    · obtain ⟨g, rfl⟩ := Shown.ex hq₀
      have h3 := (sig_point (Ξ := Ξ) tm.n5 ho hl.1 (tm.onCol hf) ow hf (rk_pos (hc g)) (rk_le (palette col) (c g))).1
      have h1 : (x l).1 - b = s * ((sig n (palette col).card b Ξ (x g).1 (rk (palette col) (c g))).1 - b) := h1
      have h2 : (x l).2 - v - Ξ = s * ((sigOf n (palette col) b Ξ (((x g).1, (x g).2 - v), c g)).2 - Ξ) := h2
      have s0 : s = 0 := by
        rw [hx, sub_self] at h1
        refine (mul_eq_zero.1 h1.symm).resolve_right fun h4 => ?_
        rw [sub_eq_zero.1 h4, offs_base b0] at h3; exact lt_irrefl _ h3
      rw [s0, zero_mul] at h2
      linarith
  · obtain rfl := own_unique hl.1 hp.1 (tm.onCol hq.1) hq.2 op
    obtain rfl := tm.lead_one hl hp
    have h3 := (sig_point (Ξ := Ξ + v) tm.n5 ho hl.1 (tm.onCol hq.1) hq.2 hq.1 (rk_pos (mem_palette col q)) (rk_le (palette col) (col q))).1
    rw [h] at hx
    have hx : (sig n (palette col).card b (Ξ + v) (x q).1 (rk (palette col) (col q))).1 = b := hx
    rw [hx, offs_base b0] at h3; exact lt_irrefl _ h3

/-- **The level of a final phase that is seen is `X`**, if two followers of one half are on their rows for `X`: else both would call the same leader. -/
theorem perchFirmHigh_level (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (hc : ∀ f, Foll n (x f).1 → c f = col f)
    (F : InFinal n (palette col) (Shown x c v) Z) (ne : q ≠ q') (hq : Foll n (x q).1 ∧ Own b (x q).1) (hq' : Foll n (x q').1 ∧ Own b (x q').1) (q0 : gap col x X q = 0) (q0' : gap col x X q' = 0) : Z + v = X := by
  by_contra no
  have sh : ∀ {f}, gap col x X f = 0 → gap col x (Z + v) f = X - (Z + v) := fun {f} h => by unfold gap rowOf row at h ⊢; linarith
  have n1 : gap col x (Z + v) q ≠ 0 := fun h => no (by rw [sh q0] at h; linarith)
  have n2 : gap col x (Z + v) q' ≠ 0 := fun h => no (by rw [sh q0'] at h; linarith)
  obtain ⟨-, one, ⟨β, p, hp, -, near, tw⟩, -⟩ := SevenLastHomeInTop.calls_of hc F hq.1 n1
  obtain ⟨-, -, ⟨β', p', hp', -, near', tw'⟩, -⟩ := SevenLastHomeInTop.calls_of hc F hq'.1 n2
  have hcol := one q' hq'.1 n2
  have same : β = β' := by
    rw [sh q0] at tw
    rw [sh q0'] at tw'
    rcases tw with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases tw' with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [← own_unique hl.1 hp.1 (tm.onCol hq.1) hq.2 a2, ← own_unique hl.1 hp'.1 (tm.onCol hq'.1) hq'.2 b2]
    · linarith
    · linarith
    · have h1 := (third β p hp).resolve_left fun h => a2 (h.1 ▸ hq.2)
      have h2 := (third β' p' hp').resolve_left fun h => b2 (h.1 ▸ hq'.2)
      rw [h1.1, h2.1]
  subst same
  exact ne (SevenHaltSix.only_one tm ho hp.1 hq.1 hq'.1 (near q' hq'.1 hcol) (near' q hq.1 hcol.symm))

/-- **A follower does not move while `l'` is off its base column**, if `j` is above its row by at most `1/4` and `l` is on its base column under `X`: no service is seen, and in a final phase with a leader off its base column all followers are on their rows. -/
theorem perchFirmHigh_shut (tm : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hl : Leads x b l) (hl' : Leads x b' l') (hx : (x l).1 = b) (lo : (x l).2 < X) (high : X - 1 / 3 ≤ (x l').2)
    (ne : q ≠ q') (hq : Foll n (x q).1 ∧ Own b (x q).1) (hq' : Foll n (x q').1 ∧ Own b (x q').1) (q0 : gap col x X q = 0) (q0' : gap col x X q' = 0)
    (off' : (x l').1 ≠ b') (hj : Foll n (x j).1) (j0 : 0 < gap col x X j) (j1 : gap col x X j ≤ 1 / 4) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) : z = x i := by
  refine (SevenLastBadInside.gate tm hW hH hi hT).resolve_right ?_
  rintro ⟨c, hc, cf, Ξ, hS⟩
  obtain ⟨p, pi, hp, p0⟩ : ∃ p, p ≠ i ∧ (Foll n (x p).1 ∧ Own b (x p).1) ∧ gap col x X p = 0 := by
    by_cases h : q = i
    · exact ⟨q', fun h' => ne (h.trans h'.symm), hq', q0'⟩
    · exact ⟨q, h, hq, q0⟩
  rcases hS with hI | hI
  · exact perchFirmHigh_unserved tm ho hl hl' hx lo high hp p0 (cf p pi hp.1) hc hI
  have all : ∀ q ∈ Shown x c (x i).2, Foll n q.1.1 → Right (palette col) Ξ q := by
    rcases hI.2 b' hl'.1 _ (Shown.mem l') hl'.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h off'
    · exact absurd (congrArg Prod.fst h) off'
    · exact absurd h off'
    · exact h
  have on : ∀ g, Foll n (x g).1 → (x g).2 - (x i).2 = Ξ - ((rk (palette col) (c g) : ℝ) + 1 / 2) := fun g fg => all _ (Shown.mem g) fg
  have h1 := on p hp.1
  have h2 := on j hj
  rw [cf p pi hp.1] at h1
  unfold gap rowOf row at p0 j0 j1
  have h3 : (x j).2 = X - ((rk (palette col) (c j) : ℝ) + 1 / 2) := by linarith
  rw [h3] at j0 j1
  have h4 : (rk (palette col) (c j) : ℝ) < rk (palette col) (col j) := by linarith
  have h5 : (rk (palette col) (col j) : ℝ) < rk (palette col) (c j) + 1 := by linarith
  have h4 : rk (palette col) (c j) < rk (palette col) (col j) := by exact_mod_cast h4
  have h5 : rk (palette col) (col j) < rk (palette col) (c j) + 1 := by exact_mod_cast h5
  omega

/-- **A follower off its row does not move while `j`, of another colour, is off its row too**: no service is seen, and in a final phase all that are off their rows have one colour. -/
theorem perchFirmHigh_still (tm : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hl : Leads x b l) (hl' : Leads x b' l') (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l'))
    (hx : (x l).1 = b) (lo : (x l).2 < X) (high : X - 1 / 3 ≤ (x l').2)
    (ne : q ≠ q') (hq : Foll n (x q).1 ∧ Own b (x q).1) (hq' : Foll n (x q').1 ∧ Own b (x q').1) (q0 : gap col x X q = 0) (q0' : gap col x X q' = 0)
    (hj : Foll n (x j).1) (j0 : gap col x X j ≠ 0) (hi : Foll n (x i).1) (i0 : gap col x X i ≠ 0) (i1 : |gap col x X i| ≤ 1 / 4) (ij : col i ≠ col j) (hT : Turn col x i ρ z) : z = x i := by
  refine (SevenLastBadInside.gate tm hW hH hi hT).resolve_right ?_
  rintro ⟨c, hc, cf, Ξ, hS⟩
  have qi : q ≠ i := fun h => i0 (h ▸ q0)
  rcases hS with hI | hI
  · exact perchFirmHigh_unserved tm ho hl hl' hx lo high hq q0 (cf q qi hq.1) hc hI
  -- `i` is shown with its own colour
  have ci : c i = col i := by
    have h1 : |(x q).2 - (x i).2 - (Ξ - ((rk (palette col) (c q) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hI.1 _ (Shown.mem q) hq.1).1
    have h2 : |(x i).2 - (x i).2 - (Ξ - ((rk (palette col) (c i) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hI.1 _ (Shown.mem i) hi).1
    rw [cf q qi hq.1] at h1
    unfold gap rowOf row at q0 i1
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨a3, a4⟩ := abs_le.1 h2
    obtain ⟨a5, a6⟩ := abs_le.1 i1
    have u1 : (rk (palette col) (c i) : ℝ) < rk (palette col) (col i) + 1 := by linarith
    have u2 : (rk (palette col) (col i) : ℝ) < rk (palette col) (c i) + 1 := by linarith
    have u1 : rk (palette col) (c i) < rk (palette col) (col i) + 1 := by exact_mod_cast u1
    have u2 : rk (palette col) (col i) < rk (palette col) (c i) + 1 := by exact_mod_cast u2
    exact rk_eq_of_mem (hc i) (mem_palette col i) (by omega)
  have cf : ∀ f, Foll n (x f).1 → c f = col f := fun f hf => by
    by_cases h : f = i
    · rw [h]; exact ci
    · exact cf f h hf
  have lv := perchFirmHigh_level tm ho hl third cf hI ne hq hq' q0 q0'
  exact ij ((SevenLastHomeInTop.calls_of cf hI hj (by rw [lv]; exact j0)).2.1 i hi (by rw [lv]; exact i0))

/-- **`l'` is blind**, if it has another colour than `j`, whose colour `l` has: both leaders are under `X`, `l` on its base column on the row of `j` or above it, and `l` is above this row or `j` is above it. -/
theorem perchFirmHigh_blind (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (hl' : Leads x b' l') (nb : b ≠ b') (hx : (x l).1 = b) (lo : (x l).2 < X) (ge : rowOf col X j ≤ (x l).2) (high : X - 1 / 3 ≤ (x l').2) (lo' : (x l').2 < X)
    (gk : g ≠ k) (hk : Foll n (x k).1 ∧ Own b (x k).1) (hg : Foll n (x g).1 ∧ Own b (x g).1) (k0 : gap col x X k = 0) (g0 : gap col x X g = 0)
    (nk : ∀ β p, Leads x β p → ¬ Caller col x β p k) (ng : ∀ β p, Leads x β p → ¬ Caller col x β p g) (hue : col l = col j) (hue' : col l' ≠ col j) (hj : Foll n (x j).1 ∧ Own b' (x j).1) (j0 : 0 ≤ gap col x X j)
    (mates : ∀ f, Foll n (x f).1 → f ≠ j → gap col x X f ≠ 0 → Caller col x b' l' f) (call : ∃ f, Foll n (x f).1 ∧ col f = col l') (up : rowOf col X j < (x l).2 ∨ 0 < gap col x X j) : ¬ Snd col x l' := by
  rintro ⟨a, ha, -, Ξ, hI⟩
  have hI : InService n (palette col) (seenBy col x l' a) Ξ ∨ InFinal n (palette col) (seenBy col x l' a) Ξ := hI
  have nl : ∀ {f}, Foll n (x f).1 → f ≠ l' := fun hf h => tm.not_foll hl' (h ▸ hf)
  have ll : l ≠ l' := fun h => nb (tm.lead_base hl (h ▸ hl'))
  rcases hI with hI | hI
  · rw [calm_seen] at hI
    refine perchFirmHigh_unserved tm ho hl hl' hx lo high hk k0 (ite_eq_right (nl hk.1)) (fun i => ?_) hI
    by_cases h : i = l'
    · simp only [h, ite_true]; exact ha
    · simp only [h, ite_false]; exact mem_palette col i
  obtain rfl := SevenHaltSix.reading_kept tm ho hl' hI gk.symm hk.1 hg.1 k0 g0 nk ng
  have eo : ∀ {f}, off (palette col) Ξ (x f, col f) = gap col x Ξ f := by intro f; unfold off gap rowOf; rfl
  have q0 : ∀ {f}, |gap col x Ξ f| = 1 / 4 → gap col x Ξ f ≠ 0 := fun h h' => by rw [h', abs_zero] at h; norm_num at h
  have one : ∀ {f f'}, Foll n (x f).1 → Foll n (x f').1 → gap col x Ξ f ≠ 0 → gap col x Ξ f' ≠ 0 → col f' = col f := fun {f f'} hf hf' h h' => by
    have hI' := hI
    rw [calm_seen] at hI'
    exact (SevenLastHomeInTop.calls_of (fun f hf => ite_eq_right (nl hf)) hI' hf (by rw [add_zero]; exact h)).2.1 f' hf' (by rw [add_zero]; exact h')
  -- where `l` is
  have wl : rowOf col Ξ j < (x l).2 → ∃ f, Foll n (x f).1 ∧ col f = col j ∧ gap col x Ξ f ≠ 0 := fun h => by
    rcases SevenSeenOver.home_place tm (fun f hf => nl hf) hI hl hx with ⟨h', -⟩ | h' | ⟨-, -, f, hf, hc, -, hg⟩ | ⟨h', -⟩
    · rw [ite_eq_right ll, hue] at h'; unfold rowOf at h; linarith
    · linarith
    · rw [ite_eq_right (nl hf), ite_eq_right ll] at hc
      rw [ite_eq_right (nl hf), eo] at hg
      exact ⟨f, hf, hc.trans hue, q0 hg⟩
    · exact absurd (by rw [ite_eq_right (nl hj.1), ite_eq_right ll]; exact hue.symm) (h' j hj.1)
  have off_ : ∃ f, Foll n (x f).1 ∧ col f = col j ∧ gap col x Ξ f ≠ 0 := up.elim wl fun h => ⟨j, hj.1, rfl, h.ne'⟩
  obtain ⟨f₀, h1, h2, h3⟩ := off_
  by_cases on : (x l').1 = b'
  swap
  · exact h3 ((SevenSeenOver.off_ray hI (fun f hf => nl hf) hl' on).1 f₀ h1)
  rcases SevenSeenOver.home_place tm (fun f hf => nl hf) hI hl' on with ⟨h, -⟩ | h | ⟨-, -, f, hf, -, hC, hg⟩ | ⟨h, -⟩
  · rw [ite_eq_left rfl] at h
    have : (0 : ℝ) ≤ rk (palette col) a := Nat.cast_nonneg _
    unfold row at h; linarith
  · linarith
  · rw [ite_eq_right (nl hf)] at hC hg
    have tw := hC.2.2
    rw [eo] at hg tw
    have fj : f ≠ j := by
      rintro rfl
      rcases tw with ⟨h, -⟩ | ⟨-, h⟩
      · linarith
      · exact h hj.2
    exact hue' ((mates f hf fj (q0 hg)).2.1.symm.trans ((one h1 hf h3 (q0 hg)).trans h2))
  · obtain ⟨f, hf, hc⟩ : ∃ f, Foll n (x f).1 ∧ col f = a := by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      rcases tm.foll_or i with h' | ⟨β, h'⟩
      · exact ⟨i, h', rfl⟩
      · by_cases hi : i = l'
        · rw [hi]; exact call
        · have : i = l := by
            by_contra hil
            rcases tm.foll_or l with h'' | ⟨-, -⟩
            · exact tm.not_foll hl h''
            · have := SevenLastHomeWide.bases ho hl.1 hl'.1 nb
              have : β = b ∨ β = b' := by
                rcases (base_even ho).1 h'.1 with h5 | h5 <;> rcases (base_even ho).1 hl.1 with h6 | h6
                · exact .inl (h5.trans h6.symm)
                · right; rw [this, h5, h6]; ring
                · right; rw [this, h5, h6]
                · exact .inl (h5.trans h6.symm)
              rcases this with rfl | rfl
              · exact hil (tm.lead_one h' hl)
              · exact hi (tm.lead_one h' hl')
          rw [this]; exact ⟨j, hj.1, hue.symm⟩
    exact h f hf (by rw [ite_eq_right (nl hf), ite_eq_left rfl]; exact hc)

/-- **A good look of `l`** on its base column, on the row of `j` or above it, under `X`: it stays on the base column, does not rise, and does not aim under the row. -/
theorem perchFirmHigh_lead (tm : Team x col e) (ho : ¬ Odd n) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1)
    (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (nb : b ≠ b')
    (hl : Leads x b l) (hl' : Leads x b' l') (hx : (x l).1 = b) (lo : (x l).2 < X) (ge : rowOf col X j ≤ (x l).2) (high : X - 1 / 3 ≤ (x l').2)
    (gk : g ≠ k) (hk : Foll n (x k).1 ∧ Own b (x k).1) (hg : Foll n (x g).1 ∧ Own b (x g).1) (k0 : gap col x X k = 0) (g0 : gap col x X g = 0)
    (nk : ∀ β p, Leads x β p → ¬ Caller col x β p k) (ng : ∀ β p, Leads x β p → ¬ Caller col x β p g) (hue : col l = col j) (hj : Foll n (x j).1 ∧ Own b' (x j).1)
    (sides : ∀ f, Foll n (x f).1 → f ≠ j → (Own b' (x f).1 ∧ gap col x X f ≤ 0) ∨ (Own b (x f).1 ∧ 0 ≤ gap col x X f)) (call : ∃ f, Foll n (x f).1 ∧ col f = col l')
    (hT : Turn col x l ρ z) (hS : Snd col x l) : z.1 = b ∧ rowOf col X j ≤ z.2 ∧ z.2 ≤ (x l).2 := by
  obtain ⟨a, ha, -, Ξ, hI⟩ := hS
  have hI : InService n (palette col) (seenBy col x l a) Ξ ∨ InFinal n (palette col) (seenBy col x l a) Ξ := hI
  have nl : ∀ {f}, Foll n (x f).1 → f ≠ l := fun hf h => tm.not_foll hl (h ▸ hf)
  rcases hI with hI | hI
  · exfalso
    rw [calm_seen] at hI
    refine perchFirmHigh_unserved tm ho hl hl' hx lo high hk k0 (ite_eq_right (nl hk.1)) (fun i => ?_) hI
    by_cases h : i = l
    · simp only [h, ite_true]; exact ha
    · simp only [h, ite_false]; exact mem_palette col i
  obtain rfl := SevenHaltSix.reading_kept tm ho hl hI gk.symm hk.1 hg.1 k0 g0 nk ng
  obtain ⟨zt, γ, c0, c1, ez, -, h⟩ := SevenSeenOver.lead_go tm ho hl hT hH hW hin ha hI ⟨k, hk.1, k0⟩
  suffices h : zt.1 = b ∧ rowOf col Ξ j ≤ zt.2 ∧ zt.2 ≤ (x l).2 by
    obtain ⟨h1, h2, h3⟩ := h
    rw [ez, SevenOver.part_fst, SevenOver.part_snd, h1, hx]
    exact ⟨by ring, by nlinarith [mul_nonneg c0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 ge)], by nlinarith [mul_nonneg c0 (sub_nonneg.2 h3)]⟩
  rcases h with ⟨h | ⟨β, P, hP, hb, h⟩, -⟩ | ⟨-, z1, ⟨f, hf, h, z2⟩ | ⟨none, ⟨h, -⟩ | ⟨-, h'⟩⟩⟩
  · exact absurd hx h
  · obtain ⟨-, rfl⟩ := (third β P hP).resolve_left fun h => hb h.1
    obtain ⟨f, hf, h'⟩ := call
    exact absurd h' (h f hf)
  · obtain rfl : f = j := by
      by_contra fj
      rcases sides f hf fj with ⟨o, h1⟩ | ⟨o, h1⟩
      · rcases h with ⟨h2, -⟩ | ⟨-, h2⟩
        · exact nb (own_unique hl.1 hl'.1 (tm.onCol hf) h2 o)
        · linarith
      · rcases h with ⟨-, h2⟩ | ⟨h2, -⟩
        · linarith
        · exact h2 o
    exact ⟨z1, z2.ge, z2.le.trans ge⟩
  · rw [h]; exact ⟨hx, ge, le_rfl⟩
  · exfalso
    rcases SevenSeenOver.home_place tm (fun f hf => nl hf) hI hl hx with ⟨h, -⟩ | h | ⟨-, -, f, hf, -, hC, hg⟩ | ⟨h, -⟩
    · rw [ite_eq_left rfl] at h
      exact h' _ (rk_pos ha) (rk_le _ _) h
    · linarith
    · rw [ite_eq_right (nl hf)] at hC hg
      have eo : off (palette col) Ξ (x f, col f) = gap col x Ξ f := by unfold off gap rowOf; rfl
      have tw := hC.2.2
      rw [eo] at hg tw
      refine none ⟨f, hf, ?_⟩
      rcases tw with ⟨t1, t2⟩ | ⟨t1, t2⟩
      · rw [abs_of_neg t1] at hg; exact .inl ⟨t2, by linarith⟩
      · rw [abs_of_pos t1] at hg; exact .inr ⟨t2, hg⟩
    · obtain ⟨f, hf, h1⟩ : ∃ f, Foll n (x f).1 ∧ col f = a := by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
        rcases tm.foll_or i with h' | ⟨β, h'⟩
        · exact ⟨i, h', rfl⟩
        · rcases third β i h' with ⟨-, rfl⟩ | ⟨-, rfl⟩
          exacts [⟨j, hj.1, hue.symm⟩, call]
      exact h f hf (by rw [ite_eq_right (nl hf), ite_eq_left rfl]; exact h1)

/-- **One look of `j` with both leaders on their base columns**, `l` above the row of `j`, whose colour it has: `j` stays `0` to `1/4` above its row; it goes lower only if the colour of `l'` is before its own, and rises only if it is not. -/
theorem perchFirmHigh_mark (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (nb : b ≠ b') (hl : Leads x b l) (hl' : Leads x b' l')
    (hue : col l = col j) (hj : Foll n (x j).1 ∧ Own b' (x j).1) (firm : ¬ Caller col x b' l' j) (near : Caller col x b l j) (up : rowOf col X j < (x l).2) (high : gap col x X l' ≠ 0)
    (kj : k ≠ j) (hk : Foll n (x k).1) (k0 : gap col x X k = 0) (nk : ∀ β p, Leads x β p → ¬ Caller col x β p k) (j0 : 0 ≤ gap col x X j) (j1 : gap col x X j ≤ 1 / 4) (hT : Turn col x j ρ z) :
    (0 ≤ z.2 - rowOf col X j ∧ z.2 - rowOf col X j ≤ 1 / 4) ∧ (col j ≤ col l' → gap col x X j ≤ z.2 - rowOf col X j) ∧ (col l' < col j → z.2 - rowOf col X j ≤ gap col x X j) := by
  have ez : z.2 - rowOf col X j = gap col x X j + (z.2 - (x j).2) := by unfold gap; ring
  have lj : gap col x X l ≠ 0 := by
    have : rowOf col X l = rowOf col X j := by unfold rowOf; rw [hue]
    unfold gap; rw [this]; linarith
  rcases SevenSeenOver.foll_go tm ho hj.1 hT home (abs_le.2 ⟨by linarith, j1⟩) ⟨k, kj, hk, k0, nk⟩ with h | ⟨γ, d, c0, c1, e2, ⟨-, ⟨β, p, hw, o⟩, -⟩ | ⟨rfl, -, -, nB, -⟩ | ⟨rfl, h⟩⟩
  · rw [ez, h]; exact ⟨⟨by linarith, by linarith⟩, fun _ => by linarith, fun _ => by linarith⟩
  · exfalso
    rcases third β p hw.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact nb (own_unique hl.1 hl'.1 (tm.onCol hj.1) o hj.2)
    · exact firm hw.2.1
  · rw [ez, e2]
    have h4 : 0 ≤ 1 / 4 - gap col x X j := by linarith
    exact ⟨⟨by nlinarith [mul_nonneg c0 h4], by nlinarith [mul_nonneg (sub_nonneg.2 c1) h4]⟩, fun _ => by nlinarith [mul_nonneg c0 h4], fun h => absurd ⟨b', l', hl', h, high⟩ nB⟩
  · have lt : col l' < col j := by
      rcases h with h | ⟨β, p, hp, h, -⟩
      · exact absurd ⟨b, l, hl, near, lj⟩ h
      · rcases third β p hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact absurd hue h.ne
        · exact h
    rw [ez, e2]
    exact ⟨⟨by nlinarith [mul_nonneg (sub_nonneg.2 c1) j0], by nlinarith [mul_nonneg c0 j0]⟩, fun h => absurd lt h.not_gt, fun _ => by nlinarith [mul_nonneg c0 j0]⟩

/-- **One look of another follower `i` with both leaders on their base columns**: it stays on its row, or it is the caller of `l'` and its call does not go back. -/
theorem perchFirmHigh_mate (tm : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (home : ∀ b l, Leads x b l → (x l).1 = b) (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (nb : b ≠ b')
    (hl : Leads x b l) (hl' : Leads x b' l') (lo : (x l).2 < X) (high : X - 1 / 3 ≤ (x l').2)
    (hue : col l = col j) (hue' : col l' ≠ col j) (hj : Foll n (x j).1) (near : Caller col x b l j) (j0 : gap col x X j = 0 → col l' < col j)
    (gk : g ≠ k) (hk : Foll n (x k).1 ∧ Own b (x k).1) (hg : Foll n (x g).1 ∧ Own b (x g).1) (k0 : gap col x X k = 0) (g0 : gap col x X g = 0)
    (nk : ∀ β p, Leads x β p → ¬ Caller col x β p k) (ng : ∀ β p, Leads x β p → ¬ Caller col x β p g) (hi : Foll n (x i).1) (ij : i ≠ j)
    (sh : (Own b' (x i).1 ∧ -(1 / 4) ≤ gap col x X i ∧ gap col x X i ≤ 0) ∨ (Own b (x i).1 ∧ 0 ≤ gap col x X i ∧ gap col x X i ≤ 1 / 4)) (cl : gap col x X i ≠ 0 → Caller col x b' l' i) (hT : Turn col x i ρ z) :
    ((Own b' (x i).1 ∧ z.2 - rowOf col X i ≤ gap col x X i ∧ gap col x X i ≤ 0 ∧ -(1 / 4) ≤ z.2 - rowOf col X i) ∨
      (Own b (x i).1 ∧ 0 ≤ gap col x X i ∧ gap col x X i ≤ z.2 - rowOf col X i ∧ z.2 - rowOf col X i ≤ 1 / 4)) ∧ (z.2 - rowOf col X i = 0 ∨ Caller col x b' l' i) := by
  have ez : z.2 - rowOf col X i = gap col x X i + (z.2 - (x i).2) := by unfold gap; ring
  have i1 : |gap col x X i| ≤ 1 / 4 := by rcases sh with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  have stay : z.2 = (x i).2 → ((Own b' (x i).1 ∧ z.2 - rowOf col X i ≤ gap col x X i ∧ gap col x X i ≤ 0 ∧ -(1 / 4) ≤ z.2 - rowOf col X i) ∨
      (Own b (x i).1 ∧ 0 ≤ gap col x X i ∧ gap col x X i ≤ z.2 - rowOf col X i ∧ z.2 - rowOf col X i ≤ 1 / 4)) ∧ (z.2 - rowOf col X i = 0 ∨ Caller col x b' l' i) := fun h => by
    have e3 : z.2 - rowOf col X i = gap col x X i := by rw [ez, h]; ring
    rw [e3]
    exact And.intro (sh.imp (fun ⟨o, h1, h2⟩ => ⟨o, le_rfl, h2, h1⟩) fun ⟨o, h1, h2⟩ => ⟨o, h1, le_rfl, h2⟩) (or_iff_not_imp_left.2 cl)
  by_cases both : gap col x X i ≠ 0 ∧ gap col x X j ≠ 0
  · exact stay (congrArg Prod.snd <| perchFirmHigh_still tm ho hW hH hl hl' third (home b l hl) lo high gk hg hk g0 k0 hj both.2 hi both.1 i1 (fun h => hue' ((cl both.1).2.1.symm.trans h)) hT)
  have wants : ∀ {β p}, SevenSeenOver.Wants col x X β p i → β = b' ∧ p = l' := fun {β p} ⟨hp, h, _⟩ => by
    rcases third β p hp with ⟨rfl, rfl⟩ | h'
    · exact absurd (SevenLastManyLeader.closest_one tm ho hl.1 h.1 near.1 (h.2.2 j near.1 near.2.1) (near.2.2 i h.1 h.2.1)) ij
    · exact h'
  have lrow' : gap col x X l' ≠ 0 := fun h => by
    have := calm_row col X l'
    unfold gap at h; linarith
  have h3 : ∃ f, f ≠ i ∧ Foll n (x f).1 ∧ gap col x X f = 0 ∧ ∀ β p, Leads x β p → ¬ Caller col x β p f := by
    by_cases ki : k = i
    · exact ⟨g, fun h => gk (h.trans ki.symm), hg.1, g0, ng⟩
    · exact ⟨k, ki, hk.1, k0, nk⟩
  rcases SevenSeenOver.foll_go tm ho hi hT home i1 h3 with h | ⟨γ, d, c0, c1, e2, ⟨rfl, ⟨β, p, hw, o⟩, -⟩ | ⟨rfl, ⟨β, p, hw⟩, no, -⟩ | ⟨rfl, h⟩⟩
  · exact stay (congrArg Prod.snd h)
  · obtain ⟨rfl, rfl⟩ := wants hw
    refine ⟨.inl ⟨o, ?_⟩, .inr hw.2.1⟩
    rcases sh with ⟨-, h1, h2⟩ | ⟨o', -⟩
    · rw [ez, e2]
      have h4 : 0 ≤ gap col x X i + 1 / 4 := by linarith
      exact ⟨by nlinarith [mul_nonneg c0 h4], h2, by nlinarith [mul_nonneg (sub_nonneg.2 c1) h4]⟩
    · exact absurd (own_unique hl.1 hl'.1 (tm.onCol hi) o' o) nb
  · obtain ⟨rfl, rfl⟩ := wants hw
    refine ⟨.inr ?_, .inr hw.2.1⟩
    rcases sh with ⟨o, -⟩ | ⟨o, h1, h2⟩
    · exact absurd o (no _ _ hw)
    · rw [ez, e2]
      have h4 : 0 ≤ 1 / 4 - gap col x X i := by linarith
      exact ⟨o, h1, by nlinarith [mul_nonneg c0 h4], by nlinarith [mul_nonneg (sub_nonneg.2 c1) h4]⟩
  · have i0 : gap col x X i = 0 := by
      by_contra h'
      have c2 := cl h'
      rcases h with h | ⟨β, p, hp, h, -⟩
      · exact h ⟨b', l', hl', c2, lrow'⟩
      · rcases third β p hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · have := j0 (by_contra fun h => both ⟨h', h⟩)
          rw [hue, c2.2.1] at h
          exact lt_asymm h this
        · exact h.ne c2.2.1.symm
    exact stay (by rw [e2, i0]; ring)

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
open SevenLastManyEightRest (restEpochs)
open SevenLastHomeInFallen (Firm firm_at)
open SevenLastHomeInUnmarked (look_called look_beside)
open SevenLastHomeInStalled (in_team)
open SevenLastHomeInPerchUnclear (unclear_home)
open SevenLastHomeInPerchNear (NearCore)
open SevenLastHomeInNearCalm (calm_row calm_quiet tailEpochs)
open SevenLastHomeInPerchFirm (PerchFirmAt PerchFirmRun perchFirm_caller perchFirm_not_caller perchFirm_low perchFirm_step)
open SevenLastHomeInPerchFirmLeft (PerchFirmLeftDive perchFirmLeft_before perchFirmLeft_inn perchFirmLeft_rest)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n} {t T N J : ℕ}

/-- **The state that is followed.**  `l` is on its base column with its target, on the row of `j` or above it, under `X`, and does not rise.  `l'`, whose colour is not that of `j`, is up, with a target under `X`.
`j` is the caller of `l`, `0` to `1/4` above its row, place and target; `turn`: it is above and its colour is not after that of `l'`, or it does not rise and its colour is after that of `l'`, or it does not rise and `l` is on its row.
The other followers are as in `SevenLastHomeInPerchFirm.PerchFirmAt`. -/
structure PerchFirmHighRun (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j k : Fin w.1.n) (X φ : ℝ) (t : ℕ) : Prop where
  core : NearCore r α c b b' l l' j k False X φ t
  base : (plc r α c t l).1 = b ∧ (tgt r α c t l).1 = b
  way : rowOf w.1.col X j ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 < X
  hue : w.1.col l = w.1.col j
  hue' : w.1.col l' ≠ w.1.col j
  firm : Firm (plc r α c t) w.1.col j
  near : Caller w.1.col (plc r α c t) b l j
  mates : ∀ g, Foll w.1.n (plc r α c t g).1 → g ≠ j → ((Own b' (plc r α c t g).1 ∧ gap w.1.col (tgt r α c t) X g ≤ gap w.1.col (plc r α c t) X g ∧ gap w.1.col (plc r α c t) X g ≤ 0 ∧ -(1 / 4) ≤ gap w.1.col (tgt r α c t) X g) ∨
    (Own b (plc r α c t g).1 ∧ 0 ≤ gap w.1.col (plc r α c t) X g ∧ gap w.1.col (plc r α c t) X g ≤ gap w.1.col (tgt r α c t) X g ∧ gap w.1.col (tgt r α c t) X g ≤ 1 / 4)) ∧
    (gap w.1.col (tgt r α c t) X g = 0 ∨ Caller w.1.col (plc r α c t) b' l' g)
  own : ∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → w.1.col g ≠ w.1.col j
  strip : (0 ≤ gap w.1.col (tgt r α c t) X j ∧ gap w.1.col (tgt r α c t) X j ≤ 1 / 4) ∧ 0 ≤ gap w.1.col (plc r α c t) X j ∧ gap w.1.col (plc r α c t) X j ≤ 1 / 4
  turn : (w.1.col j ≤ w.1.col l' ∧ 0 < gap w.1.col (tgt r α c t) X j ∧ 0 < gap w.1.col (plc r α c t) X j) ∨ (w.1.col l' < w.1.col j ∧ gap w.1.col (tgt r α c t) X j ≤ gap w.1.col (plc r α c t) X j) ∨
    ((plc r α c t l).2 = rowOf w.1.col X j ∧ gap w.1.col (tgt r α c t) X j ≤ gap w.1.col (plc r α c t) X j)
  late : w.1.col k ≠ w.1.col l'
  call : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l'
  high : X - 1 / 3 ≤ (plc r α c t l').2 ∧ X - 1 / 3 ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 < X
  up : φ ≤ (plc r α c t l').2 ∧ φ ≤ (tgt r α c t l').2
  inn : offs b' (plc r α c t l').1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0

/-- `l` has come down to the row of `j`, and `j` does not rise. -/
def PerchFirmHighReady (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  (plc r α c t l).2 = rowOf w.1.col X j ∧ gap w.1.col (tgt r α c t) X j ≤ gap w.1.col (plc r α c t) X j

theorem PerchFirmHighRun.out (S : PerchFirmHighRun r α c b b' l l' j k X φ t) (D : Duo r α c e b b' l l') : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
  rintro ⟨β, P, hP, h⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [S.base.1, offs_base D.b0] at h; exact lt_irrefl _ h
  · exact absurd h (not_lt.2 S.inn.1)

/-- **When `l` has come down, the state of 8072 holds.** -/
theorem PerchFirmHighRun.run (S : PerchFirmHighRun r α c b b' l l' j k X φ t) (D : Duo r α c e b b' l l') (R : PerchFirmHighReady r α c l j X t) : PerchFirmRun r α c b b' l l' j k X φ t := by
  obtain ⟨⟨ij, ik, -, -⟩, -, -⟩ := S.core.pair
  exact ⟨S.core, ⟨D.lead t, D.lead' t, fun β p h => D.third h, D.ne, S.hue, ⟨ij.foll, S.core.oj⟩, perchFirm_not_caller (D.lead' t) S.firm S.core.oj, Prod.ext S.base.1 R.1,
    Prod.ext (S.base.2.trans S.base.1.symm) (le_antisymm S.way.2.1 (R.1.le.trans S.way.1)), S.mates, S.own, ⟨S.strip.1.1, R.2, S.strip.2.2⟩, S.high.1, ⟨ik.foll, S.core.ok⟩, S.late⟩, S.firm, S.call, ⟨S.high.2.1, S.up⟩, S.inn⟩

/-- Two followers of the half of `l` that rest on their rows and call nobody; the first is `k`. -/
theorem PerchFirmHighRun.two (S : PerchFirmHighRun r α c b b' l l' j k X φ t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n) :
    ∃ g, g ≠ k ∧ (Foll w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1) ∧
      ((gap w.1.col (plc r α c t) X k = 0 ∧ gap w.1.col (tgt r α c t) X k = 0) ∧ gap w.1.col (plc r α c t) X g = 0 ∧ gap w.1.col (tgt r α c t) X g = 0) ∧
      (∀ β p, Leads (plc r α c t) β p → ¬ Caller w.1.col (plc r α c t) β p k) ∧ (∀ β p, Leads (plc r α c t) β p → ¬ Caller w.1.col (plc r α c t) β p g) ∧ ¬ Caller w.1.col (plc r α c t) b' l' g := by
  obtain ⟨⟨ij, ik, -, -⟩, -, -⟩ := S.core.pair
  have ok := S.core.ok
  have nk : ¬ Caller w.1.col (plc r α c t) b' l' k := fun h => S.late h.2.1
  have idle : ∀ {g}, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → ¬ Caller w.1.col (plc r α c t) b' l' g → ∀ β p, Leads (plc r α c t) β p → ¬ Caller w.1.col (plc r α c t) β p g := fun hg og no β p hp h => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact S.own _ hg og (h.2.1.trans S.hue)
    · exact no h
  have zero : ∀ {g}, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → ¬ Caller w.1.col (plc r α c t) b' l' g → gap w.1.col (plc r α c t) X g = 0 ∧ gap w.1.col (tgt r α c t) X g = 0 := fun {g} hg og no => by
    obtain ⟨h, h'⟩ := S.mates g hg fun h => S.own g hg og (by rw [h])
    have h' := h'.resolve_right no
    refine ⟨?_, h'⟩
    rcases h with ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩ <;> linarith
  obtain ⟨g, gk, fg, og, ng⟩ : ∃ g, g ≠ k ∧ Foll w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1 ∧ ¬ Caller w.1.col (plc r α c t) b' l' g := by
    have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
    have h2 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b) (a := k)
    obtain ⟨g, m1, g', m2, ne⟩ := Finset.one_lt_card.1 (show 1 < ((halfOf (plc r α c t) b).erase k).card by omega)
    obtain ⟨a1, a2⟩ := Finset.mem_erase.1 m1
    obtain ⟨a3, a4⟩ := Finset.mem_erase.1 m2
    by_cases h' : Caller w.1.col (plc r α c t) b' l' g
    · refine ⟨g', a3, (mem_half.1 a4).1, (mem_half.1 a4).2, fun h'' => ne ?_⟩
      exact SevenLastManyLeader.closest_one tm D.even (D.lead' t).1 h'.1 h''.1 (h'.2.2 g' h''.1 h''.2.1) (h''.2.2 g h'.1 h'.2.1)
    · exact ⟨g, a1, (mem_half.1 a2).1, (mem_half.1 a2).2, h'⟩
  exact ⟨g, gk, ⟨fg, og⟩, ⟨zero ik.foll ok nk, zero fg og ng⟩, idle ik.foll ok nk, idle fg og ng, ng⟩

/-- **Until `l` has come down, `l'` is blind.** -/
theorem PerchFirmHighRun.blind (S : PerchFirmHighRun r α c b b' l l' j k X φ t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (R : ¬ PerchFirmHighReady r α c l j X t) (hl : r.Looks t l') : ¬ Snd w.1.col (plc r α c t) l' := by
  have tm := in_team D (S.out D)
  obtain ⟨g, gk, hg, ⟨⟨k0, -⟩, g0, -⟩, nk, ng, -⟩ := S.two D tm n8
  obtain ⟨⟨ij, ik, -, -⟩, -, -⟩ := S.core.pair
  obtain ⟨f, hf, hc⟩ := S.call
  have lo' : (plc r α c t l').2 < X := by rw [← (D.look hl).1]; exact S.high.2.2
  have ge := S.way.1.trans S.way.2.1
  refine perchFirmHigh_blind tm D.even (D.lead t) (D.lead' t) D.ne S.base.1 S.way.2.2 ge S.high.1 lo' gk ⟨ik.foll, S.core.ok⟩ hg k0 g0 nk ng S.hue S.hue' ⟨ij.foll, S.core.oj⟩ S.strip.2.1 (fun f hf fj h0 => ?_) ⟨f, hf.foll, hc⟩ ?_
  · obtain ⟨h, h'⟩ := S.mates f hf fj
    refine h'.resolve_left fun h' => h0 ?_
    rcases h with ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩ <;> linarith
  · rcases S.turn with ⟨-, -, h⟩ | ⟨-, h⟩ | h
    · exact .inr h
    · exact .inl (lt_of_le_of_ne ge fun h' => R ⟨h'.symm, h⟩)
    · exact absurd h R

/-- **`l` in one event**: it stays on its base column and does not rise, and it aims at the row of `j` or higher; or it aims lower, and then no follower is more than `3/4` under it. -/
theorem PerchFirmHighRun.lead_next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : PerchFirmHighRun r α c b b' l l' j k X φ t) (K' : NearCore r α c b b' l l' j k False X φ (t + 1)) (q1 : offs b (tgt r α c (t + 1) l).1 ≤ 0) :
    ((plc r α c (t + 1) l).1 = b ∧ (tgt r α c (t + 1) l).1 = b) ∧ ((plc r α c (t + 1) l).2 ≤ (plc r α c t l).2 ∧ (tgt r α c (t + 1) l).2 ≤ (plc r α c (t + 1) l).2) ∧
      (rowOf w.1.col X j ≤ (tgt r α c (t + 1) l).2 ∨ ((tgt r α c (t + 1) l).2 < rowOf w.1.col X j ∧ ∀ g, Inner w.1.n (plc r α c t g).1 → rowOf w.1.col X j - 3 / 4 ≤ (plc r α c t g).2)) := by
  have D := O.duo
  have tm := in_team D (S.out D)
  have K := S.core
  have hHX := K.no_home
  have hW := O.no_wait ht
  obtain ⟨⟨ij, ik, -, -⟩, -, -⟩ := K.pair
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have ge := S.way.1.trans S.way.2.1
  have base : (tgt r α c (t + 1) l).1 = b := SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 K'.held.2)
  rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · obtain ⟨w1, w2, w3⟩ := S.way
    refine ⟨⟨by rw [e1, SevenOver.part_fst, S.base.1, S.base.2]; ring, base⟩, ?_, .inl (by rw [e2]; exact w1)⟩
    rw [e1, e2, SevenOver.part_snd]
    exact ⟨by nlinarith [mul_nonneg g0 (sub_nonneg.2 w2)], by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 w2)]⟩
  rw [e1]
  refine ⟨⟨S.base.1, base⟩, ?_⟩
  by_cases hS : Snd w.1.col (plc r α c t) l
  · obtain ⟨g, gk, hg, ⟨⟨k0, -⟩, g0, -⟩, nk, ng, -⟩ := S.two D tm n8
    obtain ⟨f, hf, hc⟩ := S.call
    have hin : ∀ β p, Leads (plc r α c t) β p → ¬ Outside β (plc r α c t p).1 := fun β p hp h =>
      SevenHaltSix.not_outside (SevenRowGroups.ne_zero D.n5 D.even hp.1) (not_lt.1 fun h' => S.out D ⟨β, p, hp, h'⟩) h
    obtain ⟨-, h1, h2⟩ := perchFirmHigh_lead tm D.even hHX hW hin (fun β p h => D.third h) D.ne (D.lead t) (D.lead' t) S.base.1 S.way.2.2 ge S.high.1 gk ⟨ik.foll, K.ok⟩ hg k0 g0 nk ng S.hue ⟨ij.foll, K.oj⟩
      (fun f hf fj => (S.mates f hf fj).1.imp (fun h => ⟨h.1, h.2.2.1⟩) fun h => ⟨h.1, h.2.1⟩) ⟨f, hf.foll, hc⟩ hT hS
    exact ⟨⟨le_rfl, h2⟩, .inl h1⟩
  · obtain ⟨W, ⟨-, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead t) D.b0 hT (by rw [S.base.1, offs_base D.b0]; norm_num) hHX hW hS
    have wj := hm j ij
    have sj := S.strip.2.2
    unfold gap at sj
    rcases h with h | ⟨h, -⟩ | ⟨-, h1, h⟩
    · linarith
    · exact ⟨⟨le_rfl, h.le⟩, .inl (by rw [h]; exact ge)⟩
    · refine ⟨⟨le_rfl, h1⟩, (le_or_gt _ _).imp id fun h2 => ⟨h2, fun g hg => by linarith [hm g hg]⟩⟩

/-- **`l'` in one event, until `l` has come down**: it stays up, and it does not aim at `X`; a look is blind, and does not change its height. -/
theorem PerchFirmHighRun.other_next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : PerchFirmHighRun r α c b b' l l' j k X φ t) (R : ¬ PerchFirmHighReady r α c l j X t) :
    (X - 1 / 3 ≤ (plc r α c (t + 1) l').2 ∧ X - 1 / 3 ≤ (tgt r α c (t + 1) l').2 ∧ (tgt r α c (t + 1) l').2 < X) ∧ φ ≤ (plc r α c (t + 1) l').2 ∧ φ ≤ (tgt r α c (t + 1) l').2 := by
  have D := O.duo
  obtain ⟨⟨ij, ik, -, -⟩, -, -⟩ := S.core.pair
  obtain ⟨u1, u2, u3⟩ := S.high
  obtain ⟨v1, v2⟩ := S.up
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · have mix : ∀ {B}, B ≤ (plc r α c t l').2 → B ≤ (tgt r α c t l').2 → B ≤ (plc r α c (t + 1) l').2 := fun h1 h2 => by
      rw [e1, SevenOver.part_snd]; nlinarith [mul_nonneg g0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)]
    rw [e2]
    exact ⟨⟨mix u1 u2, u2, u3⟩, mix v1 v2, v2⟩
  have same : (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := by
    obtain ⟨W, ⟨-, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (lt_of_le_of_lt S.inn.1 (by norm_num)) S.core.no_home (O.no_wait ht) (S.blind D n8 R hl)
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have wj := hm j ij
    have wk := hm k ik
    have yk : (plc r α c t k).2 = rowOf w.1.col X k := (S.core.tied.resolve_left fun h => h.1).2.2
    have rk := calm_row w.1.col X k
    have rj := calm_row w.1.col X j
    have sj := S.strip.2.2
    unfold gap at sj
    rcases h with h | ⟨h, -⟩ | ⟨-, -, h⟩
    · linarith
    · exact h
    · linarith
  have lo : (plc r α c t l').2 < X := by rw [← e0]; exact u3
  rw [e1, same]
  exact ⟨⟨u1, u1, lo⟩, v1, v1⟩

/-- **`j` in one event, until `l` has come down**: it stays `0` to `1/4` above its row, and `turn` holds again. -/
theorem PerchFirmHighRun.last_next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : PerchFirmHighRun r α c b b' l l' j k X φ t) (R : ¬ PerchFirmHighReady r α c l j X t) :
    ((0 ≤ gap w.1.col (tgt r α c (t + 1)) X j ∧ gap w.1.col (tgt r α c (t + 1)) X j ≤ 1 / 4) ∧ 0 ≤ gap w.1.col (plc r α c (t + 1)) X j ∧ gap w.1.col (plc r α c (t + 1)) X j ≤ 1 / 4) ∧
      ((w.1.col j ≤ w.1.col l' ∧ 0 < gap w.1.col (tgt r α c (t + 1)) X j ∧ 0 < gap w.1.col (plc r α c (t + 1)) X j) ∨ (w.1.col l' < w.1.col j ∧ gap w.1.col (tgt r α c (t + 1)) X j ≤ gap w.1.col (plc r α c (t + 1)) X j)) := by
  have D := O.duo
  have tm := in_team D (S.out D)
  have K := S.core
  have hHX := K.no_home
  have hW := O.no_wait ht
  obtain ⟨⟨ij, ik, -, -⟩, -, sk⟩ := K.pair
  obtain ⟨⟨j1, j2⟩, j3, j4⟩ := S.strip
  have tu : (w.1.col j ≤ w.1.col l' ∧ 0 < gap w.1.col (tgt r α c t) X j ∧ 0 < gap w.1.col (plc r α c t) X j) ∨ (w.1.col l' < w.1.col j ∧ gap w.1.col (tgt r α c t) X j ≤ gap w.1.col (plc r α c t) X j) := by
    rcases S.turn with h | h | h
    exacts [.inl h, .inr h, absurd h R]
  obtain ⟨g, gk, hg, ⟨⟨k0, -⟩, g0, -⟩, nk, ng, -⟩ := S.two D tm n8
  have ge := S.way.1.trans S.way.2.1
  rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · obtain ⟨h1, h2⟩ := perchFirm_step (X := X) e1 e2
    rw [h1, h2]
    refine ⟨⟨⟨j1, j2⟩, by nlinarith [mul_nonneg g0 j1, mul_nonneg (sub_nonneg.2 g1) j3], by nlinarith [mul_nonneg g0 (sub_nonneg.2 j2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 j4)]⟩, tu.imp (fun ⟨a1, a2, a3⟩ => ⟨a1, a2, ?_⟩) fun ⟨a1, a2⟩ => ⟨a1, ?_⟩⟩
    · rcases g1.eq_or_lt with rfl | g1
      · linarith
      · nlinarith [mul_nonneg g0 a2.le, mul_pos (sub_pos.2 g1) a3]
    · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a2)]
  have te : gap w.1.col (tgt r α c t) X j = gap w.1.col (plc r α c t) X j := by unfold gap; rw [e0]
  have same : gap w.1.col (plc r α c (t + 1)) X j = gap w.1.col (plc r α c t) X j := by rw [e1]
  rw [same]
  by_cases h' : (plc r α c t l').1 = b'
  · have up : rowOf w.1.col X j < (plc r α c t l).2 := lt_of_le_of_ne ge fun h => R ⟨h.symm, te.le⟩
    have high : gap w.1.col (plc r α c t) X l' ≠ 0 := fun h => by
      have h1 := calm_row w.1.col X l'
      have h2 := S.high.1
      unfold gap at h; linarith
    have kj : k ≠ j := fun h => S.own k ik.foll K.ok (by rw [h])
    obtain ⟨h1, h2, h3⟩ := perchFirmHigh_mark tm D.even (unclear_home D K.held.1 h' (S.out D)) (fun β p h => D.third h) D.ne (D.lead t) (D.lead' t) S.hue ⟨ij.foll, K.oj⟩ (perchFirm_not_caller (D.lead' t) S.firm K.oj) S.near up high kj ik.foll k0 nk j3 j4 hT
    exact ⟨⟨h1, j3, j4⟩, tu.imp (fun ⟨a1, _, a3⟩ => ⟨a1, lt_of_lt_of_le a3 (h2 a1), a3⟩) fun ⟨a1, _⟩ => ⟨a1, h3 a1⟩⟩
  · rcases j3.eq_or_lt with z0 | p0
    · have a1 := (tu.resolve_left fun h => by rw [← z0] at h; exact lt_irrefl _ h.2.2).1
      obtain ⟨f, fj, hf, lf⟩ := K.flat.mate D tm n8
      have kj : k ≠ j := fun h => S.own k ik.foll K.ok (by rw [h])
      have h2 : 0 ≤ gap w.1.col (tgt r α c (t + 1)) X j ∧ gap w.1.col (tgt r α c (t + 1)) X j ≤ gap w.1.col (plc r α c t) X j := by
        rcases look_called tm D.even hW hHX (D.lead t) (D.lead' t) K.held.1 S.up.1 K.high h' hf fj lf ⟨ij.foll, K.oj⟩ K.depth ⟨ik.foll, K.ok⟩ kj sk hT with h | h
        · unfold gap at j3 ⊢; rw [h]; exact ⟨j3, le_rfl⟩
        · unfold gap; exact ⟨by linarith [h.1], by linarith [h.2]⟩
      exact ⟨⟨⟨h2.1, h2.2.trans j4⟩, j3, j4⟩, .inr ⟨a1, h2.2⟩⟩
    · have h := perchFirmHigh_shut tm D.even hW hHX (D.lead t) (D.lead' t) S.base.1 S.way.2.2 S.high.1 gk hg ⟨ik.foll, K.ok⟩ g0 k0 h' ij.foll p0 j4 ij.foll hT
      have h2 : gap w.1.col (tgt r α c (t + 1)) X j = gap w.1.col (plc r α c t) X j := by unfold gap; rw [h]
      rw [h2]
      exact ⟨⟨⟨j3, j4⟩, j3, j4⟩, tu.imp (fun h => ⟨h.1, p0, p0⟩) fun h => ⟨h.1, le_rfl⟩⟩

/-- **The other followers in one event, until `l` has come down**, if enough epochs are left: their rows, or a call of `l'` that does not go back. -/
theorem PerchFirmHighRun.mates_next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmHighRun r α c b b' l l' j k X φ t) (R : ¬ PerchFirmHighReady r α c l j X t) (K' : NearCore r α c b b' l l' j k False X φ (t + 1))
    (tm' : Team (plc r α c (t + 1)) w.1.col e) (E1 : r.EpochsBetween (1 + restEpochs J N) (t + 1) T) : ∀ g, Foll w.1.n (plc r α c (t + 1) g).1 → g ≠ j →
      ((Own b' (plc r α c (t + 1) g).1 ∧ gap w.1.col (tgt r α c (t + 1)) X g ≤ gap w.1.col (plc r α c (t + 1)) X g ∧ gap w.1.col (plc r α c (t + 1)) X g ≤ 0 ∧ -(1 / 4) ≤ gap w.1.col (tgt r α c (t + 1)) X g) ∨
      (Own b (plc r α c (t + 1) g).1 ∧ 0 ≤ gap w.1.col (plc r α c (t + 1)) X g ∧ gap w.1.col (plc r α c (t + 1)) X g ≤ gap w.1.col (tgt r α c (t + 1)) X g ∧ gap w.1.col (tgt r α c (t + 1)) X g ≤ 1 / 4)) ∧
      (gap w.1.col (tgt r α c (t + 1)) X g = 0 ∨ Caller w.1.col (plc r α c (t + 1)) b' l' g) := by
  intro i hi' ij'
  have ht : t ≤ T := by have := epochs_le E1; omega
  have D := O.duo
  have tm := in_team D (S.out D)
  have K := S.core
  have hHX := K.no_home
  have hW := O.no_wait ht
  obtain ⟨⟨ij, ik, -, -⟩, -, -⟩ := K.pair
  have ii' := inner_of tm' hi'
  have ii := D.inner t ii'
  obtain ⟨sh, or⟩ := S.mates i ii.foll ij'
  rw [D.column (t + 1) ii]
  rcases D.one t i with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · obtain ⟨h1, h2⟩ := perchFirm_step (X := X) e1 e2
    rw [h1, h2]
    refine ⟨sh.imp (fun ⟨o, a1, a2, a3⟩ => ⟨o, ?_, ?_, a3⟩) fun ⟨o, a1, a2, a3⟩ => ⟨o, ?_, ?_, a3⟩, or.imp id fun h => perchFirm_caller D tm tm' h⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a1)]
    · nlinarith [mul_nonneg g0 (sub_nonneg.2 a1)]
    · nlinarith [mul_nonneg g0 (sub_nonneg.2 a2)]
    · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a2)]
  have same : gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i := by rw [e1]
  have te : gap w.1.col (tgt r α c t) X i = gap w.1.col (plc r α c t) X i := by unfold gap; rw [e0]
  rw [same]
  rw [te] at sh or
  obtain ⟨g, gk, hg, ⟨⟨k0, -⟩, g0, -⟩, nk, ng, -⟩ := S.two D tm n8
  by_cases h' : (plc r α c t l').1 = b'
  · have j0 : gap w.1.col (plc r α c t) X j = 0 → w.1.col l' < w.1.col j := fun h => by
      rcases S.turn with h1 | h1 | h1
      · rw [h] at h1; exact absurd h1.2.2 (lt_irrefl _)
      · exact h1.1
      · exact absurd h1 R
    obtain ⟨h1, h2⟩ := perchFirmHigh_mate tm D.even hW hHX (unclear_home D K.held.1 h' (S.out D)) (fun β p h => D.third h) D.ne (D.lead t) (D.lead' t) S.way.2.2 S.high.1 S.hue S.hue' ij.foll S.near j0 gk ⟨ik.foll, K.ok⟩ hg k0 g0 nk ng ii.foll ij'
      (sh.imp (fun h => ⟨h.1, h.2.2.2, h.2.2.1⟩) fun h => ⟨h.1, h.2.1, h.2.2.2⟩) or.resolve_left hT
    exact ⟨h1, h2.imp id fun h => perchFirm_caller D tm tm' h⟩
  obtain ⟨-, j3, j4⟩ := S.strip
  rcases j3.eq_or_lt with z0 | p0
  swap
  · have h := perchFirmHigh_shut tm D.even hW hHX (D.lead t) (D.lead' t) S.base.1 S.way.2.2 S.high.1 gk hg ⟨ik.foll, K.ok⟩ g0 k0 h' ij.foll p0 j4 ii.foll hT
    have h2 : gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i := by unfold gap; rw [h]
    rw [h2]
    exact ⟨sh, or.imp id fun h => perchFirm_caller D tm tm' h⟩
  rcases sh with ⟨o, a1, a2, a3⟩ | ⟨o, a1, a2, a3⟩
  · have down : (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 := by
      rcases SevenSeenService.foll_look tm hW hHX ii.foll hT with h | home | ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩
      · rw [h]
      · exact absurd (home b' l' (D.lead' t)) h'
      · exact h
    obtain ⟨⟨⟨p1, -⟩, p2, -⟩, p3⟩ := S.last_next O n8 ht R
    have p3 : gap w.1.col (tgt r α c (t + 1)) X j ≤ gap w.1.col (plc r α c (t + 1)) X j := by
      rcases p3 with h | h
      · rcases S.turn with h1 | h1 | h1
        · rw [← z0] at h1; exact absurd h1.2.2 (lt_irrefl _)
        · exact absurd h1.1 (not_lt.2 h.1)
        · exact absurd h1 R
      · exact h.2
    unfold gap at p1 p3
    obtain ⟨l1, l2⟩ := perchFirm_low O n8 hH hN hJ K' tm' (firm_at D ij S.firm (t + 1)) (by rw [S.hue]; exact S.own k ik.foll K.ok) ⟨by linarith, by linarith⟩ ij' ii' (by rw [D.column (t + 1) ii]; exact o) (by rw [e1]; unfold gap at a2; linarith) E1
    have a2' := a2
    unfold gap at a2'
    refine ⟨.inl ⟨o, by unfold gap; linarith, a2, by unfold gap; linarith⟩, ?_⟩
    rcases l2 with h | h
    · exact .inr h
    · exact .inl (by unfold gap; linarith)
  · have h := look_beside tm D.even hW hHX (D.lead t) (D.lead' t) K.held.1 h' ⟨ii.foll, o⟩ hT
    have h2 : gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i := by unfold gap; rw [h]
    rw [h2]
    exact ⟨.inr ⟨o, a1, a2, a3⟩, or.imp id fun h => perchFirm_caller D tm tm' h⟩

/-- **One event of the state, until `l` has come down**, if enough epochs are left: the state again, or `l` dives (`SevenLastHomeInPerchFirmLeft.PerchFirmLeftDive`). -/
theorem PerchFirmHighRun.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmHighRun r α c b b' l l' j k X φ t) (R : ¬ PerchFirmHighReady r α c l j X t) (hE : r.EpochsBetween (tailEpochs J N) (t + 1) T) :
    PerchFirmHighRun r α c b b' l l' j k X φ (t + 1) ∨ ∃ g, PerchFirmLeftDive r α c b b' l l' j k g X φ (t + 1) := by
  have D := O.duo
  have tT : t + 1 ≤ T := epochs_le hE
  have ht : t ≤ T := by omega
  have tm := in_team D (S.out D)
  have K := S.core
  have hHX := K.no_home
  obtain ⟨⟨ij, ik, -, -⟩, -, -⟩ := K.pair
  have K' : NearCore r α c b b' l l' j k False X φ (t + 1) := (K.next O n8 ht).resolve_right fun ⟨Y, F⟩ => F.ends O hH hN (epochs_fewer hE (by unfold tailEpochs; omega))
  obtain ⟨q1, q2⟩ := calm_quiet O n8 hH hN K' (epochs_fewer hE (by unfold tailEpochs; omega))
  obtain ⟨base, ⟨h1, h2⟩, h3⟩ := S.lead_next O n8 ht K' q1
  have inn := perchFirmLeft_inn D S.inn
  have out' : ¬ ∃ β P, Leads (plc r α c (t + 1)) β P ∧ 0 < offs β (plc r α c (t + 1) P).1 := by
    rintro ⟨β, P, hP, h⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [base.1, offs_base D.b0] at h; exact lt_irrefl _ h
    · exact absurd h (not_lt.2 inn)
  have tm' := in_team D out'
  obtain ⟨f, hf, hc⟩ := S.call
  rcases h3 with h3 | ⟨h3, hm⟩
  · obtain ⟨high, up⟩ := S.other_next O n8 ht R
    obtain ⟨strip, tu⟩ := S.last_next O n8 ht R
    refine .inl ⟨K', base, ⟨h3, h2, h1.trans_lt S.way.2.2⟩, S.hue, S.hue', firm_at D ij S.firm (t + 1), perchFirm_caller D tm tm' S.near, S.mates_next O n8 hH hN hJ R K' tm' (epochs_fewer hE (by unfold tailEpochs; omega)), fun g hg og => ?_, strip,
      tu.imp id .inl, S.late, ⟨f, D.inner _ hf, hc⟩, high, up, inn, q2⟩
    have ig := D.inner t (inner_of tm' hg)
    exact S.own g ig.foll (by rw [← D.column (t + 1) ig]; exact og)
  · obtain ⟨g, gk, ⟨fg, og⟩, ⟨⟨k0, k1⟩, g0, g1⟩, nk, ng, ng'⟩ := S.two D tm n8
    have yk := And.intro (sub_eq_zero.1 k0) (sub_eq_zero.1 k1)
    have yg := And.intro (sub_eq_zero.1 g0) (sub_eq_zero.1 g1)
    have ig := inner_of tm fg
    have ck := S.own k ik.foll K.ok
    exact .inr ⟨g, K', base, h3, S.hue, gk, D.inner _ ig, by rw [D.column (t + 1) ig]; exact og,
      perchFirmLeft_rest O ht tm hHX (S.out D) K.held.1 gk ik.foll K.ok fg yk yg.1 nk ng, perchFirmLeft_rest O ht tm hHX (S.out D) K.held.1 gk.symm fg og ik.foll yg yk.1 ng nk,
      ⟨ck, S.late⟩, ⟨S.own g fg og, fun h => ng' (perchFirm_caller D tm' tm h)⟩, .inl (perchFirmLeft_before (X := X) (by rw [← yk.1]; exact hm k ik) ck), ⟨f, D.inner _ hf, hc⟩, inn, q2⟩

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
open SevenLastHomeInPerch (Early InPerchMany)
open SevenLastHomeInMarks (deep)
open SevenLastHomeInStalled (in_team perch_places)
open SevenLastHomeInPerchClose (snug_rest)
open SevenLastHomeInNearCalm (calm_quiet calm_lead calm_row tailEpochs blindEpochs calmEpochs)
open SevenLastHomeInPerchClear (PerchFirm)
open SevenLastHomeInPerchFirm (PerchFirmRun perchFirm_core perchFirm_late)
open SevenLastHomeInPerchFirmLeft (PerchFirmHigh InPerchFirmHigh HomePerchFirmHigh over_or_homePerchFirmHigh perchFirmLeft_call perchFirmLeft_other perchFirmLeft_dives perchFirmLeft_sees perchFirmLeft_turn)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j k : Fin w.1.n} {s t T N J : ℕ}

/-- **The state of 8072 does not last**, whatever the order of the colours of `j` and `l'` is, if the colour of `j` is not after that of `l'` or the colour of `k` is after that of `j` (the argument of `SevenLastHomeInPerchFirmLeft.perchFirmLeft_rest_ends`, from the state and not from `Perch`). -/
theorem perchFirmHigh_run_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmRun r α c b b' l l' j k X φ t) (tu : w.1.col j ≤ w.1.col l' ∨ w.1.col j < w.1.col k) (hE : r.EpochsBetween (calmEpochs J N) t T) : False := by
  have D := O.duo
  rcases tu with tu | kj
  · refine S.ends O n8 hH hN hJ (.inl tu) (q := (1 + blindEpochs J N) + tailEpochs J N) (by omega) (fun τ _ S' hq => ?_) hE
    by_contra ne
    obtain ⟨g, V⟩ := perchFirmLeft_dives (J := J) O n8 hH hN S' (epochs_fewer hq (by omega)) ne
    exact V.ends O n8 hH hN hJ hq
  obtain ⟨u, ⟨u', E₁, hu⟩, A⟩ := epochs_add 1 (epochs_fewer hE (show 1 + ((blindEpochs J N + (1 + blindEpochs J N)) + tailEpochs J N) ≤ calmEpochs J N by unfold calmEpochs; omega))
  have hu : u' ≤ u := hu
  obtain ⟨v, v1, v2, hl, -⟩ := SevenLooseCut.next_look D E₁ l
  have tail : ∀ {τ}, τ ≤ v → r.EpochsBetween (tailEpochs J N) (τ + 1) T := fun hτ => epochs_earlier (by omega) (epochs_fewer A (by omega))
  have R : ∀ τ, t ≤ τ → τ ≤ v → PerchFirmRun r α c b b' l l' j k X φ τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun hT => (ih (by omega)).next O n8 hH hN hJ ((ih (by omega)).stays (J := J) O n8 hH hN kj (tail (by omega))) (tail (by omega))
  have Sv := R v v1 le_rfl
  have hs := perchFirmLeft_sees O (by have := epochs_le A; omega) Sv hl (Sv.stays (J := J) O n8 hH hN kj (tail le_rfl))
  exact Sv.ends O n8 hH hN hJ (perchFirmLeft_turn Sv.at_ (in_team D (Sv.out D)) D.even n8 hs) (q := tailEpochs J N) le_rfl (fun τ _ S' hq => S'.stays (J := J) O n8 hH hN kj hq) (epochs_earlier (by omega) A)

/-- **The state `PerchFirmHighRun` does not last**: within `blindEpochs` epochs `l` has come down to the row of `j` (then the state of 8072 holds), or it dives, or `l'` is blind all the time. -/
theorem PerchFirmHighRun.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmHighRun r α c b b' l l' j k X φ t) (tu : w.1.col j ≤ w.1.col l' ∨ w.1.col j < w.1.col k) (hE : r.EpochsBetween (blindEpochs J N + calmEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨T₀, A, E₃⟩ := epochs_add _ hE
  have tT := epochs_le E₃
  have up : ∀ {τ}, τ ≤ T₀ → r.EpochsBetween (calmEpochs J N) τ T := fun h => epochs_earlier h E₃
  have R : ∀ τ, t ≤ τ → τ ≤ T₀ → PerchFirmHighRun r α c b b' l l' j k X φ τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih =>
      intro hT
      have Q := ih (by omega)
      refine (Q.next O n8 hH hN hJ (fun h => perchFirmHigh_run_ends O n8 hH hN hJ (Q.run D h) tu (up (by omega))) (epochs_fewer (up hT) (by unfold calmEpochs; omega))).resolve_right fun ⟨g, V⟩ => ?_
      exact V.ends O n8 hH hN hJ (epochs_fewer (up hT) (by unfold calmEpochs; omega))
  have ik := S.core.pair.1.2.1
  refine SevenLastHomeAlone.blind_over (g := k) (y := rowOf w.1.col X k) (v := t) (T := T₀) ⟨O.duo, O.frame, fun v hv => O.opn v (by omega)⟩ hH hN hJ (D.inner 0 ik) (fun σ h3 h4 => (R σ h3 h4).core.no_home) (fun σ h3 h4 hl => ?_) (fun σ h3 h4 => ?_) A
  · have Q := R σ h3 h4
    exact Q.blind D n8 (fun h => perchFirmHigh_run_ends O n8 hH hN hJ (Q.run D h) tu (up h4)) hl
  · have Q := R σ h3 h4
    obtain ⟨g, -, -, ⟨⟨k0, k1⟩, -⟩, -⟩ := Q.two D (in_team D (Q.out D)) n8
    exact ⟨sub_eq_zero.1 k0, sub_eq_zero.1 k1⟩

/-- **`l` has the colour of `j`, `l'` has not, and `l` is strictly between the row of `j` and `X`, its target not under this row: impossible in a run that is not over up to `T`.** -/
theorem perchFirmHigh_between_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (blindEpochs J N + calmEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (P : PerchFirm r α c b b' j X t) (E : Early r α c b b' t) (hue : w.1.col l = w.1.col j) (hue' : w.1.col l' ≠ w.1.col j)
    (lo : (plc r α c t l).2 < X) (aim₂ : rowOf w.1.col X j ≤ (tgt r α c t l).2) : False := by
  have D := O.duo
  have hE1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs SevenLooseReturn.outEpochs; omega)
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨sink, low, -, -⟩ := perch_places O n8 hH hN K st first hE1 h
  have Z := P.1.2.2
  obtain ⟨fj, oj⟩ := mem_half.1 h.mem
  have half : ∀ g ∈ halfOf (plc r α c t) b, (plc r α c t g).2 = rowOf w.1.col X g ∧ (tgt r α c t g).2 = rowOf w.1.col X g := fun g hg => snug_rest O n8 hH hN K st first hE1 home home' h Z hue hg
  obtain ⟨k, hk, kl, tu⟩ : ∃ k ∈ halfOf (plc r α c t) b, w.1.col k ≠ w.1.col l' ∧ (w.1.col j ≤ w.1.col l' ∨ w.1.col j < w.1.col k) := by
    by_cases tu : w.1.col j ≤ w.1.col l'
    · obtain ⟨k, hk, kl⟩ := perchFirmLeft_other D tm h E hue
      exact ⟨k, hk, kl, .inl tu⟩
    · obtain ⟨k, hk, kl, kj⟩ := perchFirm_late D tm h E hue ((rk_lt (mem_palette w.1.col j) (not_le.1 tu)).trans (E.half' j h.mem))
      exact ⟨k, hk, kl, .inr kj⟩
  have K₀ := perchFirm_core O n8 hH hN K st first hE1 home home' inw h hue hk kl (half k hk).2.ge
  obtain ⟨q1, -⟩ := calm_quiet O n8 hH hN K₀ (epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs; omega))
  have aim : (tgt r α c t l).1 = b := SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 h.aim)
  have down := calm_lead O.symm n8 hH.symm hN (SevenLastHomeInside.rooted_symm K) st first hE1 home aim
  have top := ((SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE1 (by unfold SevenLooseReturn.outEpochs; omega))).2 home' inw).1
  rw [h.level] at top
  obtain ⟨Up', -⟩ := K₀.lead'.resolve_right fun H' => absurd H'.2 (not_le.2 inw)
  obtain ⟨u1, u2⟩ := Up'.high
  have hφ := K₀.high
  obtain ⟨j1, j2, j3⟩ := h.up
  have mates : ∀ g, Foll w.1.n (plc r α c t g).1 → g ≠ j → ((Own b' (plc r α c t g).1 ∧ gap w.1.col (tgt r α c t) X g ≤ gap w.1.col (plc r α c t) X g ∧ gap w.1.col (plc r α c t) X g ≤ 0 ∧ -(1 / 4) ≤ gap w.1.col (tgt r α c t) X g) ∨
      (Own b (plc r α c t g).1 ∧ 0 ≤ gap w.1.col (plc r α c t) X g ∧ gap w.1.col (plc r α c t) X g ≤ gap w.1.col (tgt r α c t) X g ∧ gap w.1.col (tgt r α c t) X g ≤ 1 / 4)) ∧
      (gap w.1.col (tgt r α c t) X g = 0 ∨ Caller w.1.col (plc r α c t) b' l' g) := fun g fg gj => by
    have ig := inner_of tm fg
    rcases SevenLastCaseOne.half_own D (plc r α c t g).1 with o | o
    · obtain ⟨a1, a2⟩ := half g (mem_half.2 ⟨fg, o⟩)
      unfold gap
      rw [a1, a2, sub_self]
      exact ⟨.inr ⟨o, le_rfl, le_rfl, by norm_num⟩, .inl rfl⟩
    · have a1 := sink g ig
      have a2 := low g ig gj
      obtain ⟨a3, a4⟩ := Z.1 g ig
      unfold gap
      refine ⟨.inl ⟨o, by linarith, by linarith, by linarith⟩, or_iff_not_imp_right.2 fun no => ?_⟩
      have a5 : rowOf w.1.col X g ≤ (tgt r α c t g).2 := by
        by_cases cg : w.1.col l' = w.1.col g
        · obtain ⟨k', fk', c', lt⟩ : ∃ k', Foll w.1.n (plc r α c t k').1 ∧ w.1.col k' = w.1.col l' ∧ |(plc r α c t k').1 - b'| < |(plc r α c t g).1 - b'| := by
            by_contra h
            push Not at h
            exact no ⟨fg, cg.symm, h⟩
          exact a4 k' ⟨inner_of tm fk', c'.trans cg, fun β hβ o' => by
            obtain rfl := own_unique (D.lead' t).1 hβ (tm.onCol fg) o o'
            exact lt⟩
        · exact Z.2 g b' l' ig ⟨D.lead' t, o, cg⟩
      linarith
  -- `j` is the caller of `l`: the followers of its half are closer to `b'`, those of the other half have other colours
  have near : Caller w.1.col (plc r α c t) b l j := ⟨fj, hue.symm, fun f hf hc => by
    by_cases fj' : f = j
    · rw [fj']
    rcases SevenLastCaseOne.half_own D (plc r α c t f).1 with o | o
    · exact absurd (hc.trans hue) (h.rows f (mem_half.2 ⟨hf, o⟩)).2
    · exact perchFirmHigh_near tm D.even (D.lead t).1 (D.lead' t).1 D.ne hf fj (h.last f (mem_half.2 ⟨hf, o⟩) fj').le⟩
  have S : PerchFirmHighRun r α c b b' l l' j k X (X - deep (plc r α c t) w.1.col b' j) t :=
    ⟨K₀, ⟨home, aim⟩, ⟨aim₂, by rcases down with h1 | ⟨h1, -⟩ <;> linarith, lo⟩, hue, hue', P.2, near, mates, fun g fg og => (h.rows g (mem_half.2 ⟨fg, og⟩)).2, ⟨⟨j1.le, j2.trans j3⟩, j1.le.trans j2, j3⟩,
      (le_or_gt _ _).imp (fun h1 => ⟨h1, j1, j1.trans_le j2⟩) fun h1 => .inl ⟨h1, j2⟩, kl, perchFirmLeft_call D tm fj hue, ⟨by linarith, by linarith, top⟩, ⟨by linarith, by linarith⟩, ⟨by rw [home', offs_base D.b0'], inw.le⟩⟩
  exact S.ends O n8 hH hN hJ tu hE

/-! ## 4. What is left -/

/-- **What is left of `Perch`, a condition on the state at `t` only**: `PerchFirm`, and `l` has another colour than `j`; or it is above the row of `j`, its target is not under it, and `l` is at `X` or `l'` has the colour of `j` too. -/
def PerchFirmHighTop (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  PerchFirm r α c b b' j X t ∧ (w.1.col l ≠ w.1.col j ∨ ((rowOf w.1.col X j < (plc r α c t l).2 ∧ rowOf w.1.col X j ≤ (tgt r α c t l).2) ∧ ((plc r α c t l).2 = X ∨ w.1.col l' = w.1.col j)))

/-- **It is part of the residual of 8091.** -/
theorem PerchFirmHighTop.above (h : PerchFirmHighTop r α c b b' l l' j X t) : PerchFirmHigh r α c b b' l j X t := ⟨h.1, h.2.imp id And.left⟩

/-- **The cases that are left**: `l` has another colour than `j`, and looks at `t`; or it has this colour and is at `X`, its target not under the row of `j`; or both leaders have this colour, `l` is strictly between the row and `X`, its target not under the row, and `j` is exactly `1/4` above its row. -/
theorem PerchFirmHighTop.cases (h : Perch r α c b b' l l' j X t) (S : PerchFirmHighTop r α c b b' l l' j X t) :
    (w.1.col l ≠ w.1.col j ∧ r.Looks t l) ∨ (w.1.col l = w.1.col j ∧ (plc r α c t l).2 = X ∧ rowOf w.1.col X j ≤ (tgt r α c t l).2) ∨
      ((w.1.col l = w.1.col j ∧ w.1.col l' = w.1.col j) ∧ (rowOf w.1.col X j < (plc r α c t l).2 ∧ (plc r α c t l).2 < X ∧ rowOf w.1.col X j ≤ (tgt r α c t l).2) ∧ gap w.1.col (plc r α c t) X j = 1 / 4) := by
  by_cases hue : w.1.col l = w.1.col j
  swap
  · exact .inl ⟨hue, h.hue.resolve_left hue⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := S.2.resolve_left fun h' => h' hue
  by_cases top : (plc r α c t l).2 = X
  · exact .inr (.inl ⟨hue, top, h2⟩)
  rcases h.lead with h4 | h4 | ⟨h4, -, h5⟩
  exacts [absurd h4 top, absurd h4 h1.ne', .inr (.inr ⟨⟨hue, h3.resolve_left top⟩, ⟨h1, lt_of_le_of_ne h5 top, h2⟩, h4⟩)]

/-- **`PerchFirmHigh` at a first last step, with `Early`: over in time or `PerchFirmHighTop`**, every even `n ≥ 8`, any number of colours. -/
theorem over_or_perchFirmHighTop (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (blindEpochs J N + calmEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (E : Early r α c b b' t) (P : PerchFirmHigh r α c b b' l j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchFirmHighTop r α c b b' l l' j X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  refine .inr ⟨P.1, or_iff_not_imp_left.2 fun hue => ?_⟩
  have hue := not_not.1 hue
  have h1 := P.2.resolve_left fun h' => h' hue
  refine ⟨h1, or_iff_not_imp_left.2 fun top => by_contra fun hue' => ?_⟩
  have lo : (plc r α c t l).2 < X := by
    rcases h.lead with h4 | h4 | ⟨-, -, h5⟩
    exacts [absurd h4 top, absurd h4 h1.1.ne', lt_of_le_of_ne h5 top]
  exact perchFirmHigh_between_ends ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hH hN hJ K st first hE home home' inw h P.1 E hue hue' lo h1.2

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, and the state is `Perch` with `PerchFirmHighTop`. -/
structure InPerchFirmHighTop (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchFirmHighTop r α c b b' l l' j X t)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column; a condition on the state at `t`. -/
def HomePerchFirmHighTop (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchFirmHighTop r α c b b' l l' X t)

/-- It is part of `HomePerchFirmHigh`. -/
theorem HomePerchFirmHighTop.above (h : HomePerchFirmHighTop r α c b b' l l' t) : HomePerchFirmHigh r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.above⟩⟩⟩]

/-- `HomePerchFirmHigh` at the first last step: over in time or `HomePerchFirmHighTop`. -/
theorem over_or_firmHighTop (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (blindEpochs J N + calmEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchFirmHigh r α c b b' l l' t) : (∃ v ≤ T, Over r α c v) ∨ HomePerchFirmHighTop r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchFirmHighTop D n8 hF hH hN hJ K st first hE home home' h.old.old.old.old.old.old.old.old.old.inw hP h4 h5).imp id fun h6 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h6⟩⟩⟩

/-- **Case B with both leaders home, reduced to `PerchFirmHighTop`**: `crestEpochs + (blindEpochs + calmEpochs)` epochs. -/
theorem over_or_homePerchFirmHighTop (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1) + (blindEpochs J N + calmEpochs J N)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchFirmHighTop r α c b b' l l' t ∨ HomePerchFirmHighTop r α c b' b l' l t := by
  have E2 : r.EpochsBetween (blindEpochs J N + calmEpochs J N) t T := epochs_fewer hE (by omega)
  rcases over_or_homePerchFirmHigh D n8 hF hH hN hJ K st first St home home' off (epochs_fewer hE (by omega)) with h | h | h
  · exact .inl h
  · exact (over_or_firmHighTop D n8 hF hH hN hJ K st first E2 home home' h).imp id .inl
  · exact (over_or_firmHighTop D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E2 home' home h).imp id .inr

end time

end SevenLastHomeInPerchFirmHigh

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
