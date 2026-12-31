module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutStuck

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: a leader with an old target in `StuckOld`

Hub task 7932, after 7914 (`SevenLastHomeOutStuck.lean`) and 7904 (`SevenLastHomeOutSoon.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: for item (3) of the task a smaller residual, `StateStuck`, that is a condition on one state.  Item (1), a pending follower after a first last step of case B, and item (2)
are open.

`StuckOld` (7904) is the state in which a leader looks and reads a service on `H` while some robot has an *old target*, that is a target from an earlier look that is not its place: both leaders are exactly at their ends `(b, H)`, `(b', H)`, and every follower is on `H` or on
its own row under `H`.  A robot is *pending* if it has an old target.  *Inside* is the side of a base column towards the other base; a leader is *called inside* if it looks and gets a target strictly inside.  *Below* is `Below` its home line, *beneath* also allows the line itself.

## Results

1. **`called_of`**: from `StuckOld` with a pending leader `l'` the start is over in time, or a state **`CallPending`** comes: `StuckOld` still holds, `l'` is still at its end with the same old target, some follower of the half of `l` is on `H`, and `l`, at rest at its end, looks
   with a good view and is called inside.  Nothing is asked of the half of `l'`: it may rest on its rows, or on `H` without holding `H`, or have pending followers.  So both forms of item (3) are reduced to this one.
2. **`pending_ends`**: if `l` is never called inside from `σ` to `T`, then `StuckOld` at `σ` with a pending `l'` ends the start in time.
3. **`end_level`**: an old target outside of a leader exactly at its end is level, at the height `H` exactly.  So the old target in `CallPending` is straight below the end, or level and outside.
4. **The residual**: **`LastStuck`** is `StuckOld`, and both leaders rest at their ends and a follower is pending; or it is `CallPending` for one of the two leaders.  It is contained in `StuckOld` (a field).  `lastStuck_of`: from every `StuckOld` the start is over in time, or a
   `LastStuck` on the same height comes.  **`over_or_homeLastStuck`**: case B with both leaders home is over in time, or `HomeLastStuck`, which is `HomeStuck` (a field) with this added at every state up to `T₁`.
5. **`StateStuck`, a condition on the state at `t` alone**: `CallReady` is `CallPending` without the field on the new target of `l`, and `StateStuck` is `LastStuck` with `CallReady`.  It is contained in `StuckOld` (a field), and `stateStuck_of` gives the same bounded reduction.
   **`end_called`**: a leader at its end with a good view on `H`, and with a follower of its half on `H`, is always called inside.  So in an open run nothing is lost: `CallReady.pending`, `stateStuck_iff`.  **`over_or_homeStateStuck`** is the form for case B.
6. **The one old case that is taken out is `RowsStuck`**: one leader has an old target, and every follower of the half of the other leader is on its own row under `H`.  `state_or_rows`: in an open run `StuckOld` is `StateStuck`, or `RowsStuck` for one of the leaders; `RowsStuck.not_state` (with
   `StateStuck.symm` for the other leader): never both.  After `RowsStuck` the start is over in time, or a `StateStuck` comes later.  The other fields of `CallReady` exclude nothing: in every `StuckOld` with an old target of `l'` the leader `l` already looks, with a good view, at rest at its end (`stuck_look`).
   **Not taken out**: both leaders at rest with a pending follower.  The run of `stuck_reached` (7914) has such a state, so this case is not empty for admitted runs.

## Why

* **`Firm` lasts while no leader is inside** (`guard_of` of `SevenLastHomeOutSwing.lean`): two followers of different colours stay by `H`, and one follower rests on `H`.  So a good view of a leader is a service on `H`, and both leaders are exactly at their ends (`Mark.level`).
* **Up to the first look of `l'`**: a bad look of `l` leaves it beneath its home line (`beneath_step`).  A good look from its end is a service on `H`; its new target is on a ray to a signal point, so it is the end itself or strictly inside (`good_end`), and it is strictly inside only if the
  follower of this ray is not on its row, so it is on `H`.  If it is inside, the state is `CallPending`.
* **The call is forced** (`end_called`): beside two colours by `H` the good view is a service on `H`, not a final phase.  The leader is on its base column, so it shows no signal, and the rule SIGNAL sends it to the signal point of a follower of its half that is not on its row.  This
  point is off the base column, and a target is the destination or at least the least move away.
* **After it**, `l'` is `Below` its home line, and with two colours by `H` no leader has a good view (`Below.blind`).  Bad looks keep `l'` `Below` and `l` beneath.  A run without a good view is over in time (`Guard.dark_ends`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B`
over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  `hE` gives the number of epochs in the last
column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeLastStuck`** | Duo, Eight, `hF : IsFrame` at the start, Low, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE₁` (from `t` to `T₁`), `hE₂` (from `T₁` to `T`) | PROVED: over in time, or `HomeLastStuck` for one of the two leaders; `fullEpochs` (7904), then `pendingEpochs` |
| **`called_of`** | Open, Eight, Low, `h : StuckOld` at `σ`, `hz : Below` (the target of `l'` at `σ`), `hE` | PROVED: `CallPending` at some `τ` from `σ` to `T`, with the same target of `l'`; `pendingEpochs` |
| **`pending_ends`** | Open, Eight, Low, `h : StuckOld` at `σ`, `hz : Below`, `calm` (no look of `l` from `σ` to `T` gives a target strictly inside), `hE` | PROVED: contradiction; `pendingEpochs` |
| **`lastStuck_of`** | Open, Eight, Low, `h : StuckOld` at `σ`, `hE` | PROVED: `LastStuck` at some `τ` from `σ` to `T`; `pendingEpochs` |
| `end_level` | Open, `ht : t ≤ T`, `hp` (`l'` is exactly at its end), `h0` (its target is outside) | PROVED: the target has the height `H` |
| `good_end` | Open, `ht : t ≤ T`, `hl : Looks`, `hp` (`l` is exactly at its end), `M : Mark` (two followers of different colours within `1/4` of one height), `hS : Snd` (a good view) | PROVED: the new target is the end; or it is strictly inside and some follower of the half of `l` is not on its row |
| **`end_called`** | Open, `ht : t ≤ T`, `hl : Looks`, `hp` (`l` is exactly at its end), `M : Mark`, `hS : Snd`, `hf`, `ho`, `fH` (a follower of the half of `l` is on `H`) | PROVED: the new target of `l` is strictly inside |
| `CallPending.ready`; `LastStuck.state`; `HomeLastStuck.state` | `h : CallPending`; `h : LastStuck`; `h : HomeLastStuck` | PROVED: `CallReady`; `StateStuck`; `HomeStateStuck` |
| **`CallReady.pending`** | `h : CallReady` at `t`, Open, `ht : t ≤ T` | PROVED: `CallPending` at `t` |
| `stateStuck_iff` | Open, `ht : t ≤ T` | PROVED: `StateStuck` at `t` if and only if `LastStuck` at `t` |
| **`stateStuck_of`** | Open, Eight, Low, `h : StuckOld` at `σ`, `hE` | PROVED: `StateStuck` at some `τ` from `σ` to `T`; `pendingEpochs` |
| `StateStuck.ready` | `h : StateStuck`, `hz` (the target of `l'` is not its end) | PROVED: `CallReady`, `l'` pending |
| `stuck_look` | `h : StuckOld`, Duo, `hz` (the same) | PROVED: `l` looks, rests at its end and has a good view |
| `callReady_of` | Open, `ht : t ≤ T`, `h : StuckOld`, `hz` (the same), `hf`, `ho`, `fH` (a follower of the half of `l` is on `H`) | PROVED: `CallReady` |
| **`state_or_rows`** | Open, `ht : t ≤ T`, `h : StuckOld` | PROVED: `StateStuck`, or `RowsStuck` for one of the two leaders |
| `StateStuck.symm` | `h : StateStuck` | PROVED: the same with the two leaders exchanged |
| `RowsStuck.not_state` | `h : RowsStuck` | PROVED: not `StateStuck` |
| **`over_or_homeStateStuck`** | as `over_or_homeLastStuck` | PROVED: over in time, or `HomeStateStuck` for one of the two leaders; `fullEpochs`, then `pendingEpochs` |
| `CallPending.not_over` | `h : CallPending`, Duo, `M : Mark` | PROVED: the start is not over at this state |
| `squared` | Open | PROVED: `Squared` at every `t ≤ T` |
| `firm_symm`; `stuck_symm` | `h : Firm`; `h : StuckOld` | PROVED: the same with the two leaders exchanged |
| `Squared`, `CallPending`, `pendingEpochs`, `LastStuck`, `HomeLastStuck`, `CallReady`, `StateStuck`, `RowsStuck`, `HomeStateStuck` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything above is a proof.  `squared` follows the proof of `SevenLastHomeOutBack.came`, and the last part of `called_of` that of `SevenLastHomeOutMeets.low_ends`.

**Not covered here.**

* **Item (1): a pending follower with both leaders at rest, after a first last step of case B**: neither excluded nor given by a run.  The history before `σ` is not used in this file.  (7914 has an admitted run with such a state, but it is not tied to a first last step.)
* **Item (2): what follows from there**: whether the start is over in time from `StuckOld` with both leaders at rest and a pending follower.
* **`CallReady`** (in an open run the same as `CallPending`): `l` is at rest at its end and looks at a service on `H`, with a follower of its half on `H`, while `l'` has an old target.  Nothing is proved from there on, except that `l` is called inside; neither a run that reaches it is
  given, nor a proof that there is none.  So item (3) is reduced and not settled.  Followers may be pending too.
* **Strictness**: only containment is proved.  `StuckOld` that is not `StateStuck` is `RowsStuck`; that an admitted run reaches it is not proved, so the residual may be the same set of states.
* **The lifting to case B is conditional and is no smaller case B**: `HomeLastStuck` and `HomeStateStuck` keep `HomeStuck` as it is and say what follows every `StuckOld` up to `T₁`.  In an open run with the epochs `hE₂` this second part follows from `lastStuck_of` and `stateStuck_of` alone,
  so there they are equivalent to `HomeStuck`.  They do not say that `LastStuck` or `StateStuck` holds at the state `σ` that `HomeStuck` names, only that it comes later.
* **`Dip`**: a leader looks below `H` and reads a final phase beside its half that holds `H` with one colour.  Leaders that are `Apart` in a `Level` state.
* **`HalfServed`** and its parts `HalfAway` and `HalfStuck`, and **`Rejoin`**: other tasks, not touched.
* **`Meets` with too few followers at rest on `H`**, both leaders at rest at their ends or not: two colours or more among the followers, and neither `Split` for the half of `l'` nor `Firm` holds; or one colour, and there is no `Pair`.
* **`Meets` with the other leader `l` inside**, with its place or its target, or above `H` on its base column, or with a target above `H`.
* **`Meets` with `l` going down on its base column, or outside**, if its half does not hold `H` and has no rift, and neither `Firm` nor `pair_ends` applies, and the half of `l'` is not `Split`; if its half holds `H` with one colour, only `Dip` is reached.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.  If the targets of both leaders are off their base columns, `HomeLastStuck` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
* So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutStuckLast

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOutLess (Fo one_hue)
open SevenLastHomeOutBack (goneEpochs look_out look_home)
open SevenLastHomeOutCalled
open SevenLastHomeOutMeets
open SevenLastHomeOutServed (beneath_step)
open SevenLastHomeOutSwing (Both Dark darkEpochs guard_of way_way end_not_below)
open SevenLastHomeOutSoon (StuckOld aim_left old_open HomeStuck fullEpochs over_or_homeStuck)
open SevenLastHomeOutStuck (stuck_follower)
open SevenSeenInside (seenBy)

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' x y : Fin w.1.n}
  {s t σ τ T T₁ N J : ℕ} {H B : ℝ}

/-! ## 1. An old target outside is level -/

/-- **Where the target of `l'` comes from**, with more than `SevenLastHomeOutBack.Came` says: the place is on the way from `x` to the target, and the target is level with `x`, or straight above or below `x`; or neither is outside; or both are not inside and the target is not
farther out. -/
def Squared (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ x γ, (0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c t l' = partWay x (tgt r α c t l') γ) ∧
    ((tgt r α c t l').2 = x.2 ∨ offs b' (tgt r α c t l').1 = offs b' x.1 ∨ (offs b' x.1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0) ∨
      (0 ≤ offs b' (tgt r α c t l').1 ∧ offs b' (tgt r α c t l').1 ≤ offs b' x.1))

/-- `Squared` holds in every open run. -/
theorem squared (O : Opn r α c e b b' l l' T) : ∀ t ≤ T, Squared r α c b' l' t := by
  have D := O.duo
  intro t
  induction t with
  | zero =>
    intro _
    rw [Squared, O.idle]
    exact ⟨plc r α c 0 l', 0, ⟨le_rfl, zero_le_one, (SevenRowGroups.part_zero ..).symm⟩, .inl rfl⟩
  | succ t ih =>
    intro h
    obtain ⟨x, γ, ⟨g0, g1, h1⟩, h2⟩ := ih (by omega)
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · refine ⟨x, γ + β * (1 - γ), ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 g1)], by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 g1)], ?_⟩, by rw [e2]; exact h2⟩
      rw [e1, e2, h1]; exact way_way ..
    refine ⟨plc r α c t l', 0, ⟨le_rfl, zero_le_one, by rw [SevenRowGroups.part_zero, e1]⟩, ?_⟩
    by_cases hH : ∃ H, HomeX (plc r α c t) H
    · obtain ⟨H, hH⟩ := hH
      obtain ⟨k1, k2⟩ := look_home D hl hH
      exact .inr (.inr (.inr ⟨k1.1.1, k2⟩))
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · right; right; left
      obtain ⟨Q, σ, β, z, k1, k2, k3, k4, k5, k6, -⟩ := hT
      rcases SevenSeen.good_look D.n5 (D.cells t) (D.lead' t) ⟨Q, σ, β, z, k1, k2, k3, k4, k5, k6⟩ (.inr (.inr hS)) with ⟨H, h, -⟩ | ⟨h, -⟩ | ⟨a1, a2⟩
      · exact absurd ⟨H, h⟩ hH
      · exact absurd h (O.no_wait (by omega))
      · exact ⟨not_lt.1 fun h => a1 _ _ (D.lead' t) (SevenStretch.outside_of_offs D.b0' h), not_lt.1 fun h => a2 (SevenStretch.outside_of_offs D.b0' h)⟩
    · obtain ⟨W, -, -, o₁, h₁, β, -, -, hA, e3, e4, -⟩ := O.bad_look (by omega) hl hH hS
      rcases hA with ⟨-, k, -⟩ | ⟨-, -, -, k⟩ | ⟨-, -, k⟩ | ⟨-, -, k, -⟩
      · exact .inr (.inl (by rw [e3, k]; ring))
      · exact .inl (by rw [e4, k]; ring)
      · exact .inl (by rw [e4, k]; ring)
      · exact .inr (.inl (by rw [e3, k]; ring))

/-- **An old target outside of a leader exactly at its end is level**: its height is exactly `H`. -/
theorem end_level (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hp : plc r α c t l' = (b', H)) (h0 : 0 < offs b' (tgt r α c t l').1) : (tgt r α c t l').2 = H := by
  have D := O.duo
  obtain ⟨x, γ, ⟨g0, g1, h1⟩, h2⟩ := squared O t ht
  have o1 : offs b' x.1 + γ * (offs b' (tgt r α c t l').1 - offs b' x.1) = 0 := by
    rw [← offs_mix D.b0', ← offs_base D.b0']
    exact congrArg (offs b') ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst hp))
  have o2 : x.2 + γ * ((tgt r α c t l').2 - x.2) = H := (congrArg Prod.snd h1).symm.trans (congrArg Prod.snd hp)
  have c1 := sub_nonneg.2 g1
  rcases h2 with h3 | h3 | ⟨-, h3⟩ | ⟨-, h3⟩
  · rw [h3] at o2 ⊢; linarith
  · rw [h3] at o1 h0; linarith
  · linarith
  · nlinarith [mul_nonneg c1 (sub_nonneg.2 h3)]

/-! ## 2. A good look of a leader from its end -/

/-- **A look of a leader exactly at its end with a good view, beside a `Mark`**: its target is its end; or it is strictly inside, and then some follower of its own half is not on its row under `H`. -/
theorem good_end (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l) (hp : plc r α c t l = (b, H)) (M : Mark r α c t x y) (hS : Snd w.1.col (plc r α c t) l) :
    (offs b (tgt r α c (t + 1) l).1 < 0 ∧ ∃ f, Fo r α c f ∧ Own b (plc r α c 0 f).1 ∧ (plc r α c t f).2 ≠ rowOf w.1.col H f) ∨ tgt r α c (t + 1) l = (b, H) := by
  have D := O.duo
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have nf : ∀ {a : Fin w.1.m} {Z : ℝ}, ¬ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Z := fun hF =>
    M.2.2.1 (one_hue (SevenLastHomeOutFalse.gap_final D (D.lead t) hF M.1) (SevenLastHomeOutFalse.gap_final D (D.lead t) hF M.2.1) M.2.2.2)
  obtain ⟨a, ha, -, Z, hI | hF⟩ := id hS
  swap
  · exact absurd hF nf
  have top := (SevenLastHomeOutRest.serve_top tm (D.lead t) hI (D.lead t) (by rw [hp])).1
  rw [hp] at top
  obtain rfl : H = Z := top
  obtain ⟨S, -⟩ := SevenSeenService.lead_look tm (D.lead t) (D.look hl).2.2 hI fun ⟨_, _, _, hF⟩ => nf hF
  obtain ⟨f, hf, ho, s, s', -, -, s0', s1', ex, ey, up, -⟩ := S.lead b l (D.lead t)
  rw [Function.update_self] at ey
  have out : offs b (tgt r α c (t + 1) l).1 ≤ 0 := by
    have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
      rintro ⟨Z, hZ⟩
      obtain ⟨β, p, hq, hne⟩ := hZ.2.2
      have h1 := (hZ.2.1 β p hq).1.1
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne (congrArg Prod.fst hp)
      · exact hne (offs_inj D.b0' ((le_antisymm z' h1).trans (offs_base D.b0').symm))
    obtain ⟨Q, σ, β, z, k1, k2, k3, k4, k5, k6, -⟩ := (D.look hl).2.2
    rcases SevenSeen.good_look D.n5 (D.cells t) (D.lead t) ⟨Q, σ, β, z, k1, k2, k3, k4, k5, k6⟩ (.inr (.inr hS)) with ⟨H, h, -⟩ | ⟨h, -⟩ | ⟨-, a2⟩
    · exact absurd ⟨H, h⟩ hH
    · exact absurd h (O.no_wait ht)
    · exact not_lt.1 fun h => a2 (SevenStretch.outside_of_offs D.b0 h)
  refine out.lt_or_eq.imp (fun h => ⟨h, f, D.inner 0 (SevenLooseHalt.inner_of tm hf), by rw [← D.column t (D.inner 0 (SevenLooseHalt.inner_of tm hf))]; exact ho, up ?_⟩) fun h => ?_
  · have hsig : (signalFor w.1.col (plc r α c t) b H f).1 ≠ b := SevenMixed.sig_off (D.lead t).1 (tm.onCol hf) ho hf (rk_pos (mem_palette w.1.col f)) (rk_le _ _)
    have h6 : b + s * ((signalFor w.1.col (plc r α c t) b H f).1 - b) = b := (congrArg Prod.fst ex).symm.trans (congrArg Prod.fst hp)
    have hs : s = 0 := (mul_eq_zero.1 (by linarith : s * ((signalFor w.1.col (plc r α c t) b H f).1 - b) = 0)).resolve_right (sub_ne_zero.2 hsig)
    refine hs ▸ lt_of_le_of_ne s0' fun h0 => ?_
    have h7 : (tgt r α c (t + 1) l).1 = b := by rw [ey, ← h0]; unfold onWay; simp
    rw [h7, offs_base D.b0] at h; exact lt_irrefl _ h
  have hb : (tgt r α c (t + 1) l).1 = b := offs_inj D.b0 (h.trans (offs_base D.b0).symm)
  rw [ey]
  exact Service.onWay_col tm (D.lead t).1 hf ho s0' s1' (by rw [← ey]; exact hb)

/-- **The state at `t` decides the call**: a leader exactly at its end, with a good view beside a `Mark`, and a follower of its own half on `H`.  Its new target is strictly inside, whatever the choices of the scheduler and of the program are. -/
theorem end_called (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l) (hp : plc r α c t l = (b, H)) (M : Mark r α c t x y) (hS : Snd w.1.col (plc r α c t) l) {f : Fin w.1.n}
    (hf : Fo r α c f) (ho : Own b (plc r α c 0 f).1) (fH : (plc r α c t f).2 = H) : offs b (tgt r α c (t + 1) l).1 < 0 := by
  have D := O.duo
  refine (good_end O ht hl hp M hS).elim (fun h => h.1) fun hz => ?_
  exfalso
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, -, Z, hI | hF⟩ := id hS
  swap
  · exact M.2.2.1 (one_hue (SevenLastHomeOutFalse.gap_final D (D.lead t) hF M.1) (SevenLastHomeOutFalse.gap_final D (D.lead t) hF M.2.1) M.2.2.2)
  have top := (SevenLastHomeOutRest.serve_top tm (D.lead t) hI (D.lead t) (by rw [hp])).1
  rw [hp] at top
  obtain rfl : H = Z := top
  have hf' := (D.inner t hf).foll
  have ho' : Own b (plc r α c t f).1 := by rw [D.column t hf]; exact ho
  have fne : f ≠ l := fun h => tm.not_foll (D.lead t) (h ▸ hf')
  have kf : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  obtain ⟨S, Or⟩ := SevenSeenService.serve_of tm (D.lead t) hI
  have hC : Service.InOrder w.1.col (plc r α c t) (plc r α c t) H := ⟨.inl ⟨S, Or⟩, SevenSeenService.serve_notLow tm S⟩
  obtain ⟨Q, σ, β, s, -, hQ, hs, -, -, hz', hd⟩ := (D.look hl).2.2
  have hTl := Service.team_shift tm (plc r α c t l).2
  have hv0 : (lower (plc r α c t l).2 (plc r α c t) l).2 = 0 := sub_self _
  have hs := (Service.look_same hTl (Service.inOrder_shift _ hC) hQ hv0).1 ((look_six hTl (Service.inOrder_shift _ hC) hQ hv0).1 hs)
  have hv : (plc r α c t l).2 = H := by rw [hp]
  have hu : (plc r α c t l).1 = b := by rw [hp]
  have offR : (plc r α c t f).2 - (plc r α c t l).2 ≠ rowOf w.1.col (H - (plc r α c t l).2) f := by
    unfold rowOf row; intro h; linarith
  -- the destination is off the base column
  have sb : s.1 ≠ b := by
    rcases hs with ⟨hin, -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩
    · exact absurd (D.lead t).2 (hin b (D.lead t).1)
    obtain rfl := wide_unique D.n5 hb₁ (D.lead t).1 hw₁ (D.lead t).2
    rcases Service.leader_go hTl (serve_shift _ S) hQ hv0 ⟨f, hf', offR⟩ (D.lead t) hs with ⟨-, g, g1, g2, -, -, g3⟩ | hs
    · exact absurd ((congrArg Prod.fst g3).symm.trans hu) (SevenMixed.sig_off (D.lead t).1 (tm.onCol g1) g2 g1 (rk_pos (mem_palette w.1.col g)) (rk_le _ _))
    · rcases hs with ⟨-, ⟨-, q, hq, hT, -, rfl⟩ | ⟨no, -⟩⟩ | ⟨no, -⟩
      · obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
        exact SevenMixed.sig_off (D.lead t).1 (tm.onCol hT.1) hT.2.1 hT.1 (rk_pos (mem_palette w.1.col g)) (rk_le _ _)
      · refine absurd ⟨_, hQ.mem fne, hf', ho', fun h => ?_⟩ no
        have h : (plc r α c t f).2 - (plc r α c t l).2 = row (H - (plc r α c t l).2) (rk (palette w.1.col) (w.1.col f)) := h
        unfold row at h; linarith
      · exact absurd ⟨hu, by rw [hv, sub_self]⟩ no
  -- so the target, which is the destination or away from the place, is not the end
  rcases hd with rfl | hd
  · have h1 := congrArg Prod.fst (hz'.symm.trans hz)
    unfold partWay at h1
    simp only at h1
    exact sb (by linarith)
  · rw [hz, hp] at hd
    unfold Service.sqDist at hd
    simp only [sub_self] at hd
    have : 0 < (δ / α) ^ 2 := pow_pos (div_pos D.pos O.frame.1) 2
    linarith

/-! ## 3. A leader with an old target `Below` its home line -/

theorem firm_symm (h : Firm r α c b b' H t) : Firm r α c b' b H t := by
  rcases h with h | ⟨g, k, q, g', k', q', h1, h2, ne⟩ | h
  · exact .inl h.symm
  · exact .inr (.inl ⟨g', k', q', g, k, q, h2, h1, ne.symm⟩)
  · exact .inr (.inr h)

theorem stuck_symm (h : StuckOld r α c b b' l l' H t) : StuckOld r α c b' b l' l H t := ⟨firm_symm h.firm, h.home.symm, h.view, h.rows, h.old, h.lead', h.lead⟩

/-- **The other leader is called while `l'` has an old target**, a condition on the state at `t` and on the look of `l` at `t`: `StuckOld`; the target of `l'` is `Below` its home line, straight below its end or level and outside; `l` is at rest at its end, looks and has a good
view, and some follower of its half is on `H`; and (`call`, the only field about `t + 1`) its new target is strictly inside. -/
structure CallPending (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  stuck : StuckOld r α c b b' l l' H t
  low : Below b' H (tgt r α c t l')
  shape : ((tgt r α c t l').1 = b' ∧ (tgt r α c t l').2 < H) ∨ (0 < offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 = H)
  look : r.Looks t l
  rest : tgt r α c t l = (b, H)
  view : Snd w.1.col (plc r α c t) l
  task : ∃ f, Fo r α c f ∧ Own b (plc r α c 0 f).1 ∧ (plc r α c t f).2 = H
  call : offs b (tgt r α c (t + 1) l).1 < 0

/-- The start is not over yet at such a state. -/
theorem CallPending.not_over (h : CallPending r α c b b' l l' H t) (D : Duo r α c e b b' l l') (M : Mark r α c t x y) : ¬ Over r α c t :=
  old_open D M h.stuck.home.1 h.stuck.home.2 h.low

/-- **`CallPending` as a condition on the state at `t` alone**: the same fields without `call`.  Like `StuckOld` itself it says who looks at `t`; no place and no target after `t` occurs. -/
structure CallReady (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  stuck : StuckOld r α c b b' l l' H t
  low : Below b' H (tgt r α c t l')
  shape : ((tgt r α c t l').1 = b' ∧ (tgt r α c t l').2 < H) ∨ (0 < offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 = H)
  look : r.Looks t l
  rest : tgt r α c t l = (b, H)
  view : Snd w.1.col (plc r α c t) l
  task : ∃ f, Fo r α c f ∧ Own b (plc r α c 0 f).1 ∧ (plc r α c t f).2 = H

theorem CallPending.ready (h : CallPending r α c b b' l l' H t) : CallReady r α c b b' l l' H t := ⟨h.stuck, h.low, h.shape, h.look, h.rest, h.view, h.task⟩

/-- **In an open run the state decides**: `CallReady` implies `CallPending`, so nothing is lost without the field `call`. -/
theorem CallReady.pending (h : CallReady r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : CallPending r α c b b' l l' H t := by
  obtain ⟨K, K0, G⟩ := guard_of (T := T) O h.stuck.firm
  obtain ⟨x, y, M⟩ := G.mark t K0
  obtain ⟨f, h1, h2, h3⟩ := h.task
  exact ⟨h.stuck, h.low, h.shape, h.look, h.rest, h.view, h.task, end_called O ht h.look h.stuck.home.1 M h.view h1 h2 h3⟩

/-- The epochs of `called_of`. -/
def pendingEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := 1 + ((1 + goneEpochs J N) + darkEpochs n κ ρ B J N S)

/-- **`StuckOld` with a pending leader `l'`**: over in time, or `l` is called inside while `l'` is still at its end with the same old target.  Nothing is asked of the half of `l'`, nor of the old targets of the followers. -/
theorem called_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H σ) (hz : Below b' H (tgt r α c σ l'))
    (hE : r.EpochsBetween (pendingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) σ T) :
    ∃ τ, (σ ≤ τ ∧ τ ≤ T) ∧ tgt r α c τ l' = tgt r α c σ l' ∧ CallPending r α c b b' l l' H τ := by
  have D := O.duo
  by_contra no
  unfold pendingEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨K, K0, G⟩ := guard_of (T := T) O h.firm
  obtain ⟨g, hg, rest⟩ := G.rest
  obtain ⟨v₀, w1, w2, w3, -⟩ := SevenLooseCut.next_look D E l'
  have hex : ∃ v, σ ≤ v ∧ r.Looks v l' := ⟨v₀, w1, w3⟩
  obtain ⟨v1, vl⟩ := Nat.find_spec hex
  have v2 : Nat.find hex ≤ v₀ := Nat.find_min' hex ⟨w1, w3⟩
  have early : ∀ τ, σ ≤ τ → τ < Nat.find hex → ¬ r.Looks τ l' := fun τ a1 a2 a3 => Nat.find_min hex a2 ⟨a1, a3⟩
  generalize Nat.find hex = v at v1 vl v2 early
  -- up to the first look of `l'`
  have run : ∀ τ, σ ≤ τ → τ ≤ v → (K τ ∧ Both r α c b b' l l' H τ) ∧ tgt r α c τ l' = tgt r α c σ l' := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      exact fun _ => ⟨⟨K0, h.soonOld D |>.good.under.place.1, h.soonOld D |>.good.under.aim.1, h.soonOld D |>.good.under.place.2, h.soonOld D |>.good.under.aim.2⟩, rfl⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨⟨i1, i2⟩, i3⟩ := ih (by omega)
      have tT : τ ≤ T := by omega
      have gH := (rest τ i1).1
      obtain ⟨x, y, M⟩ := G.mark τ i1
      have h1 : Beneath b H (plc r α c (τ + 1) l) ∧ Beneath b H (tgt r α c (τ + 1) l) := by
        by_cases hS : r.Looks τ l ∧ Snd w.1.col (plc r α c τ) l
        swap
        · exact beneath_step O.symm tT i2.p i2.z (fun h1 h2 => hS ⟨h1, h2⟩) hg gH
        obtain ⟨hl, hS⟩ := hS
        obtain ⟨en, r1⟩ := M.level D.symm (D.lead τ) hS hg gH i2.p
        obtain ⟨en', r2⟩ := M.level D (D.lead τ) hS hg gH i2.p'
        have low : Below b' H (tgt r α c τ l') := by rw [i3]; exact hz
        rcases good_end O tT hl en M hS with ⟨k, f₁, k1, k2, k3⟩ | k
        · refine (no ⟨τ, ⟨hτ, tT⟩, i3, ⟨G.firm τ i1, ⟨en, en'⟩, ⟨b, l, D.lead τ, hl, hS⟩, fun f hf => ?_, ⟨l', fun k => ?_⟩, .inl ((D.look hl).1.trans en), ?_⟩, low, ?_, hl, (D.look hl).1.trans en, hS,
            ⟨f₁, k1, k2, ((SevenLastCaseOne.half_own D (plc r α c 0 f₁).1).elim (r1 f₁ k1) (r2 f₁ k1)).resolve_right k3⟩, k⟩).elim
          · exact (SevenLastCaseOne.half_own D (plc r α c 0 f).1).elim (r1 f hf) (r2 f hf)
          · rw [k, en'] at low; exact end_not_below D.b0' low
          · exact aim_left O hB hN hJ i2.p' (.inr ⟨low, fun S => low_ends O hB hN hJ S i2.p' low (epochs_earlier (by omega) (epochs_fewer hE (by omega)))⟩)
              (epochs_earlier (by omega) (epochs_fewer hE (Nat.le_add_right _ _)))
          · rcases low.1.eq_or_lt with z | z
            · exact .inl ⟨offs_inj D.b0' (z.symm.trans (offs_base D.b0').symm), low.lt z.symm⟩
            · exact .inr ⟨z, end_level O tT en' z⟩
        · rw [(D.look hl).2.1, k]; exact ⟨i2.p, beneath_end b H D.b0⟩
      have h2 : (Beneath b' H (plc r α c (τ + 1) l') ∧ Beneath b' H (tgt r α c (τ + 1) l')) ∧ tgt r α c (τ + 1) l' = tgt r α c τ l' := by
        rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
        · rw [e1, e2]; exact ⟨⟨i2.p'.mix D.b0' i2.z' b0 b1, i2.z'⟩, rfl⟩
        · exact absurd hl (early τ hτ (by omega))
      exact ⟨⟨G.next τ tT i1 i2.p.1 i2.p'.1, h1.1, h1.2, h2.1.1, h2.1.2⟩, h2.2.trans i3⟩
  -- from then on `l'` is `Below` its home line, and no leader has a good view
  obtain ⟨⟨Kv, Bv⟩, tv⟩ := run v v1 le_rfl
  have low : ∀ τ, v ≤ τ → τ ≤ T → (K τ ∧ Both r α c b b' l l' H τ) ∧ Below b' H (plc r α c τ l') ∧ Below b' H (tgt r α c τ l') := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨Kv, Bv⟩, by rw [← (D.look vl).1, tv]; exact hz, by rw [tv]; exact hz⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih (by omega)
      have tT : τ ≤ T := by omega
      have gH := (rest τ i1).1
      obtain ⟨x, y, M⟩ := G.mark τ i1
      have h1 := beneath_step O.symm tT i2.p i2.z (fun _ => i3.blind D M (D.lead τ) hg gH) hg gH
      have h2 : Below b' H (plc r α c (τ + 1) l') ∧ Below b' H (tgt r α c (τ + 1) l') := by
        rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2]; exact ⟨i3.mix D.b0' i4 b0 b1, i4⟩
        rw [e1]
        refine ⟨i3, ?_⟩
        rcases look_out O tT hl (i3.no_home D hg gH) (i3.blind D M (D.lead' τ) hg gH) hg gH i3.beneath.1 i3.beneath.2 with k | ⟨k1, k2, k3⟩
        · exact .of_past k
        rcases i3.1.eq_or_lt with z | z
        · have := i3.lt z.symm
          refine ⟨by rw [k1]; exact i3.1, .inl ?_⟩
          rw [k1, ← z, min_eq_right (by norm_num)]; linarith
        · rw [k3 z]; exact i3
      exact ⟨⟨G.next τ tT i1 i2.p.1 i2.p'.1, h1.1, h1.2, h2.1.beneath, h2.2.beneath⟩, h2⟩
  refine G.dark_ends O n8 hB hN hJ Kv Bv (fun τ a1 a2 β p hp _ => ?_) (epochs_earlier (by omega) (epochs_fewer hE (Nat.le_add_left _ _)))
  obtain ⟨⟨i1, -⟩, i3, -⟩ := low τ a1 (by omega)
  obtain ⟨x, y, M⟩ := G.mark τ i1
  exact i3.blind D M hp hg (rest τ i1).1

/-- **If `l` is never called inside, a pending leader `l'` in `StuckOld` ends the start in time.** -/
theorem pending_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H σ) (hz : Below b' H (tgt r α c σ l'))
    (calm : ∀ τ, σ ≤ τ → τ ≤ T → r.Looks τ l → 0 ≤ offs b (tgt r α c (τ + 1) l).1)
    (hE : r.EpochsBetween (pendingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) σ T) : False := by
  obtain ⟨τ, ⟨a1, a2⟩, -, k⟩ := called_of O n8 hB hN hJ h hz hE
  exact absurd k.call (not_lt.2 (calm τ a1 a2 k.look))

/-! ## 4. The residual -/

/-- **What is left of `StuckOld`**: `StuckOld`, and both leaders rest at their ends and a follower has an old target; or one leader has an old target and the other is `CallPending` at this time. -/
structure LastStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  stuck : StuckOld r α c b b' l l' H t
  who : ((tgt r α c t l = (b, H) ∧ tgt r α c t l' = (b', H)) ∧ ∃ f, Fo r α c f ∧ tgt r α c t f ≠ plc r α c t f) ∨ CallPending r α c b b' l l' H t ∨ CallPending r α c b' b l' l H t

/-- **From `StuckOld` the start is over in time, or `LastStuck` comes.** -/
theorem lastStuck_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H σ)
    (hE : r.EpochsBetween (pendingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) σ T) : ∃ τ, (σ ≤ τ ∧ τ ≤ T) ∧ LastStuck r α c b b' l l' H τ := by
  rcases h.lead' with z' | z'
  swap
  · obtain ⟨τ, a, -, k⟩ := called_of O n8 hB hN hJ h z'.1.1 hE
    exact ⟨τ, a, k.stuck, .inr (.inl k)⟩
  rcases h.lead with z | z
  swap
  · obtain ⟨τ, a, -, k⟩ := called_of O.symm n8 hB.symm hN hJ (stuck_symm h) z.1.1 hE
    exact ⟨τ, a, stuck_symm k.stuck, .inr (.inr k)⟩
  exact ⟨σ, ⟨le_rfl, epochs_le hE⟩, h, .inl ⟨⟨z, z'⟩, stuck_follower h O.duo (z.trans h.home.1.symm) (z'.trans h.home.2.symm)⟩⟩

/-- **The residual of case B with both leaders home**: `HomeStuck` up to `T₁`, and every `StuckOld` up to `T₁` is followed by a `LastStuck` on the same height. -/
structure HomeLastStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  stuck : HomeStuck r α c b b' l l' t T₁
  last : ∀ σ ≤ T₁, ∀ H, StuckOld r α c b b' l l' H σ → ∃ τ, (σ ≤ τ ∧ τ ≤ T) ∧ LastStuck r α c b b' l l' H τ

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeLastStuck` for one of the leaders. -/
theorem over_or_homeLastStuck (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (pendingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeLastStuck r α c b b' l l' t T₁ T ∨ HomeLastStuck r α c b' b l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_homeStuck D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | h | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨h, fun σ hσ H k => lastStuck_of O n8 hB hN hJ k (epochs_earlier hσ hE₂)⟩)
  · exact .inr (.inr ⟨h, fun σ hσ H k => lastStuck_of O.symm n8 hB.symm hN hJ k (epochs_earlier hσ hE₂)⟩)

/-! ## 5. The residual as a condition on one state -/

/-- **What is left of `StuckOld`, a condition on the state at `t` alone**: `StuckOld`, and both leaders rest at their ends and a follower has an old target; or one leader has an old target and the other is `CallReady`. -/
structure StateStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  stuck : StuckOld r α c b b' l l' H t
  who : ((tgt r α c t l = (b, H) ∧ tgt r α c t l' = (b', H)) ∧ ∃ f, Fo r α c f ∧ tgt r α c t f ≠ plc r α c t f) ∨ CallReady r α c b b' l l' H t ∨ CallReady r α c b' b l' l H t

theorem LastStuck.state (h : LastStuck r α c b b' l l' H t) : StateStuck r α c b b' l l' H t := ⟨h.stuck, h.who.imp id (Or.imp CallPending.ready CallPending.ready)⟩

/-- **In an open run `StateStuck` and `LastStuck` are the same.** -/
theorem stateStuck_iff (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : StateStuck r α c b b' l l' H t ↔ LastStuck r α c b b' l l' H t :=
  ⟨fun h => ⟨h.stuck, h.who.imp id (Or.imp (fun k => k.pending O ht) fun k => k.pending O.symm ht)⟩, LastStuck.state⟩

/-- **What `StateStuck` takes out of `StuckOld`**: if `l'` has an old target, then `l` is at rest at its end, looks with a good view, and some follower of its half is on `H`. -/
theorem StateStuck.ready (h : StateStuck r α c b b' l l' H t) (hz : tgt r α c t l' ≠ (b', H)) : CallReady r α c b b' l l' H t := by
  rcases h.who with k | k | k
  · exact absurd k.1.2 hz
  · exact k
  · exact absurd k.rest hz

/-- **In every `StuckOld` with an old target of `l'`, the other leader `l`** looks, with a good view, and is at rest at its end: a leader that looks has no old target. -/
theorem stuck_look (h : StuckOld r α c b b' l l' H t) (D : Duo r α c e b b' l l') (hz : tgt r α c t l' ≠ (b', H)) : r.Looks t l ∧ tgt r α c t l = (b, H) ∧ Snd w.1.col (plc r α c t) l := by
  obtain ⟨β, p, hp, hl, hS⟩ := h.view
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hl, (D.look hl).1.trans h.home.1, hS⟩
  · exact absurd ((D.look hl).1.trans h.home.2) hz

/-- **`CallReady` in an open run is `StuckOld` with an old target of `l'` and a follower of the half of `l` on `H`.** -/
theorem callReady_of (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h : StuckOld r α c b b' l l' H t) (hz : tgt r α c t l' ≠ (b', H)) {f : Fin w.1.n} (hf : Fo r α c f) (ho : Own b (plc r α c 0 f).1)
    (fH : (plc r α c t f).2 = H) : CallReady r α c b b' l l' H t := by
  have D := O.duo
  obtain ⟨k1, k2, k3⟩ := stuck_look h D hz
  have low := (h.lead'.resolve_left hz).1.1
  refine ⟨h, low, ?_, k1, k2, k3, f, hf, ho, fH⟩
  rcases low.1.eq_or_lt with z | z
  · exact .inl ⟨offs_inj D.b0' (z.symm.trans (offs_base D.b0').symm), low.lt z.symm⟩
  · exact .inr ⟨z, end_level O ht h.home.2 z⟩

/-- **The old case that is taken out**: `l'` has an old target, and every follower of the half of the other leader is on its own row under `H`. -/
def RowsStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  tgt r α c t l' ≠ (b', H) ∧ ∀ f, Fo r α c f → Own b (plc r α c 0 f).1 → (plc r α c t f).2 = rowOf w.1.col H f

/-- **In an open run `StuckOld` is `StateStuck`, or `RowsStuck` for one of the leaders.** -/
theorem state_or_rows (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h : StuckOld r α c b b' l l' H t) :
    StateStuck r α c b b' l l' H t ∨ RowsStuck r α c b b' l' H t ∨ RowsStuck r α c b' b l H t := by
  by_cases z' : tgt r α c t l' = (b', H)
  · by_cases z : tgt r α c t l = (b, H)
    · exact .inl ⟨h, .inl ⟨⟨z, z'⟩, stuck_follower h O.duo (z.trans h.home.1.symm) (z'.trans h.home.2.symm)⟩⟩
    by_cases k : ∃ f, Fo r α c f ∧ Own b' (plc r α c 0 f).1 ∧ (plc r α c t f).2 = H
    · obtain ⟨f, h1, h2, h3⟩ := k
      exact .inl ⟨h, .inr (.inr (callReady_of O.symm ht (stuck_symm h) z h1 h2 h3))⟩
    · exact .inr (.inr ⟨z, fun f h1 h2 => (h.rows f h1).resolve_left fun h3 => k ⟨f, h1, h2, h3⟩⟩)
  by_cases k : ∃ f, Fo r α c f ∧ Own b (plc r α c 0 f).1 ∧ (plc r α c t f).2 = H
  · obtain ⟨f, h1, h2, h3⟩ := k
    exact .inl ⟨h, .inr (.inl (callReady_of O ht h z' h1 h2 h3))⟩
  · exact .inr (.inl ⟨z', fun f h1 h2 => (h.rows f h1).resolve_left fun h3 => k ⟨f, h1, h2, h3⟩⟩)

theorem StateStuck.symm (h : StateStuck r α c b b' l l' H t) : StateStuck r α c b' b l' l H t := ⟨stuck_symm h.stuck, h.who.imp (fun k => ⟨k.1.symm, k.2⟩) Or.symm⟩

/-- **`RowsStuck` is really taken out**: it excludes `StateStuck`. -/
theorem RowsStuck.not_state (h : RowsStuck r α c b b' l' H t) : ¬ StateStuck r α c b b' l l' H t := fun k => by
  obtain ⟨f, h1, h2, h3⟩ := (k.ready h.1).task
  have h4 := h.2 f h1 h2
  have h5 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  unfold rowOf row at h4
  linarith

/-- **From `StuckOld` the start is over in time, or `StateStuck` comes.** -/
theorem stateStuck_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H σ)
    (hE : r.EpochsBetween (pendingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) σ T) : ∃ τ, (σ ≤ τ ∧ τ ≤ T) ∧ StateStuck r α c b b' l l' H τ := by
  obtain ⟨τ, a, k⟩ := lastStuck_of O n8 hB hN hJ h hE
  exact ⟨τ, a, k.state⟩

/-- **The residual of case B with both leaders home**, with `StateStuck`: `HomeStuck` up to `T₁`, and every `StuckOld` up to `T₁` is followed by a `StateStuck` on the same height. -/
structure HomeStateStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  stuck : HomeStuck r α c b b' l l' t T₁
  last : ∀ σ ≤ T₁, ∀ H, StuckOld r α c b b' l l' H σ → ∃ τ, (σ ≤ τ ∧ τ ≤ T) ∧ StateStuck r α c b b' l l' H τ

theorem HomeLastStuck.state (h : HomeLastStuck r α c b b' l l' t T₁ T) : HomeStateStuck r α c b b' l l' t T₁ T :=
  ⟨h.stuck, fun σ hσ H k => (h.last σ hσ H k).imp fun _ a => ⟨a.1, a.2.state⟩⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeStateStuck` for one of the leaders. -/
theorem over_or_homeStateStuck (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (pendingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeStateStuck r α c b b' l l' t T₁ T ∨ HomeStateStuck r α c b' b l' l t T₁ T :=
  (over_or_homeLastStuck D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂).imp id (Or.imp HomeLastStuck.state HomeLastStuck.state)

end time

end SevenLastHomeOutStuckLast

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
