module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInFitLooseFalse

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: the last signal of the right colour that is seen

Hub task 8129, after 8114 (`SevenLastHomeInFitLooseFalse.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: the state `FitLooseFalseSeen` that 8114 left open is settled in full (item 1 of the task).  The start is over in time after it, too.  At the call with few old targets only a condition on one state is left, `FitLooseFalseOne`.

**The state.**  *At the call*, at a time `v`: `l'` is at the signal point of the misreader `i` under the level `X`, `i` is at its target and `3/4` or more above its row, every other follower is exactly on its row for `X`.  A follower beside `i` can have an *old target*, under its row.  `K` is the set of those followers.

## Results

1. **After the call** (`fitLooseSeen_call`), every even `n ≥ 8`, any number of colours, every scheduler.  Let `K` have at least one and **at most `n - 7`** followers (one for `n = 8`), in any half; let `l` be at rest or aim outwards; and let two followers outside `K`, beside `i`, have different colours.  **Then the start is over in time**, within `fitLooseSeenEpochs` epochs, whatever a robot sees.
2. **The residual** (`over_or_homeFitLooseSeen`): `FitLooseSeenState` in place of `FitLooseFalseState`.  It is `FitLooseCallState`, and at a call with such a `K` and `l`: `FitLooseFalseOne`, all followers beside `i` without an old target have one colour.  The case `FitLooseFalseSeen` is gone.
   `FitLooseSeenState.false`, `FitLooseSeenLeft.false`, `FitLooseSeenNoose.false`, `InFitLooseSeen.false` and `HomeFitLooseSeen.false` give the containment in the old ones.

## Why

* **Who sees a level reads `X`, and followers that call nobody do not move for it.**  Let `G` be three followers outside `K`, beside `i`, that call no leader.  They rest on their rows, and a look that reads `X` sends them to their rows (`FitLooseSeenSunk.next`).  So the state with `k` under its row lasts, whatever the others see, until `k` itself reads `X` with its true colour.
* **An old target that is not allowed ends the start** (`FitLooseSeenSunk.bad`).  *Allowed* is `SevenHaltSix.Fit`: at most `1/4` off the row, and off it only as the true caller of a leader, on the right side.  If `k` does not call the leader of its half, no right signal ever comes.  If its target is more than `1/4` under its row, `k` gets there and never comes back (`fitLooseSeen_dive`).
  In both cases `FitLooseFalseHeld.ends` applies.
* **An allowed old target is a true call.**  If both leaders are on their base columns and all followers and their targets are allowed, the final phase is in order and `SevenLastServedAfter.over_of_fit_rim` ends the start.  Old targets that still wait are kept (`fitLooseSeen_calm`): each is carried out within an epoch, and one that is not allowed ends the start by the item before.
* **The misreader `i`** can still be on its way down (`FitLooseSeenLate`).  While its place is not allowed, it is above its row, and then `l'` has no good view (`fitLooseSeen_sight`).  So `l'` is blind until the state above comes, and a blind leader ends the start (`SevenLastHomeAlone.blind_over`; `FitLooseSeenWait.ends`).

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *In time* is `ht : t ≤ T`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); `hJ` is one for `J`; *Frame* is `hF : IsFrame`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Hues* is `hue` (two followers of different colours).  *Held* is `FitLooseFalseHeld` at `t` for `k` and a set `F`.  *Sunk* is `S : FitLooseSeenSunk` at `t`.  *Mute* is `M : FitLooseSeenMute` (`G` and `g`, the team at `v`).
*Rims* are `h1`, `h2` (`SevenHaltSix.Rim` for both leaders at `t`).  *Rows* is `V` (`SevenHaltSix.Held` for the allowed heights) and `P` (every follower has an allowed height at `t`).  *Home* is `FitLooseSeenHome` at `t`.  *More* is `hE` with `fitLooseSeenEpochs` epochs from `T₁` to `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`fitLooseSeen_call`** | `S : FitLooseRestSet` at `v`, Open, Eight, Bounds, `hJ`, Hues, `at_` (`l'` at its target), `hi` (`i` at its target), `few : FitLooseCallFew` (the old targets are those of `K`, one or more and at most `n - 7`, and `l` is at rest or aims outwards), `two` (two followers beside `i`, not in `K`, of different colours), `hE` (`fitLooseSeenEpochs` epochs from `v`) | PROVED: contradiction |
| **`over_or_homeFitLooseSeen`** | Duo, Eight, Frame, Bounds, `hJ`, Rooted, `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (the target of a leader is off its base column), `hE` (`crestEpochs`, twice `lostEpochs J N + 1` and `fitLooseSeenEpochs` epochs) | PROVED: over in time, or `HomeFitLooseSeen` for one of the two leaders |
| `fitLooseSeen_state`, `fitLooseSeen_noose`, `fitLooseSeen_inFit` | `h` (`FitLooseFalseState` at `v`, `FitLooseFalseNoose`, `InFitLooseFalse`, up to `T₁`), Open, Eight, Bounds, `hJ`, More; for the first also `vT : v ≤ T₁` and Hues at `v` | PROVED: `FitLooseSeenState`, `FitLooseSeenNoose`, `InFitLooseSeen`, up to `T` |
| `FitLooseSeenState.false`, `FitLooseSeenLeft.false`, `FitLooseSeenNoose.false`, `InFitLooseSeen.false`, `HomeFitLooseSeen.false` | `h`, the state named | PROVED: `FitLooseFalseState`, `FitLooseFalseLeft`, `FitLooseFalseNoose`, `InFitLooseFalse`, `HomeFitLooseFalse` |
| **`FitLooseSeenWait.ends`** | `S : FitLooseSeenWait` at `t`, Open, Mute, `ki` (`k` is not `i`), `mem` (`i` is a follower of the half of `l'`), Eight, Bounds, `hJ`, `hE` (`fitLooseSeenEpochs` epochs less one) | PROVED: contradiction |
| **`fitLooseSeen_calm`** | Open, Mute, Eight, Bounds, `hJ`, `hP : Present` (followers have the colours of both leaders), Home, Rims, `fits` (every follower is as in `FitLooseSeenFits`), `hE` (`haltEpochs` and `lostEpochs J N + 2` epochs) | PROVED: contradiction |
| **`FitLooseSeenSunk.bad`** | Sunk, Open, Mute, Eight, Bounds, `hJ`, `bad` (the target of `k` is not allowed), `hE` (`lostEpochs J N + 1` epochs) | PROVED: contradiction |
| `FitLooseSeenSunk.next` | Sunk, Open, Mute, In time, `sunk` (if `k` looks, its new target is under its row) | PROVED: Sunk after one event |
| `FitLooseSeenSunk.out_next`; `.symm`; `.drop` | Sunk, Open, In time; Sunk; Sunk, Duo, Mute, Home | PROVED: `FitLooseSeenOut` for `l'` after one event; the leaders exchanged; Held for `F = G` |
| `FitLooseSeenLate.next` | `h : FitLooseSeenLate` at `t`, Held, Open, `tm₀` (the team at `v`), In time, `ki`, `hi` (`i` is a follower) | PROVED: `FitLooseSeenLate` after one event |
| `FitLooseSeenLate.above`; `.fit` | `h`; and `no` (the place of `i` is not allowed); or `hF` (it is allowed) | PROVED: `i` is above its row; the target of `i` is allowed |
| `FitLooseSeenFits.step` | `h : FitLooseSeenFits` for `f` at `t`, Duo, `look` (if `f` looks, its new target is allowed) | PROVED: the same after one event, or `f` is under its row with a target that is not allowed |
| `FitLooseSeenFits.rest`; `.near` | `h`, Duo, Mute, `hj` (`j` in `G`); `h` for `g` | PROVED: `j` rests on its row; `g` is within `1/4` of its row with its target |
| `fitLooseSeen_rim`; `fitLooseSeen_look` | Open, Rows, In time, Rims; for the second also `hf`, `hl` (the follower `f` looks) | PROVED: the rim for `l'` after one event; the new target of `f` is allowed |
| `fitLooseSeen_rimSunk` | Duo, Mute, Rims, `fits` (for `G` and `g`), `hk`, `kg`, `low` (`k`, not `g`, is a follower under its row with its target) | PROVED: Sunk |
| `fitLooseSeen_order` | Duo, `tm` (the team at `t`), `h` (a service or a final phase for `X` with targets `y`), `rows` (the followers of the half of `l` are on their rows, or it is a final phase) | PROVED: `l` does not aim inwards if it is not strictly inside, and aims outside if it is outside |
| `fitLooseSeen_callers` | `tm` (a team), `ho` (even), `third` (the two leaders), `hk`, `hp`, `hc` (`k` in `K` is a caller) | PROVED: all callers lie in a set with at most one robot more than `K` |
| `fitLooseSeen_glance` | Held, Open, In time, `hl`, `kj`, `hj` (`j`, a follower other than `k`, looks) | PROVED: `j` stays, or Home and `j` reads `X`, with its target |
| `fitLooseSeen_dive` | Held, Open, Eight, In time, `hl` (`k` looks), `y1`, `y2` (`y` is the row of `k` or up to `1/4` less), `low` (`k` is under `y`) | PROVED: the new target of `k` is under `y`, or Home and `k` reads `X` with its true colour |
| `fitLooseSeen_foll` | Held, Open, Mute, `GF` (`G` is in `F`), In time, `hl`, `kj`, `hj`, `fit` (`j` looks from an allowed height) | PROVED: its new target is allowed |
| `fitLooseSeen_fit` | `V : Views` of `o` for `X` with its true colour, `fo`, `hf` (`f` is another follower) | PROVED: the height of `f` is allowed |
| `fitLooseSeen_sight` | Held, Duo, `hS` (`l'` has a good view), `hi`, `own`, `pos` (`i` is a follower of its half above its row) | PROVED: the height of `i` is allowed |
| `fitLooseSeen_due` | `h : FitLooseFalseTrue` at `t`, Duo, `tm₀` (the team at `v`), `hk` (`k` is a follower) | PROVED: `FitLooseSeenDue`, `k` calls the leader of its half |
| `FitLooseSeenHome.all`; `.team` | Home, Duo | PROVED: every leader is on its base column; the team is on its columns |
| `FitLooseSeenHome`, `FitLooseSeenMute`, `FitLooseSeenOut`, `FitLooseSeenSunk`, `FitLooseSeenDue`, `FitLooseSeenFits`, `FitLooseSeenLate`, `FitLooseSeenWait`, `fitLooseSeenEpochs`, `FitLooseSeenState`, `FitLooseSeenLeft`, `FitLooseSeenNoose`, `InFitLooseSeen`, `HomeFitLooseSeen` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **What follows `InFitLooseSeen`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InFitLooseRest`:
  * *case (1), `Ready`, `CanFit` and `FitLooseSeenLeft`*: a misread colour, `Crest`, the misreader is `j` itself, two follower colours, `l` at `(b, X)` with its target strictly inside (b) or at rest beside a follower under way (c), **and** one of these:
    * `FitLooseRestHigh` (item 5 of the task): a follower of the half of `l` is above its row for `X` at `t`.  Nothing new here;
    * at the call, one or more and at most `n - 7` old targets, `l` at rest or aiming outwards, and **`FitLooseFalseOne`** (item 2 of the task): all followers beside `i` without an old target have one colour, with `FitLooseCallShallow` or `FitLooseCallDown` later, as in 8092;
    * at the call, **more than `n - 7` old targets** (two or more for `n = 8`; item 3 of the task): as in 8073, with `FitLooseLateMany` at the call or `FitLooseLateHome` later;
    * at the call, **`l` under way inwards** (only case (b); item 4 of the task), with or without old targets of followers: as in 8073, with `FitLooseLateMany` at the call or `FitLooseLateHome` later;
    * *too early* (only case (b)): `l` is at its target strictly inside and `l'` has not arrived.  Nothing new here.
  * *case (2), `Ready` for `l`*: as in `SevenLastHomeInFit.lean`, with `Shallow` or a later state `Fallen`, and two follower colours.  Nothing new here.
  * *no misread colour, `Perch`* with at least three colours and `PerchLeft`.  Nothing new here.
  None of them is shown to end, nor to be impossible, and no run with one of them is given.
* `FitLooseFalseOne` is a condition on the state at the call, but `FitLooseSeenState` still holds the later states of `FitLooseCallState`, so it depends on the run up to `T`.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeFitLooseSeen` as it is, for every even `n ≥ 8`.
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

namespace SevenLastHomeInFitLooseSeen

/-! ## 1. One look beside a follower under its row -/

section look

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLastBadInside (Shown)
open SevenLastManyEight (mix_lt)
open SevenReturns (offs_mix)
open SevenRowGroups (offs_base ne_zero)
open SevenLastFalls (Views)
open SevenHaltSix (Fit Rim)
open SevenLastHomeInPerchThree (Held)
open SevenLastHomeInStray (le_next ge_next)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInFitLooseFalse

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X β y : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k j p i g f : Fin w.1.n} {t v T N J : ℕ} {F G : Finset (Fin w.1.n)}

/-- Both leaders are exactly on their base columns. -/
def FitLooseSeenHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop := (plc r α c t l).1 = b ∧ (plc r α c t l').1 = b'

theorem FitLooseSeenHome.all (h : FitLooseSeenHome r α c b b' l l' t) (D : Duo r α c e b b' l l') : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p hp => by
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h.1, h.2]

theorem FitLooseSeenHome.team (h : FitLooseSeenHome r α c b b' l l' t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e :=
  SevenLoosePending.team_le D fun β p hp => by rw [h.all D β p hp, offs_base (ne_zero D.n5 D.even hp.1)]

/-- **A look of a follower `j` other than `k`**: it stays, or both leaders are on their base columns and it reads `X`. -/
theorem fitLooseSeen_glance (S : FitLooseFalseHeld r α c b b' X l l' k F t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t j) (kj : k ≠ j) (hj : Inner w.1.n (plc r α c t j).1) :
    tgt r α c (t + 1) j = plc r α c t j ∨ (FitLooseSeenHome r α c b b' l l' t ∧ ∃ a, Views w.1.col (plc r α c t) j a X ∧ (|gap w.1.col (plc r α c t) X j| ≤ 1 / 4 → a = w.1.col j) ∧
      ∃ γ s : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ (tgt r α c (t + 1) j).2 = (plc r α c t j).2 + γ * (row X (rk (palette w.1.col) a) + s - (plc r α c t j).2) ∧
        ((s = -(1 / 4) ∧ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ Own β (plc r α c t j).1 ∧ SevenLastDown.Closest (plc r α c t) w.1.col a j β) ∨
          (s = 1 / 4 ∧ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ ¬ Own β (plc r α c t j).1 ∧ SevenLastDown.Closest (plc r α c t) w.1.col a j β) ∨ s = 0)) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  by_cases hz : tgt r α c (t + 1) j = plc r α c t j
  · exact .inl hz
  right
  have out : ¬ ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1 := fun ⟨β, p, hp, h⟩ => hz (SevenLastInsideOld.out_still O ht hj hT hp h)
  have tm := FitLooseFalseHeld.team D out
  have hh : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
    rcases SevenLastBadInside.gate tm (O.no_wait ht) S.no_home hj.foll hT with h | ⟨c', hc, cf, Ξ, h | h⟩
    · exact absurd h hz
    · exact absurd h (S.no_serve D tm kj hc cf)
    · exact S.home D tm kj cf h
  rcases SevenLastDown.look_why tm D.even hj.foll hT hh with h | ⟨a, Ξ, V, γ, s, g0, g1, ez, hs⟩
  · exact absurd h hz
  have aj : |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 → a = w.1.col j := fun near => by
    obtain ⟨n1, n2⟩ := abs_le.1 near
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < (F.erase j).card by
      have := Finset.pred_card_le_card_erase (s := F) (a := j)
      have := S.card
      omega)
    obtain ⟨u1, u2⟩ := S.rows u (Finset.mem_of_mem_erase hu)
    obtain ⟨m1, m2⟩ := abs_le.1 (V.others u (Finset.ne_of_mem_erase hu) u1).1
    obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
    unfold gap at m1 m2 n1 n2
    rw [u2] at m1 m2
    unfold rowOf row at m1 m2 n1 n2
    unfold row at o1 o2
    exact rk_eq_of_mem V.mem (mem_palette _ j) (fitLooseFalse_rank (by linarith) (by linarith))
  obtain rfl := fitLooseFalse_views tm D.even (D.lead t).1 (D.lead' t).1 D.ne V S.card S.rows fun h => aj (by unfold gap; rw [(S.rows j h).2, sub_self, abs_zero]; norm_num)
  refine ⟨⟨hh b l (D.lead t), hh b' l' (D.lead' t)⟩, a, V, aj, γ, s, g0, g1, ez, ?_⟩
  rcases hs with ⟨h, ⟨β, p, h1, h2, h3, -, h4⟩, -⟩ | ⟨h, h1⟩ | ⟨h, -⟩
  · exact .inl ⟨h, β, p, h1, h2, h3, h4⟩
  · exact .inr (.inl ⟨h, h1⟩)
  · exact .inr (.inr h)

/-- **A look of `k`** keeps it under `y`, its row or up to `1/4` less; or both leaders are on their base columns and `k` reads `X` with its true colour. -/
theorem fitLooseSeen_dive (S : FitLooseFalseHeld r α c b b' X l l' k F t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (hl : r.Looks t k)
    (y1 : rowOf w.1.col X k - 1 / 4 ≤ y) (y2 : y ≤ rowOf w.1.col X k) (low : (plc r α c t k).2 < y) :
    (tgt r α c (t + 1) k).2 < y ∨ (FitLooseSeenHome r α c b b' l l' t ∧ Views w.1.col (plc r α c t) k (w.1.col k) X) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  by_cases hz : tgt r α c (t + 1) k = plc r α c t k
  · rw [hz]; exact .inl low
  have out : ¬ ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1 := fun ⟨β, p, hp, h⟩ => hz (SevenLastInsideOld.out_still O ht S.inn hT hp h)
  have tm := FitLooseFalseHeld.team D out
  by_cases hh : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
  swap
  · push Not at hh
    obtain ⟨-, -, -, -, -, -, h⟩ := SevenLateSignals.gate_both tm (by omega) D.even (O.no_wait ht) S.no_home S.inn.foll hT hz hh
    exact .inl (h.trans_lt low)
  rcases SevenLastDown.look_why tm D.even S.inn.foll hT hh with h | ⟨a, Ξ, V, γ, s, g0, g1, ez, hs⟩
  · exact absurd h hz
  obtain rfl := fitLooseFalse_views tm D.even (D.lead t).1 (D.lead' t).1 D.ne V S.card S.rows fun h => absurd rfl (S.ne h)
  by_cases ha : a = w.1.col k
  · subst ha
    exact .inr ⟨⟨hh b l (D.lead t), hh b' l' (D.lead' t)⟩, V⟩
  left
  have own := abs_le.1 V.own.1
  have s4 : s ≤ 1 / 4 := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have hr : rk (palette w.1.col) a ≠ rk (palette w.1.col) (w.1.col k) := fun h => ha (rk_eq_of_mem V.mem (mem_palette _ _) h)
  unfold rowOf at y1 y2
  unfold row at y1 y2 own ez
  rcases Nat.lt_or_gt_of_ne hr with h | h
  · have h : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col k) := by exact_mod_cast h
    linarith [own.1]
  · have h : (rk (palette w.1.col) (w.1.col k) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h
    rw [ez]
    exact mix_lt g0 g1 low (by linarith)

/-- **Who reads `X` with its true colour sees true callers**: every other follower has an allowed height. -/
theorem fitLooseSeen_fit {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {o f : Fin n} (V : Views col x o (col o) X) (fo : f ≠ o) (hf : Foll n (x f).1) : Fit col x f (gap col x X f) := by
  obtain ⟨h1, h2⟩ := V.others f fo hf
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨β, p, hp, cp, tp, h3, h4⟩ := h2 h
  refine ⟨β, p, hp, ⟨hf, cp.symm, fun f' hf' hc => ?_⟩, tp⟩
  by_cases fo' : f' = o
  · subst fo'; exact h4 (hc.trans cp)
  · exact h3 f' fo' hf' (hc.trans cp)

/-- **A good view of `l'`** shows a follower of its half that is above its row as a true caller of the other leader. -/
theorem fitLooseSeen_sight (S : FitLooseFalseHeld r α c b b' X l l' k F t) (D : Duo r α c e b b' l l') (hS : Snd w.1.col (plc r α c t) l') (hi : Inner w.1.n (plc r α c t i).1) (own : Own b' (plc r α c t i).1)
    (pos : 0 < gap w.1.col (plc r α c t) X i) : Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i) := by
  obtain ⟨tm, hh, ⟨a, ha, hI⟩, -⟩ := S.sight D hS
  have e1 : Shown (plc r α c t) (fun j => if j = l' then a else w.1.col j) 0 = SevenSeenInside.seenBy w.1.col (plc r α c t) l' a := by
    unfold Shown; simp only [sub_zero]
  have cf' : ∀ f, Foll w.1.n (plc r α c t f).1 → (fun j => if j = l' then a else w.1.col j) f = w.1.col f := fun f hf => ite_eq_right fun h => by subst h; exact tm.not_foll (D.lead' t) hf
  obtain ⟨h2, -, ⟨β, p, hp, cp, cl, tp⟩, -⟩ := SevenLastHomeInTop.calls_of cf' (by rw [e1]; exact hI) hi.foll (by rw [add_zero]; exact pos.ne')
  rw [add_zero] at h2 tp
  have nb : ¬ Own β (plc r α c t i).1 := tp.elim (fun h => absurd h.1 pos.not_gt) And.right
  have pl : p ≠ l' := fun h => by
    subst h
    obtain rfl : β = b' := tm.lead_base hp (D.lead' t)
    exact nb own
  have cp : w.1.col p = w.1.col i := (ite_eq_right pl).symm.trans cp
  exact ⟨h2, fun _ => ⟨β, p, hp, ⟨hi.foll, cp.symm, fun f hf hc => cl f hf (hc.trans cp)⟩, tp⟩⟩

end look

/-! ## 2. The state with a mute set -/

section state

open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLastManyEight (mix_lt)
open SevenReturns (offs_mix)
open SevenRowGroups (offs_base ne_zero)
open SevenHaltSix (Fit Rim)
open SevenLastHomeInPerchThree (Held)
open SevenLastHomeInStray (le_next ge_next)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInFitLooseFalse

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X β y : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k j p i g f : Fin w.1.n} {t v T N J : ℕ} {F G : Finset (Fin w.1.n)}

/-- **The mute set `G`** (at `v`, but columns do not change): three or more followers that call no leader; and a follower `g` with another colour than one of them. -/
structure FitLooseSeenMute (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (G : Finset (Fin w.1.n)) (g : Fin w.1.n) (v : ℕ) : Prop where
  team : Team (plc r α c v) w.1.col e
  mute : ∀ j ∈ G, Inner w.1.n (plc r α c v j).1 ∧ ∀ β p, Leads (plc r α c v) β p → ¬ Caller w.1.col (plc r α c v) β p j
  card : 3 ≤ G.card
  inn : Inner w.1.n (plc r α c v g).1
  hue : ∃ j ∈ G, w.1.col g ≠ w.1.col j

/-- **A leader that is not strictly inside does not aim inwards**, and one that is outside aims outside. -/
def FitLooseSeenOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  (0 ≤ offs b (plc r α c t p).1 → 0 ≤ offs b (tgt r α c t p).1) ∧ (0 < offs b (plc r α c t p).1 → 0 < offs b (tgt r α c t p).1)

/-- **`k` is under its row beside the mute set `G`**: `FitLooseFalseHeld` for a set that contains `G`, `g` near its row, and the leaders as in `FitLooseSeenOut`. -/
structure FitLooseSeenSunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' k : Fin w.1.n) (G : Finset (Fin w.1.n)) (g : Fin w.1.n) (t : ℕ) : Prop where
  held : ∃ F, G ⊆ F ∧ FitLooseFalseHeld r α c b b' X l l' k F t
  kg : k ≠ g
  near : |gap w.1.col (plc r α c t) X g| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X g| ≤ 1 / 4
  out : FitLooseSeenOut r α c b l t
  out' : FitLooseSeenOut r α c b' l' t

theorem FitLooseSeenSunk.symm (S : FitLooseSeenSunk r α c b b' X l l' k G g t) : FitLooseSeenSunk r α c b' b X l' l k G g t :=
  ⟨S.held.imp fun _ h => ⟨h.1, h.2.symm⟩, S.kg, S.near, S.out', S.out⟩

/-- With both leaders at home `G` alone is enough. -/
theorem FitLooseSeenSunk.drop (S : FitLooseSeenSunk r α c b b' X l l' k G g t) (D : Duo r α c e b b' l l') (M : FitLooseSeenMute r α c e G g v) (h : FitLooseSeenHome r α c b b' l l' t) : FitLooseFalseHeld r α c b b' X l l' k G t := by
  obtain ⟨F, GF, S'⟩ := S.held
  have h' : Held r α c b' l' t := by
    have h1 : offs b' (plc r α c t l').1 = 0 := by rw [h.2, offs_base D.b0']
    exact ⟨h1.ge, S.out'.1 h1.ge⟩
  exact ⟨S'.inn, S'.low, fun j hj => S'.rest j (GF hj), M.card, ⟨g, ⟨S.kg, D.inner t M.inn⟩, S.near, M.hue⟩, S'.lead, S'.lead', .inr (.inr h')⟩

/-- A follower with an allowed height that looks gets an allowed target. -/
theorem fitLooseSeen_foll (S : FitLooseFalseHeld r α c b b' X l l' k F t) (O : Opn r α c e b b' l l' T) (M : FitLooseSeenMute r α c e G g v) (GF : G ⊆ F) (ht : t ≤ T) (hl : r.Looks t j) (kj : k ≠ j) (hj : Inner w.1.n (plc r α c t j).1)
    (fit : Fit w.1.col (plc r α c v) j (gap w.1.col (plc r α c t) X j)) : Fit w.1.col (plc r α c v) j ((tgt r α c (t + 1) j).2 - rowOf w.1.col X j) := by
  have D := O.duo
  rcases fitLooseSeen_glance S O ht hl kj hj with h | ⟨h, -⟩
  · rw [h]; exact fit
  have tm := h.team D
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < (G.erase j).card by
    have := Finset.pred_card_le_card_erase (s := G) (a := j)
    have := M.card
    omega)
  have uG := Finset.mem_of_mem_erase hu
  obtain ⟨u1, u2⟩ := S.rows u (GF uG)
  exact (SevenHaltSix.fit_look tm D.even hj.foll (D.look hl).2.2 (h.all D) (fit.same M.team tm)
    ⟨u, Finset.ne_of_mem_erase hu, u1, by unfold gap; rw [u2, sub_self], fun β p hp hc => (M.mute u uG).2 β p ((M.team.same_lead tm).1 hp) (tm.same_caller M.team hc)⟩).same tm M.team

/-- `FitLooseSeenOut` for `l'` after one event. -/
theorem FitLooseSeenSunk.out_next (S : FitLooseSeenSunk r α c b b' X l l' k G g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : FitLooseSeenOut r α c b' l' (t + 1) := by
  have D := O.duo
  obtain ⟨F, -, S'⟩ := S.held
  obtain ⟨h1, h2⟩ := S.out'
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = (1 - γ) * offs b' (plc r α c t l').1 + γ * offs b' (tgt r α c t l').1 := by
      rw [e1, SevenOver.part_fst, offs_mix D.b0']; ring
    unfold FitLooseSeenOut
    rw [e2, e3]
    have g2 := sub_nonneg.2 g1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h3
      have h4 := not_le.1 fun h4 => h3 (h1 h4)
      rcases g0.eq_or_lt with rfl | g0
      · linarith
      · nlinarith [mul_pos_of_neg_of_neg (neg_neg_of_pos g0) (not_le.1 h3), mul_nonneg g2 (neg_nonneg.2 h4.le)]
    · by_contra h3
      have h4 := not_lt.1 fun h4 => h3 (h2 h4)
      nlinarith [mul_nonneg g0 (neg_nonneg.2 (not_lt.1 h3)), mul_nonneg g2 (neg_nonneg.2 h4)]
  · unfold FitLooseSeenOut
    rw [e1]
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · obtain ⟨tm, hh, ⟨a, ha, hI⟩, -⟩ := S'.sight D hS
      obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) S'.card)
      obtain ⟨u1, u2⟩ := S'.rows u hu
      rw [(SevenHaltSix.final_look tm D.even (D.lead' t) hh hT (O.no_wait ht) ha hI ⟨u, u1, by unfold gap; rw [u2, sub_self]⟩).1, hh b' l' (D.lead' t), offs_base D.b0']
      exact ⟨id, id⟩
    · have h3 := (D.bad_mono hl ⟨S'.no_home, hS⟩).1
      exact ⟨fun h => (le_min (by norm_num) h).trans h3, fun h => (lt_min (by norm_num) h).trans_le h3⟩

/-- **One event keeps the state, whatever is seen**, if a look of `k` leaves it under its row. -/
theorem FitLooseSeenSunk.next (S : FitLooseSeenSunk r α c b b' X l l' k G g t) (O : Opn r α c e b b' l l' T) (M : FitLooseSeenMute r α c e G g v) (ht : t ≤ T) (sunk : r.Looks t k → (tgt r α c (t + 1) k).2 < rowOf w.1.col X k) :
    FitLooseSeenSunk r α c b b' X l l' k G g (t + 1) := by
  have D := O.duo
  obtain ⟨F, GF, S', calm⟩ : ∃ F, G ⊆ F ∧ FitLooseFalseHeld r α c b b' X l l' k F t ∧ (FitLooseSeenHome r α c b b' l l' t → F = G) := by
    by_cases h : FitLooseSeenHome r α c b b' l l' t
    · exact ⟨G, subset_rfl, S.drop D M h, fun _ => rfl⟩
    · obtain ⟨F, GF, S'⟩ := S.held
      exact ⟨F, GF, S', fun h' => absurd h' h⟩
  have hg := D.inner t M.inn
  have near : |gap w.1.col (plc r α c (t + 1)) X g| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c (t + 1)) X g| ≤ 1 / 4 := by
    obtain ⟨h1, h2⟩ := S.near
    have h1' := h1
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨a3, a4⟩ := abs_le.1 h2
    unfold gap at a1 a2 a3 a4
    rcases D.one t g with ⟨γ, -, -, -, e2⟩ | ⟨hl, -, e1, -⟩
    · have a5 := le_next D (t := t) (k := g) (y := rowOf w.1.col X g + 1 / 4) (by linarith) (by linarith)
      have a6 := ge_next D (t := t) (k := g) (y := rowOf w.1.col X g - 1 / 4) (by linarith) (by linarith)
      unfold gap
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by rw [e2]; exact h2⟩
    · refine ⟨by rw [e1]; exact h1, ?_⟩
      rcases fitLooseSeen_glance S' O ht hl S.kg hg with h | ⟨-, a, V, ha, γ, s, g0, g1, ez, hs⟩
      · unfold gap at h1 ⊢; rw [h]; exact h1
      · obtain rfl := ha h1'
        have s1 : -(1 / 4) ≤ s ∧ s ≤ 1 / 4 := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | h <;> rw [h] <;> norm_num
        have g2 := sub_nonneg.2 g1
        have e3 : gap w.1.col (tgt r α c (t + 1)) X g = (1 - γ) * ((plc r α c t g).2 - rowOf w.1.col X g) + γ * s := by unfold gap; rw [ez]; unfold rowOf; ring
        rw [e3]
        exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  refine ⟨⟨F, GF, ⟨D.inner _ S'.inn, ?_, fun j hj => ?_, S'.card, ?_, S'.symm.lead_next O.symm ht, S'.lead_next O ht, S'.more.imp id (Or.imp (S'.symm.held_next O.symm ht) (S'.held_next O ht))⟩⟩, S.kg, near, S.symm.out_next O.symm ht, S.out_next O ht⟩
  · rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · refine ⟨?_, by rw [e2]; exact S'.low.2⟩
      rw [e1, SevenOver.part_snd]
      exact mix_lt g0 g1 S'.low.1 S'.low.2
    · exact ⟨by rw [e1]; exact S'.low.1, sunk hl⟩
  · obtain ⟨h1, h2, h3⟩ := S'.rest j hj
    rcases D.one t j with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have h4 : plc r α c (t + 1) j = plc r α c t j := by rw [e1, h3, mix_self]
      exact ⟨D.inner _ h1, by rw [h4]; exact h2, by rw [e2, h4, h3]⟩
    · refine ⟨D.inner _ h1, by rw [e1]; exact h2, ?_⟩
      rw [e1]
      rcases fitLooseSeen_glance S' O ht hl (S'.ne hj) h1 with h | ⟨h, -⟩
      · exact h
      · have jG : j ∈ G := calm h ▸ hj
        have g0 : gap w.1.col (plc r α c t) X j = 0 := by unfold gap; rw [h2, sub_self]
        have h5 := (fitLooseSeen_foll S' O M GF ht hl (S'.ne hj) h1 (by rw [g0]; exact .zero)).free (M.mute j jG).2
        refine Prod.ext ?_ (by rw [h2]; linarith)
        rw [SevenLastInsideOld.tgt_fst D (D.inner (t + 1) h1), e1]
  · obtain ⟨j, hj, h⟩ := M.hue
    exact ⟨g, ⟨S.kg, D.inner _ hg⟩, near, j, GF hj, h⟩

/-- `k` calls the leader of its half. -/
def FitLooseSeenDue (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (k : Fin w.1.n) (v : ℕ) : Prop :=
  ∃ β p, Leads (plc r α c v) β p ∧ Caller w.1.col (plc r α c v) β p k ∧ Own β (plc r α c v k).1

/-- Only such a `k` gives a last signal of the right colour. -/
theorem fitLooseSeen_due (h : FitLooseFalseTrue r α c b b' X l l' k t) (D : Duo r α c e b b' l l') (tm₀ : Team (plc r α c v) w.1.col e) (hk : Inner w.1.n (plc r α c t k).1) : FitLooseSeenDue r α c k v := by
  obtain ⟨h1, -, -, β, p, hp, cp, own, cl⟩ := h
  have tm := FitLooseSeenHome.team h1 D
  refine ⟨β, p, (tm.same_lead tm₀).2 hp, tm.same_caller tm₀ ⟨hk.foll, cp.symm, fun f hf hc => cl f (inner_of tm hf) (hc.trans cp)⟩, ?_⟩
  rw [D.column v hk]; exact own

/-- **A follower `k` under its row whose target is not allowed ends the start**, whatever is seen: it does not call the leader of its half, or it goes more than `1/4` under its row, and never comes back. -/
theorem FitLooseSeenSunk.bad (S : FitLooseSeenSunk r α c b b' X l l' k G g t) (O : Opn r α c e b b' l l' T) (M : FitLooseSeenMute r α c e G g v) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (bad : ¬ Fit w.1.col (plc r α c v) k ((tgt r α c t k).2 - rowOf w.1.col X k)) (hE : r.EpochsBetween (lostEpochs J N + 1) t T) : False := by
  have D := O.duo
  obtain ⟨F, GF, S'⟩ := id S.held
  have hk := S'.inn
  by_cases due : FitLooseSeenDue r α c k v
  swap
  · exact S'.ends O n8 hH hN hJ (fun τ _ _ h => due (fitLooseSeen_due h.1 D M.team (D.inner τ hk))) (epochs_fewer hE (by omega))
  have deep : (tgt r α c t k).2 < rowOf w.1.col X k - 1 / 4 := by
    by_contra h
    obtain ⟨β, p, hp, hc, own⟩ := due
    have h1 := S'.low.2
    exact bad ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun _ => ⟨β, p, hp, hc, .inl ⟨by linarith, own⟩⟩⟩
  have down : ∀ τ, FitLooseSeenSunk r α c b b' X l l' k G g τ → (plc r α c τ k).2 < rowOf w.1.col X k - 1 / 4 → τ ≤ T → r.Looks τ k → (tgt r α c (τ + 1) k).2 < rowOf w.1.col X k - 1 / 4 := fun τ hS h1 hτ hl => by
    obtain ⟨F, -, hS⟩ := hS.held
    refine (fitLooseSeen_dive hS O n8 hτ hl le_rfl (by linarith) h1).resolve_right fun ⟨_, V⟩ => ?_
    have h2 := (abs_le.1 V.own.1).1
    unfold rowOf at h1
    linarith
  have all : ∀ τ, t ≤ τ → τ ≤ T → FitLooseSeenSunk r α c b b' X l l' k G g τ ∧ (tgt r α c τ k).2 < rowOf w.1.col X k - 1 / 4 := fun τ hτ => by
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, deep⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 : r.Looks τ k → (tgt r α c (τ + 1) k).2 < rowOf w.1.col X k - 1 / 4 := fun hl => down τ h1 (by rw [← (D.look hl).1]; exact h2) (by omega) hl
      refine ⟨h1.next O M (by omega) fun hl => (h3 hl).trans (by linarith), ?_⟩
      rcases D.one τ k with ⟨-, -, -, -, e2⟩ | ⟨hl, -⟩
      · rw [e2]; exact h2
      · exact h3 hl
  rw [add_comm] at hE
  obtain ⟨u, E₁, E₂⟩ := epochs_add 1 hE
  obtain ⟨u', Ep, h0⟩ := E₁
  have h0 : u' ≤ u := h0
  have uT := epochs_le E₂
  obtain ⟨q, q1, q2, -, q4, -⟩ := SevenLooseCut.next_look D Ep k
  have low : ∀ τ, q ≤ τ → τ ≤ T → (plc r α c τ k).2 < rowOf w.1.col X k - 1 / 4 := fun τ hτ => by
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => by rw [q4]; exact deep
    | succ τ hτ ih =>
      intro h
      rcases D.one τ k with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, SevenOver.part_snd]
        exact mix_lt g0 g1 (ih (by omega)) (all τ (by omega) (by omega)).2
      · rw [e1]; exact ih (by omega)
  obtain ⟨F', -, S''⟩ := (all q q1 (by omega)).1.held
  exact S''.ends O n8 hH hN hJ (fun τ h1 h2 h => absurd h.1.2.1.1 (not_le.2 (low τ h1 h2))) (epochs_earlier (by omega) E₂)

end state

/-! ## 3. True callers, old targets that wait, and the misreader -/

section wait

open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenReturns (offs_mix)
open SevenRowGroups (offs_base ne_zero)
open SevenHaltSix (Fit Rim AtHome haltEpochs)
open SevenLastPending (Present)
open SevenLastHomeInPerchThree (Held)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInFitLooseFalse

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X β y : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k j p i g f : Fin w.1.n} {t v T N J : ℕ} {F G : Finset (Fin w.1.n)}

/-- **The height of `f` is allowed, and its target too**; or `f`, not in `G` and not `g`, is exactly on its row with an old target under it. -/
def FitLooseSeenFits (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (G : Finset (Fin w.1.n)) (g : Fin w.1.n) (v : ℕ) (f : Fin w.1.n) (t : ℕ) : Prop :=
  Fit w.1.col (plc r α c v) f (gap w.1.col (plc r α c t) X f) ∧ (Fit w.1.col (plc r α c v) f ((tgt r α c t f).2 - rowOf w.1.col X f) ∨
    ((f ∉ G ∧ f ≠ g) ∧ gap w.1.col (plc r α c t) X f = 0 ∧ (tgt r α c t f).2 < rowOf w.1.col X f))

/-- One event for one follower: the same, or it goes under its row with a target that is not allowed. -/
theorem FitLooseSeenFits.step (h : FitLooseSeenFits r α c X G g v f t) (D : Duo r α c e b b' l l') (look : r.Looks t f → Fit w.1.col (plc r α c v) f ((tgt r α c (t + 1) f).2 - rowOf w.1.col X f)) :
    FitLooseSeenFits r α c X G g v f (t + 1) ∨ ((f ∉ G ∧ f ≠ g) ∧ ((plc r α c (t + 1) f).2 < rowOf w.1.col X f ∧ (tgt r α c (t + 1) f).2 < rowOf w.1.col X f) ∧ ¬ Fit w.1.col (plc r α c v) f ((tgt r α c (t + 1) f).2 - rowOf w.1.col X f)) := by
  obtain ⟨h1, h2⟩ := h
  unfold FitLooseSeenFits
  rcases D.one t f with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have e3 : gap w.1.col (plc r α c (t + 1)) X f = gap w.1.col (plc r α c t) X f + γ * ((tgt r α c t f).2 - rowOf w.1.col X f - gap w.1.col (plc r α c t) X f) := by
      unfold gap; rw [e1]; show _ + γ * (_ - _) - _ = _; ring
    rw [e2]
    by_cases h3 : Fit w.1.col (plc r α c v) f ((tgt r α c t f).2 - rowOf w.1.col X f)
    · exact .inl ⟨by rw [e3]; exact h1.mix h3 g0 g1, .inl h3⟩
    obtain ⟨h4, h5, h6⟩ := h2.resolve_left h3
    rw [h5, zero_add, sub_zero] at e3
    rcases g0.eq_or_lt with rfl | g0
    · rw [zero_mul] at e3
      exact .inl ⟨by rw [e3]; exact .zero, .inr ⟨h4, e3, h6⟩⟩
    · refine .inr ⟨h4, ⟨?_, h6⟩, h3⟩
      have := mul_neg_of_pos_of_neg g0 (sub_neg.2 h6)
      rw [← e3] at this
      exact sub_neg.1 this
  · rw [e1]
    exact .inl ⟨h1, .inl (look hl)⟩

/-- The members of `G` rest on their rows. -/
theorem FitLooseSeenFits.rest (h : FitLooseSeenFits r α c X G g v j t) (D : Duo r α c e b b' l l') (M : FitLooseSeenMute r α c e G g v) (hj : j ∈ G) :
    Inner w.1.n (plc r α c t j).1 ∧ (plc r α c t j).2 = rowOf w.1.col X j ∧ tgt r α c t j = plc r α c t j := by
  obtain ⟨m1, m2⟩ := M.mute j hj
  have hi := D.inner t m1
  have h1 := h.1.free m2
  have h2 := (h.2.resolve_right fun h => h.1.1 hj).free m2
  unfold gap at h1
  exact ⟨hi, by linarith, Prod.ext (SevenLastInsideOld.tgt_fst D hi) (by linarith)⟩

theorem FitLooseSeenFits.near (h : FitLooseSeenFits r α c X G g v g t) : |gap w.1.col (plc r α c t) X g| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X g| ≤ 1 / 4 :=
  ⟨h.1.1, (h.2.resolve_right fun h => h.1.2 rfl).1⟩

/-- Both leaders on the rim, and a follower `k` under its row. -/
theorem fitLooseSeen_rimSunk (D : Duo r α c e b b' l l') (M : FitLooseSeenMute r α c e G g v) (h1 : Rim r α c b l t) (h2 : Rim r α c b' l' t) (fits : ∀ f, f ∈ G ∨ f = g → FitLooseSeenFits r α c X G g v f t)
    (hk : Inner w.1.n (plc r α c t k).1) (kg : k ≠ g) (low : (plc r α c t k).2 < rowOf w.1.col X k ∧ (tgt r α c t k).2 < rowOf w.1.col X k) : FitLooseSeenSunk r α c b b' X l l' k G g t := by
  have near := (fits g (.inr rfl)).near
  exact ⟨⟨G, subset_rfl, hk, low, fun j hj => (fits j (.inl hj)).rest D M hj, M.card, ⟨g, ⟨kg, D.inner t M.inn⟩, near, M.hue⟩, .inl ⟨h1.1, h1.2.1⟩, .inl ⟨h2.1, h2.2.1⟩, .inr (.inl ⟨h1.1, h1.2.1⟩)⟩, kg, near,
    ⟨fun _ => h1.2.1, h1.2.2⟩, ⟨fun _ => h2.2.1, h2.2.2⟩⟩

/-- **The rim for `l'` after one event**, if all followers have allowed heights; nothing is asked of their targets. -/
theorem fitLooseSeen_rim (O : Opn r α c e b b' l l' T) (V : SevenHaltSix.Held w.1.col e X (Fit w.1.col (plc r α c v))) (ht : t ≤ T) (P : ∀ f, Inner w.1.n (plc r α c t f).1 → Fit w.1.col (plc r α c v) f (gap w.1.col (plc r α c t) X f))
    (h1 : Rim r α c b l t) (h2 : Rim r α c b' l' t) : Rim r α c b' l' (t + 1) := by
  have D := O.duo
  obtain ⟨R1, R2, R3⟩ := h2
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    unfold Rim
    rw [e2, e3]
    refine ⟨by nlinarith, R2, fun h3 => ?_⟩
    by_contra h4
    have h5 : offs b' (tgt r α c t l').1 = 0 := le_antisymm (not_lt.1 h4) R2
    have h6 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => h4 (R3 h)) R1
    rw [h5, h6] at h3
    simp at h3
  · unfold Rim
    rw [e2]
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · have z1 : offs b (plc r α c t l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 l' hS) h1.1
      have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' l' hS) R1
      have hh : FitLooseSeenHome r α c b b' l l' t := ⟨SevenHaltSix.base_of_offs D.b0 z1, SevenHaltSix.base_of_offs D.b0' z2⟩
      have A : AtHome w.1.col e X (Fit w.1.col (plc r α c v)) (plc r α c t) := ⟨hh.team D, D.cells t, hh.all D, fun f hf => P f (inner_of (hh.team D) hf)⟩
      rw [(SevenHaltSix.good_look O V ht A hl hS).1, z2, offs_base D.b0']
      exact ⟨le_rfl, le_rfl, id⟩
    · have h3 := (D.bad_mono hl ⟨V.noHome (D.cells t) P, hS⟩).1
      exact ⟨R1, (le_min (by norm_num) R1).trans h3, fun h => (lt_min (by norm_num) h).trans_le h3⟩

/-- **A look of a follower gives it an allowed target**, with both leaders on the rim. -/
theorem fitLooseSeen_look (O : Opn r α c e b b' l l' T) (V : SevenHaltSix.Held w.1.col e X (Fit w.1.col (plc r α c v))) (ht : t ≤ T) (P : ∀ f, Inner w.1.n (plc r α c t f).1 → Fit w.1.col (plc r α c v) f (gap w.1.col (plc r α c t) X f))
    (h1 : Rim r α c b l t) (h2 : Rim r α c b' l' t) (hf : Inner w.1.n (plc r α c t f).1) (hl : r.Looks t f) : Fit w.1.col (plc r α c v) f ((tgt r α c (t + 1) f).2 - rowOf w.1.col X f) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  by_cases hz : tgt r α c (t + 1) f = plc r α c t f
  · rw [hz]; exact P f hf
  have out : ∀ {β p}, Leads (plc r α c t) β p → ¬ 0 < offs β (plc r α c t p).1 := fun hp h => hz (SevenLastInsideOld.out_still O ht hf hT hp h)
  have hh : FitLooseSeenHome r α c b b' l l' t :=
    ⟨SevenHaltSix.base_of_offs D.b0 (le_antisymm (not_lt.1 (out (D.lead t))) h1.1), SevenHaltSix.base_of_offs D.b0' (le_antisymm (not_lt.1 (out (D.lead' t))) h2.1)⟩
  exact V.look ⟨hh.team D, D.cells t, hh.all D, fun f hf => P f (inner_of (hh.team D) hf)⟩ hf.foll hT

/-- **True callers, and old targets that wait**: both leaders are on their base columns and do not aim inwards, every follower is as in `FitLooseSeenFits`, and followers have the colours of both leaders.  The start ends in time. -/
theorem fitLooseSeen_calm (O : Opn r α c e b b' l l' T) (M : FitLooseSeenMute r α c e G g v) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hP : Present r α c l l') (home : FitLooseSeenHome r α c b b' l l' t) (h1 : Rim r α c b l t) (h2 : Rim r α c b' l' t)
    (fits : ∀ f, Inner w.1.n (plc r α c t f).1 → FitLooseSeenFits r α c X G g v f t) (hE : r.EpochsBetween (haltEpochs J N (SevenStartEnds.size δ w.1) + lostEpochs J N + 2) t T) : False := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have tm := home.team D
  by_cases all : ∀ f, Inner w.1.n (plc r α c t f).1 → Fit w.1.col (plc r α c v) f ((tgt r α c t f).2 - rowOf w.1.col X f)
  · obtain ⟨-, hR⟩ := O.rels hH
    have hg := D.inner t M.inn
    have k1 := (abs_le.1 (fits g hg).1.1).2
    have k2 : gap w.1.col (plc r α c t) X g = (plc r α c t g).2 - (X - (rk (palette w.1.col) (w.1.col g) + 1 / 2)) := rfl
    have k3 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := Nat.cast_nonneg _
    have k4 := hR t (epochs_le hE)
    exact SevenLastServedAfter.over_of_fit_rim (J := J) (R := X) (K := H + 4 * (palette w.1.col).card + 5) O (by omega) hH hN (by linarith) hP tm h1 h2 (by linarith [(k4.1 g hg).2.1]) (by linarith [(k4.2 g hg).2.1])
      (fun f hf => ⟨(fits f hf).1.same M.team tm, (all f hf).same M.team tm⟩) (epochs_fewer hE (by omega))
  push Not at all
  obtain ⟨f, hf, bad⟩ := all
  have V : SevenHaltSix.Held w.1.col e X (Fit w.1.col (plc r α c v)) := by
    obtain ⟨j, hj, hc⟩ := M.hue
    exact SevenHaltSix.held_fit M.team (D.cells v) (by omega) D.even ⟨g, j, M.inn.foll, (M.mute j hj).1.foll, hc⟩
  obtain ⟨u, Ep, E₂⟩ : ∃ u, r.Epoch t u ∧ r.EpochsBetween (lostEpochs J N + 1) u T := epochs_fewer hE (show lostEpochs J N + 1 + 1 ≤ _ by omega)
  have uT := epochs_le E₂
  obtain ⟨q, q1, q2, -, q4, -⟩ := SevenLooseCut.next_look D Ep f
  have main : ∀ τ, t ≤ τ → τ ≤ q → (Rim r α c b l τ ∧ Rim r α c b' l' τ) ∧ ∀ f, Inner w.1.n (plc r α c τ f).1 → FitLooseSeenFits r α c X G g v f τ := fun τ hτ => by
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨h1, h2⟩, fits⟩
    | succ τ hτ ih =>
      intro hq
      obtain ⟨⟨a1, a2⟩, a3⟩ := ih (by omega)
      have P := fun f hf => (a3 f hf).1
      have R1 := fitLooseSeen_rim O.symm V (show τ ≤ T by omega) P a2 a1
      have R2 := fitLooseSeen_rim O V (show τ ≤ T by omega) P a1 a2
      have st := fun f (hf : Inner w.1.n (plc r α c τ f).1) => (a3 f hf).step D (fitLooseSeen_look O V (show τ ≤ T by omega) P a1 a2 hf)
      refine ⟨⟨R1, R2⟩, fun f hf => ?_⟩
      have hf' := D.inner τ hf
      refine (st f hf').resolve_right fun ⟨⟨_, fg⟩, low, no⟩ => ?_
      refine (fitLooseSeen_rimSunk D M R1 R2 (fun f hf => ?_) hf fg low).bad O M n8 hH hN hJ no (epochs_earlier (by omega) E₂)
      rcases hf with hf | rfl
      · exact (st f (D.inner τ (M.mute f hf).1)).resolve_right fun h => h.1.1 hf
      · exact (st f (D.inner τ M.inn)).resolve_right fun h => h.1.2 rfl
  have h3 := ((main q q1 le_rfl).2 f (D.inner q hf)).1
  unfold gap at h3
  rw [q4] at h3
  exact bad h3

/-- **The misreader `i`**: its target is allowed and its place too or not under its row; or it goes down to a point that is not under its row; or it is more than `1/4` above its row with its target. -/
def FitLooseSeenLate (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (v : ℕ) (i : Fin w.1.n) (t : ℕ) : Prop :=
  (Fit w.1.col (plc r α c v) i ((tgt r α c t i).2 - rowOf w.1.col X i) ∧ (Fit w.1.col (plc r α c v) i (gap w.1.col (plc r α c t) X i) ∨ 0 ≤ gap w.1.col (plc r α c t) X i)) ∨
    (0 ≤ (tgt r α c t i).2 - rowOf w.1.col X i ∧ (tgt r α c t i).2 - rowOf w.1.col X i ≤ gap w.1.col (plc r α c t) X i) ∨
    (1 / 4 < gap w.1.col (plc r α c t) X i ∧ 1 / 4 < (tgt r α c t i).2 - rowOf w.1.col X i)

theorem FitLooseSeenLate.above (h : FitLooseSeenLate r α c X v i t) (no : ¬ Fit w.1.col (plc r α c v) i (gap w.1.col (plc r α c t) X i)) : 0 < gap w.1.col (plc r α c t) X i := by
  have h0 : gap w.1.col (plc r α c t) X i ≠ 0 := fun h => no (by rw [h]; exact .zero)
  rcases h with ⟨-, h | h⟩ | ⟨h1, h2⟩ | ⟨h, -⟩
  · exact absurd h no
  · exact lt_of_le_of_ne h h0.symm
  · exact lt_of_le_of_ne (h1.trans h2) h0.symm
  · linarith

/-- With an allowed place its target is allowed. -/
theorem FitLooseSeenLate.fit (h : FitLooseSeenLate r α c X v i t) (hF : Fit w.1.col (plc r α c v) i (gap w.1.col (plc r α c t) X i)) : Fit w.1.col (plc r α c v) i ((tgt r α c t i).2 - rowOf w.1.col X i) := by
  rcases h with ⟨h, -⟩ | ⟨h1, h2⟩ | ⟨h, -⟩
  · exact h
  · rcases h1.eq_or_lt with h3 | h3
    · rw [← h3]; exact .zero
    · have h4 := h3.trans_le h2
      have := Fit.zero.mix hF (s := ((tgt r α c t i).2 - rowOf w.1.col X i) / gap w.1.col (plc r α c t) X i) (by positivity) ((div_le_one h4).2 h2)
      rwa [sub_zero, zero_add, div_mul_cancel₀ _ h4.ne'] at this
  · exact absurd (abs_le.1 hF.1).2 (not_le.2 h)

/-- One event for the misreader. -/
theorem FitLooseSeenLate.next (h : FitLooseSeenLate r α c X v i t) (S : FitLooseFalseHeld r α c b b' X l l' k F t) (O : Opn r α c e b b' l l' T) (tm₀ : Team (plc r α c v) w.1.col e) (ht : t ≤ T) (ki : k ≠ i) (hi : Inner w.1.n (plc r α c t i).1) :
    FitLooseSeenLate r α c X v i (t + 1) := by
  have D := O.duo
  unfold FitLooseSeenLate
  rcases D.one t i with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · have e3 : gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + γ * ((tgt r α c t i).2 - rowOf w.1.col X i - gap w.1.col (plc r α c t) X i) := by
      unfold gap; rw [e1]; show _ + γ * (_ - _) - _ = _; ring
    have g2 := sub_nonneg.2 g1
    rw [e2, e3]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine .inl ⟨h1, ?_⟩
      rcases h2 with h2 | h2
      · exact .inl (h2.mix h1 g0 g1)
      by_cases h3 : 0 ≤ gap w.1.col (plc r α c t) X i + γ * ((tgt r α c t i).2 - rowOf w.1.col X i - gap w.1.col (plc r α c t) X i)
      · exact .inr h3
      left
      have h3 := not_le.1 h3
      have h4 : (tgt r α c t i).2 - rowOf w.1.col X i < 0 := by
        by_contra h
        nlinarith [mul_nonneg g0 (not_lt.1 h), mul_nonneg g2 h2]
      obtain ⟨β, p, hp, hc, ht⟩ := h1.2 h4.ne
      refine ⟨abs_le.2 ⟨?_, by linarith⟩, fun _ => ⟨β, p, hp, hc, .inl ⟨h3, (ht.resolve_right fun h => absurd h.1 h4.not_gt).2⟩⟩⟩
      nlinarith [(abs_le.1 h1.1).1, mul_nonneg g2 h2]
    · exact .inr (.inl ⟨h1, by nlinarith⟩)
    · refine .inr (.inr ⟨?_, h2⟩)
      nlinarith [mul_nonneg g0 (sub_nonneg.2 h2.le), mul_nonneg g2 (sub_nonneg.2 h1.le), mul_pos_of_neg_of_neg (show (1/4 : ℝ) - gap w.1.col (plc r α c t) X i < 0 by linarith) (show (1/4 : ℝ) - ((tgt r α c t i).2 - rowOf w.1.col X i) < 0 by linarith)]
  · have eg : (tgt r α c t i).2 - rowOf w.1.col X i = gap w.1.col (plc r α c t) X i := by rw [e0]; rfl
    rw [e1]
    rw [FitLooseSeenLate, eg] at h
    rcases fitLooseSeen_glance S O ht hl ki hi with h1 | ⟨hh, a, V, ha, γ, s, g0, g1, ez, hs⟩
    · rw [h1]; exact h
    have tm := hh.team D
    obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
    have g2 := sub_nonneg.2 g1
    by_cases near : |gap w.1.col (plc r α c t) X i| ≤ 1 / 4
    · obtain rfl := ha near
      have ez : (tgt r α c (t + 1) i).2 - rowOf w.1.col X i = gap w.1.col (plc r α c t) X i + γ * (s - gap w.1.col (plc r α c t) X i) := by unfold gap; rw [ez]; unfold rowOf; ring
      rw [ez]
      have fs : (s = -(1 / 4) ∨ s = 1 / 4 → ∃ β p, Leads (plc r α c v) β p ∧ Caller w.1.col (plc r α c v) β p i ∧ Towards (plc r α c v) β i s) := by
        have cl : ∀ {β p}, w.1.col p = w.1.col i → SevenLastDown.Closest (plc r α c t) w.1.col (w.1.col i) i β → Caller w.1.col (plc r α c t) β p i := fun cp hC => ⟨hi.foll, cp.symm, fun f hf hc => by
          by_cases fi : f = i
          · rw [fi]
          · exact hC f fi hf (hc.trans cp)⟩
        intro _
        rcases hs with ⟨rfl, β, p, hp, cp, own, hC⟩ | ⟨rfl, β, p, hp, cp, own, hC⟩ | rfl
        · exact ⟨β, p, (tm.same_lead tm₀).2 hp, tm.same_caller tm₀ (cl cp hC), SevenHaltSix.towards_same tm tm₀ hi.foll (.inl ⟨by norm_num, own⟩)⟩
        · exact ⟨β, p, (tm.same_lead tm₀).2 hp, tm.same_caller tm₀ (cl cp hC), SevenHaltSix.towards_same tm tm₀ hi.foll (.inr ⟨by norm_num, own⟩)⟩
        · norm_num at *
      have Fs : Fit w.1.col (plc r α c v) i s := by
        rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | h
        · exact ⟨by rw [h]; norm_num, fun _ => fs (.inl h)⟩
        · exact ⟨by rw [h]; norm_num, fun _ => fs (.inr h)⟩
        · rw [h]; exact .zero
      by_cases Fg : Fit w.1.col (plc r α c v) i (gap w.1.col (plc r α c t) X i)
      · exact .inl ⟨Fg.mix Fs g0 g1, .inl Fg⟩
      have pos : 0 < gap w.1.col (plc r α c t) X i := FitLooseSeenLate.above (by rw [FitLooseSeenLate, eg]; exact h) Fg
      by_cases h3 : gap w.1.col (plc r α c t) X i + γ * (s - gap w.1.col (plc r α c t) X i) < 0
      · have h4 : s < 0 := by
          by_contra h
          nlinarith [mul_nonneg g0 (not_lt.1 h), mul_nonneg g2 pos.le]
        obtain ⟨β, p, hp, hc, ht⟩ := Fs.2 h4.ne
        refine .inl ⟨⟨abs_le.2 ⟨?_, by linarith⟩, fun _ => ⟨β, p, hp, hc, .inl ⟨h3, (ht.resolve_right fun h => absurd h.1 h4.not_gt).2⟩⟩⟩, .inr pos.le⟩
        nlinarith [(abs_le.1 Fs.1).1, mul_nonneg g2 pos.le]
      have h3 := not_lt.1 h3
      by_cases h4 : s ≤ 0
      · exact .inr (.inl ⟨h3, by nlinarith⟩)
      · have h4 := not_le.1 h4
        obtain ⟨β, p, hp, hc, ht⟩ := Fs.2 h4.ne'
        have own := (ht.resolve_left fun h => absurd h.1 h4.not_gt).2
        exact absurd ⟨near, fun _ => ⟨β, p, hp, hc, .inr ⟨pos, own⟩⟩⟩ Fg
    · have far : 1 / 4 < gap w.1.col (plc r α c t) X i := by
        by_contra h5
        refine near ?_
        rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact h.1
        · exact abs_le.2 ⟨by linarith, not_lt.1 h5⟩
        · exact absurd h h5
      refine .inr (.inr ⟨far, ?_⟩)
      have s1 : -(1 / 4) ≤ s := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | h <;> rw [h] <;> norm_num
      have hr : rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col i) := by
        unfold gap rowOf row at far
        unfold row at o1 o2
        by_contra h
        have h : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast not_lt.1 h
        have h6 : rk (palette w.1.col) a = rk (palette w.1.col) (w.1.col i) := fitLooseFalse_rank (by linarith) (by linarith)
        refine near (abs_le.2 ?_)
        unfold gap rowOf row
        rw [← h6]
        exact ⟨by linarith, by linarith⟩
      have hr : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast hr
      rw [ez]
      unfold gap at far
      unfold rowOf row at far ⊢
      nlinarith [mul_nonneg g0 (show (0 : ℝ) ≤ s + 1 / 4 by linarith), mul_nonneg g0 (show (0 : ℝ) ≤ (rk (palette w.1.col) (w.1.col i) : ℝ) - rk (palette w.1.col) a - 1 by linarith), mul_nonneg g2 (sub_nonneg.2 far.le),
        mul_nonneg g0 (show (0 : ℝ) ≤ 1 by norm_num), g0.eq_or_lt]

/-- **The state after the first move of an old target `k`**: `k` is under its row, all followers but the misreader `i` are as in `FitLooseSeenFits`, and `i` is as in `FitLooseSeenLate`. -/
structure FitLooseSeenWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' k i : Fin w.1.n) (G : Finset (Fin w.1.n)) (g : Fin w.1.n) (v t : ℕ) : Prop where
  sunk : FitLooseSeenSunk r α c b b' X l l' k G g t
  fits : ∀ f, f ≠ i → Inner w.1.n (plc r α c t f).1 → FitLooseSeenFits r α c X G g v f t
  late : FitLooseSeenLate r α c X v i t

/-- **It ends in time.** -/
theorem FitLooseSeenWait.ends (S : FitLooseSeenWait r α c b b' X l l' k i G g v t) (O : Opn r α c e b b' l l' T) (M : FitLooseSeenMute r α c e G g v) (ki : k ≠ i) (mem : Inner w.1.n (plc r α c v i).1 ∧ Own b' (plc r α c v i).1) (n8 : 8 ≤ w.1.n)
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (lostEpochs J N + (haltEpochs J N (SevenStartEnds.size δ w.1) + lostEpochs J N + 2)) t T) : False := by
  have D := O.duo
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have TT := epochs_le E₂
  -- with both leaders at home and `i` at an allowed height the end is near
  have exit : ∀ τ, τ ≤ T₁ → FitLooseSeenWait r α c b b' X l l' k i G g v τ → FitLooseSeenHome r α c b b' l l' τ → ¬ Fit w.1.col (plc r α c v) i (gap w.1.col (plc r α c τ) X i) := fun τ hτ S home fi => by
    obtain ⟨F, -, S'⟩ := S.sunk.held
    have z1 : offs b (plc r α c τ l).1 = 0 := by rw [home.1, offs_base D.b0]
    have z2 : offs b' (plc r α c τ l').1 = 0 := by rw [home.2, offs_base D.b0']
    have hP : Present r α c l l' := by
      by_contra hP
      obtain ⟨β, p, hp, hc, -⟩ := (S.fits k ki S'.inn).1.2 (sub_neg.2 S'.low.1).ne
      exact SevenHaltSix.absent_both D M.team hP β p hp k hc.1 hc.2.1
    refine fitLooseSeen_calm (X := X) O M n8 hH hN hJ hP home ⟨z1.ge, S.sunk.out.1 z1.ge, fun h => absurd z1 h.ne'⟩ ⟨z2.ge, S.sunk.out'.1 z2.ge, fun h => absurd z2 h.ne'⟩ (fun f hf => ?_) (epochs_earlier hτ E₂)
    by_cases h : f = i
    · subst h; exact ⟨fi, .inl (S.late.fit fi)⟩
    · exact S.fits f h hf
  have all : ∀ τ, t ≤ τ → τ ≤ T₁ → FitLooseSeenWait r α c b b' X l l' k i G g v τ := fun τ hτ => by
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih =>
      intro h
      have S := ih (by omega)
      have ht : τ ≤ T := by omega
      have E₃ : r.EpochsBetween (lostEpochs J N + 1) (τ + 1) T := epochs_earlier h (epochs_fewer E₂ (by omega))
      obtain ⟨F, GF, S'⟩ := id S.sunk.held
      have hk := S'.inn
      have down : r.Looks τ k → (tgt r α c (τ + 1) k).2 < rowOf w.1.col X k := fun hl => by
        refine (fitLooseSeen_dive S' O n8 ht hl (by linarith) le_rfl S'.low.1).resolve_right fun ⟨home, V⟩ => exit τ (by omega) S home ?_
        exact (fitLooseSeen_fit V ki.symm (D.inner τ mem.1).foll).same (home.team D) M.team
      have N := S.sunk.next O M ht down
      have worse : ∀ f, Inner w.1.n (plc r α c (τ + 1) f).1 → f ≠ g → (plc r α c (τ + 1) f).2 < rowOf w.1.col X f ∧ (tgt r α c (τ + 1) f).2 < rowOf w.1.col X f → Fit w.1.col (plc r α c v) f ((tgt r α c (τ + 1) f).2 - rowOf w.1.col X f) := fun f hf fg low => by
        by_contra bad
        obtain ⟨F, GF, N'⟩ := N.held
        have h1 : FitLooseSeenSunk r α c b b' X l l' f G g (τ + 1) :=
          ⟨⟨F, GF, hf, low, N'.rest, N'.card, by obtain ⟨j, hj, h⟩ := M.hue; exact ⟨g, ⟨fg, D.inner _ M.inn⟩, N.near, j, GF hj, h⟩, N'.lead, N'.lead', N'.more⟩, fg, N.near, N.out, N.out'⟩
        exact h1.bad O M n8 hH hN hJ bad E₃
      refine ⟨N, fun f fi hf => ?_, S.late.next S' O M.team ht ki (D.inner τ mem.1)⟩
      have hf' := D.inner τ hf
      have St := S.fits f fi hf'
      by_cases fk : f = k
      · subst fk
        have low : (plc r α c (τ + 1) f).2 < rowOf w.1.col X f ∧ (tgt r α c (τ + 1) f).2 < rowOf w.1.col X f := by
          obtain ⟨_, -, N'⟩ := N.held; exact N'.low
        have h1 := worse f hf N.kg low
        exact (St.step D fun _ => h1).resolve_right fun h => h.2.2 h1
      · exact (St.step D fun hl => fitLooseSeen_foll S' O M GF ht hl (Ne.symm fk) hf' St.1).resolve_right fun h => h.2.2 (worse f hf h.1.2 h.2.1)
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) M.card)
  have O₁ : Opn r α c e b b' l l' T₁ := ⟨D, O.frame, fun τ hτ => O.opn τ (by omega)⟩
  refine SevenLastHomeAlone.blind_over (g := u) (v := t) (y := rowOf w.1.col X u) O₁ hH hN hJ (D.inner 0 (M.mute u hu).1) (fun τ h1 h2 => ?_) (fun τ h1 h2 _ hS => ?_) (fun τ h1 h2 => ?_)
    (epochs_fewer E₁ (by unfold lostEpochs SevenLastAloneAfter.darkEpochs; omega))
  · obtain ⟨F, -, S'⟩ := (all τ h1 h2).sunk.held
    exact S'.no_home
  · have S := all τ h1 h2
    obtain ⟨F, -, S'⟩ := S.sunk.held
    obtain ⟨tm, hh, -⟩ := S'.sight D hS
    refine exit τ h2 S ⟨hh b l (D.lead τ), hh b' l' (D.lead' τ)⟩ (by_contra fun h => h ?_)
    exact (fitLooseSeen_sight S' D hS (D.inner τ mem.1) (by rw [D.column τ mem.1]; exact mem.2) (S.late.above h)).same tm M.team
  · obtain ⟨F, GF, S'⟩ := (all τ h1 h2).sunk.held
    obtain ⟨-, h3, h4⟩ := S'.rest u (GF hu)
    exact ⟨h3, by rw [h4]; exact h3⟩

end wait

/-! ## 4. After the call -/

section run

open Service (InOrder)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenLastHomeWide (Mem)
open SevenLastHomeInStray (le_next)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInFit (FitTop FitExit fit_event fit_turn fit_inn)
open SevenLastHomeInFitLooseRest (FitLooseRestSet fitLooseRest_ray)
open SevenHaltSix (Fit haltEpochs)
open SevenLastHomeInFitLooseFalse
open SevenLastHomeInFitLooseLate (fitLooseLateGhost FitLooseLateHold fitLooseLate_split)
open SevenLastHomeInPerchThree (Held)
open SevenLastHomeInFitLooseCall (fitLooseCallGhost fitLooseCall_in fitLooseCall_out fitLooseCall_wait fitLooseCall_part fitLooseCall_keep fitLooseCall_flat fitLooseCall_lead fitLooseCall_rest fitLooseCall_count fitLooseCall_ray FitLooseCallFew)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i k : Fin w.1.n} {t v T N J : ℕ} {A : Prop} {W : Fin w.1.n → Prop} {K : Finset (Fin w.1.n)}

/-- The epochs that a call with few old targets needs. -/
def fitLooseSeenEpochs (J N S : ℕ) : ℕ := lostEpochs J N + (haltEpochs J N S + lostEpochs J N + 2) + 1

/-- **All callers lie in `K` and one more robot**, if one of them is in `K`. -/
theorem fitLooseSeen_callers {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β : ℝ} {l l' k p : Fin n} {K : Finset (Fin n)} (tm : Team x col e) (ho : ¬ Odd n)
    (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (hk : k ∈ K) (hp : Leads x β p) (hc : Caller col x β p k) : ∃ Z : Finset (Fin n), (K ⊆ Z ∧ Z.card ≤ K.card + 1) ∧ ∀ f β p, Leads x β p → Caller col x β p f → f ∈ Z := by
  have one : ∀ {f g β p q}, Leads x β p → Leads x β q → Caller col x β p f → Caller col x β q g → f = g := fun hp hq h1 h2 => by
    obtain rfl := tm.lead_one hp hq
    exact tm.caller_one ho hp.1 h1 h2
  by_cases h : ∃ u β' q, β' ≠ β ∧ Leads x β' q ∧ Caller col x β' q u
  · obtain ⟨u, β', q, ne, hq, hu⟩ := h
    refine ⟨insert u K, ⟨Finset.subset_insert _ _, Finset.card_insert_le _ _⟩, fun f β₁ p₁ h1 h2 => ?_⟩
    by_cases h3 : β₁ = β
    · subst h3
      rw [one h1 hp h2 hc]; exact Finset.mem_insert_of_mem hk
    · have : β₁ = β' := by
        rcases third _ _ hp with ⟨a1, -⟩ | ⟨a1, -⟩ <;> rcases third _ _ hq with ⟨a2, -⟩ | ⟨a2, -⟩ <;> rcases third _ _ h1 with ⟨a3, -⟩ | ⟨a3, -⟩ <;> first
          | exact a3.trans a2.symm
          | exact absurd (a2.trans a1.symm) ne
          | exact absurd (a3.trans a1.symm) h3
      subst this
      rw [one h1 hq h2 hu]; exact Finset.mem_insert_self _ _
  · push Not at h
    refine ⟨K, ⟨subset_rfl, by omega⟩, fun f β₁ p₁ h1 h2 => ?_⟩
    by_cases h3 : β₁ = β
    · subst h3
      rw [one h1 hp h2 hc]; exact hk
    · exact absurd h2 (h f β₁ p₁ h3 h1)

/-- **A state in order**: the leader `l` that is not strictly inside does not aim inwards, if the followers of its half are on their rows in a service. -/
theorem fitLooseSeen_order (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) {y : Fin w.1.n → ℝ × ℝ} (h : Serve w.1.col (plc r α c t) y X ∨ Finish w.1.col (plc r α c t) y X)
    (rows : (∀ f, Inner w.1.n (plc r α c t f).1 → Own b (plc r α c t f).1 → (plc r α c t f).2 = rowOf w.1.col X f) ∨ Finish w.1.col (plc r α c t) y X) :
    (0 ≤ offs b (plc r α c t l).1 → 0 ≤ offs b (y l).1) ∧ (0 < offs b (plc r α c t l).1 → 0 < offs b (y l).1) := by
  have base : ∀ {u : ℝ}, u = b → offs b u = 0 := fun h => by rw [h, offs_base D.b0]
  have flat : (plc r α c t l).1 = b → (y l).1 = b → (0 ≤ offs b (plc r α c t l).1 → 0 ≤ offs b (y l).1) ∧ (0 < offs b (plc r α c t l).1 → 0 < offs b (y l).1) := fun h1 h2 => by
    rw [base h1, base h2]; exact ⟨id, id⟩
  have ray : ∀ f, Foll w.1.n (plc r α c t f).1 → Own b (plc r α c t f).1 → ∀ s s' : ℝ, 0 ≤ s' → s' ≤ s → plc r α c t l = onWay b X (signalFor w.1.col (plc r α c t) b X f) s → y l = onWay b X (signalFor w.1.col (plc r α c t) b X f) s' →
      (0 ≤ offs b (plc r α c t l).1 → 0 ≤ offs b (y l).1) ∧ (0 < offs b (plc r α c t l).1 → 0 < offs b (y l).1) := fun f hf own s s' s0 ss e1 e2 => by
    obtain ⟨h1, h2, -⟩ := fitLooseRest_ray D X ⟨inner_of tm hf, own⟩ s
    obtain ⟨h3, -, -⟩ := fitLooseRest_ray D X ⟨inner_of tm hf, own⟩ s'
    rw [e1, e2, h1, h3]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  rcases (show (Serve w.1.col (plc r α c t) y X ∧ ∀ f, Inner w.1.n (plc r α c t f).1 → Own b (plc r α c t f).1 → (plc r α c t f).2 = rowOf w.1.col X f) ∨ Finish w.1.col (plc r α c t) y X from
      rows.elim (fun rows => h.imp (fun h => ⟨h, rows⟩) id) .inr) with ⟨hS, rows⟩ | F
  · obtain ⟨f, hf, own, s, s', s0, s1, s0', s1', e1, e2, e3, -⟩ := hS.lead b l (D.lead t)
    exact ray f hf own s s' s0' (not_lt.1 fun h => e3 h (rows f (inner_of tm hf) own)) e1 e2
  · rcases F.lead b l (D.lead t) with ⟨-, h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', -⟩ | ⟨-, ⟨f, hf, own, s, s', s0', ss, s1, e1, e2⟩ | ⟨-, h1, h2, -⟩⟩
    · exact flat (by rw [h]) (by rw [h', h])
    · exact flat (by rw [h]) (by rw [h', h])
    · exact flat h h'
    · exact ray f hf own s s' s0' ss e1 e2
    · exact flat h1 h2

/-- **What follows the right call with at most `n - 7` old targets**, `l` at rest or aiming outwards, if two followers beside `i` without an old target have different colours: **the start is over in time**, whatever is seen. -/
theorem fitLooseSeen_call (S : FitLooseRestSet r α c b b' X A l l' i v) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hue : ∃ f f', Inner w.1.n (plc r α c v f).1 ∧ Inner w.1.n (plc r α c v f').1 ∧ w.1.col f ≠ w.1.col f')
    (at_ : plc r α c v l' = tgt r α c v l') (hi : tgt r α c v i = plc r α c v i) (few : FitLooseCallFew r α c b l i K v)
    (two : ∃ f f', (i ≠ f ∧ f ∉ K ∧ Inner w.1.n (plc r α c v f).1) ∧ (i ≠ f' ∧ f' ∉ K ∧ Inner w.1.n (plc r α c v f').1) ∧ w.1.col f ≠ w.1.col f')
    (hE : r.EpochsBetween (fitLooseSeenEpochs J N (SevenStartEnds.size δ w.1)) v T) : False := by
  have D := O.duo
  have tm := S.team D
  have tm₀ := tm
  obtain ⟨⟨⟨k₀, hk₀⟩, card⟩, olds, new, hl⟩ := few
  have il' : i ≠ l' := fun h => S.mem.1 b' (D.lead' v).1 (by rw [h]; exact (D.lead' v).2)
  have nl : ∀ {k}, k ∈ K → k ≠ l := fun h h' => (olds _ h).2.1 b (D.lead v).1 (by rw [h']; exact (D.lead v).2)
  have nl' : ∀ {k}, k ∈ K → k ≠ l' := fun h h' => (olds _ h).2.1 b' (D.lead' v).1 (by rw [h']; exact (D.lead' v).2)
  have ll : l' ≠ l := fun h => D.ne (tm.lead_base (D.lead v) (by have h1 := D.lead' v; rwa [h] at h1))
  obtain ⟨u, Ep, hE⟩ := hE
  have uT := epochs_le hE
  have E2 : r.EpochsBetween (N + 2) u T := epochs_fewer hE (by unfold lostEpochs; omega)
  obtain ⟨W, hW⟩ : ∃ W : Fin w.1.n → Prop, W = fun j => j ∈ K ∨ (j = l ∧ 0 < offs b (tgt r α c v l).1) := ⟨_, rfl⟩
  have wk : ∀ {k}, k ∈ K → W k := fun h => by rw [hW]; exact .inl h
  have wl' : ¬ W l' := by rw [hW]; rintro (h | ⟨h, -⟩); exacts [nl' h rfl, ll h]
  have wl : W l → 0 < offs b (tgt r α c v l).1 := fun h => by rw [hW] at h; exact (h.resolve_left fun h => nl h rfl).2
  have onlyW : ∀ j, W j → j ∈ K ∨ j = l := fun j h => by rw [hW] at h; exact h.imp id And.left
  have top : W l → plc r α c v l = (b, X) ∧ (tgt r α c v l).2 = X := fun h => by
    have out := wl h
    rcases S.top with ⟨g, hg, s, s', -, ⟨s0, -⟩, -, h, -⟩ | ⟨h, -, h'⟩
    · obtain ⟨h4, h5, -⟩ := fitLooseRest_ray D X hg s'
      rw [h, h4] at out
      exact absurd out (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos s0 h5.le))
    · exact ⟨h, h'⟩
  have rest : ∀ j, i ≠ j → j ∉ K → Inner w.1.n (plc r α c v j).1 → tgt r α c v j = plc r α c v j := fun j ij kj hj =>
    Prod.ext (SevenLastInsideOld.tgt_fst D hj) (le_antisymm (by rw [(S.rows j ij hj).1]; exact (S.rows j ij hj).2) (not_lt.1 (new j ij kj hj)))
  obtain ⟨E, hEd⟩ : ∃ E : Fin w.1.n → Prop, E = fun j => (i ≠ j ∧ j ∉ K) ∧ Inner w.1.n (plc r α c v j).1 := ⟨_, rfl⟩
  have ord := S.order D hue at_
  have g₀ : fitLooseCallGhost r α c W v = plc r α c v := funext fun j => by
    by_cases wj : W j
    · exact fitLooseCall_in wj
    rw [fitLooseCall_out wj]
    by_cases ji : j = i
    · rw [ji, hi]
    rcases tm.foll_or (j := j) with h | ⟨β, h⟩
    · exact rest j (Ne.symm ji) (fun h => wj (wk h)) (inner_of tm h)
    · rcases D.third h with ⟨-, h⟩ | ⟨-, h⟩
      · subst h
        exact hl.resolve_right fun h => wj (by rw [hW]; exact .inr ⟨rfl, h⟩)
      · rw [h, at_]
  have start : FitLooseLateHold r α c b b' X l l' i E v := by
    have g : fitLooseLateGhost r α c l' i v = plc r α c v := by
      unfold fitLooseLateGhost
      rw [hi, ← at_, Function.update_eq_self, Function.update_eq_self]
    have off : (plc r α c v l').1 ≠ b' := fun h => by
      have h1 := (fitLooseRest_ray D.symm X S.mem 1).2.1
      rw [← S.aim, ← at_, h, offs_base D.b0'] at h1
      exact lt_irrefl _ h1
    refine ⟨S.mem, S.ceil.1, S.inn' D, ?_, S.rows, fun j hj => ?_, S.top.imp (fun ⟨g, hg, s, s', h1, h2, h3, h4, _⟩ => ⟨g, hg, s, s', h1, h2, h3, h4⟩) id⟩
    · rw [g]
      refine (fitLooseLate_split (i := i) tm ?_ (D.lead' v) (fun β p hp => ?_) (fun j ij hj => (S.rows j ij (inner_of tm hj)).1) (.inr off) ord).resolve_right fun h => off (h.1 b' l' (D.lead' v))
      · obtain ⟨f, f', hf, hf', hc⟩ := hue
        exact ⟨f, f', hf.foll, hf'.foll, hc⟩
      · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact S.ray D
        · obtain ⟨s, s0, s1, h⟩ := S.way
          exact ⟨i, S.mem.1.foll, S.mem.2, s, s0, s1, h⟩
    · rw [hEd] at hj
      exact ⟨⟨hj.1.1, hj.2⟩, rest j hj.1.1 hj.1.2 hj.2⟩
  obtain ⟨q, q1, q2, -, q4, -⟩ := SevenLooseCut.next_look D Ep k₀
  -- the state until a follower of `K` moves
  have main : ∀ τ, v ≤ τ → τ ≤ q → ((∀ k ∈ K, tgt r α c τ k = tgt r α c v k ∧ (plc r α c τ k).2 = rowOf w.1.col X k) ∧ (W l → plc r α c τ l = (b, X) ∧ tgt r α c τ l = tgt r α c v l)) ∧
      (Team (plc r α c τ) w.1.col e ∧ InOrder w.1.col (plc r α c τ) (fitLooseCallGhost r α c W τ) X) ∧
      (FitLooseLateHold r α c b b' X l l' i E τ ∨ Finish w.1.col (plc r α c τ) (fitLooseCallGhost r α c W τ) X) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨fun k hk => ⟨rfl, (S.rows k (olds k hk).1 (olds k hk).2.1).1⟩, fun h => ⟨(top h).1, rfl⟩⟩, ⟨tm, by rw [g₀]; exact ord⟩, .inl start⟩
    | succ τ hτ ih =>
      intro hq
      obtain ⟨⟨ks, l1⟩, ⟨tm, ho⟩, ph⟩ := ih (by omega)
      have inn := fun {k} (h : k ∈ K) => D.inner τ (olds k h).2.1
      have k3 : ∀ {k}, k ∈ K → (tgt r α c τ k).2 < rowOf w.1.col X k := fun {k} h => by
        obtain ⟨h1, h2, h3⟩ := olds k h
        rw [(ks k h).1, ← (S.rows k h1 h2).1]; exact h3
      have k5 : ∀ {k}, k ∈ K → tgt r α c (τ + 1) k = tgt r α c τ k := fun {k} hk => by
        rcases D.one τ k with ⟨-, -, -, -, h⟩ | ⟨-, h, -, -⟩
        · exact h
        · have h3 := k3 hk
          rw [h, (ks k hk).2] at h3
          exact absurd h3 (lt_irrefl _)
      have inn' : offs b' (plc r α c τ l').1 ≤ 0 := fit_inn tm D.even ho (D.lead' τ)
      obtain ⟨j, hj⟩ := fit_event D τ
      by_cases mk : ∀ k ∈ K, plc r α c (τ + 1) k = plc r α c τ k
      swap
      · exfalso
        push Not at mk
        obtain ⟨k, kK, mk⟩ := mk
        have hk := inn kK
        have k2 := (ks k kK).2
        have k3 := k3 kK
        have k5 := k5 kK
        obtain rfl : k = j := by_contra fun h => mk (hj k h).1
        have low : (plc r α c (τ + 1) k).2 < rowOf w.1.col X k ∧ (tgt r α c (τ + 1) k).2 < rowOf w.1.col X k :=
          ⟨lt_of_le_of_ne (le_next D k2.le k3.le) fun h => mk (Prod.ext (D.column (τ + 1) hk) (h.trans k2.symm)), by rw [k5]; exact k3⟩
        have hE' : r.EpochsBetween (lostEpochs J N + (haltEpochs J N (SevenStartEnds.size δ w.1) + lostEpochs J N + 2)) (τ + 1) T := epochs_earlier (by omega) hE
        have el := hj l (nl kK).symm
        have el' := hj l' (nl' kK).symm
        have free : ∀ f, i ≠ f → f ∉ K → Inner w.1.n (plc r α c v f).1 → |gap w.1.col (plc r α c τ) X f| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c τ) X f| ≤ 1 / 4 := fun f fi fK hf => by
          have hf' := D.inner τ hf
          rcases ph with Q | F
          · have h1 : gap w.1.col (plc r α c τ) X f = 0 := by unfold gap; rw [(Q.rows f fi hf').1, sub_self]
            have h2 : gap w.1.col (tgt r α c τ) X f = 0 := by unfold gap; rw [(Q.rest f (by rw [hEd]; exact ⟨⟨fi, fK⟩, hf⟩)).2, (Q.rows f fi hf').1, sub_self]
            rw [h1, h2, abs_zero]; norm_num
          · have wf : ¬ W f := fun h => by
              rcases onlyW f h with h | h
              · exact fK h
              · subst h; exact hf' b (D.lead τ).1 (D.lead τ).2
            obtain ⟨-, h1, h2⟩ := F.foll f hf'.foll
            unfold gap at h2
            rw [fitLooseCall_out wf] at h2
            exact ⟨h1, h2⟩
        obtain ⟨B, B3, all, L1, L2, more⟩ : ∃ B : Finset (Fin w.1.n), 3 ≤ B.card ∧ (∀ f ∈ B, f ∉ K ∧ Inner w.1.n (plc r α c τ f).1 ∧ (plc r α c τ f).2 = rowOf w.1.col X f ∧ tgt r α c τ f = plc r α c τ f) ∧
            FitLooseFalseLead r α c b X l τ ∧ FitLooseFalseLead r α c b' X l' τ ∧ (4 ≤ B.card ∨ Held r α c b l τ ∨ Held r α c b' l' τ) := by
          rcases ph with Q | F
          · obtain ⟨B, B5, all⟩ := fitLooseCall_count tm (fun β p hp => (D.third hp).imp And.right And.right) (insert i K)
            have h1 := Finset.card_insert_le i K
            refine ⟨B, by omega, fun f hf => ?_, ?_, .inr (Q.up D).high, .inl (by omega)⟩
            · obtain ⟨h2, h3⟩ := all f hf
              simp only [Finset.mem_insert, not_or] at h2
              have h3 := inner_of tm h3
              exact ⟨h2.2, h3, (Q.rows f (Ne.symm h2.1) h3).1, (Q.rest f (by rw [hEd]; exact ⟨⟨Ne.symm h2.1, h2.2⟩, D.inner v h3⟩)).2⟩
            · rcases Q.top with ⟨g, hg, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, h3, h4⟩ | ⟨h3, h4, -⟩
              · exact .inr ⟨by rw [h3]; exact (fitLooseCall_ray tm D.even (D.lead τ).1 hg.1.foll hg.2 s0 s1).2, by rw [h4]; exact (fitLooseCall_ray tm D.even (D.lead τ).1 hg.1.foll hg.2 s0' s1').2⟩
              · exact .inl ⟨by rw [h3, offs_base D.b0], h4.le⟩
          · have facts : ∀ β p, β ≠ 0 → Leads (plc r α c τ) β p → FitLooseFalseLead r α c β X p τ ∧ (Held r α c β p τ ∨ ∀ f, Foll w.1.n (plc r α c τ f).1 → (plc r α c τ f).2 = rowOf w.1.col X f ∧ fitLooseCallGhost r α c W τ f = plc r α c τ f) := fun β p b0 hp => by
              by_cases wp : W p
              · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · obtain ⟨h1, h2⟩ := l1 wp
                  have h : Held r α c β p τ := ⟨by rw [h1, offs_base b0], by rw [h2]; exact (wl wp).le⟩
                  exact ⟨.inl h, .inl h⟩
                · exact absurd wp wl'
              · have h := fitLooseCall_lead tm D.even F hp
                rw [fitLooseCall_out wp] at h
                rcases h with ⟨h1, h2⟩ | ⟨⟨-, h1⟩, h2⟩
                · have h : Held r α c β p τ := ⟨by rw [h1, offs_base b0], by rw [h2, offs_base b0]⟩
                  exact ⟨.inl h, .inl h⟩
                · exact ⟨.inr h1, .inr h2⟩
            obtain ⟨B, ⟨B3, B4⟩, all⟩ := fitLooseCall_rest tm D.even F (fun β p hp => D.third hp) K
            obtain ⟨L1, h1⟩ := facts b l D.b0 (D.lead τ)
            refine ⟨B, by omega, fun f hf => ?_, L1, (facts b' l' D.b0' (D.lead' τ)).1, ?_⟩
            · obtain ⟨h1, h2, h3, h4⟩ := all f hf
              have wf : ¬ W f := fun h => by
                rcases onlyW f h with h | h
                · exact h1 h
                · subst h; exact tm.not_foll (D.lead τ) h2
              rw [fitLooseCall_out wf] at h4
              exact ⟨h1, inner_of tm h2, h3, h4⟩
            · rcases h1 with h1 | h1
              · exact .inr (.inl h1)
              · have := B4 h1
                exact .inl (by omega)
        have other : ∀ u, ∃ g, (i ≠ g ∧ g ∉ K ∧ Inner w.1.n (plc r α c v g).1) ∧ w.1.col g ≠ w.1.col u := fun u => by
          obtain ⟨f, f', hf, hf', hc⟩ := two
          by_cases h : w.1.col f = w.1.col u
          · exact ⟨f', hf', fun h' => hc (h.trans h'.symm)⟩
          · exact ⟨f, hf, h⟩
        have mk : ∀ F : Finset (Fin w.1.n), B ⊆ F → (∀ f ∈ F, f ∉ K ∧ Inner w.1.n (plc r α c τ f).1 ∧ (plc r α c τ f).2 = rowOf w.1.col X f ∧ tgt r α c τ f = plc r α c τ f) → ∀ u ∈ F, ∀ g, (i ≠ g ∧ g ∉ K ∧ Inner w.1.n (plc r α c v g).1) → w.1.col g ≠ w.1.col u →
            FitLooseFalseHeld r α c b b' X l l' k F (τ + 1) := fun F BF all u hu g ⟨gi, gK, hg⟩ gu => by
          have gk : g ≠ k := fun h => gK (h ▸ kK)
          obtain ⟨g1, g2⟩ := free g gi gK hg
          refine ⟨D.inner _ hk, low, fun f hf => ?_, B3.trans (Finset.card_le_card BF), ⟨g, ⟨gk.symm, D.inner _ hg⟩, ?_, u, hu, gu⟩, ?_, ?_, ?_⟩
          · obtain ⟨h1, h2, h3, h4⟩ := all f hf
            have fk : f ≠ k := fun h => h1 (h ▸ kK)
            rw [(hj f fk).1, (hj f fk).2]
            exact ⟨h2, h3, h4⟩
          · unfold gap at g1 g2 ⊢
            rw [(hj g gk).1, (hj g gk).2]
            exact ⟨g1, g2⟩
          · unfold FitLooseFalseLead Held at L1 ⊢
            rw [el.1, el.2]; exact L1
          · unfold FitLooseFalseLead Held at L2 ⊢
            rw [el'.1, el'.2]; exact L2
          · have more := more.imp (fun h => h.trans (Finset.card_le_card BF)) id
            unfold Held at more ⊢
            rw [el.1, el.2, el'.1, el'.2]; exact more
        by_cases due : FitLooseSeenDue r α c k v
        swap
        · obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) B3)
          obtain ⟨g, hg, gu⟩ := other u
          exact (mk B subset_rfl all u hu g hg gu).ends O n8 hH hN hJ (fun σ _ _ h => due (fitLooseSeen_due h.1 D tm₀ (D.inner σ hk))) (epochs_fewer hE' (by omega))
        obtain ⟨β, p, hp, hc, -⟩ := due
        obtain ⟨Z, ⟨KZ, Z1⟩, callers⟩ := fitLooseSeen_callers tm₀ D.even (fun β p hp => D.third hp) kK hp hc
        obtain ⟨G, G3, Gall⟩ := fitLooseCall_count tm₀ (fun β p hp => (D.third hp).imp And.right And.right) (insert i Z)
        have Z2 := Finset.card_insert_le i Z
        have G3 : 3 ≤ G.card := by omega
        have Gall : ∀ j ∈ G, (i ≠ j ∧ j ∉ K) ∧ Inner w.1.n (plc r α c v j).1 ∧ ∀ β p, Leads (plc r α c v) β p → ¬ Caller w.1.col (plc r α c v) β p j := fun j hj => by
          obtain ⟨h1, h2⟩ := Gall j hj
          simp only [Finset.mem_insert, not_or] at h1
          exact ⟨⟨Ne.symm h1.1, fun h => h1.2 (KZ h)⟩, inner_of tm₀ h2, fun β p hp hc => h1.2 (callers j β p hp hc)⟩
        obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) G3)
        obtain ⟨g, hg, gu⟩ := other u
        have M : FitLooseSeenMute r α c e G g v := ⟨tm₀, fun j hj => (Gall j hj).2, G3, hg.2.2, u, hu, gu⟩
        have out : ∀ {f}, f ∉ K → Inner w.1.n (plc r α c τ f).1 → ¬ W f := fun fK hf h => by
          rcases onlyW _ h with h | h
          · exact fK h
          · subst h; exact hf b (D.lead τ).1 (D.lead τ).2
        have ord : Serve w.1.col (plc r α c τ) (fitLooseCallGhost r α c W τ) X ∨ Finish w.1.col (plc r α c τ) (fitLooseCallGhost r α c W τ) X := ho.1.imp And.left id
        have fin : ∀ f, f ∉ K → Inner w.1.n (plc r α c τ f).1 → Finish w.1.col (plc r α c τ) (fitLooseCallGhost r α c W τ) X → Fit w.1.col (plc r α c v) f (gap w.1.col (plc r α c τ) X f) ∧ Fit w.1.col (plc r α c v) f ((tgt r α c τ f).2 - rowOf w.1.col X f) := fun f fK hf F => by
          obtain ⟨-, h1, h2⟩ := F.foll f hf.foll
          have h3 := F.back f hf.foll
          have h4 := F.out f hf.foll
          unfold gap at h2 h4
          rw [fitLooseCall_out (out fK hf)] at h2 h4
          refine ⟨Fit.same tm tm₀ ⟨h1, fun h => ?_⟩, Fit.same tm tm₀ ⟨h2, fun h => ?_⟩⟩
          · obtain ⟨β, p, a1, a2, a3, -⟩ := h3 h; exact ⟨β, p, a1, a2, a3⟩
          · obtain ⟨β, p, a1, a2, a3, -⟩ := h4 h; exact ⟨β, p, a1, a2, a3⟩
        have fits : ∀ f, f ≠ i → Inner w.1.n (plc r α c τ f).1 → FitLooseSeenFits r α c X G g v f τ := fun f fi hf => by
          by_cases fK : f ∈ K
          · have h1 : gap w.1.col (plc r α c τ) X f = 0 := by unfold gap; rw [(ks f fK).2, sub_self]
            refine ⟨by rw [h1]; exact .zero, .inr ⟨⟨fun h => (Gall f h).1.2 fK, fun h => hg.2.1 (h ▸ fK)⟩, h1, ?_⟩⟩
            obtain ⟨h1, h2, h3⟩ := olds f fK
            rw [(ks f fK).1, ← (S.rows f h1 h2).1]; exact h3
          rcases ph with Q | F
          · have h1 : gap w.1.col (plc r α c τ) X f = 0 := by unfold gap; rw [(Q.rows f fi.symm hf).1, sub_self]
            have h2 : (tgt r α c τ f).2 - rowOf w.1.col X f = 0 := by rw [(Q.rest f (by rw [hEd]; exact ⟨⟨fi.symm, fK⟩, D.inner v hf⟩)).2, (Q.rows f fi.symm hf).1, sub_self]
            exact ⟨by rw [h1]; exact .zero, .inl (by rw [h2]; exact .zero)⟩
          · exact ⟨(fin f fK hf F).1, .inl (fin f fK hf F).2⟩
        have iK : i ∉ K := fun h => (olds i h).1 rfl
        have hi' := D.inner τ S.mem.1
        have late : FitLooseSeenLate r α c X v i τ := by
          rcases ph with Q | F
          · have gi : fitLooseLateGhost r α c l' i τ i = tgt r α c τ i := by unfold fitLooseLateGhost; rw [Function.update_of_ne il', Function.update_self]
            obtain ⟨-, h⟩ := Q.serve.1.foll i hi'.foll
            rw [gi] at h
            have r1 := rowOf_le w.1.col X i
            refine .inr (.inl ?_)
            unfold gap
            rcases h with ⟨h, h1 | h1⟩ | ⟨h1, h2, -⟩
            · rw [h]; exact ⟨by linarith, le_rfl⟩
            · rw [h]; exact ⟨by linarith, le_rfl⟩
            · exact ⟨by linarith, by linarith⟩
          · exact .inl ⟨(fin i iK hi' F).2, .inl (fin i iK hi' F).1⟩
        have O1 : FitLooseSeenOut r α c b l τ := by
          by_cases wl₁ : W l
          · obtain ⟨-, h2⟩ := l1 wl₁
            have := wl wl₁
            rw [← h2] at this
            exact ⟨fun _ => this.le, fun _ => this⟩
          · have h : Finish w.1.col (plc r α c τ) (fitLooseCallGhost r α c W τ) X ∨ FitLooseLateHold r α c b b' X l l' i E τ := ph.symm
            rcases h with F | Q
            · have h := fitLooseSeen_order D tm (.inr F) (.inr F)
              rw [fitLooseCall_out wl₁] at h; exact h
            · have h := fitLooseSeen_order D tm ord (.inl fun f hf own => (Q.rows f (fun h => D.ne (own_unique (D.lead τ).1 (D.lead' τ).1 (tm.onCol hf.foll) own (by rw [← h, D.column τ S.mem.1]; exact S.mem.2))) hf).1)
              rw [fitLooseCall_out wl₁] at h; exact h
        have O2 : FitLooseSeenOut r α c b' l' τ := by
          have h : (∀ f, Inner w.1.n (plc r α c τ f).1 → Own b' (plc r α c τ f).1 → (plc r α c τ f).2 = rowOf w.1.col X f) → FitLooseSeenOut r α c b' l' τ := fun rows => by
            have h := fitLooseSeen_order D.symm tm ord (.inl rows)
            rw [fitLooseCall_out wl'] at h; exact h
          rcases ph with Q | F
          · rcases Q.act D with ⟨h1, -⟩ | ⟨-, h2⟩
            · exact h fun f hf _ => by
                by_cases fi : i = f
                · rw [← fi]; exact h1
                · exact (Q.rows f fi hf).1
            · have h3 : offs b' (plc r α c τ l').1 < 0 := lt_of_le_of_ne inn' fun h => h2 (SevenHaltSix.base_of_offs D.b0' h)
              exact ⟨fun h => absurd h (not_le.2 h3), fun h => absurd h h3.not_gt⟩
          · have h := fitLooseSeen_order D.symm tm (.inr F) (.inr F)
            rw [fitLooseCall_out wl'] at h; exact h
        have fits' : ∀ f, f ≠ i → f ≠ k → Inner w.1.n (plc r α c (τ + 1) f).1 → FitLooseSeenFits r α c X G g v f (τ + 1) := fun f fi fk hf => by
          have h := fits f fi (D.inner τ hf)
          unfold FitLooseSeenFits gap at h ⊢
          rw [(hj f fk).1, (hj f fk).2]; exact h
        have ki : k ≠ i := fun h => iK (h ▸ kK)
        have gk : g ≠ k := fun h => hg.2.1 (h ▸ kK)
        have near := (fits' g (Ne.symm hg.1) gk (D.inner _ M.inn)).near
        have Sk : FitLooseSeenSunk r α c b b' X l l' k G g (τ + 1) := by
          refine ⟨⟨B ∪ G, Finset.subset_union_right, mk _ Finset.subset_union_left (fun f hf => ?_) u (Finset.mem_union_right _ hu) g hg gu⟩, gk.symm, near, ?_, ?_⟩
          · rcases Finset.mem_union.1 hf with hf | hf
            · exact all f hf
            · obtain ⟨⟨h1, h2⟩, h3, -⟩ := Gall f hf
              exact ⟨h2, (fits f (Ne.symm h1) (D.inner τ h3)).rest D M hf⟩
          · unfold FitLooseSeenOut at O1 ⊢
            rw [el.1, el.2]; exact O1
          · unfold FitLooseSeenOut at O2 ⊢
            rw [el'.1, el'.2]; exact O2
        have look : ¬ r.Looks τ k := fun hl => by
          rw [(D.look hl).1, k2] at k3
          exact lt_irrefl _ k3
        rcases (fits k ki hk).step D fun hl => absurd hl look with h | ⟨-, -, bad⟩
        swap
        · exact Sk.bad O M n8 hH hN hJ bad (epochs_fewer hE' (by omega))
        refine FitLooseSeenWait.ends ⟨Sk, fun f fi hf => ?_, ?_⟩ O M ki S.mem n8 hH hN hJ hE'
        · by_cases fk : f = k
          · rw [fk]; exact h
          · exact fits' f fi fk hf
        · unfold FitLooseSeenLate gap at late ⊢
          rw [(hj i ki.symm).1, (hj i ki.symm).2]; exact late
      by_cases ml : W l ∧ plc r α c (τ + 1) l ≠ plc r α c τ l
      · exfalso
        obtain ⟨w1, ml⟩ := ml
        obtain ⟨h1, h2⟩ := l1 w1
        obtain rfl : l = j := by_contra fun h => ml (hj l h).1
        have F : FitTop r α c b X l τ := ⟨h1, .inr (by rw [h2]; exact ⟨wl w1, (top w1).2⟩)⟩
        rcases D.one τ l with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, -, e1, -⟩
        · rcases F.move D g0 e1 e2 with ⟨h3, -⟩ | ⟨h3, h4, h5⟩
          · exact ml h3
          · refine FitExit.ends (X := X) ⟨h3, ⟨h4, h5⟩, by rw [(hj l' ll).1]; exact inn', k₀, D.inner _ (inn hk₀), ?_, ?_⟩ O hH hN (epochs_earlier (by omega) E2)
            · rw [mk k₀ hk₀, (ks k₀ hk₀).2]; linarith [rowOf_le w.1.col X k₀]
            · rw [k5 hk₀]; linarith [rowOf_le w.1.col X k₀, k3 hk₀]
        · exact ml (by rw [e1])
      push Not at ml
      have pl : W l → tgt r α c τ l ≠ plc r α c τ l := fun h h' => by
        obtain ⟨h1, h2⟩ := l1 h
        have h3 := wl h
        rw [← h2, h', h1, offs_base D.b0] at h3
        exact lt_irrefl _ h3
      have still : ∀ j, W j → plc r α c (τ + 1) j = plc r α c τ j := fun j h => by
        rcases onlyW j h with h' | rfl
        exacts [mk j h', ml h]
      have ord' := fitLooseCall_wait D tm ho still
      refine ⟨⟨fun k hk => ⟨(k5 hk).trans (ks k hk).1, by rw [mk k hk]; exact (ks k hk).2⟩, fun h => ?_⟩, ord', ?_⟩
      · obtain ⟨h1, h2⟩ := l1 h
        refine ⟨(ml h).trans h1, ?_⟩
        rcases D.one τ l with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, -⟩
        exacts [e2.trans h2, absurd e0 (pl h)]
      rcases ph with Q | F
      · rcases Q.next D with h | ⟨-, -, h⟩ | F | ⟨k', ik', hk', h1, h2, h3⟩
        · exact .inl h
        · right
          rcases ord'.2.1 with ⟨h1, -⟩ | h1
          · exact fitLooseCall_flat h1 fun f hf => h f (inner_of ord'.1 hf)
          · exact h1
        · exact (F.ends O hH hN (epochs_earlier (by omega) E2)).elim
        · exfalso
          by_cases kk : k' ∈ K
          · rw [mk k' kk, (ks k' kk).2] at h1
            exact lt_irrefl _ h1
          · obtain ⟨-, h4⟩ := Q.rest k' (by rw [hEd]; exact ⟨⟨ik', kk⟩, D.inner v hk'⟩)
            have h5 := (Q.rows k' ik' hk').1
            have h6 : plc r α c (τ + 1) k' = plc r α c τ k' := by
              rcases D.one τ k' with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
              · rw [e1, h4, mix_self]
              · rw [e1]
            rw [h6, h5] at h1
            exact lt_irrefl _ h1
      · exact .inr (fitLooseCall_keep tm ord'.1 D.even F ord'.2 (fitLooseCall_part D still))
  obtain ⟨h1, h2, old⟩ := olds k₀ hk₀
  rw [(S.rows k₀ h1 h2).1, ← q4, ((main q q1 le_rfl).1.1 k₀ hk₀).2] at old
  exact lt_irrefl _ old

end run

/-! ## 5. The joined statements -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest Crest)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInPerchThree (Shallow Fallen PerchLeft)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInSnare (CanFit)
open SevenLastHomeInFitLoose (FitLooseHues)
open SevenLastHomeInFitLooseRest (FitLooseRestHigh FitLooseRestLeft InFitLooseRest)
open SevenLastHomeInFitLooseCall (FitLooseCallFew FitLooseCallState)
open SevenLastHomeInFitLooseFalse

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {s t v T T₁ N J : ℕ} {H X : ℝ} {A : Prop}

/-- **What is left of `FitLooseFalseState`** at `v`: `FitLooseCallState`, and at the call, if at most `n - 7` followers beside `i` have old targets and `l` is at rest or aims outwards, all other followers beside `i` have one colour.  This last part is a condition on the state at `v` alone. -/
def FitLooseSeenState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (A : Prop) (l l' i : Fin w.1.n) (T v : ℕ) : Prop :=
  FitLooseCallState r α c b b' X A l l' i T v ∧ (plc r α c v l' = tgt r α c v l' → ∀ K, FitLooseCallFew r α c b l i K v → FitLooseFalseOne r α c i K v)

/-- It is a part of `FitLooseFalseState`. -/
theorem FitLooseSeenState.false (h : FitLooseSeenState r α c b b' X A l l' i T v) : FitLooseFalseState r α c b b' X A l l' i T v :=
  ⟨h.1, fun at_ K few => .inr (h.2 at_ K few)⟩

/-- **`FitLooseFalseState` is `FitLooseSeenState`** in a run that stays open for `fitLooseSeenEpochs` epochs more. -/
theorem fitLooseSeen_state (h : FitLooseFalseState r α c b b' X A l l' i T₁ v) (vT : v ≤ T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hue : ∃ f f', Inner w.1.n (plc r α c v f).1 ∧ Inner w.1.n (plc r α c v f').1 ∧ w.1.col f ≠ w.1.col f') (hE : r.EpochsBetween (fitLooseSeenEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) :
    FitLooseSeenState r α c b b' X A l l' i T v := by
  have tT := epochs_le hE
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  refine ⟨⟨⟨h1, fun at_ => (h2 at_).imp id fun ⟨τ, a1, a2, a3⟩ => ⟨τ, a1, a2.trans tT, a3⟩⟩, fun at_ K few => ?_⟩, fun at_ K few => ?_⟩
  · obtain ⟨k, kK, τ, a1, a2, a3⟩ := h3 at_ K few
    exact ⟨k, kK, τ, a1, a2.trans tT, a3⟩
  by_contra two
  have hi : tgt r α c v i = plc r α c v i := by
    rcases h1.2 with ⟨⟨-, h1⟩, -⟩ | ⟨-, h1, -⟩
    exacts [h1, absurd at_ h1]
  refine fitLooseSeen_call h1.1 O n8 hH hN hJ hue at_ hi few ?_ (epochs_earlier vT hE)
  unfold FitLooseFalseOne at two
  push Not at two
  exact two

/-- `FitLooseFalseLeft` with `FitLooseSeenState` in place of `FitLooseFalseState`. -/
def FitLooseSeenLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop :=
  FitLooseRestLeft r α c b b' l l' i X t ∧ (FitLooseRestHigh r α c b l X t ∨ ∃ v, t ≤ v ∧ v ≤ T ∧ FitLooseSeenState r α c b b' X (tgt r α c t l = plc r α c t l) l l' i T v)

theorem FitLooseSeenLeft.false (h : FitLooseSeenLeft r α c b b' l l' i X T t) : FitLooseFalseLeft r α c b b' l l' i X T t :=
  ⟨h.1, h.2.imp id fun ⟨v, h1, h2, h3⟩ => ⟨v, h1, h2, h3.false⟩⟩

/-- `FitLooseFalseNoose` with `FitLooseSeenLeft` in place of `FitLooseFalseLeft` in case (1); case (2) is untouched. -/
def FitLooseSeenNoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop :=
  FitLooseHues r α c t ∧
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f = 0) ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ (plc r α c t l').2 = X ∧
    ((i = j ∧ SevenLastHomeInLure.Ready r α c b' b l' l i X t ∧ CanFit r α c b l X t ∧ FitLooseSeenLeft r α c b b' l l' i X T t) ∨
      (i ∈ halfOf (plc r α c t) b ∧ SevenLastHomeInLure.Ready r α c b b' l l' i X t ∧ offs b (tgt r α c t l).1 < 0 ∧ (plc r α c t l).2 = (plc r α c t l').2 ∧
        (Shallow r α c b' j (plc r α c t l').2 t ∨
          ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g (plc r α c t l').2 v)))

/-- It is a part of `FitLooseFalseNoose`. -/
theorem FitLooseSeenNoose.false (h : FitLooseSeenNoose r α c b b' l l' X T t) : FitLooseFalseNoose r α c b b' l l' X T t := by
  obtain ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  exact ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.false⟩) id⟩

/-- **`FitLooseFalseNoose` is `FitLooseSeenNoose`** in a run that stays open for `fitLooseSeenEpochs` epochs more. -/
theorem fitLooseSeen_noose (h : FitLooseFalseNoose r α c b b' l l' X T₁ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (fitLooseSeenEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : FitLooseSeenNoose r α c b b' l l' X T t := by
  have D := O.duo
  obtain ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  refine ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun ⟨ij, Q, C, F, h⟩ => ⟨ij, Q, C, F, h.imp id fun ⟨v, v1, v2, S⟩ => ⟨v, v1, v2.trans (epochs_le hE), ?_⟩⟩) id⟩
  refine fitLooseSeen_state S v2 O n8 hH hN hJ ?_ hE
  obtain ⟨f, f', hf, hf', hc⟩ := F.1.1
  exact ⟨f, f', D.inner _ hf, D.inner _ hf', hc⟩

/-- `InFitLooseFalse` with `FitLooseSeenNoose` in place of `FitLooseFalseNoose`. -/
structure InFitLooseSeen (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop where
  old : InFitLooseRest r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Crest r α c b' l' X t ∧ FitLooseSeenNoose r α c b b' l l' X T t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- It is a part of `InFitLooseFalse`. -/
theorem InFitLooseSeen.false (h : InFitLooseSeen r α c b b' l l' X T t) : InFitLooseFalse r α c b b' l l' X T t :=
  ⟨h.old, h.why.imp (fun h => ⟨h.1, h.2.1, h.2.2.false⟩) id⟩

/-- **`InFitLooseFalse` is `InFitLooseSeen`** in a run that stays open for `fitLooseSeenEpochs` epochs more. -/
theorem fitLooseSeen_inFit (h : InFitLooseFalse r α c b b' l l' X T₁ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (fitLooseSeenEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : InFitLooseSeen r α c b b' l l' X T t :=
  ⟨h.old, h.why.imp (fun h => ⟨h.1, h.2.1, fitLooseSeen_noose h.2.2 O n8 hH hN hJ hE⟩) id⟩

/-- `HomeFitLooseFalse` with its second part cut down to `InFitLooseSeen`; `OutRest` is untouched. -/
def HomeFitLooseSeen (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (T t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InFitLooseSeen r α c b b' l l' X T t)

/-- It is a part of `HomeFitLooseFalse`. -/
theorem HomeFitLooseSeen.false (h : HomeFitLooseSeen r α c b b' l l' T t) : HomeFitLooseFalse r α c b b' l l' T t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.false⟩

/-- **Case B with both leaders on their base columns, at least eight robots: over in time, or `HomeFitLooseSeen` for one order of the two leaders.** -/
theorem over_or_homeFitLooseSeen (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1) + (lostEpochs J N + 1) + (lostEpochs J N + 1) + fitLooseSeenEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeFitLooseSeen r α c b b' l l' T t ∨ HomeFitLooseSeen r α c b' b l' l T t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  rcases over_or_homeFitLooseFalse D n8 hF hH hN hJ K st first St home home' off E₁ with ⟨v, h1, h2⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, h1.trans (epochs_le E₂), h2⟩
  · exact .inr (.inl ⟨X, R, h.imp id fun h => fitLooseSeen_inFit h O n8 hH hN hJ E₂⟩)
  · exact .inr (.inr ⟨X, R, h.imp id fun h => fitLooseSeen_inFit h O.symm n8 hH.symm hN hJ E₂⟩)

end time

end SevenLastHomeInFitLooseSeen

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
