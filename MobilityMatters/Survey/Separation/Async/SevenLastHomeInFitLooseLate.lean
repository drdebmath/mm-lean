module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInFitLooseRest

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: what follows the right call with an old target pending

Hub task 8073, after 8054 (`SevenLastHomeInFitLooseRest.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: the run *after* the right call of the misreader is followed, with old targets of followers and with `l` on its way on its ray.  The start is over in time, unless there are several old targets or both leaders come to their base columns while a move is still pending.  No item of the task is closed in full.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns.  In case (1) a follower `i` of the half of `l'` (*the misreader*) is called at `t` for a colour that is not its own, under the level `X`.
*At the call* (a part of `FitLooseRestLate`), at a time `v`: `l'` is at the signal point of `i` under `X`, `i` is at its target and `3/4` or more above its row, every other follower is exactly on its row for `X`; and a follower beside `i` has an old target under its row (cases (b) and (c)), or `l` is on its way on its ray (only case (b)).

## Results

1. **After the call** (`fitLooseLate_call`, items (1) and (2) of the task in part), every even `n ≥ 8`, any number of colours, every scheduler: the start is over in time, unless one of these holds:
   * `FitLooseLateMany` at `v`: two followers beside `i` have old targets, and one of them is in the half of `l`;
   * `FitLooseLateHome` at one time from `v` to `T`: **both leaders are exactly on their base columns**, every follower but at most one is within `1/4` of its row for `X`, and a move is pending: a follower at most `1/4` under its row has its target under its row, or the target of `l` is strictly inside.
2. **A follower under its row** (`FitLooseLateSunk.ends`): if some follower `k` is under its row for `X` with its target, `l'` is up, `l` is not outside, and enough followers rest exactly on their rows for `X`, then the start is over in time, unless `FitLooseLateHome` comes.  Nothing is asked of the other followers; `i` can be anywhere.
3. **What is left is `FitLooseLateLeft`** (`fitLooseLate_left`): `FitLooseRestLeft`, and `FitLooseRestHigh` at `t` or `FitLooseLateState` at one time from `t` to `T`.  `FitLooseLateState` is `FitLooseRestLate` that is *too early*, or that is at the call and has one of the two conditions of 1.
4. **The residual** (`over_or_fitLooseLateNoose`, `over_or_inFitLooseLate`, `over_or_homeFitLooseLate`): `FitLooseLateNoose` in place of `FitLooseRestNoose`.  `FitLooseLateNoose.noose` and `HomeFitLooseLate.rest` give the containment in the old ones.

**What is taken out is settled**: at the call, without `FitLooseLateMany`, every run in which no `FitLooseLateHome` occurs up to `T` is over by `T`.  So an old target that is carried out while a leader is off its base column does no harm, as long as the leaders do not both come to their base columns later with a move pending.

## Why

* **While nothing old is carried out** the state is a service in order for `X`, if the old targets and the target of `l` are replaced by the places in the description (`FitLooseLateHold`).  An event of a robot without an old target keeps it so; or it is a final phase that is no service, and then both leaders are on their base columns (`fitLooseLate_split`).  `l` can stand anywhere on its ray, since the followers of its half are on their rows (`fitLooseLate_slide`).
* **With no old target** `l` arrives within one epoch, and then the state is clean.
* **An old target is carried out within one epoch.**  Then its follower `k` is under its row.  Two resting followers of one half on their rows fix the level `X` for every view (`fitLooseLate_level`), since a leader is at `X - 1/3` or higher and the rows are `3/2` or more under the level.  `k` fits no service under `X`; it fits a final phase only at `1/4` or less under its row, and then both leaders are on their base columns (`fitLooseLate_blank`).
  So only `k` sees a level, and its own look leaves it under its row (`FitLooseLateSunk.look`).  Then `SevenLastHomeInStray.alone_ends` ends the start.
* **Enough followers rest** if there is one old target, or if all of them are in the half of `l'`, since each half has three followers or more (`fitLooseLate_steady`).

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *In time* is `ht : t ≤ T`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); `hJ` is one for `J`; *Frame* is `hF : IsFrame`.
*Past* is `P : Past` (the rest at `s₀`, no leader outside and no last step from there on before `t`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Hues* is `hue` (two followers of different colours).
*Short* is `hE` with `outEpochs N` epochs from `t` to `T`; *Lost* is `lostEpochs J N + 3` of them; *Long* is `hE` with `crestEpochs` of them.
*Misread* is `hc` (`i` looks at `t`), `V : Views` of `i` at the level `X` for a colour `a`, `hi` (`i` in the half of `l'`), `high` (`i` is `3/4` or more above its row for `X`), `Q : Ready`.
*Set* is `S : FitLooseRestSet` at the time named.  *No home* is `no`: the state is not `FitLooseLateHome`, at `t` or at all times up to `T`.
*Team* is `tm` (the team on its columns), `ho` its even size.  *View* is `hc`, `cf`, `hS`: the robot `o` sees a service or a final phase for the level `Ξ` with some colour for itself.  *Pair* is `hp`, `hq`, `pq`, `op`, `oq`, `half`, `ep`, `eq`: two followers of one half, not `o`, exactly on their rows for `X`; with `hl`, `high`: a leader at `X - 1/3` or higher.

| Statement | Hypotheses | Status |
|---|---|---|
| **`fitLooseLate_call`** | Set at `v`, Open, Eight, Bounds, `hJ`, Hues, `at_` (`l'` at its target), `hi` (`i` at its target), `pend` (an old target of a follower beside `i`, or `l` under way and not outwards), `many` (not `FitLooseLateMany`), No home from `v` to `T`, `hE` (`lostEpochs J N + 1` epochs from `v`) | PROVED: contradiction |
| **`fitLooseLate_late`** | Set at `t`, Open, Eight, Bounds, `hJ`, Hues, Lost | PROVED: `FitLooseLateState` at some time from `t` to `T` |
| **`fitLooseLate_left`** | Past, Open, Eight, Bounds, `hJ`, Short, Lost, `home'` (`l'` on its base column), Misread, `F : FitLooseRestLeft` | PROVED: `FitLooseLateLeft` |
| **`over_or_fitLooseLateNoose`** | Duo, Eight, Frame, Bounds, `hJ`, Rooted, Short, Lost, `home'`, `h : FitLooseRestNoose` | PROVED: over in time, or `FitLooseLateNoose` |
| **`over_or_inFitLooseLate`** | Duo, Eight, Frame, Bounds, `hJ`, Rooted, Long, `home'`, `h : InFitLooseRest` | PROVED: over in time, or `InFitLooseLate` |
| **`over_or_homeFitLooseLate`** | Duo, Eight, Frame, Bounds, `hJ`, Rooted, `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeFitLooseLate` for one of the two leaders |
| `FitLooseLateNoose.noose`; `HomeFitLooseLate.rest` | `h : FitLooseLateNoose`; `h : HomeFitLooseLate` | PROVED: `FitLooseRestNoose`; `HomeFitLooseRest` |
| **`FitLooseLateSunk.ends`** | `S : FitLooseLateSunk` at `t`, Open, Eight, Bounds, `hJ`, `U : Up` (`l'` at `X - 1/3` or higher, not outside), `inn` (`l` not outside), No home from `t` to `T`, `hE` (`lostEpochs J N` epochs) | PROVED: contradiction |
| `FitLooseLateSunk.next`; `.look` | `S`, Open, Eight, In time, `A : Alone` (only `k` sees a level), No home at `t`; for `.look` also `hl` (`k` looks) | PROVED: the state after one event; the new target of `k` is under its row |
| `FitLooseLateSunk.blank` | `S`, Duo, `U`, `tm`, No home at `t`, `ko` (`o` is not `k`) | PROVED: `o` sees no level |
| `FitLooseLateSunk.ne`; `FitLooseLateSteady.at` | `S`, `hj` (`j` in `E`); `S : FitLooseLateSteady`, Duo | PROVED: `k` is not `j`; the same at another time |
| `fitLooseLate_steady` | Duo, `tm`, Eight, `mi` (`i` in the half of `l'`), `sink` (no target of another follower above its place), `many` | PROVED: `FitLooseLateSteady` for the resting followers beside `i` |
| `FitLooseLateHold.next` | `S : FitLooseLateHold`, Duo | PROVED: after one event the state; or both leaders on their base columns, all followers on their rows and `l` not moved; or `FitExit`; or one old target carried out in part and nothing else changed |
| `FitLooseLateHold.inn`, `.team`, `.order`, `.way`, `.up`, `.act`; `.ghost_lead` | `S`, Duo; none | PROVED: `l` is not outside; the team is on its columns; in order for `X`; `l'` is on a ray with its target; it is up; `i` is on its row with its target or `l'` rests off its base column; the target of `l'` in the description |
| `fitLooseLate_split` | Team, `hue`, `hl'`, `ray` (every leader on a ray), `rows` (the followers beside `i` on their rows), `act` (`i` on its row, or `l'` off its base column), `hC : InOrder`, one view | PROVED: a service in order, or both leaders on their base columns and all followers on their rows |
| `fitLooseLate_slide` | Team before and after, `ne` (`b ≠ b'`), `ll`, the two leaders (`hl`, `hl₁`, `hl'`, `hl₁'`, `third`, `third'`), `own`, `rows`, `hS`, `hO` (a service in order), `hg`, `og`, `s0`, `s1`, `hz` (`l` goes to a point of a ray of its half), `hx` (nobody else moves) | PROVED: a service in order |
| `fitLooseLate_level` | Team, Pair, View | PROVED: the level is `X` |
| `fitLooseLate_blank` | Team, Pair, `hk`, `ok`, `low` (`k`, not `o`, under its row for `X`), `far` (not: both leaders on their base columns and every follower but `o` within `1/4` of its row) | PROVED: `o` sees no level |
| `fitLooseLateGhost`, `FitLooseLateHold`, `FitLooseLateHome`, `FitLooseLateSteady`, `FitLooseLateSunk`, `FitLooseLateMany`, `FitLooseLateState`, `FitLooseLateLeft`, `FitLooseLateNoose`, `InFitLooseLate`, `HomeFitLooseLate` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **What follows `InFitLooseLate`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InFitLooseRest`:
  * *case (1), `Ready`, `CanFit` and `FitLooseLateLeft`*: a misread colour, `Crest`, the misreader is `j` itself, two follower colours, `l` at `(b, X)` with its target strictly inside (b) or at rest beside a follower under way (c), **and** one of these:
    * `FitLooseRestHigh` (item 3 of the task): a follower of the half of `l` is above its row for `X` at `t`.  Nothing new here;
    * at the call, `FitLooseLateMany`: two old targets or more beside `i`, one of them in the half of `l` (cases (b) and (c));
    * at the call, and later `FitLooseLateHome`: both leaders are on their base columns with a move pending (cases (b) and (c)).  A follower can call a leader then, or `k` itself, at most `1/4` under its row, can be read as a call.  By hand only: this is a false last signal, and a leader can go down to its row because of it; an argument for what follows is missing;
    * *too early* (only case (b)): `l` is at its target strictly inside and `l'` has not arrived.  Nothing new here.
  * *case (2), `Ready` for `l`* (item 4 of the task): as in `SevenLastHomeInFit.lean`, with `Shallow` or a later state `Fallen`, and two follower colours.  Nothing new here.
  * *no misread colour, `Perch`* with at least three colours and `PerchLeft`.  Nothing new here.
  None of them is shown to end, nor to be impossible, and no run with one of them is given.
* `FitLooseLateHome` is a condition on one state, but at a later time than `t`, and it is not shown that it can be reached.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeFitLooseLate` as it is, for every even `n ≥ 8`.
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

namespace SevenLastHomeInFitLooseLate

/-! ## 1. One view -/

section view

open Service (InOrder)
open SevenLastBadInside (Shown)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (lead_le)
open SevenLastHomeInStray (Blank)
open SevenLastHomeInDrift (serve_ge)

variable {n m : ℕ} {x x' y : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {g i k l l' o p q : Fin n} {b b' h s X Ξ : ℝ}

/-- **A state in order with every follower but `i` on its row and the leaders on rays is a service in order, or both leaders are on their base columns and all followers are on their rows.** -/
theorem fitLooseLate_split (tm : Team x col e) (hue : ∃ f f', Foll n (x f).1 ∧ Foll n (x f').1 ∧ col f ≠ col f') (hl' : Leads x b' l')
    (ray : ∀ β p, Leads x β p → ∃ f, Foll n (x f).1 ∧ Own β (x f).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x p = onWay β Ξ (signalFor col x β Ξ f) s)
    (rows : ∀ k, i ≠ k → Foll n (x k).1 → (x k).2 = rowOf col Ξ k) (act : (x i).2 = rowOf col Ξ i ∨ (x l').1 ≠ b') (hC : InOrder col x y Ξ) :
    (Serve col x y Ξ ∧ Ord col x y Ξ) ∨ ((∀ β p, Leads x β p → (x p).1 = β) ∧ ∀ k, Foll n (x k).1 → (x k).2 = rowOf col Ξ k) := by
  rcases hC.1 with h | F
  · exact .inl h
  by_cases all : ∀ k, Foll n (x k).1 → (x k).2 = rowOf col Ξ k ∧ y k = x k
  · left
    have base : ∀ β p, Leads x β p → (x p).1 = β → x p = (β, Ξ) := fun β p hp hb => by
      obtain ⟨f, ff, of, s, s0, s1, h⟩ := ray β p hp
      obtain rfl : s = 0 := (tm.way_facts (col := col) (Ξ := Ξ) hp.1 ff of s0 s1).2.2.2.2.2.1 (by rw [← h]; exact hb)
      rw [h, onWay_zero]
    have lead : ∀ β p, Leads x β p → ∃ f, Foll n (x f).1 ∧ Own β (x f).1 ∧ ∃ s s' : ℝ, 0 ≤ s' ∧ s' ≤ s ∧ s ≤ 1 ∧ x p = onWay β Ξ (signalFor col x β Ξ f) s ∧ y p = onWay β Ξ (signalFor col x β Ξ f) s' := fun β p hp => by
      obtain ⟨f₀, ff₀, of₀, -⟩ := ray β p hp
      have top : x p = (β, Ξ) → y p = (β, Ξ) → ∃ f, Foll n (x f).1 ∧ Own β (x f).1 ∧ ∃ s s' : ℝ, 0 ≤ s' ∧ s' ≤ s ∧ s ≤ 1 ∧ x p = onWay β Ξ (signalFor col x β Ξ f) s ∧ y p = onWay β Ξ (signalFor col x β Ξ f) s' := fun h h' => ⟨f₀, ff₀, of₀, 0, 0, le_rfl, le_rfl, zero_le_one, by rw [onWay_zero, h], by rw [onWay_zero, h']⟩
      rcases F.lead β p hp with ⟨-, h, -⟩ | ⟨h, h'⟩ | ⟨-, -, -, -, -, f, hf, -, hg, -⟩ | ⟨-, ⟨f, ff, of, s, s', s0, ss, s1, h1, h2⟩ | ⟨-, h1, h2, h3, h4⟩⟩
      · have h1 := base β p hp (by rw [h])
        rw [h] at h1
        have h2 := congrArg Prod.snd h1
        have h3 := rowOf_le col Ξ p
        simp only at h2
        linarith
      · exact top h (h'.trans h)
      · unfold gap at hg
        rw [(all f hf.1).1, sub_self, abs_zero] at hg
        norm_num at hg
      · exact ⟨f, ff, of, s, s', s0, ss, s1, h1, h2⟩
      · have h5 := base β p hp h1
        exact top h5 (Prod.ext h2 (le_antisymm h4 (by rw [h5] at h3; exact h3)))
    refine ⟨⟨hue, fun k hk => ⟨by rw [(all k hk).2], .inl ⟨(all k hk).2, .inr (all k hk).1⟩⟩, fun β p hp => ?_⟩, fun β p _ => ⟨fun _ _ _ _ _ _ _ g hg _ _ => (all g hg).1, fun _ _ _ _ _ _ _ g hg _ _ => (all g hg).1⟩⟩
    obtain ⟨f, ff, of, s, s', s0, ss, s1, h1, h2⟩ := lead β p hp
    exact ⟨f, ff, of, s, s', s0.trans ss, s1, s0, ss.trans s1, h1, h2, fun h => absurd h (not_lt.2 ss), fun _ => (all f ff).1⟩
  · right
    have bases : ∀ β p, Leads x β p → (x p).1 = β := fun β p hp => by
      rcases F.lead β p hp with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]
      · rw [h]
      · exact h
      · exact absurd h all
    refine ⟨bases, fun k hk => ?_⟩
    by_cases ik : i = k
    · subst ik; exact act.resolve_right fun h => h (bases b' l' hl')
    · exact rows k ik hk

/-- **The leader `l` may stand anywhere on the rays of its half** while the followers of this half are on their rows: the service stays in order. -/
theorem fitLooseLate_slide (tm : Team x col e) (tm' : Team x' col e) (ne : b ≠ b') (hl : Leads x b l) (hl₁ : Leads x' b l) (hl' : Leads x b' l') (hl₁' : Leads x' b' l') (ll : l' ≠ l)
    (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (third' : ∀ β p, Leads x' β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l'))
    (own : Own b' (x i).1) (rows : ∀ k, i ≠ k → Foll n (x k).1 → (x k).2 = rowOf col Ξ k) (hS : Serve col x y Ξ) (hO : Ord col x y Ξ)
    (hg : Foll n (x g).1) (og : Own b (x g).1) (s0 : 0 ≤ s) (s1 : s ≤ 1) (hx : ∀ k, k ≠ l → x' k = x k) (hz : x' l = onWay b Ξ (signalFor col x b Ξ g) s) :
    Serve col x' (Function.update y l (x' l)) Ξ ∧ Ord col x' (Function.update y l (x' l)) Ξ := by
  have fl : ∀ {f}, Foll n (x f).1 → f ≠ l := fun hf h => tm.not_foll hl (by rw [← h]; exact hf)
  have fl' : ∀ {f}, Foll n (x' f).1 → f ≠ l := fun hf h => tm'.not_foll hl₁ (by rw [← h]; exact hf)
  have sg : ∀ {f β}, f ≠ l → signalFor col x' β Ξ f = signalFor col x β Ξ f := fun hf => by unfold signalFor; rw [hx _ hf]
  have up : ∀ {k}, k ≠ l → Function.update y l (x' l) k = y k := fun hk => Function.update_of_ne hk _ _
  have half : ∀ {f}, Foll n (x f).1 → Own b (x f).1 → (x f).2 = rowOf col Ξ f := fun {f} hf of => rows f (fun h => by subst h; exact ne (own_unique hl.1 hl'.1 (tm.onCol hf) of own)) hf
  refine ⟨⟨?_, fun f hf => ?_, fun β p hp => ?_⟩, fun β p hp => ?_⟩
  · obtain ⟨f, f', hf, hf', hc⟩ := hS.two
    exact ⟨f, f', by rw [hx f (fl hf)]; exact hf, by rw [hx f' (fl hf')]; exact hf', hc⟩
  · have h := fl' hf
    rw [hx f h] at hf
    rw [hx f h, up h]
    obtain ⟨h1, h2⟩ := hS.foll f hf
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | ⟨a1, a2, a3, β, p, hp, op, e1, e2⟩
    · exact .inl h2
    rcases third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h3 := half hf op
      exact .inl ⟨Prod.ext h1 (le_antisymm a2 (by rw [h3]; exact a1)), .inr h3⟩
    · exact .inr ⟨a1, a2, a3, β, p, hl₁', op, by rw [hx p ll, sg h]; exact e1, by rw [up ll, hx p ll]; exact e2⟩
  · rcases third' β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := fl hg
      exact ⟨g, by rw [hx g h]; exact hg, by rw [hx g h]; exact og, s, s, s0, s1, s0, s1, by rw [sg h]; exact hz, by rw [Function.update_self, sg h]; exact hz, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · obtain ⟨f, hf, of, s, s', a0, a1, a2, a3, e1, e2, e3, e4⟩ := hS.lead β p hl'
      have h := fl hf
      exact ⟨f, by rw [hx f h]; exact hf, by rw [hx f h]; exact of, s, s', a0, a1, a2, a3, by rw [sg h, hx p ll]; exact e1, by rw [sg h, up ll]; exact e2, by rw [hx f h]; exact e3, by rw [hx f h]; exact e4⟩
  · rcases third' β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h : ∀ z, OrdAt col x' β Ξ z := fun z f _ _ s _ _ _ g hg og _ => by
        have h := fl' hg
        rw [hx g h] at hg og ⊢
        exact half hg og
      exact ⟨h _, h _⟩
    · have h : ∀ z, OrdAt col x β Ξ z → OrdAt col x' β Ξ z := fun z H f hf of s s0 s1 he g hg og hlt => by
        have h1 := fl' hf
        have h2 := fl' hg
        rw [hx f h1] at hf of hlt
        rw [hx g h2] at hg og hlt ⊢
        rw [sg h1] at he
        exact H f hf of s s0 s1 he g hg og hlt
      rw [up ll, hx p ll]
      exact ⟨h _ (hO β p hl').1, h _ (hO β p hl').2⟩

/-- **Two followers of one half that are exactly on their rows for `X` fix the level**, if a leader is at `X - 1/3` or higher. -/
theorem fitLooseLate_level (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (high : X - 1 / 3 ≤ (x l).2) (hp : Foll n (x p).1) (hq : Foll n (x q).1) (pq : p ≠ q) (op : o ≠ p) (oq : o ≠ q)
    (half : ∃ β, Base n β ∧ Own β (x p).1 ∧ Own β (x q).1) (ep : (x p).2 = rowOf col X p) (eq : (x q).2 = rowOf col X q) (hc : ∀ j, c j ∈ palette col) (cf : ∀ f, f ≠ o → Foll n (x f).1 → c f = col f)
    (hS : InService n (palette col) (Shown x c h) Ξ ∨ InFinal n (palette col) (Shown x c h) Ξ) : Ξ + h = X := by
  have h1 := lead_le tm ho hl hc hS
  have cp := cf p op.symm hp
  have cq := cf q oq.symm hq
  have rp := rowOf_le col X p
  have rq := rowOf_le col X q
  obtain ⟨β, hβ, bp, bq⟩ := half
  rcases hS with hS | hS
  · have one : ∀ {j}, Foll n (x j).1 → c j = col j → (x j).2 = rowOf col X j → Own β (x j).1 → Ξ + h = X ∨ ∃ k, Leads x β k ∧ x k = signalFor col x β (Ξ + h) j := fun {j} fj cj ej oj => by
      have rj := rowOf_le col X j
      rcases hS.2.1 _ (Shown.mem j) fj with (h3 | h3) | ⟨β₀, hb, hown, -, l₀, hl₀, hw, hpt⟩
      · have h3 : (x j).2 - h = Ξ := h3
        linarith
      · have h3 : (x j).2 - h = Ξ - ((rk (palette col) (c j) : ℝ) + 1 / 2) := h3
        rw [cj, ej] at h3
        unfold rowOf row at h3
        exact .inl (by linarith)
      · obtain ⟨k, rfl⟩ := Shown.ex hl₀
        obtain rfl : β₀ = β := own_unique hb hβ (tm.onCol fj) hown oj
        have hpt : ((x k).1, (x k).2 - h) = sigOf n (palette col) β₀ Ξ (((x j).1, (x j).2 - h), c j) := hpt
        rw [cj] at hpt
        have a1 : (x k).1 = (sigOf n (palette col) β₀ Ξ (((x j).1, (x j).2 - h), col j)).1 := by rw [← hpt]
        have a2 : (x k).2 - h = (sigOf n (palette col) β₀ Ξ (((x j).1, (x j).2 - h), col j)).2 := by rw [← hpt]
        exact .inr ⟨k, ⟨hb, hw⟩, SevenLastBadInside.sigOf_eq a1 a2⟩
    rcases one hp cp ep bp with h | ⟨k, hk, h2⟩
    · exact h
    rcases one hq cq eq bq with h | ⟨k', hk', h3⟩
    · exact h
    obtain rfl := tm.lead_one hk hk'
    exact absurd (tm.signal_inj hβ hp bp hq bq zero_le_one le_rfl (by rw [onWay_one, ← h2, h3])).2 pq
  · by_contra hne
    have o0 : off (palette col) Ξ (((x p).1, (x p).2 - h), c p) = X - (Ξ + h) := by
      unfold off row; rw [cp]; simp only; rw [ep]; unfold rowOf row; ring
    have o1 : off (palette col) Ξ (((x q).1, (x q).2 - h), c q) = X - (Ξ + h) := by
      unfold off row; rw [cq]; simp only; rw [eq]; unfold rowOf row; ring
    have G : X - (Ξ + h) ≠ 0 := fun h' => hne (by linarith)
    obtain ⟨H1, ⟨β₁, -, -, -, -, B1, c1, t1⟩, -⟩ := (hS.1 _ (Shown.mem p) hp).2 (by rw [o0]; exact G)
    obtain ⟨-, ⟨β₂, -, -, -, -, B2, c2, t2⟩, -⟩ := (hS.1 _ (Shown.mem q) hq).2 (by rw [o1]; exact G)
    have cc : c q = c p := H1 _ (Shown.mem q) hq (by rw [o1]; exact G)
    rw [o0] at t1
    rw [o1] at t2
    have eb : β₁ = β₂ := by
      rcases t1 with ⟨s0, t0⟩ | ⟨s0, t0⟩ <;> rcases t2 with ⟨s1, t1⟩ | ⟨s1, t1⟩
      · exact (own_unique B1 hβ (tm.onCol hp) t0 bp).trans (own_unique hβ B2 (tm.onCol hq) bq t1)
      · linarith
      · linarith
      · by_contra hbb
        have o2 : Own β₂ (x p).1 := by
          by_contra o2
          exact hbb (not_own_one B1 B2 t0 o2)
        have := own_unique B2 hβ (tm.onCol hp) o2 bp
        exact t1 (this ▸ bq)
    subst eb
    exact pq (SevenHaltSix.only_one tm ho B1 hp hq (c1 _ (Shown.mem q) hq cc) (c2 _ (Shown.mem p) hp cc.symm))

/-- **If moreover a follower `k` is under its row for `X`, another robot sees no level**, unless both leaders are on their base columns, `k` is at most `1/4` under its row and every follower but the robot that looks is within `1/4` of its row. -/
theorem fitLooseLate_blank (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (high : X - 1 / 3 ≤ (x l).2) (hp : Foll n (x p).1) (hq : Foll n (x q).1) (pq : p ≠ q) (op : o ≠ p) (oq : o ≠ q)
    (half : ∃ β, Base n β ∧ Own β (x p).1 ∧ Own β (x q).1) (ep : (x p).2 = rowOf col X p) (eq : (x q).2 = rowOf col X q) (hk : Foll n (x k).1) (ok : o ≠ k) (low : (x k).2 < rowOf col X k)
    (far : ¬ ((∀ β p, Leads x β p → (x p).1 = β) ∧ ∀ j, o ≠ j → Foll n (x j).1 → |gap col x X j| ≤ 1 / 4)) : Blank x col o := fun c h Ξ hc cf hS => by
  have L := fitLooseLate_level tm ho hl high hp hq pq op oq half ep eq hc cf hS
  have ck := cf k ok.symm hk
  have er : ∀ j, c j = col j → off (palette col) Ξ (((x j).1, (x j).2 - h), c j) = gap col x X j := fun j cj => by
    unfold off gap rowOf row; rw [cj, ← L]; simp only; ring
  rcases hS with hS | hS
  · have h1 := serve_ge hk hS
    rw [ck] at h1
    unfold rowOf row at low
    linarith
  · refine far ⟨fun β p hβ => ?_, fun j oj hj => ?_⟩
    · rcases hS.2 β hβ.1 _ (Shown.mem p) hβ.2 with ⟨-, h1, -⟩ | h1 | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exact congrArg Prod.fst h1
      · exact h1
      · have h2 : (x k).2 - h = row Ξ (rk (palette col) (c k)) := h1 _ (Shown.mem k) hk
        rw [ck] at h2
        unfold rowOf at low
        unfold row at low h2
        linarith
    · rw [← er j (cf j oj.symm hj)]
      exact (hS.1 _ (Shown.mem j) hj).1

end view

/-! ## 2. After the call: old targets and the target of `l` are not carried out yet -/

section event

open Service (InOrder)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (Up)
open SevenLastHomeInStray (le_next mem_next)
open SevenLastHomeInFit (FitTop FitExit fit_event fit_turn fit_inn)
open SevenLastHomeInFitLooseRest (fitLooseRest_ray)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {t : ℕ} {E : Fin w.1.n → Prop}

/-- The targets, with those of all robots but `i` and `l'` replaced by their places. -/
def fitLooseLateGhost (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l' i : Fin w.1.n) (t : ℕ) : Fin w.1.n → ℝ × ℝ :=
  Function.update (Function.update (plc r α c t) i (tgt r α c t i)) l' (tgt r α c t l')

/-- **After the call**: with `fitLooseLateGhost` for the targets the state is a service in order for `X`.  Every follower beside `i` is exactly on its row for `X`, with its target on it or under it; those in `E` rest.  The leader `l` is on a ray of its half with its target on this ray too, or it is at `(b, X)` and aims outwards on the height `X`. -/
structure FitLooseLateHold (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' i : Fin w.1.n) (E : Fin w.1.n → Prop) (t : ℕ) : Prop where
  mem : Mem (plc r α c t) b' i
  ceil : (plc r α c t i).2 ≤ X - 1
  inn' : offs b' (plc r α c t l').1 ≤ 0
  serve : Serve w.1.col (plc r α c t) (fitLooseLateGhost r α c l' i t) X ∧ Ord w.1.col (plc r α c t) (fitLooseLateGhost r α c l' i t) X
  rows : ∀ k, i ≠ k → Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 = rowOf w.1.col X k ∧ (tgt r α c t k).2 ≤ rowOf w.1.col X k
  rest : ∀ k, E k → (i ≠ k ∧ Inner w.1.n (plc r α c t k).1) ∧ tgt r α c t k = plc r α c t k
  top : (∃ g, Mem (plc r α c t) b g ∧ ∃ s s' : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ s' ∧ s' ≤ 1) ∧ plc r α c t l = onWay b X (signalFor w.1.col (plc r α c t) b X g) s ∧
      tgt r α c t l = onWay b X (signalFor w.1.col (plc r α c t) b X g) s') ∨ (plc r α c t l = (b, X) ∧ 0 < offs b (tgt r α c t l).1 ∧ (tgt r α c t l).2 = X)

namespace FitLooseLateHold

theorem inn (S : FitLooseLateHold r α c b b' X l l' i E t) (D : Duo r α c e b b' l l') : offs b (plc r α c t l).1 ≤ 0 := by
  rcases S.top with ⟨g, hg, s, s', ⟨s0, -⟩, -, h, -⟩ | ⟨h, -⟩
  · obtain ⟨h1, h2, -⟩ := fitLooseRest_ray D X hg s
    rw [h, h1]
    exact mul_nonpos_of_nonneg_of_nonpos s0 h2.le
  · rw [h, SevenRowGroups.offs_base D.b0]

theorem team (S : FitLooseLateHold r α c b b' X l l' i E t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (S.inn D) S.inn'

theorem order (S : FitLooseLateHold r α c b b' X l l' i E t) (D : Duo r α c e b b' l l') : InOrder w.1.col (plc r α c t) (fitLooseLateGhost r α c l' i t) X :=
  ⟨.inl S.serve, SevenSeenService.serve_notLow (S.team D) S.serve.1⟩

theorem ghost_lead : fitLooseLateGhost r α c l' i t l' = tgt r α c t l' := Function.update_self ..

/-- The leader `l'` and its target are on one ray of its half. -/
theorem way (S : FitLooseLateHold r α c b b' X l l' i E t) (D : Duo r α c e b b' l l') : ∃ f, Mem (plc r α c t) b' f ∧ ∃ s s' : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ s' ∧ s' ≤ 1) ∧
    plc r α c t l' = onWay b' X (signalFor w.1.col (plc r α c t) b' X f) s ∧ tgt r α c t l' = onWay b' X (signalFor w.1.col (plc r α c t) b' X f) s' := by
  obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, e2, -⟩ := S.serve.1.lead b' l' (D.lead' t)
  rw [ghost_lead] at e2
  exact ⟨f, ⟨inner_of (S.team D) hf, of⟩, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, e1, e2⟩

/-- So `l'` is up. -/
theorem up (S : FitLooseLateHold r α c b b' X l l' i E t) (D : Duo r α c e b b' l l') : Up r α c b' X l' t := by
  obtain ⟨f, mf, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, e1, e2⟩ := S.way D
  have tm := S.team D
  obtain ⟨h1, h2, -⟩ := fitLooseRest_ray D.symm X mf s'
  refine ⟨⟨?_, ?_⟩, S.inn', .inl ?_⟩
  · rw [e1]; exact (tm.way_facts (col := w.1.col) (Ξ := X) (D.lead' t).1 mf.1.foll mf.2 s0 s1).2.2.2.1.le
  · rw [e2]; exact (tm.way_facts (col := w.1.col) (Ξ := X) (D.lead' t).1 mf.1.foll mf.2 s0' s1').2.2.2.1.le
  · rw [e2, h1]; exact mul_nonpos_of_nonneg_of_nonpos s0' h2.le

/-- The follower `i` is on its row with its target, or `l'` rests strictly inside. -/
theorem act (S : FitLooseLateHold r α c b b' X l l' i E t) (D : Duo r α c e b b' l l') : ((plc r α c t i).2 = rowOf w.1.col X i ∧ (tgt r α c t i).2 = rowOf w.1.col X i) ∨
    (tgt r α c t l' = plc r α c t l' ∧ (plc r α c t l').1 ≠ b') := by
  have il' : i ≠ l' := fun h => S.mem.1 b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  have gi : fitLooseLateGhost r α c l' i t i = tgt r α c t i := by unfold fitLooseLateGhost; rw [Function.update_of_ne il', Function.update_self]
  obtain ⟨-, h⟩ := S.serve.1.foll i S.mem.1.foll
  rw [gi] at h
  rcases h with ⟨h, h1 | h1⟩ | ⟨-, -, -, β, p, hp, op, e1, e2⟩
  · linarith [S.ceil]
  · exact .inl ⟨h1, by rw [h]; exact h1⟩
  · right
    obtain rfl : β = b' := own_unique hp.1 (D.lead' t).1 ((S.team D).onCol S.mem.1.foll) op S.mem.2
    obtain rfl := (S.team D).lead_one hp (D.lead' t)
    rw [ghost_lead] at e2
    refine ⟨e2, fun h => ?_⟩
    have h1 := (fitLooseRest_ray D.symm X S.mem 1).2.1
    rw [← e1, h, SevenRowGroups.offs_base D.b0'] at h1
    exact lt_irrefl _ h1

/-- **One event** after the call: the state goes on; or both leaders are on their base columns and all followers on their rows, and `l` has not moved; or `l` leaves its base outwards; or a follower `k` has carried out a part of its old target, and nothing else has changed. -/
theorem next (S : FitLooseLateHold r α c b b' X l l' i E t) (D : Duo r α c e b b' l l') :
    FitLooseLateHold r α c b b' X l l' i E (t + 1) ∨
    ((plc r α c (t + 1) l = plc r α c t l) ∧ (∀ β p, Leads (plc r α c (t + 1)) β p → (plc r α c (t + 1) p).1 = β) ∧ ∀ k, Inner w.1.n (plc r α c (t + 1) k).1 → (plc r α c (t + 1) k).2 = rowOf w.1.col X k) ∨
    FitExit r α c b b' X l l' (t + 1) ∨
    ∃ k, i ≠ k ∧ Inner w.1.n (plc r α c t k).1 ∧ (plc r α c (t + 1) k).2 < rowOf w.1.col X k ∧ (tgt r α c (t + 1) k).2 < rowOf w.1.col X k ∧
      ∀ j, j ≠ k → plc r α c (t + 1) j = plc r α c t j ∧ tgt r α c (t + 1) j = tgt r α c t j := by
  have tm := S.team D
  have ord := S.order D
  have il : i ≠ l := fun h => S.mem.1 b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
  have il' : i ≠ l' := fun h => S.mem.1 b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  have ll : l' ≠ l := fun h => D.ne (by
    have h1 := D.lead' t
    rw [h] at h1
    exact (tm.lead_base (D.lead t) h1))
  have sg : ∀ {β k}, Inner w.1.n (plc r α c t k).1 → signalFor w.1.col (plc r α c (t + 1)) β X k = signalFor w.1.col (plc r α c t) β X k := fun hk => by
    unfold signalFor; rw [D.column (t + 1) hk]
  have ne_l : ∀ {k}, Inner w.1.n (plc r α c t k).1 → k ≠ l := fun hk h => hk b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
  have ne_l' : ∀ {k}, Inner w.1.n (plc r α c t k).1 → k ≠ l' := fun hk h => hk b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  have gh : ∀ {τ k}, k ≠ i → k ≠ l' → fitLooseLateGhost r α c l' i τ k = plc r α c τ k := fun h h' => by
    unfold fitLooseLateGhost; rw [Function.update_of_ne h', Function.update_of_ne h]
  have gi : ∀ {τ}, fitLooseLateGhost r α c l' i τ i = tgt r α c τ i := by intro τ; unfold fitLooseLateGhost; rw [Function.update_of_ne il', Function.update_self]
  have gl' : ∀ {τ}, fitLooseLateGhost r α c l' i τ l' = tgt r α c τ l' := ghost_lead
  have ghosts : ∀ {τ} {z : Fin w.1.n → ℝ × ℝ}, z i = tgt r α c τ i → z l' = tgt r α c τ l' → (∀ k, k ≠ i → k ≠ l' → z k = plc r α c τ k) → z = fitLooseLateGhost r α c l' i τ := fun h1 h2 h3 => funext fun k => by
    by_cases h : k = i
    · rw [h, h1, gi]
    by_cases h' : k = l'
    · rw [h', h2, gl']
    · rw [h3 k h h', gh h h']
  obtain ⟨hue, -, -⟩ := id S.serve.1
  obtain ⟨j, hj⟩ := fit_event D t
  have mem := mem_next D S.mem
  -- nothing changes
  have same : plc r α c (t + 1) = plc r α c t → tgt r α c (t + 1) = tgt r α c t → FitLooseLateHold r α c b b' X l l' i E (t + 1) := fun h1 h2 => by
    have h3 : fitLooseLateGhost r α c l' i (t + 1) = fitLooseLateGhost r α c l' i t := by unfold fitLooseLateGhost; rw [h1, h2]
    exact ⟨mem, by rw [h1]; exact S.ceil, by rw [h1]; exact S.inn', by rw [h1, h3]; exact S.serve, by rw [h1, h2]; exact S.rows, by rw [h1, h2]; exact S.rest, by rw [h1, h2]; exact S.top⟩
  have top' : j ≠ l → (∃ g, Mem (plc r α c (t + 1)) b g ∧ ∃ s s' : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ s' ∧ s' ≤ 1) ∧ plc r α c (t + 1) l = onWay b X (signalFor w.1.col (plc r α c (t + 1)) b X g) s ∧
      tgt r α c (t + 1) l = onWay b X (signalFor w.1.col (plc r α c (t + 1)) b X g) s') ∨ (plc r α c (t + 1) l = (b, X) ∧ 0 < offs b (tgt r α c (t + 1) l).1 ∧ (tgt r α c (t + 1) l).2 = X) := fun h => by
    rw [(hj l h.symm).1, (hj l h.symm).2]
    rcases S.top with ⟨g, hg, s, s', h⟩ | h
    · exact .inl ⟨g, mem_next D hg, s, s', by rw [sg hg.1]; exact h⟩
    · exact .inr h
  obtain ⟨p₀, -, fp₀, -, op₀, -, -⟩ := tm.served_two (D.lead t).1
  have rayl : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ Own b (plc r α c t f).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ plc r α c t l = onWay b X (signalFor w.1.col (plc r α c t) b X f) s := by
    rcases S.top with ⟨g, hg, s, s', ⟨s0, s1⟩, -, h, -⟩ | ⟨h, -⟩
    · exact ⟨g, hg.1.foll, hg.2, s, s0, s1, h⟩
    · exact ⟨p₀, fp₀, op₀, 0, le_rfl, zero_le_one, by rw [onWay_zero, h]⟩
  have rays : ∀ β p, Leads (plc r α c t) β p → ∃ f, Foll w.1.n (plc r α c t f).1 ∧ Own β (plc r α c t f).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ plc r α c t p = onWay β X (signalFor w.1.col (plc r α c t) β X f) s := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact rayl
    · obtain ⟨f, mf, s, s', ⟨s0, s1⟩, -, h1, -⟩ := S.way D
      exact ⟨f, mf.1.foll, mf.2, s, s0, s1, h1⟩
  -- an event of `i` or `l'`
  have close : j ≠ l → (∀ k, k ≠ i → k ≠ l' → plc r α c (t + 1) k = plc r α c t k ∧ tgt r α c (t + 1) k = tgt r α c t k) → Team (plc r α c (t + 1)) w.1.col e →
      InOrder w.1.col (plc r α c (t + 1)) (fitLooseLateGhost r α c l' i (t + 1)) X → FitLooseLateHold r α c b b' X l l' i E (t + 1) ∨
      ((plc r α c (t + 1) l = plc r α c t l) ∧ (∀ β p, Leads (plc r α c (t + 1)) β p → (plc r α c (t + 1) p).1 = β) ∧ ∀ k, Inner w.1.n (plc r α c (t + 1) k).1 → (plc r α c (t + 1) k).2 = rowOf w.1.col X k) := fun jl ho tm' o' => by
    have rows : ∀ k, i ≠ k → Inner w.1.n (plc r α c (t + 1) k).1 → (plc r α c (t + 1) k).2 = rowOf w.1.col X k ∧ (tgt r α c (t + 1) k).2 ≤ rowOf w.1.col X k := fun k ik hk => by
      have hk := D.inner t hk
      rw [(ho k ik.symm (ne_l' hk)).1, (ho k ik.symm (ne_l' hk)).2]; exact S.rows k ik hk
    have act : (plc r α c (t + 1) i).2 = rowOf w.1.col X i ∨ (plc r α c (t + 1) l').1 ≠ b' := by
      rcases S.act D with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        rcases D.one t i with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
        · rw [e1, SevenOver.part_snd, h1, h2]; ring
        · rw [e1]; exact h1
      · right
        rcases D.one t l' with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
        · rw [e1, h1, mix_self]; exact h2
        · rw [e1]; exact h2
    have ceil : (plc r α c (t + 1) i).2 ≤ X - 1 := by
      refine le_next D S.ceil ?_
      rcases S.serve.1.foll i S.mem.1.foll with ⟨-, ⟨h, -⟩ | ⟨-, h, -⟩⟩
      · rw [← gi, h]; exact S.ceil
      · rw [← gi]; exact h.trans S.ceil
    have rays' : ∀ β p, Leads (plc r α c (t + 1)) β p → ∃ f, Foll w.1.n (plc r α c (t + 1) f).1 ∧ Own β (plc r α c (t + 1) f).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ plc r α c (t + 1) p = onWay β X (signalFor w.1.col (plc r α c (t + 1)) β X f) s := fun β p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨f, hf, of, s, s0, s1, h⟩ := rayl
        have hf' := inner_of tm hf
        exact ⟨f, (D.inner (t + 1) hf').foll, by rw [D.column (t + 1) hf']; exact of, s, s0, s1, by rw [sg hf', (hj p jl.symm).1]; exact h⟩
      · obtain ⟨f, mf, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, h1, h2⟩ := S.way D
        have mf' := mem_next D mf
        rcases D.one t p with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
        · refine ⟨f, mf'.1.foll, mf'.2, s + γ * (s' - s), ?_, ?_, by rw [sg mf.1, e1, h1, h2, mix_onWay]⟩
          · nlinarith [mul_nonneg g0 s0', mul_nonneg (sub_nonneg.2 g1) s0]
          · nlinarith [mul_nonneg g0 (sub_nonneg.2 s1'), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 s1)]
        · exact ⟨f, mf'.1.foll, mf'.2, s, s0, s1, by rw [sg mf.1, e1]; exact h1⟩
    rcases fitLooseLate_split (i := i) tm' (by
        obtain ⟨f, f', hf, hf', hc⟩ := hue
        exact ⟨f, f', (D.inner (t + 1) (inner_of tm hf)).foll, (D.inner (t + 1) (inner_of tm hf')).foll, hc⟩) (D.lead' (t + 1)) rays' (fun k ik hk => (rows k ik (inner_of tm' hk)).1) act o' with h | ⟨h1, h2⟩
    · refine .inl ⟨mem, ceil, fit_inn tm' D.even o' (D.lead' _), h, rows, fun k hk => ?_, top' jl⟩
      obtain ⟨⟨ik, hk'⟩, h3⟩ := S.rest k hk
      obtain ⟨h4, h5⟩ := ho k ik.symm (ne_l' hk')
      exact ⟨⟨ik, D.inner _ hk'⟩, by rw [h4, h5, h3]⟩
    · exact .inr ⟨(hj l jl.symm).1, h1, fun k hk => h2 k hk.foll⟩
  by_cases jl : j = l
  · subst jl
    have rows' : ∀ k, i ≠ k → Inner w.1.n (plc r α c (t + 1) k).1 → (plc r α c (t + 1) k).2 = rowOf w.1.col X k ∧ (tgt r α c (t + 1) k).2 ≤ rowOf w.1.col X k := fun k ik hk => by
      have hk := D.inner t hk
      rw [(hj k (ne_l hk)).1, (hj k (ne_l hk)).2]; exact S.rows k ik hk
    have rest' : ∀ k, E k → (i ≠ k ∧ Inner w.1.n (plc r α c (t + 1) k).1) ∧ tgt r α c (t + 1) k = plc r α c (t + 1) k := fun k hk => by
      obtain ⟨⟨ik, hk'⟩, h3⟩ := S.rest k hk
      exact ⟨⟨ik, D.inner _ hk'⟩, by rw [(hj k (ne_l hk')).1, (hj k (ne_l hk')).2, h3]⟩
    have ceil' : (plc r α c (t + 1) i).2 ≤ X - 1 := by rw [(hj i il).1]; exact S.ceil
    have inn' : offs b' (plc r α c (t + 1) l').1 ≤ 0 := by rw [(hj l' ll).1]; exact S.inn'
    rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, h0, e1, hT⟩
    · rcases S.top with ⟨g, hg, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, h1, h2⟩ | h
      · have hz : plc r α c (t + 1) j = onWay b X (signalFor w.1.col (plc r α c t) b X g) (s + γ * (s' - s)) := by rw [e1, h1, h2, mix_onWay]
        have a0 : 0 ≤ s + γ * (s' - s) := by nlinarith [mul_nonneg g0 s0', mul_nonneg (sub_nonneg.2 g1) s0]
        have a1 : s + γ * (s' - s) ≤ 1 := by nlinarith [mul_nonneg g0 (sub_nonneg.2 s1'), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 s1)]
        have tm' : Team (plc r α c (t + 1)) w.1.col e := SevenLastMono.team_in D (by
          obtain ⟨h3, h4, -⟩ := fitLooseRest_ray D X hg (s + γ * (s' - s))
          rw [hz, h3]; exact mul_nonpos_of_nonneg_of_nonpos a0 h4.le) inn'
        have h3 := fitLooseLate_slide tm tm' D.ne (D.lead t) (D.lead _) (D.lead' t) (D.lead' _) ll (fun β p hp => D.third hp) (fun β p hp => D.third hp) S.mem.2 (fun k ik hk => (S.rows k ik (inner_of tm hk)).1)
          S.serve.1 S.serve.2 hg.1.foll hg.2 a0 a1 (fun k hk => (hj k hk).1) hz
        rw [ghosts (τ := t + 1) (z := Function.update (fitLooseLateGhost r α c l' i t) j (plc r α c (t + 1) j)) (by rw [Function.update_of_ne il, gi, (hj i il).2]) (by rw [Function.update_of_ne ll, gl', (hj l' ll).2]) (fun k hk hk' => by
          by_cases kj : k = j
          · rw [kj, Function.update_self]
          · rw [Function.update_of_ne kj, gh hk hk', (hj k kj).1])] at h3
        exact .inl ⟨mem, ceil', inn', h3, rows', rest', .inl ⟨g, mem_next D hg, _, s', ⟨a0, a1⟩, ⟨s0', s1'⟩, by rw [sg hg.1]; exact hz, by rw [sg hg.1, e2]; exact h2⟩⟩
      · have F : FitTop r α c b X j t := ⟨h.1, .inr h.2⟩
        rcases F.move D g0 e1 e2 with ⟨h1, -⟩ | ⟨h1, h2, h3⟩
        · refine .inl (same (funext fun k => ?_) (funext fun k => ?_))
          · by_cases kj : k = j
            · rw [kj, h1]
            · exact (hj k kj).1
          · by_cases kj : k = j
            · rw [kj, e2]
            · exact (hj k kj).2
        · have ip : i ≠ p₀ := fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol fp₀) op₀ (by rw [← h]; exact S.mem.2))
          have h4 := rowOf_le w.1.col X p₀
          have h5 := D.inner (t + 1) (inner_of tm fp₀)
          obtain ⟨h6, h7⟩ := rows' p₀ ip h5
          exact .inr (.inr (.inl ⟨h1, ⟨h2, h3⟩, inn', p₀, h5, by linarith, by linarith⟩))
    · have o' := fit_turn tm ord (gh il.symm ll.symm) hT
      rcases fitLooseLate_split (i := i) tm hue (D.lead' t) rays (fun k ik hk => (S.rows k ik (inner_of tm hk)).1) ((S.act D).imp And.left And.right) o' with ⟨h, -⟩ | ⟨h1, h2⟩
      · obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', h1, h2, -⟩ := h.lead b j (D.lead t)
        rw [Function.update_self] at h2
        have hf' := inner_of tm hf
        have h3 : fitLooseLateGhost r α c l' i t = fitLooseLateGhost r α c l' i (t + 1) := ghosts (by rw [gi, (hj i il).2]) (by rw [gl', (hj l' ll).2]) fun k hk hk' => by rw [gh hk hk', e1]
        exact .inl ⟨mem, ceil', inn', by rw [← h3, e1]; exact S.serve, rows', rest', .inl ⟨f, mem_next D ⟨hf', of⟩, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, by rw [sg hf', e1]; exact h1, by rw [sg hf']; exact h2⟩⟩
      · exact .inr (.inl ⟨by rw [e1], by rw [e1]; exact h1, by rw [e1]; exact fun k hk => h2 k hk.foll⟩)
  by_cases act : j = i ∨ j = l'
  · have gj : fitLooseLateGhost r α c l' i t j = tgt r α c t j := by rcases act with rfl | rfl; exacts [gi, gl']
    have others : ∀ k, k ≠ i → k ≠ l' → plc r α c (t + 1) k = plc r α c t k ∧ tgt r α c (t + 1) k = tgt r α c t k := fun k hk hk' => hj k (fun h => by
      subst h; exact act.elim hk hk')
    rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, h0, e1, hT⟩
    · obtain ⟨tm', o'⟩ := Service.inOrder_move tm ord g0 g1 (by rw [gj]; exact e1) fun k hk => (hj k hk).1
      have g : tgt r α c (t + 1) = tgt r α c t := funext fun k => by
        by_cases hk : k = j
        · rw [hk, e2]
        · exact (hj k hk).2
      refine (close jl others tm' ?_).imp id Or.inl
      rw [← ghosts (τ := t + 1) (z := fitLooseLateGhost r α c l' i t) (by rw [gi, g]) (by rw [gl', g]) (fun k hk hk' => by rw [gh hk hk', (others k hk hk').1])]
      exact o'
    · have o' := fit_turn tm ord (by rw [gj]; exact h0) hT
      refine (close jl others (by rw [e1]; exact tm) ?_).imp id Or.inl
      rw [← ghosts (τ := t + 1) (z := Function.update (fitLooseLateGhost r α c l' i t) j (tgt r α c (t + 1) j)) ?_ ?_ ?_, e1]
      · exact o'
      · by_cases h : i = j
        · rw [← h, Function.update_self]
        · rw [Function.update_of_ne h, gi, (hj i h).2]
      · by_cases h : l' = j
        · rw [← h, Function.update_self]
        · rw [Function.update_of_ne h, gl', (hj l' h).2]
      · intro k hk hk'
        rw [Function.update_of_ne (fun h => by subst h; exact act.elim hk hk'), gh hk hk', e1]
  push Not at act
  obtain ⟨ji, jl'⟩ := act
  have fj : Inner w.1.n (plc r α c t j).1 := by
    rcases tm.foll_or (j := j) with h | ⟨β, h⟩
    · exact inner_of tm h
    · rcases D.third h with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h jl
      · exact absurd h jl'
  obtain ⟨rj, tj⟩ := S.rows j ji.symm fj
  have still : plc r α c (t + 1) j = plc r α c t j → tgt r α c (t + 1) j = tgt r α c t j → FitLooseLateHold r α c b b' X l l' i E (t + 1) := fun h1 h2 => same
    (funext fun k => by
      by_cases kj : k = j
      · rw [kj, h1]
      · exact (hj k kj).1)
    (funext fun k => by
      by_cases kj : k = j
      · rw [kj, h2]
      · exact (hj k kj).2)
  rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, h0, e1, hT⟩
  · by_cases hs : plc r α c (t + 1) j = plc r α c t j
    · exact .inl (still hs e2)
    have c1 := D.column (t + 1) fj
    have c2 := SevenLastInsideOld.tgt_fst D fj
    have lt : (tgt r α c t j).2 < rowOf w.1.col X j := lt_of_le_of_ne tj fun h => hs (by rw [e1, show tgt r α c t j = plc r α c t j from Prod.ext c2 (h.trans rj.symm), mix_self])
    refine .inr (.inr (.inr ⟨j, ji.symm, fj, lt_of_le_of_ne (le_next D rj.le tj) fun h => hs (Prod.ext c1 (h.trans rj.symm)), by rw [e2]; exact lt, hj⟩))
  · have o' := fit_turn tm ord (gh ji jl') hT
    rcases fitLooseLate_split (i := i) tm hue (D.lead' t) rays (fun k ik hk => (S.rows k ik (inner_of tm hk)).1) ((S.act D).imp And.left And.right) o' with ⟨h, -⟩ | ⟨h1, h2⟩
    · left
      refine still (by rw [e1]) ?_
      obtain ⟨h1, h2⟩ := h.foll j fj.foll
      rw [Function.update_self] at h1 h2
      rw [h0]
      rcases h2 with ⟨h2, -⟩ | ⟨h2, h3, -⟩
      · exact h2
      · exact Prod.ext h1 (le_antisymm h3 (by rw [rj]; exact h2))
    · exact .inr (.inl ⟨by rw [e1], by rw [e1]; exact h1, by rw [e1]; exact fun k hk => h2 k hk.foll⟩)

end FitLooseLateHold

end event

/-! ## 3. An old target has been carried out -/

section sunk

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLastManyEight (mix_lt)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (Up)
open SevenLastHomeInStray (Alone Blank alone_ends look_cases mem_next)
open SevenLastHomeInCrestEight (lostEpochs not_both)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k o : Fin w.1.n} {t T N J : ℕ} {E : Fin w.1.n → Prop}

/-- **Both leaders are on their base columns and a move is pending**: every follower but at most one (`o`) is within `1/4` of its row for `X`; and a follower that is at most `1/4` under its row has its target under its row, or the target of `l` is strictly inside. -/
def FitLooseLateHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t l).1 = b ∧ (plc r α c t l').1 = b') ∧ (∃ o, ∀ j, o ≠ j → Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) ∧
    ((∃ k, Inner w.1.n (plc r α c t k).1 ∧ rowOf w.1.col X k - 1 / 4 ≤ (plc r α c t k).2 ∧ (tgt r α c t k).2 < rowOf w.1.col X k) ∨ offs b (tgt r α c t l).1 < 0)

/-- **Whichever robot is left out, two followers of one half are in `E`.** -/
def FitLooseLateSteady (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (E : Fin w.1.n → Prop) (t : ℕ) : Prop :=
  ∀ o, ∃ p q, p ≠ q ∧ (o ≠ p ∧ o ≠ q) ∧ (E p ∧ E q) ∧ ∃ β, (β = b ∨ β = b') ∧ Mem (plc r α c t) β p ∧ Mem (plc r α c t) β q

theorem FitLooseLateSteady.at (S : FitLooseLateSteady r α c b b' E t) (D : Duo r α c e b b' l l') (t' : ℕ) : FitLooseLateSteady r α c b b' E t' := fun o => by
  obtain ⟨p, q, pq, oo, ee, β, hβ, mp, mq⟩ := S o
  exact ⟨p, q, pq, oo, ee, β, hβ, ⟨D.inner _ mp.1, by rw [D.column t' mp.1]; exact mp.2⟩, ⟨D.inner _ mq.1, by rw [D.column t' mq.1]; exact mq.2⟩⟩

/-- **The follower `k` is under its row for `X`, with its target**; the followers in `E` rest exactly on their rows for `X`, and two of them are in one half whichever robot is left out.  Nothing is asked of the other followers. -/
structure FitLooseLateSunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (k : Fin w.1.n) (E : Fin w.1.n → Prop) (t : ℕ) : Prop where
  inn : Inner w.1.n (plc r α c t k).1
  low : (plc r α c t k).2 < rowOf w.1.col X k ∧ (tgt r α c t k).2 < rowOf w.1.col X k
  rest : ∀ j, E j → Inner w.1.n (plc r α c t j).1 ∧ (plc r α c t j).2 = rowOf w.1.col X j ∧ tgt r α c t j = plc r α c t j
  two : FitLooseLateSteady r α c b b' E t

namespace FitLooseLateSunk

theorem ne (S : FitLooseLateSunk r α c b b' X k E t) {j : Fin w.1.n} (hj : E j) : k ≠ j := fun h => by
  subst h
  have h1 := S.low.1
  rw [(S.rest k hj).2.1] at h1
  exact lt_irrefl _ h1

/-- Every robot but `k` sees no level, unless the state is `FitLooseLateHome`. -/
theorem blank (S : FitLooseLateSunk r α c b b' X k E t) (D : Duo r α c e b b' l l') (U : Up r α c b' X l' t) (tm : Team (plc r α c t) w.1.col e) (no : ¬ FitLooseLateHome r α c b b' X l l' t) (ko : k ≠ o) :
    Blank (plc r α c t) w.1.col o := by
  obtain ⟨p, q, pq, ⟨op, oq⟩, ⟨ep, eq⟩, β, hβ, mp, mq⟩ := S.two o
  have bb : Base w.1.n β := by rcases hβ with rfl | rfl; exacts [(D.lead t).1, (D.lead' t).1]
  refine fitLooseLate_blank tm D.even (D.lead' t) U.high.1 mp.1.foll mq.1.foll pq op oq ⟨β, bb, mp.2, mq.2⟩ (S.rest p ep).2.1 (S.rest q eq).2.1 S.inn.foll ko.symm S.low.1 fun ⟨h1, h2⟩ => no
    ⟨⟨h1 b l (D.lead t), h1 b' l' (D.lead' t)⟩, ⟨o, fun j oj hj => h2 j oj hj.foll⟩, .inl ⟨k, S.inn, ?_, S.low.2⟩⟩
  have h3 := (abs_le.1 (h2 k ko.symm S.inn.foll)).1
  unfold gap at h3
  linarith

/-- **A look of `k` keeps it under its row**, unless the state is `FitLooseLateHome`. -/
theorem look (S : FitLooseLateSunk r α c b b' X k E t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (A : Alone r α c k t) (no : ¬ FitLooseLateHome r α c b b' X l l' t) (hl : r.Looks t k) :
    (tgt r α c (t + 1) k).2 < rowOf w.1.col X k := by
  have D := O.duo
  rcases look_cases O n8 ht A S.inn hl with h | ⟨tm, home | ⟨h, -⟩⟩
  · rw [h]; exact S.low.1
  swap
  · exact h.trans_lt S.low.1
  obtain ⟨h0, -, hT⟩ := D.look hl
  rcases SevenLastDown.look_why tm D.even S.inn.foll hT home with h | ⟨a, Ξ, V, γ, s, g0, g1, ez, hs⟩
  · rw [h]; exact S.low.1
  obtain ⟨p, q, pq, ⟨kp, kq⟩, ⟨ep, eq⟩, β, hβ, mp, mq⟩ := S.two k
  have gp : ∀ {j}, E j → gap w.1.col (plc r α c t) Ξ j = X - Ξ := fun hj => by
    unfold gap; rw [(S.rest _ hj).2.1]; unfold rowOf row; ring
  have nb : ¬ (X - Ξ < 0) ∧ ¬ (0 < X - Ξ) := by
    have h : ¬ (gap w.1.col (plc r α c t) Ξ p < 0 ∧ gap w.1.col (plc r α c t) Ξ q < 0) ∧ ¬ (0 < gap w.1.col (plc r α c t) Ξ p ∧ 0 < gap w.1.col (plc r α c t) Ξ q) := by
      rcases hβ with rfl | rfl
      · exact not_both tm D.even (D.lead t).1 (D.lead' t).1 D.ne mp mq pq kp.symm kq.symm V
      · exact not_both tm D.even (D.lead' t).1 (D.lead t).1 D.ne.symm mp mq pq kp.symm kq.symm V
    rw [gp ep, gp eq] at h
    exact ⟨fun h' => h.1 ⟨h', h'⟩, fun h' => h.2 ⟨h', h'⟩⟩
  obtain rfl : Ξ = X := by linarith [not_lt.1 nb.1, not_lt.1 nb.2]
  have own := abs_le.1 V.own.1
  have low := S.low.1
  by_cases ha : a = w.1.col k
  · subst ha
    refine absurd ⟨⟨home b l (D.lead t), home b' l' (D.lead' t)⟩, ⟨k, fun j kj hj => (V.others j kj.symm hj.foll).1⟩, .inl ⟨k, S.inn, ?_, S.low.2⟩⟩ no
    unfold rowOf
    linarith [own.1]
  · have s4 : s ≤ 1 / 4 := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
    have hr : rk (palette w.1.col) a ≠ rk (palette w.1.col) (w.1.col k) := fun h => ha (rk_eq_of_mem V.mem (mem_palette _ _) h)
    unfold rowOf at low ⊢
    unfold row at low own ez ⊢
    rcases Nat.lt_or_gt_of_ne hr with h | h
    · have h : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col k) := by exact_mod_cast h
      linarith [own.1]
    · have h : (rk (palette w.1.col) (w.1.col k) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h
      rw [ez]
      exact mix_lt g0 g1 low (by linarith)

/-- **One event** keeps the state, unless it is `FitLooseLateHome`. -/
theorem next (S : FitLooseLateSunk r α c b b' X k E t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (A : Alone r α c k t) (no : ¬ FitLooseLateHome r α c b b' X l l' t) : FitLooseLateSunk r α c b b' X k E (t + 1) := by
  have D := O.duo
  refine ⟨D.inner _ S.inn, ?_, fun j hj => ?_, S.two.at D _⟩
  · rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · refine ⟨?_, by rw [e2]; exact S.low.2⟩
      rw [e1, SevenOver.part_snd]
      exact mix_lt g0 g1 S.low.1 S.low.2
    · exact ⟨by rw [e1]; exact S.low.1, S.look O n8 ht A no hl⟩
  · obtain ⟨h1, h2, h3⟩ := S.rest j hj
    have h4 : plc r α c (t + 1) j = plc r α c t j := by
      rcases D.one t j with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, h3, mix_self]
      · rw [e1]
    exact ⟨D.inner _ h1, by rw [h4]; exact h2, by rw [A.stay j (S.ne hj) h1, h4, h3]⟩

/-- **From there the start ends in time**, unless the state `FitLooseLateHome` comes. -/
theorem ends (S : FitLooseLateSunk r α c b b' X k E t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (U : Up r α c b' X l' t) (inn : offs b (plc r α c t l).1 ≤ 0) (no : ∀ τ, t ≤ τ → τ ≤ T → ¬ FitLooseLateHome r α c b b' X l l' τ)
    (hE : r.EpochsBetween (lostEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨p, -, -, -, ⟨ep, -⟩, -⟩ := S.two k
  refine alone_ends O hH hN hJ (i := k) (k := p) (V := X) (fun τ => t ≤ τ ∧ FitLooseLateSunk r α c b b' X k E τ) S.inn (S.rest p ep).1 (S.ne ep) (fun τ _ h => ?_) (fun τ hτ h U' tm o ko => h.2.blank D U' tm (no τ h.1 hτ) ko)
    (fun τ hτ h A => ⟨by omega, h.2.next O n8 hτ A (no τ h.1 hτ)⟩) ⟨le_rfl, S⟩ U (fun h => by linarith) hE
  obtain ⟨h1, h2, h3⟩ := h.2.rest p ep
  have h4 := rowOf_le w.1.col X p
  exact ⟨p, h1, by linarith, by rw [h3]; linarith⟩

end FitLooseLateSunk

end sunk

/-! ## 4. The late state -/

section late

open Service (InOrder)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenSeenService (halfOf mem_half)
open SevenRowGroups (offs_base)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (Up)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInFit (FitExit)
open SevenLastHomeInFitLooseRest (FitLooseRestSet FitLooseRestLate fitLooseRest_ray)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {t v T N J : ℕ} {A : Prop}

/-- **Two followers beside `i` have old targets, and one of them is in the half of `l`.** -/
def FitLooseLateMany (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (i : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ k k', k ≠ k' ∧ (i ≠ k ∧ i ≠ k') ∧ Mem (plc r α c t) b k ∧ Inner w.1.n (plc r α c t k').1 ∧ (tgt r α c t k).2 < (plc r α c t k).2 ∧ (tgt r α c t k').2 < (plc r α c t k').2

/-- If not, enough followers rest: each half has three followers or more. -/
theorem fitLooseLate_steady (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n) (mi : Mem (plc r α c t) b' i)
    (sink : ∀ k, i ≠ k → Inner w.1.n (plc r α c t k).1 → (tgt r α c t k).2 ≤ (plc r α c t k).2) (many : ¬ FitLooseLateMany r α c b i t) :
    FitLooseLateSteady r α c b b' (fun k => (i ≠ k ∧ Inner w.1.n (plc r α c t k).1) ∧ tgt r α c t k = plc r α c t k) t := fun o => by
  have apart : ∀ {k}, Mem (plc r α c t) b k → ¬ Mem (plc r α c t) b' k := fun h h' => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol h.1.foll) h.2 h'.2)
  have ne : ∀ {k}, Mem (plc r α c t) b k → i ≠ k := fun h h' => by subst h'; exact apart h mi
  have mem : ∀ {β k}, k ∈ halfOf (plc r α c t) β → Mem (plc r α c t) β k := fun h => ⟨inner_of tm (mem_half.1 h).1, (mem_half.1 h).2⟩
  have rest : ∀ {k}, i ≠ k → Inner w.1.n (plc r α c t k).1 → ¬ (tgt r α c t k).2 < (plc r α c t k).2 → (i ≠ k ∧ Inner w.1.n (plc r α c t k).1) ∧ tgt r α c t k = plc r α c t k := fun ik hk h =>
    ⟨⟨ik, hk⟩, Prod.ext (SevenLastInsideOld.tgt_fst D hk) (le_antisymm (sink _ ik hk) (not_lt.1 h))⟩
  have c1 : 3 ≤ (halfOf (plc r α c t) b).card := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  have c2 : 3 ≤ (halfOf (plc r α c t) b').card := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
  have two : ∀ {β} (d : Fin w.1.n), 3 ≤ (halfOf (plc r α c t) β).card → ∃ p q, p ≠ q ∧ (d ≠ p ∧ d ≠ q) ∧ Mem (plc r α c t) β p ∧ Mem (plc r α c t) β q := fun {β} d h => by
    have h1 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) β) (a := d)
    obtain ⟨p, hp, q, hq, pq⟩ := Finset.one_lt_card.1 (show 1 < ((halfOf (plc r α c t) β).erase d).card by omega)
    exact ⟨p, q, pq, ⟨(Finset.ne_of_mem_erase hp).symm, (Finset.ne_of_mem_erase hq).symm⟩, mem (Finset.mem_of_mem_erase hp), mem (Finset.mem_of_mem_erase hq)⟩
  by_cases old : ∃ k, Mem (plc r α c t) b k ∧ (tgt r α c t k).2 < (plc r α c t k).2
  · obtain ⟨k, mk, hk⟩ := old
    have others : ∀ {j}, i ≠ j → k ≠ j → Inner w.1.n (plc r α c t j).1 → (i ≠ j ∧ Inner w.1.n (plc r α c t j).1) ∧ tgt r α c t j = plc r α c t j := fun ij kj hj =>
      rest ij hj fun h => many ⟨k, _, kj, ⟨ne mk, ij⟩, mk, hj, hk, h⟩
    by_cases ho : Mem (plc r α c t) b o
    · obtain ⟨p, q, pq, ⟨ip, iq⟩, mp, mq⟩ := two i c2
      have nk : ∀ {d j}, Mem (plc r α c t) b d → Mem (plc r α c t) b' j → d ≠ j := fun h h' h'' => by subst h''; exact apart h h'
      exact ⟨p, q, pq, ⟨nk ho mp, nk ho mq⟩, ⟨others ip (nk mk mp) mp.1, others iq (nk mk mq) mq.1⟩, b', .inr rfl, mp, mq⟩
    · obtain ⟨p, q, pq, ⟨kp, kq⟩, mp, mq⟩ := two k c1
      exact ⟨p, q, pq, ⟨fun h => ho (by rw [h]; exact mp), fun h => ho (by rw [h]; exact mq)⟩, ⟨others (ne mp) kp mp.1, others (ne mq) kq mq.1⟩, b, .inl rfl, mp, mq⟩
  · obtain ⟨p, q, pq, oo, mp, mq⟩ := two o c1
    exact ⟨p, q, pq, oo, ⟨rest (ne mp) mp.1 fun h => old ⟨p, mp, h⟩, rest (ne mq) mq.1 fun h => old ⟨q, mq, h⟩⟩, b, .inl rfl, mp, mq⟩

/-- **What follows the right call**: `l'` is at the signal point and `i` at its target, and a follower beside `i` has an old target, or `l` is on its way on its ray.  If not `FitLooseLateMany`, the start is over in time, unless the state `FitLooseLateHome` comes. -/
theorem fitLooseLate_call (S : FitLooseRestSet r α c b b' X A l l' i v) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hue : ∃ f f', Inner w.1.n (plc r α c v f).1 ∧ Inner w.1.n (plc r α c v f').1 ∧ w.1.col f ≠ w.1.col f')
    (at_ : plc r α c v l' = tgt r α c v l') (hi : tgt r α c v i = plc r α c v i)
    (pend : (∃ k, i ≠ k ∧ Inner w.1.n (plc r α c v k).1 ∧ (tgt r α c v k).2 < (plc r α c v k).2) ∨ (tgt r α c v l ≠ plc r α c v l ∧ offs b (tgt r α c v l).1 ≤ 0))
    (many : ¬ FitLooseLateMany r α c b i v) (no : ∀ τ, v ≤ τ → τ ≤ T → ¬ FitLooseLateHome r α c b b' X l l' τ) (hE : r.EpochsBetween (lostEpochs J N + 1) v T) : False := by
  have D := O.duo
  have tm := S.team D
  have il' : i ≠ l' := fun h => S.mem.1 b' (D.lead' v).1 (by rw [h]; exact (D.lead' v).2)
  obtain ⟨u, Ep, hE⟩ := hE
  have uT := epochs_le hE
  have E2 : r.EpochsBetween (N + 2) u T := epochs_fewer hE (by unfold lostEpochs; omega)
  obtain ⟨E, hEd⟩ : ∃ E : Fin w.1.n → Prop, E = fun k => (i ≠ k ∧ Inner w.1.n (plc r α c v k).1) ∧ tgt r α c v k = plc r α c v k := ⟨_, rfl⟩
  have two : FitLooseLateSteady r α c b b' E v := by
    rw [hEd]
    exact fitLooseLate_steady D tm n8 S.mem (fun k ik hk => by rw [(S.rows k ik hk).1]; exact (S.rows k ik hk).2) many
  have start : FitLooseLateHold r α c b b' X l l' i E v := by
    have g : fitLooseLateGhost r α c l' i v = plc r α c v := by
      unfold fitLooseLateGhost
      rw [hi, ← at_, Function.update_eq_self, Function.update_eq_self]
    have off : (plc r α c v l').1 ≠ b' := fun h => by
      have h1 := (fitLooseRest_ray D.symm X S.mem 1).2.1
      rw [← S.aim, ← at_, h, offs_base D.b0'] at h1
      exact lt_irrefl _ h1
    refine ⟨S.mem, S.ceil.1, S.inn' D, ?_, S.rows, fun k hk => by rw [hEd] at hk; exact hk, S.top.imp (fun ⟨g, hg, s, s', h1, h2, h3, h4, _⟩ => ⟨g, hg, s, s', h1, h2, h3, h4⟩) id⟩
    rw [g]
    refine (fitLooseLate_split (i := i) tm ?_ (D.lead' v) (fun β p hp => ?_) (fun k ik hk => (S.rows k ik (inner_of tm hk)).1) (.inr off) (S.order D hue at_)).resolve_right fun h => off (h.1 b' l' (D.lead' v))
    · obtain ⟨f, f', hf, hf', hc⟩ := hue
      exact ⟨f, f', hf.foll, hf'.foll, hc⟩
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact S.ray D
      · obtain ⟨s, s0, s1, h⟩ := S.way
        exact ⟨i, S.mem.1.foll, S.mem.2, s, s0, s1, h⟩
  -- the ways out that end the start
  have step : ∀ τ, v ≤ τ → τ < u → FitLooseLateHold r α c b b' X l l' i E τ → FitLooseLateHold r α c b b' X l l' i E (τ + 1) ∨
      ((plc r α c (τ + 1) l = plc r α c τ l) ∧ (∀ β p, Leads (plc r α c (τ + 1)) β p → (plc r α c (τ + 1) p).1 = β) ∧ ∀ k, Inner w.1.n (plc r α c (τ + 1) k).1 → (plc r α c (τ + 1) k).2 = rowOf w.1.col X k) := fun τ h1 h2 K => by
    rcases K.next D with h | h | F | ⟨k, ik, hk, k1, k2, hj⟩
    · exact .inl h
    · exact .inr h
    · exact (F.ends O hH hN (epochs_earlier (by omega) E2)).elim
    exfalso
    have a1 := hj l (fun h => hk b (D.lead τ).1 (by rw [← h]; exact (D.lead τ).2))
    have a2 := hj l' (fun h => hk b' (D.lead' τ).1 (by rw [← h]; exact (D.lead' τ).2))
    have U := K.up D
    refine FitLooseLateSunk.ends (k := k) (E := E) (t := τ + 1) ⟨D.inner _ hk, ⟨k1, k2⟩, fun j hj' => ?_, two.at D _⟩ O n8 hH hN hJ ⟨by rw [a2.1, a2.2]; exact U.high, by rw [a2.1]; exact U.inn, by rw [a2.1, a2.2]; exact U.way⟩
      (by rw [a1.1]; exact K.inn D) (fun σ s1 s2 => no σ (by omega) s2) (epochs_earlier (by omega) hE)
    obtain ⟨⟨ij, hj1⟩, hj2⟩ := K.rest j hj'
    have hj3 := (K.rows j ij hj1).1
    have h4 : plc r α c (τ + 1) j = plc r α c τ j := by
      rcases D.one τ j with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, hj2, mix_self]
      · rw [e1]
    have jk : j ≠ k := fun h => by
      subst h
      rw [h4, hj3] at k1
      exact lt_irrefl _ k1
    exact ⟨D.inner _ hj1, by rw [h4]; exact hj3, by rw [(hj j jk).2, h4, hj2]⟩
  have flat : ∀ {τ}, (∀ k, Inner w.1.n (plc r α c τ k).1 → (plc r α c τ k).2 = rowOf w.1.col X k) → ∀ j, i ≠ j → Inner w.1.n (plc r α c τ j).1 → |gap w.1.col (plc r α c τ) X j| ≤ 1 / 4 := fun h j _ hj => by
    unfold gap; rw [h j hj, sub_self, abs_zero]; norm_num
  by_cases old : ∃ k, i ≠ k ∧ Inner w.1.n (plc r α c v k).1 ∧ (tgt r α c v k).2 < (plc r α c v k).2
  · obtain ⟨k, ik, hk, h⟩ := old
    rw [(S.rows k ik hk).1] at h
    obtain ⟨q, q1, q2, -, q4, -⟩ := SevenLooseCut.next_look D Ep k
    have main : ∀ τ, v ≤ τ → τ ≤ q → FitLooseLateHold r α c b b' X l l' i E τ ∧ tgt r α c τ k = tgt r α c v k := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => ⟨start, rfl⟩
      | succ τ hτ ih =>
        intro hq
        obtain ⟨K, i2⟩ := ih (by omega)
        have g : tgt r α c (τ + 1) k = tgt r α c v k := by
          rcases D.one τ k with ⟨-, -, -, -, e2⟩ | ⟨-, h0, -, -⟩
          · rw [e2, i2]
          · rw [← i2, h0, (K.rows k ik (D.inner τ hk)).1] at h
            exact absurd h (lt_irrefl _)
        rcases step τ hτ (by omega) K with K' | ⟨-, h1, h2⟩
        · exact ⟨K', g⟩
        · exact absurd ⟨⟨h1 b l (D.lead _), h1 b' l' (D.lead' _)⟩, ⟨i, flat h2⟩, .inl ⟨k, D.inner _ hk, by rw [h2 k (D.inner _ hk)]; linarith, by rw [g]; exact h⟩⟩ (no (τ + 1) (by omega) (by omega))
    obtain ⟨K, -⟩ := main q q1 le_rfl
    rw [← q4, (K.rows k ik (D.inner q hk)).1] at h
    exact lt_irrefl _ h
  · obtain ⟨l1, l2⟩ := pend.resolve_left old
    have all : ∀ k, i ≠ k → Inner w.1.n (plc r α c v k).1 → E k := fun k ik hk => by
      rw [hEd]
      refine ⟨⟨ik, hk⟩, Prod.ext (SevenLastInsideOld.tgt_fst D hk) (le_antisymm (by rw [(S.rows k ik hk).1]; exact (S.rows k ik hk).2) (not_lt.1 fun h => old ⟨k, ik, hk, h⟩))⟩
    have ends : ∀ {τ}, τ ≤ T → FitLooseLateHold r α c b b' X l l' i E τ → tgt r α c τ l ≠ plc r α c τ l := fun {τ} hτ K h => by
      have tm' := K.team D
      have ho := K.order D
      have g : fitLooseLateGhost r α c l' i τ = tgt r α c τ := funext fun k => by
        unfold fitLooseLateGhost
        by_cases h1 : k = l'
        · rw [h1, Function.update_self]
        rw [Function.update_of_ne h1]
        by_cases h2 : k = i
        · rw [h2, Function.update_self]
        rw [Function.update_of_ne h2]
        rcases tm'.foll_or (j := k) with h3 | ⟨β, h3⟩
        · exact (K.rest k (all k (Ne.symm h2) (D.inner v (inner_of tm' h3)))).2.symm
        · rcases D.third h3 with ⟨-, h3⟩ | ⟨-, h3⟩
          · rw [h3, h]
          · exact absurd h3 h1
      rw [g] at ho
      exact O.opn τ hτ (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay τ).framed, fun β p hp => tm'.lead_near hp, X, ho⟩))
    obtain ⟨q, q1, q2, -, q4, q5⟩ := SevenLooseCut.next_look D Ep l
    have main : ∀ τ, v ≤ τ → τ ≤ q → FitLooseLateHold r α c b b' X l l' i E τ ∧ tgt r α c τ l = tgt r α c v l := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => ⟨start, rfl⟩
      | succ τ hτ ih =>
        intro hq
        obtain ⟨K, i2⟩ := ih (by omega)
        have pd := ends (by omega) K
        have g : tgt r α c (τ + 1) l = tgt r α c τ l := by
          rcases D.one τ l with ⟨-, -, -, -, e2⟩ | ⟨-, h0, -, -⟩
          · exact e2
          · exact absurd h0 pd
        rcases step τ hτ (by omega) K with K' | ⟨h0, h1, h2⟩
        · exact ⟨K', g.trans i2⟩
        refine absurd ⟨⟨h1 b l (D.lead _), h1 b' l' (D.lead' _)⟩, ⟨i, flat h2⟩, .inr ?_⟩ (no (τ + 1) (by omega) (by omega))
        have h3 := h1 b l (D.lead _)
        rw [h0] at h3
        rw [g]
        rcases K.top with ⟨f, hf, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, e1, e2⟩ | ⟨-, e1, -⟩
        · obtain rfl : s = 0 := ((K.team D).way_facts (col := w.1.col) (Ξ := X) (D.lead τ).1 hf.1.foll hf.2 s0 s1).2.2.2.2.2.1 (by rw [← e1]; exact h3)
          obtain ⟨f1, f2, -⟩ := fitLooseRest_ray D X hf s'
          rcases s0'.eq_or_lt with h4 | h4
          · subst h4; exact absurd (e2.trans e1.symm) pd
          · rw [e2, f1]; exact mul_neg_of_pos_of_neg h4 f2
        · rw [i2] at e1; exact absurd e1 (not_lt.2 l2)
    obtain ⟨K, -⟩ := main q q1 le_rfl
    exact ends (by omega) K (by rw [q4, q5])

/-- **What is left of the late state** at `v`: it is *too early*; or at the call there is `FitLooseLateMany`, or the state `FitLooseLateHome` comes at a later time up to `T`. -/
def FitLooseLateState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (A : Prop) (l l' i : Fin w.1.n) (T v : ℕ) : Prop :=
  FitLooseRestLate r α c b b' X A l l' i v ∧ (plc r α c v l' = tgt r α c v l' → FitLooseLateMany r α c b i v ∨ ∃ τ, v ≤ τ ∧ τ ≤ T ∧ FitLooseLateHome r α c b b' X l l' τ)

/-- **The state before the call leads in time to the end of the start, or to `FitLooseLateState`.** -/
theorem fitLooseLate_late (S : FitLooseRestSet r α c b b' X A l l' i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hue : ∃ f f', Inner w.1.n (plc r α c t f).1 ∧ Inner w.1.n (plc r α c t f').1 ∧ w.1.col f ≠ w.1.col f') (hE : r.EpochsBetween (lostEpochs J N + 1 + 1 + 1) t T) :
    ∃ v, t ≤ v ∧ v ≤ T ∧ FitLooseLateState r α c b b' X A l l' i T v := by
  have D := O.duo
  obtain ⟨u, E, u', E', hE⟩ := hE
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨q, q1, q2, q3, -, -⟩ := SevenLooseCut.next_look D E' i
  have hues : ∀ τ, ∃ f f', Inner w.1.n (plc r α c τ f).1 ∧ Inner w.1.n (plc r α c τ f').1 ∧ w.1.col f ≠ w.1.col f' := fun τ => by
    obtain ⟨f, f', h, h', hc⟩ := hue
    exact ⟨f, f', D.inner _ h, D.inner _ h', hc⟩
  have E1 : r.EpochsBetween (1 + (N + 2)) u' T := epochs_fewer hE (by unfold lostEpochs; omega)
  have E2 : r.EpochsBetween (N + 2) u' T := epochs_fewer hE (by unfold lostEpochs; omega)
  have E3 : r.EpochsBetween (lostEpochs J N) u' T := epochs_fewer hE (by omega)
  by_contra no
  have none : ∀ {τ}, t ≤ τ → τ < u' → ¬ FitLooseLateState r α c b b' X A l l' i T τ := fun h1 h2 h => no ⟨_, h1, by omega, h⟩
  have flag : ∀ {τ}, FitLooseRestSet r α c b b' X A l l' i τ → offs b (tgt r α c τ l).1 ≤ 0 → A → tgt r α c τ l = plc r α c τ l ∧ plc r α c τ l = (b, X) := fun S h a => by
    rcases S.top with ⟨g, -, s, s', -, -, h1, h2, h3⟩ | ⟨-, h1, -⟩
    · obtain ⟨rfl, rfl⟩ := h3 a
      exact ⟨by rw [h1, h2], by rw [h1, onWay_zero]⟩
    · linarith
  have stop : ∀ {τ}, t ≤ τ → τ < u' → FitLooseRestSet r α c b b' X A l l' i τ → ¬ (plc r α c τ l' = tgt r α c τ l' ∧ tgt r α c τ i = plc r α c τ i) := fun {τ} h1 h2 S h' => by
    have call : ((∃ k, i ≠ k ∧ Inner w.1.n (plc r α c τ k).1 ∧ (tgt r α c τ k).2 < (plc r α c τ k).2) ∨ (tgt r α c τ l ≠ plc r α c τ l ∧ offs b (tgt r α c τ l).1 ≤ 0)) → False := fun pend =>
      fitLooseLate_call S O n8 hH hN hJ (hues τ) h'.1 h'.2 pend
        (fun many => none h1 h2 ⟨⟨S, .inl ⟨h', pend.imp id fun o2 => ⟨fun a => o2.1 (flag S o2.2 a).1, o2⟩⟩⟩, fun _ => .inl many⟩)
        (fun σ s1 s2 home => none h1 h2 ⟨⟨S, .inl ⟨h', pend.imp id fun o2 => ⟨fun a => o2.1 (flag S o2.2 a).1, o2⟩⟩⟩, fun _ => .inr ⟨σ, s1, s2, home⟩⟩)
        (epochs_earlier h2.le hE)
    by_cases o1 : ∃ k, i ≠ k ∧ Inner w.1.n (plc r α c τ k).1 ∧ (tgt r α c τ k).2 < (plc r α c τ k).2
    · exact call (.inl o1)
    push Not at o1
    by_cases o2 : tgt r α c τ l ≠ plc r α c τ l ∧ offs b (tgt r α c τ l).1 ≤ 0
    · exact call (.inr o2)
    refine S.call_ends O hH hN (by omega) (hues τ) h'.1 h'.2 o1 ?_ (epochs_earlier h2.le E1)
    by_cases h0 : tgt r α c τ l = plc r α c τ l
    · exact .inl h0
    · exact .inr (not_le.1 fun h => o2 ⟨h0, h⟩)
  have soon : ∀ {τ}, t ≤ τ → τ < u' → FitLooseRestSet r α c b b' X A l l' i τ → ¬ (plc r α c τ l' ≠ tgt r α c τ l' ∧ tgt r α c τ l = plc r α c τ l ∧ offs b (plc r α c τ l).1 < 0) := fun h1 h2 S h =>
    none h1 h2 ⟨⟨S, .inr ⟨fun a => by
      have h3 := h.2.2
      rw [(flag S (by rw [h.2.1]; exact h3.le) a).2, offs_base D.b0] at h3
      exact lt_irrefl _ h3, h⟩⟩, fun h' => absurd h' h.1⟩
  have main : ∀ τ, t ≤ τ → τ ≤ q → FitLooseRestSet r α c b b' X A l l' i τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih =>
      intro h
      have S' := ih (by omega)
      rcases S'.next O n8 (by omega) (hues τ) (stop hτ (by omega) S') (soon hτ (by omega) S') with h1 | F | ⟨k, F, h1⟩
      · exact h1
      · exact (F.ends O hH hN (epochs_earlier (by omega) E2)).elim
      · exact (F.ends O n8 hH hN hJ (fun h => by linarith) (epochs_earlier (by omega) E3)).elim
  have held : ∀ τ, v ≤ τ → τ ≤ q → plc r α c τ l' = tgt r α c τ l' := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => by rw [v4, v5]
    | succ τ hτ ih =>
      intro h
      have i1 := ih (by omega)
      have S₁ := main τ (by omega) (by omega)
      have S₂ := main (τ + 1) (by omega) h
      have sg : signalFor w.1.col (plc r α c (τ + 1)) b' X i = signalFor w.1.col (plc r α c τ) b' X i := by
        unfold signalFor; rw [D.column (τ + 1) S₁.mem.1]
      rw [S₂.aim, sg, ← S₁.aim, ← i1]
      rcases D.one τ l' with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, ← i1, mix_self]
      · rw [e1]
  exact stop (by omega) q2 (main q (by omega) le_rfl) ⟨held q (by omega) le_rfl, (D.look q3).1⟩

end late

/-! ## 5. The joined statements -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeWide (Mem)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest Crest)
open SevenLastHomeInRest (Past)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInPerchThree (Shallow Fallen PerchLeft)
open SevenLastHomeInCrestEight (lostEpochs not_both)
open SevenLastHomeInSnare (CanFit)
open SevenLastHomeInFitLoose (FitLooseHues)
open SevenLastHomeInFitLooseLeft (fitLooseLeft_near)
open SevenLastHomeInFitLooseRest (FitLooseRestHigh FitLooseRestLeft FitLooseRestNoose InFitLooseRest HomeFitLooseRest fitLooseRest_set over_or_homeFitLooseRest)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {a : Fin w.1.m} {s s₀ t T N J : ℕ} {H X : ℝ}

/-- **What is left of `FitLooseRestLeft`**: `FitLooseRestHigh` at `t`, or `FitLooseLateState` at one time from `t` to `T`. -/
def FitLooseLateLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop :=
  FitLooseRestLeft r α c b b' l l' i X t ∧ (FitLooseRestHigh r α c b l X t ∨ ∃ v, t ≤ v ∧ v ≤ T ∧ FitLooseLateState r α c b b' X (tgt r α c t l = plc r α c t l) l l' i T v)

/-- **`FitLooseRestLeft` at the first last step is `FitLooseLateLeft`** in a run that is not over up to `T`. -/
theorem fitLooseLate_left (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE₂ : r.EpochsBetween (lostEpochs J N + 1 + 1 + 1) t T)
    (home' : (plc r α c t l').1 = b') (hc : r.Looks t i) (V : Views w.1.col (plc r α c t) i a X) (hi : i ∈ halfOf (plc r α c t) b')
    (high : 3 / 4 ≤ gap w.1.col (plc r α c t) X i) (Q : SevenLastHomeInLure.Ready r α c b' b l' l i X t)
    (F : FitLooseRestLeft r α c b b' l l' i X t) : FitLooseLateLeft r α c b b' l l' i X T t := by
  have D := O.duo
  have tm := P.team D P.le le_rfl
  have mi : Mem (plc r α c t) b' i := ⟨inner_of tm (mem_half.1 hi).1, (mem_half.1 hi).2⟩
  have X1 : (plc r α c t l).1 = b := congrArg Prod.fst F.1.2.1
  have X2 : (plc r α c t l).2 = X := congrArg Prod.snd F.1.2.1
  have ne : ∀ {k}, Mem (plc r α c t) b k → i ≠ k := fun mk h => by
    subst h
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol mk.1.foll) mk.2 mi.2)
  refine ⟨F, ?_⟩
  by_cases up : ∃ k, Mem (plc r α c t) b k ∧ rowOf w.1.col X k < (plc r α c t k).2
  · obtain ⟨k, mk, h⟩ := up
    have h1 := (abs_le.1 (V.others k (ne mk).symm mk.1.foll).1).2
    refine .inl ⟨k, mk, h, by unfold gap at h1; linarith, fun f fk mf => ⟨le_antisymm (not_lt.1 fun h2 => ?_) (Q.2 f (ne mf) mf.1).1, fun hl pend => ?_⟩, fun hl => ?_⟩
    · refine (not_both tm D.even (D.lead t).1 (D.lead' t).1 D.ne mf mk fk (ne mf).symm (ne mk).symm V).2 ⟨?_, ?_⟩ <;> unfold gap <;> linarith
    · exact fitLooseLeft_near P.symm O.symm (by omega) hH.symm hN hE X1 hl mk (by rw [X2]; exact h) fk.symm mf pend
    · exact ((Q.2 k (ne mk) mk.1).2 h).resolve_right fun h2 => absurd h2.2 (not_lt.2 hl)
  push Not at up
  refine .inr (fitLooseLate_late (fitLooseRest_set P O n8 hH hN hE home' hc V hi high Q F.1 fun k ik hk => ?_) O n8 hH hN hJ F.1.1 hE₂)
  have ho : Own b (plc r α c t k).1 ∨ Own b' (plc r α c t k).1 := by
    by_contra h
    push Not at h
    exact D.ne (not_own_one (D.lead t).1 (D.lead' t).1 h.1 h.2)
  rcases ho with h | h
  · exact le_antisymm (up k ⟨hk, h⟩) (Q.2 k ik hk).1
  · exact (F.2.1 k ik ⟨hk, h⟩).1

/-- **What is left of `FitLooseRestNoose`**: `FitLooseLateLeft` in place of `FitLooseRestLeft` in case (1); case (2) is untouched. -/
def FitLooseLateNoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop :=
  FitLooseHues r α c t ∧
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f = 0) ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ (plc r α c t l').2 = X ∧
    ((i = j ∧ SevenLastHomeInLure.Ready r α c b' b l' l i X t ∧ CanFit r α c b l X t ∧ FitLooseLateLeft r α c b b' l l' i X T t) ∨
      (i ∈ halfOf (plc r α c t) b ∧ SevenLastHomeInLure.Ready r α c b b' l l' i X t ∧ offs b (tgt r α c t l).1 < 0 ∧ (plc r α c t l).2 = (plc r α c t l').2 ∧
        (Shallow r α c b' j (plc r α c t l').2 t ∨
          ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g (plc r α c t l').2 v)))

/-- It is a part of `FitLooseRestNoose`. -/
theorem FitLooseLateNoose.noose (h : FitLooseLateNoose r α c b b' l l' X T t) : FitLooseRestNoose r α c b b' l l' X t := by
  obtain ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  exact ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) id⟩

/-- **`FitLooseRestNoose` leads in time to the end of the start, or it is `FitLooseLateNoose`.** -/
theorem over_or_fitLooseLateNoose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE₂ : r.EpochsBetween (lostEpochs J N + 1 + 1 + 1) t T)
    (home' : (plc r α c t l').1 = b') (h : FitLooseRestNoose r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ FitLooseLateNoose r α c b b' l l' X T t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  obtain ⟨h0, i, a, j, h1, V, ne, hj, up, oth, h7, h8, h⟩ := h
  refine .inr ⟨h0, i, a, j, h1, V, ne, hj, up, oth, h7, h8, h.imp (fun ⟨ij, Q, C, F⟩ => ⟨ij, Q, C, ?_⟩) id⟩
  exact fitLooseLate_left P O n8 hH hN hJ hE hE₂ home' h1.2.1 V (by rw [ij]; exact hj) h7 Q F

/-- `InFitLooseRest` with `FitLooseLateNoose` in place of `FitLooseRestNoose`. -/
structure InFitLooseLate (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop where
  old : InFitLooseRest r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Crest r α c b' l' X t ∧ FitLooseLateNoose r α c b b' l l' X T t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- **`InFitLooseRest` leads in time to the end of the start, or it is `InFitLooseLate`.** -/
theorem over_or_inFitLooseLate (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) (home' : (plc r α c t l').1 = b') (h : InFitLooseRest r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ InFitLooseLate r α c b b' l l' X T t := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E3 : r.EpochsBetween (lostEpochs J N + 1 + 1 + 1) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs SevenLooseReturn.outEpochs lostEpochs; omega)
  rcases h.why with ⟨hf, hC, hS⟩ | h'
  · exact (over_or_fitLooseLateNoose D n8 hF hH hN hJ K st first E1 E3 home' hS).imp id fun h1 => ⟨h, .inl ⟨hf, hC, h1⟩⟩
  · exact .inr ⟨h, .inr h'⟩

/-- `HomeFitLooseRest` with its second part cut down to `InFitLooseLate`; `OutRest` is untouched. -/
def HomeFitLooseLate (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (T t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InFitLooseLate r α c b b' l l' X T t)

/-- It is a part of `HomeFitLooseRest`. -/
theorem HomeFitLooseLate.rest (h : HomeFitLooseLate r α c b b' l l' T t) : HomeFitLooseRest r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.old⟩

/-- **Case B with both leaders on their base columns, at least eight robots: over in time, or `HomeFitLooseLate` for one order of the two leaders.** -/
theorem over_or_homeFitLooseLate (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeFitLooseLate r α c b b' l l' T t ∨ HomeFitLooseLate r α c b' b l' l T t := by
  rcases over_or_homeFitLooseRest D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inFitLooseLate D n8 hF hH hN hJ K st first hE home' h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inFitLooseLate D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE home h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInFitLooseLate

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
