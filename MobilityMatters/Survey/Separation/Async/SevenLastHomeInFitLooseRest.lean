module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInFitLooseLeft

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: the residual `FitLooseLeftRest`

Hub task 8054, after 8025 (`SevenLastHomeInFitLooseLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: followers with old targets are now allowed up to the right call of the misreader, and so is a leader `l` with its target strictly inside.  What follows that call with an old target is **not** proved.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns.  In case (1) a follower `i` of the half of `l'` (*the misreader*) is called at `t` for a colour that is not its own, under the level `X`; it is `3/4` or more above its own row for `X`.
`l'` is at `(b', X)` and its target is exactly the signal point of `i` under `X`; `l` is at `(b, X)`.  `FitLooseLeftRest` says: two follower colours, and (b) the target of `l` is strictly inside, or (c) `l` rests and a follower beside `i` is under way.

## Results

1. **One state for (b) and (c) before the right call** (`FitLooseRestSet`, `fitLooseRest_set`), if at `t` every follower beside `i` is exactly on its row for `X`.  Its target may be on this row or under it (an old target), and `l` may be anywhere on a ray of its half.
2. **From it the start is over in time, or the *late state* `FitLooseRestLate` comes within two epochs** (`FitLooseRestSet.late`), every even `n ≥ 8`, any number of colours, every scheduler.  In the late state one of these holds:
   *at the call*: `l'` is at the signal point, `i` is at its target, and a follower beside `i` is on its row with an old target under it, or `l` is still on its way on its ray;
   *too early*: `l` is at its target strictly inside, and `l'` has not arrived.
   **If `l` rests at `t` (case (c)), only the first is left, with an old target of a follower**: at the call one service, in which a follower on its row has an old target.
3. **What is taken out is settled**: if a follower carries out an old target before the call, the start is over in time (`Barred` of `SevenLastHomeInLure.lean`); so it is if `l` leaves its base outwards before the call, and if at the call nothing is old (`FitLooseRestSet.call_ends`).
4. **In case (b) too a follower under way in the half of `l'` is exactly on its row and nearer than `i`** (item 2 of the task; part of `FitLooseRestLeft`).  In the half of `l` at most one follower is above its row, by at most `1/4`, and in case (b) one under way beside it is nearer (`FitLooseRestHigh`).
5. **What is left is `FitLooseRestLeft`** (`fitLooseRest_left`): `FitLooseLeftRest`, and `FitLooseRestHigh` at `t` or the late state at one later time.
6. **The residual** (`over_or_fitLooseRestNoose`, `over_or_inFitLooseRest`, `over_or_homeFitLooseRest`): `FitLooseRestNoose` in place of `FitLooseLeftNoose`.  `FitLooseRestLeft` has `FitLooseLeftRest` as its first part; `FitLooseRestNoose.noose` and `HomeFitLooseRest.left` give the containment in the old ones.

`SevenLastHomeInFit.fitTight_not_over` asks nothing of the targets of `l` and of the followers beside `i`, so it applies to these states as well: they are not already over at `t`.

## Why

* **Before the signal** only `i` can see a level (`SevenLastHomeInLure.one_level`): this uses the places of the others, not their targets.  So the followers beside `i` keep their targets, and `l` at `(b, X)` stays or aims outwards on the height `X`.
* **An old target that is carried out** puts its follower under its row for `X` while `i` is still raised.  Then no other robot sees a level at all, and `Barred.ends` applies.
* **At the signal** the places are those of a service under `X`, also with `l` on a ray of its half, since all followers of that half are on their rows (`fitLooseRest_order`).  A look of `l` then gives a target on its ray and not farther inside (`fitLooseRest_back`); a look of another robot but `i` changes nothing (`fitLooseRest_still`).
* **If `l` is at the signal point of its follower before `l'` arrives**, its next look is not good, and it leaves its ray.  This is the state *too early*.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *In time* is `ht : t ≤ T`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); `hJ` is one for `J`; *Frame* is `hF : IsFrame`.
*Past* is `P : Past` (the rest at `s₀`, no leader outside and no last step from there on before `t`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Hues* is `hue` (two followers of different colours).
*Short* is `hE` with `outEpochs N` epochs from `t` to `T`; *Lost* is `lostEpochs J N + 2` of them; *Long* is `hE` with `crestEpochs` of them.
*Misread* is `hc` (`i` looks at `t`), `V : Views` of `i` at the level `X` for a colour `a`, `hi` (`i` in the half of `l'`), `high` (`i` is `3/4` or more above its row for `X`), `Q : Ready`, and `F : FitLooseLeftRest`.
*View* is `tm` (the team on its columns), `hC : InOrder` (the places are in order for `Ξ`), `hi`, `own`, `raise` (`i` is a follower of the half of `b'`, `3/4` or more above its row), and `hT` (a look).  *Set* is `S : FitLooseRestSet` at `t`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`FitLooseRestSet.late`** | Set, Open, Eight, Bounds, `hJ`, Hues, Lost | PROVED: `FitLooseRestLate` at some time of the two epochs after `t` |
| **`fitLooseRest_set`** | Past, Open, Eight, Bounds, Short, `home'` (`l'` on its base column), Misread, `flat` (every follower beside `i` exactly on its row for `X`) | PROVED: `FitLooseRestSet` for `A` = "`l` rests at `t`" |
| **`fitLooseRest_left`** | Past, Open, Eight, Bounds, `hJ`, Short, Lost, `home'`, `inw` (the target of `l'` strictly inside), Misread, `flat` (only: the others of the half of `l'` on their rows) | PROVED: `FitLooseRestLeft` |
| **`over_or_fitLooseRestNoose`** | Duo, Eight, Frame, Bounds, `hJ`, Rooted, Short, Lost, `home'`, `inw`, `h : FitLooseLeftNoose` | PROVED: over in time, or `FitLooseRestNoose` |
| **`over_or_inFitLooseRest`** | Duo, Eight, Frame, Bounds, `hJ`, Rooted, Long, `home'`, `h : InFitLooseLeft` | PROVED: over in time, or `InFitLooseRest` |
| **`over_or_homeFitLooseRest`** | Duo, Eight, Frame, Bounds, `hJ`, Rooted, `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeFitLooseRest` for one of the two leaders |
| `FitLooseRestNoose.noose`; `HomeFitLooseRest.left` | `h : FitLooseRestNoose`; `h : HomeFitLooseRest` | PROVED: `FitLooseLeftNoose`; `HomeFitLooseLeft` |
| `FitLooseRestSet.next` | Set, Open, Eight, In time, Hues, `wait` (not both `l'` and `i` at their targets), `soon` (not *too early*) | PROVED: after one event `FitLooseRestSet`, or `FitExit`, or `Barred` for some follower with `l` not outside |
| `FitLooseRestSet.call_ends` | Set, Open, Bounds, In time, Hues, `at_` (`l'` at its target), `hi` (`i` at its target), `new` (no target of another follower under its place), `hl` (`l` at its target, or this is outside), `hE` (`1 + (N + 2)` epochs) | PROVED: contradiction |
| `FitLooseRestSet.alone`; `.look`; `.look_top` | Set, Open, In time, `go` (`l'` not at its target); for `.look` also Eight and `hl` (`i` looks); for `.look_top` also `hl` (`l` looks) and `top` (`l` at `(b, X)`) | PROVED: only `i` sees a level; its target stays `3/4` above its row and at `X - 1` or lower; `l` stays or aims outwards on the height `X` |
| `FitLooseRestSet.order` | Set, Duo, Hues, `at_` | PROVED: the places are in order for `X`, all at rest |
| `FitLooseRestSet.inn`, `.inn'`, `.team`, `.pair`, `.near`, `.ray` | Set, Duo | PROVED: no leader is outside; the team is on its columns; two followers of the half of `l`; `l'` is not beyond the signal points; `l` is on a ray |
| `fitLooseRest_ray` | Duo, `hg` (`g` a follower of the half of `b`) | PROVED: numbers of a signal point and of the points of its ray |
| `fitLooseRest_order` | `tm`, `hue`, `hl`, `hl'`, `third` (the two leaders), `ne` (`b ≠ b'`), `hi`, `own`, `raise` (`i` not under its row), `ceil` (`i` not above `Ξ`), `rest` (the others on their rows), `pt` (`l'` at the signal point of `i`), `ray` (`l` on a ray of its half) | PROVED: `InOrder` for `x`, `x`, one view |
| `fitLooseRest_serve` | `tm`, `hC`, `hi`, `raise`, `hT` | PROVED: a service after the look, one view |
| `fitLooseRest_still` | View, `hl'`, `third`, `rest`, `pt`, `hp`, `pl` (the robot that looks is not `i` and not `l`) | PROVED: it stays, one view |
| `fitLooseRest_back` | View (a look of `l`), `hl`, `hl'`, `ne`, `rest` | PROVED: the target is on the ray of `l`, not farther inside, one view |
| `FitLooseRestSet`, `FitLooseRestLate`, `FitLooseRestHigh`, `FitLooseRestLeft`, `FitLooseRestNoose`, `InFitLooseRest`, `HomeFitLooseRest` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **What follows `InFitLooseRest`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InFitLooseLeft`:
  * *case (1), `Ready`, `CanFit` and `FitLooseRestLeft`*: a misread colour, `Crest`, the misreader is `j` itself, two follower colours, `l` at `(b, X)` with its target strictly inside (b) or at rest beside a follower under way (c), **and** one of these:
    * `FitLooseRestHigh`: a follower of the half of `l` is above its row for `X` at `t`, at rest or under way.  Nothing is proved then about the run after `t`;
    * the late state *at the call* with an old target: the places are those of a service, `i` can be called rightly, and a follower on its row leaves it later (cases (b) and (c));
    * the late state *at the call* with `l` on its way on its ray, with or without old targets (only case (b));
    * the late state *too early* (only case (b)).
  * *case (2), `Ready` for `l`* (item 3 of the task): as in `SevenLastHomeInFit.lean`, with `Shallow` or a later state `Fallen`, and two follower colours.  Nothing new here.
  * *no misread colour, `Perch`* with at least three colours and `PerchLeft`.  Nothing new here.
  None of them is shown to end, nor to be impossible, and no run with one of them is given.
* **After the right call with an old target** (item 1 of the task) nothing is proved.  By hand only: the service loses that follower when it moves, and this can also happen in the final phase; an argument for this is missing.
* **After *too early*** nothing is proved.  By hand only: `l` goes outwards and can stop on another ray of its half, where it sees a service again if `l'` is at the signal point then.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeFitLooseRest` as it is, for every even `n ≥ 8`.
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

namespace SevenLastHomeInFitLooseRest

/-! ## 1. The places at the signal, one view -/

section view

open Service (InOrder)
open SevenRowGroups (ne_zero)
open SevenMixed (Turn)
open SevenLastHomeInFit (fit_turn)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i l l' p : Fin n} {b b' ρ Ξ : ℝ} {z : ℝ × ℝ}

/-- **The leader `l'` holds the signal for the raised follower `i`, the leader `l` is on a ray of its half, and every other follower is on its row**: the places are in order for `Ξ`, all at rest.  (`SevenLastHomeInFit.fit_order` has `l` at `(b, Ξ)`.) -/
theorem fitLooseRest_order (tm : Team x col e) (hue : ∃ f f', Foll n (x f).1 ∧ Foll n (x f').1 ∧ col f ≠ col f') (hl : Leads x b l) (hl' : Leads x b' l') (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (ne : b ≠ b')
    (hi : Foll n (x i).1) (own : Own b' (x i).1) (raise : rowOf col Ξ i ≤ (x i).2) (ceil : (x i).2 ≤ Ξ) (rest : ∀ k, i ≠ k → Foll n (x k).1 → (x k).2 = rowOf col Ξ k)
    (pt : x l' = signalFor col x b' Ξ i) (ray : ∃ g, Foll n (x g).1 ∧ Own b (x g).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x l = onWay b Ξ (signalFor col x b Ξ g) s) : InOrder col x x Ξ := by
  have hS : Serve col x x Ξ := by
    refine ⟨hue, fun k hk => ⟨rfl, ?_⟩, fun β p hp => ?_⟩
    · by_cases h : i = k
      · subst h
        exact .inr ⟨raise, le_rfl, ceil, b', l', hl', own, pt, rfl⟩
      · exact .inl ⟨rfl, .inr (rest k h hk)⟩
    · rcases third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨g, hg, og, s, s0, s1, h⟩ := ray
        exact ⟨g, hg, og, s, s, s0, s1, s0, s1, h, h, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
      · exact ⟨i, hi, own, 1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, by rw [onWay_one, pt], by rw [onWay_one, pt], fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  refine ⟨.inl ⟨hS, fun β p hp => ?_⟩, SevenSeenService.serve_notLow tm hS⟩
  have h : OrdAt col x β Ξ (x p) := by
    intro f hf of s s0 s1 he g hg og hlt
    rcases third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact rest g (fun h => by subst h; exact ne (own_unique hl.1 hl'.1 (tm.onCol hi) og own)) hg
    · obtain ⟨-, rfl⟩ := tm.signal_inj hl'.1 hf of hi own s0.le s1 (by rw [← he, pt])
      exact rest g (fun h => by subst h; exact lt_irrefl _ hlt) hg
  exact ⟨h, h⟩

/-- A *Look* in these places leaves a service. -/
theorem fitLooseRest_serve (tm : Team x col e) (hC : InOrder col x x Ξ) (hi : Foll n (x i).1) (raise : rowOf col Ξ i + 3 / 4 ≤ (x i).2) (hT : Turn col x p ρ z) : Serve col x (Function.update x p z) Ξ := by
  rcases (fit_turn tm hC rfl hT).1 with h | h
  · exact h.1
  · have := (abs_le.1 (h.foll i hi).2.1).2
    unfold gap at this
    linarith

/-- **In these places a *Look* of any robot but `i` and `l` changes nothing.** -/
theorem fitLooseRest_still (tm : Team x col e) (hC : InOrder col x x Ξ) (hl' : Leads x b' l') (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l'))
    (hi : Foll n (x i).1) (own : Own b' (x i).1) (raise : rowOf col Ξ i + 3 / 4 ≤ (x i).2) (rest : ∀ k, i ≠ k → Foll n (x k).1 → (x k).2 = rowOf col Ξ k)
    (pt : x l' = signalFor col x b' Ξ i) (hp : i ≠ p) (pl : p ≠ l) (hT : Turn col x p ρ z) : z = x p := by
  have hS := fitLooseRest_serve tm hC hi raise hT
  have up : Function.update x p z p = z := Function.update_self ..
  by_cases hf : Foll n (x p).1
  · obtain ⟨h1, ⟨h2, -⟩ | ⟨h2, h3, -⟩⟩ := hS.foll p hf
    · rw [← up, h2]
    · rw [up] at h1 h2 h3
      exact Prod.ext h1 (le_antisymm h3 (by rw [rest p hp hf]; exact h2))
  · obtain ⟨β, hβ⟩ := (tm.foll_or (j := p)).resolve_left hf
    obtain ⟨f, ff, of, s, s', s0, s1, s0', s1', e1, e2, e3, e4⟩ := hS.lead β p hβ
    rw [up] at e2
    rcases third β p hβ with ⟨-, h⟩ | ⟨rfl, rfl⟩
    · exact absurd h pl
    · obtain ⟨hs, rfl⟩ := tm.signal_inj hl'.1 ff of hi own s0 s1 (by rw [← e1, pt])
      have hs' : s' = 1 := by
        by_contra h
        have := e4 (by rw [hs]; exact lt_of_le_of_ne s1' h)
        linarith
      rw [e2, e1, hs, hs']

/-- **And a *Look* of `l` gives a target on its ray**, not farther inside than `l`. -/
theorem fitLooseRest_back (tm : Team x col e) (hC : InOrder col x x Ξ) (hl : Leads x b l) (hl' : Leads x b' l') (ne : b ≠ b')
    (hi : Foll n (x i).1) (own : Own b' (x i).1) (raise : rowOf col Ξ i + 3 / 4 ≤ (x i).2) (rest : ∀ k, i ≠ k → Foll n (x k).1 → (x k).2 = rowOf col Ξ k) (hT : Turn col x l ρ z) :
    ∃ g, Foll n (x g).1 ∧ Own b (x g).1 ∧ ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ s ∧ x l = onWay b Ξ (signalFor col x b Ξ g) s ∧ z = onWay b Ξ (signalFor col x b Ξ g) s' := by
  have hS := fitLooseRest_serve tm hC hi raise hT
  obtain ⟨f, ff, of, s, s', s0, s1, s0', s1', e1, e2, e3, -⟩ := hS.lead b l hl
  rw [Function.update_self] at e2
  refine ⟨f, ff, of, s, s', s0, s1, s0', not_lt.1 fun h => e3 h (rest f (fun h => ?_) ff), e1, e2⟩
  subst h
  exact ne (own_unique hl.1 hl'.1 (tm.onCol hi) of own)

end view

/-! ## 2. The run up to the signal, with old targets -/

section event

open Service (InOrder)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenReturns (offs_mix offs_inj)
open SevenRowGroups (offs_base sig_point)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (Up)
open SevenLastHomeInStray (Alone Below alone_of le_next ge_next mem_next look_high)
open SevenLastHomeInLure (Within3 one_level Barred)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInFit (FitTop FitExit FitShadow fit_event)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g i : Fin w.1.n} {t T N J : ℕ} {A : Prop}

/-- Numbers of a point of a ray. -/
theorem fitLooseRest_ray (D : Duo r α c e b b' l l') (X : ℝ) (hg : Mem (plc r α c t) b g) (s : ℝ) :
    offs b (onWay b X (signalFor w.1.col (plc r α c t) b X g) s).1 = s * offs b (signalFor w.1.col (plc r α c t) b X g).1 ∧ offs b (signalFor w.1.col (plc r α c t) b X g).1 < 0 ∧
      (signalFor w.1.col (plc r α c t) b X g).2 < X ∧ X - 1 / 3 ≤ (signalFor w.1.col (plc r α c t) b X g).2 ∧
      offs b (signalFor w.1.col (plc r α c t) b X g).1 ^ 2 + (X - (signalFor w.1.col (plc r α c t) b X g).2) ^ 2 = 1 / 9 := by
  obtain ⟨c1, c2, c3, c4⟩ := sig_point (Ξ := X) D.n5 D.even (D.lead t).1 ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells t) hg.1⟩ hg.2 hg.1.foll (rk_pos (mem_palette w.1.col g)) (rk_le (palette w.1.col) (w.1.col g))
  refine ⟨?_, c1, c2, c3, c4⟩
  show offs b (b + s * ((signalFor w.1.col (plc r α c t) b X g).1 - b)) = _
  rw [offs_mix D.b0, offs_base D.b0]; ring

/-- **The state before the right call, with old targets**: the follower `i` of the half of `l'` is `3/4` or more above its row for `X` with its target, and at `X - 1` or lower; every other follower is exactly on its row, and its target is on this row *or under it*; `l'` is on the way from `(b', X)` to the signal point of `i`, its target;
`l` is on the ray from `(b, X)` to the signal point of a follower of its half with its target on this ray too, or it is at `(b, X)` and aims outwards on the height `X`.  If `A` holds, then `l` is at `(b, X)`. -/
structure FitLooseRestSet (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (A : Prop) (l l' i : Fin w.1.n) (t : ℕ) : Prop where
  mem : Mem (plc r α c t) b' i
  raise : rowOf w.1.col X i + 3 / 4 ≤ (plc r α c t i).2 ∧ rowOf w.1.col X i + 3 / 4 ≤ (tgt r α c t i).2
  ceil : (plc r α c t i).2 ≤ X - 1 ∧ (tgt r α c t i).2 ≤ X - 1
  rows : ∀ k, i ≠ k → Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 = rowOf w.1.col X k ∧ (tgt r α c t k).2 ≤ rowOf w.1.col X k
  way : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ plc r α c t l' = onWay b' X (signalFor w.1.col (plc r α c t) b' X i) s
  aim : tgt r α c t l' = signalFor w.1.col (plc r α c t) b' X i
  top : (∃ g, Mem (plc r α c t) b g ∧ ∃ s s' : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ s' ∧ s' ≤ 1) ∧ plc r α c t l = onWay b X (signalFor w.1.col (plc r α c t) b X g) s ∧
      tgt r α c t l = onWay b X (signalFor w.1.col (plc r α c t) b X g) s' ∧ (A → s = 0 ∧ s' = 0)) ∨
    (plc r α c t l = (b, X) ∧ 0 < offs b (tgt r α c t l).1 ∧ (tgt r α c t l).2 = X)

/-- **The late state**: `FitLooseRestSet`, and one of these.
*At the call*: `l'` is at the signal point, `i` is at its target, and some other follower is on its row with an old target under it, or `l` is still on its way on its ray (not if `A` holds).
*Too early*: `l` is at its target strictly inside, and `l'` has not arrived (not if `A` holds). -/
def FitLooseRestLate (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (A : Prop) (l l' i : Fin w.1.n) (v : ℕ) : Prop :=
  FitLooseRestSet r α c b b' X A l l' i v ∧
    (((plc r α c v l' = tgt r α c v l' ∧ tgt r α c v i = plc r α c v i) ∧
        ((∃ k, i ≠ k ∧ Inner w.1.n (plc r α c v k).1 ∧ (tgt r α c v k).2 < (plc r α c v k).2) ∨ (¬ A ∧ tgt r α c v l ≠ plc r α c v l ∧ offs b (tgt r α c v l).1 ≤ 0))) ∨
      (¬ A ∧ plc r α c v l' ≠ tgt r α c v l' ∧ tgt r α c v l = plc r α c v l ∧ offs b (plc r α c v l).1 < 0))

namespace FitLooseRestSet

theorem inn' (S : FitLooseRestSet r α c b b' X A l l' i t) (D : Duo r α c e b b' l l') : offs b' (plc r α c t l').1 ≤ 0 := by
  obtain ⟨s, s0, s1, h⟩ := S.way
  obtain ⟨h1, h2, -⟩ := fitLooseRest_ray D.symm X S.mem s
  rw [h, h1]
  exact mul_nonpos_of_nonneg_of_nonpos s0 h2.le

theorem inn (S : FitLooseRestSet r α c b b' X A l l' i t) (D : Duo r α c e b b' l l') : offs b (plc r α c t l).1 ≤ 0 := by
  rcases S.top with ⟨g, hg, s, s', ⟨s0, -⟩, -, h, -⟩ | ⟨h, -⟩
  · obtain ⟨h1, h2, -⟩ := fitLooseRest_ray D X hg s
    rw [h, h1]
    exact mul_nonpos_of_nonneg_of_nonpos s0 h2.le
  · rw [h, offs_base D.b0]

theorem team (S : FitLooseRestSet r α c b b' X A l l' i t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (S.inn D) (S.inn' D)

/-- Two followers of the half of `l`, on their rows. -/
theorem pair (S : FitLooseRestSet r α c b b' X A l l' i t) (D : Duo r α c e b b' l l') : ∃ p q, p ≠ q ∧ (i ≠ p ∧ i ≠ q) ∧ (Mem (plc r α c t) b p ∧ Mem (plc r α c t) b q) := by
  have tm := S.team D
  obtain ⟨p, q, hp, hq, op, oq, hlt⟩ := tm.served_two (D.lead t).1
  have ne : ∀ {j}, Own b (plc r α c t j).1 → i ≠ j := fun oj h => by
    subst h
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol S.mem.1.foll) oj S.mem.2)
  exact ⟨p, q, fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, ⟨ne op, ne oq⟩, ⟨⟨inner_of tm hp, op⟩, ⟨inner_of tm hq, oq⟩⟩⟩

theorem near (S : FitLooseRestSet r α c b b' X A l l' i t) (D : Duo r α c e b b' l l') :
    (Within3 b' X (plc r α c t l') ∧ Within3 b' X (tgt r α c t l')) ∧ X - 1 / 3 ≤ (plc r α c t l').2 ∧ X - 1 / 3 ≤ (tgt r α c t l').2 ∧ offs b' (tgt r α c t l').1 < 0 := by
  obtain ⟨s, s0, s1, h⟩ := S.way
  have tm := S.team D
  obtain ⟨-, c1, c2, c3, c4⟩ := fitLooseRest_ray D.symm X S.mem s
  have a : Within3 b' X (b', X) := ⟨0, 0, le_rfl, le_rfl, by simp only; rw [offs_base D.b0', neg_zero], by simp, by norm_num⟩
  have a' : Within3 b' X (signalFor w.1.col (plc r α c t) b' X i) := ⟨_, _, neg_nonneg.2 c1.le, sub_nonneg.2 c2.le, le_rfl, le_rfl, by rw [neg_sq]; exact c4.le⟩
  refine ⟨⟨by rw [h]; exact a.mix D.b0' a' s0 s1, by rw [S.aim]; exact a'⟩, ?_, by rw [S.aim]; exact c3, by rw [S.aim]; exact c1⟩
  rw [h]
  exact (tm.way_facts (col := w.1.col) (Ξ := X) (D.lead' t).1 S.mem.1.foll S.mem.2 s0 s1).2.2.2.1.le

/-- **While `l'` is on its way**, only `i` can see a level. -/
theorem alone (S : FitLooseRestSet r α c b b' X A l l' i t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (go : plc r α c t l' ≠ tgt r α c t l') : Alone r α c i t := by
  have D := O.duo
  obtain ⟨p, q, pq, ⟨ip, iq⟩, mp, mq⟩ := S.pair D
  obtain ⟨⟨n1, -⟩, n2, n3, n4⟩ := S.near D
  have h1 := rowOf_le w.1.col X p
  obtain ⟨ep, fp⟩ := S.rows p ip mp.1
  refine alone_of (V := X) O ht ⟨⟨n2, n3⟩, S.inn' D, .inl n4.le⟩ ⟨p, mp.1, by linarith, by linarith⟩ fun tm o io c h Ξ hc cf hS => ?_
  exact go ((one_level tm D.even (D.lead' t) n2 S.ceil.1 S.mem n1 S.raise.1 io mp.1.foll mq.1.foll pq ep.le (S.rows q iq mq.1).1.le le_rfl hc cf hS).2.2.trans S.aim.symm)

/-- **A look of `i` while `l'` is on its way**: its target stays between `3/4` above its row and `X - 1`. -/
theorem look (S : FitLooseRestSet r α c b b' X A l l' i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (go : plc r α c t l' ≠ tgt r α c t l') (hl : r.Looks t i) :
    rowOf w.1.col X i + 3 / 4 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ X - 1 := by
  have D := O.duo
  have tm := S.team D
  have B := S.alone O ht go
  obtain ⟨-, -, hT⟩ := D.look hl
  obtain ⟨p, q, pq, ⟨ip, iq⟩, mp, mq⟩ := S.pair D
  have ep := (S.rows p ip mp.1).1
  have eq := (S.rows q iq mq.1).1
  by_cases hz : tgt r α c (t + 1) i = plc r α c t i
  · rw [hz]; exact ⟨S.raise.1, S.ceil.1⟩
  by_cases hh : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
  · obtain ⟨Ξ, h1, ⟨-, h3⟩, h4, p', -, -, ⟨mp', -⟩, lp', -⟩ := (look_high tm D.even n8 hh hT (D.lead' t).1 (D.lead t).1 D.ne.symm S.mem mp mq pq ep.le eq.le S.raise.1).resolve_left hz
    have ip' : i ≠ p' := fun h => by
      subst h
      exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol S.mem.1.foll) mp'.2 S.mem.2)
    have h5 := (S.rows p' ip' mp'.1).1
    obtain rfl : Ξ = X := le_antisymm h1 (by rw [h5] at lp'; unfold rowOf row at lp'; linarith)
    refine ⟨h3, ?_⟩
    rcases h4 with h4 | h4
    · exact h4.trans S.ceil.1
    · exact h4
  exfalso
  push Not at hh
  obtain ⟨β₀, p₀, hp₀, off⟩ := hh
  obtain ⟨β, o, Ξ, κ, R, -, -⟩ := SevenLateSignals.gate_both tm (by omega) D.even (O.no_wait ht) B.no_home S.mem.1.foll hT hz ⟨β₀, p₀, hp₀, off⟩
  obtain rfl : β = b' := own_unique R.lead.1 (D.lead' t).1 (tm.onCol S.mem.1.foll) R.own S.mem.2
  obtain rfl := tm.lead_one R.lead (D.lead' t)
  have h1 : Ξ ≤ X := by
    have k0 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col p) := Nat.cast_nonneg _
    have ep := ep
    unfold rowOf row at ep
    rcases R.other p mp.1.foll ip.symm with (h | h) | ⟨h, -⟩
    · linarith
    · unfold rowOf row at h; linarith
    · unfold rowOf row at h; linarith
  obtain ⟨s1, s2, -, s4⟩ := sig_point (Ξ := Ξ) D.n5 D.even R.lead.1 (tm.onCol S.mem.1.foll) R.own S.mem.1.foll R.k1 R.k2
  have pt := R.point
  rw [← pt] at s1 s2 s4
  obtain rfl := (S.near D).1.1.level s1 s2 s4 h1
  obtain ⟨s, s0, s1, h⟩ := S.way
  obtain ⟨rfl, -, -⟩ := tm.way_decode R.lead.1 S.mem.1.foll S.mem.2 S.mem.1.foll R.own s0 s1 R.k1 R.k2 (h.symm.trans pt)
  exact go (by rw [h, onWay_one, S.aim])

/-- **A look of `l` at `(b, X)` while `l'` is on its way**: it stays, or it aims outwards on the height `X`. -/
theorem look_top (S : FitLooseRestSet r α c b b' X A l l' i t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (go : plc r α c t l' ≠ tgt r α c t l') (hl : r.Looks t l) (top : plc r α c t l = (b, X)) :
    tgt r α c (t + 1) l = plc r α c t l ∨ (0 < offs b (tgt r α c (t + 1) l).1 ∧ (tgt r α c (t + 1) l).2 = X) := by
  have D := O.duo
  have B := S.alone O ht go
  have il : i ≠ l := fun h => S.mem.1 b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
  obtain ⟨p, -, -, ⟨ip, -⟩, mp, -⟩ := S.pair D
  have ep := (S.rows p ip mp.1).1
  have h1 := rowOf_le w.1.col X p
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have o : offs b (plc r α c t l).1 = 0 := by rw [top, offs_base D.b0]
  have h2 : (plc r α c t l).2 = X := by rw [top]
  obtain ⟨W, ⟨-, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead t) D.b0 (D.look hl).2.2 (by rw [o]; norm_num) B.no_home (O.no_wait ht) (B.not_snd l il)
  have h3 := hm p mp.1
  rcases h with h | ⟨h4, h5, -⟩ | ⟨-, -, h⟩
  · linarith
  · rw [o] at h5
    rcases h5.eq_or_lt with h5 | h5
    · exact .inl (Prod.ext (offs_inj D.b0 (by rw [← h5, o])) h4)
    · exact .inr ⟨h5, h4.trans h2⟩
  · linarith

/-- The place of `l` is a point of a ray in every case. -/
theorem ray (S : FitLooseRestSet r α c b b' X A l l' i t) (D : Duo r α c e b b' l l') :
    ∃ g, Foll w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ plc r α c t l = onWay b X (signalFor w.1.col (plc r α c t) b X g) s := by
  rcases S.top with ⟨g, hg, s, s', ⟨s0, s1⟩, -, h, -⟩ | ⟨h, -⟩
  · exact ⟨g, hg.1.foll, hg.2, s, s0, s1, h⟩
  · obtain ⟨p, -, -, -, mp, -⟩ := S.pair D
    exact ⟨p, mp.1.foll, mp.2, 0, le_rfl, zero_le_one, by rw [onWay_zero, h]⟩

/-- At the signal the places are in order for `X`, all at rest. -/
theorem order (S : FitLooseRestSet r α c b b' X A l l' i t) (D : Duo r α c e b b' l l') (hue : ∃ f f', Inner w.1.n (plc r α c t f).1 ∧ Inner w.1.n (plc r α c t f').1 ∧ w.1.col f ≠ w.1.col f')
    (at_ : plc r α c t l' = tgt r α c t l') : InOrder w.1.col (plc r α c t) (plc r α c t) X := by
  have tm := S.team D
  obtain ⟨f, f', hf, hf', hc⟩ := hue
  exact fitLooseRest_order tm ⟨f, f', hf.foll, hf'.foll, hc⟩ (D.lead t) (D.lead' t) (fun β p hp => D.third hp) D.ne S.mem.1.foll S.mem.2 (by linarith [S.raise.1]) (by linarith [S.ceil.1]) (fun k ik hk => (S.rows k ik (inner_of tm hk)).1) (at_.trans S.aim) (S.ray D)

/-- **At the call with nothing old, the start ends**: `i` and all other followers are at their targets, and `l` is at its target or aims outwards. -/
theorem call_ends (S : FitLooseRestSet r α c b b' X A l l' i t) (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (ht : t ≤ T)
    (hue : ∃ f f', Inner w.1.n (plc r α c t f).1 ∧ Inner w.1.n (plc r α c t f').1 ∧ w.1.col f ≠ w.1.col f') (at_ : plc r α c t l' = tgt r α c t l') (hi : tgt r α c t i = plc r α c t i)
    (new : ∀ k, i ≠ k → Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ (tgt r α c t k).2) (hl : tgt r α c t l = plc r α c t l ∨ 0 < offs b (tgt r α c t l).1) (hE : r.EpochsBetween (1 + (N + 2)) t T) : False := by
  have D := O.duo
  have tm := S.team D
  have ord := S.order D hue at_
  have rest : ∀ k, k ≠ l → tgt r α c t k = plc r α c t k := fun k hk => by
    by_cases ik : i = k
    · subst ik; exact hi
    rcases tm.foll_or (j := k) with h | ⟨β, h⟩
    · have h := inner_of tm h
      obtain ⟨h1, h2⟩ := S.rows k ik h
      exact Prod.ext (SevenLastInsideOld.tgt_fst D h) (le_antisymm (by rw [h1]; exact h2) (new k ik h))
    · rcases D.third h with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h hk
      · rw [h, at_]
  by_cases h0 : tgt r α c t l = plc r α c t l
  · have h : tgt r α c t = plc r α c t := funext fun k => by
      by_cases hk : k = l
      · rw [hk, h0]
      · exact rest k hk
    have ord' : InOrder w.1.col (plc r α c t) (tgt r α c t) X := by rw [h]; exact ord
    exact O.opn t ht (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β p hp => tm.lead_near hp, X, ord'⟩))
  have out := hl.resolve_left h0
  obtain ⟨p, -, -, ⟨ip, -⟩, mp, -⟩ := S.pair D
  obtain ⟨h2, h3⟩ := S.rows p ip mp.1
  have h1 := rowOf_le w.1.col X p
  have top : FitTop r α c b X l t := by
    rcases S.top with ⟨g, hg, s, s', -, ⟨s0, -⟩, -, h, -⟩ | ⟨h, h'⟩
    · obtain ⟨h4, h5, -⟩ := fitLooseRest_ray D X hg s'
      rw [h, h4] at out
      exact absurd out (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos s0 h5.le))
    · exact ⟨h, .inr h'⟩
  refine (⟨top, S.inn' D, ?_, p, mp.1, by linarith, by linarith⟩ : FitShadow r α c b b' X l l' t).ends O hH hN hE
  have g : Function.update (tgt r α c t) l (plc r α c t l) = plc r α c t := funext fun k => by
    by_cases hk : k = l
    · subst hk; exact Function.update_self ..
    · rw [Function.update_of_ne hk]; exact rest k hk
  rw [g]
  exact ord

/-- **One event** before the call, unless `l` is at its target strictly inside too early: the state goes on; or `l` leaves its base outwards; or a follower has carried out an old target, and is under its row while `i` is raised. -/
theorem next (S : FitLooseRestSet r α c b b' X A l l' i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (hue : ∃ f f', Inner w.1.n (plc r α c t f).1 ∧ Inner w.1.n (plc r α c t f').1 ∧ w.1.col f ≠ w.1.col f')
    (wait : ¬ (plc r α c t l' = tgt r α c t l' ∧ tgt r α c t i = plc r α c t i)) (soon : ¬ (plc r α c t l' ≠ tgt r α c t l' ∧ tgt r α c t l = plc r α c t l ∧ offs b (plc r α c t l).1 < 0)) :
    FitLooseRestSet r α c b b' X A l l' i (t + 1) ∨ FitExit r α c b b' X l l' (t + 1) ∨ ∃ k, Barred r α c b b' X l l' i k (t + 1) ∧ offs b (plc r α c (t + 1) l).1 ≤ 0 := by
  have D := O.duo
  have tm := S.team D
  have il : i ≠ l := fun h => S.mem.1 b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
  have il' : i ≠ l' := fun h => S.mem.1 b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  have ll : l' ≠ l := fun h => D.ne (by
    have h1 := D.lead' t
    rw [h] at h1
    exact (tm.lead_base (D.lead t) h1))
  have sg : ∀ {β k}, Inner w.1.n (plc r α c t k).1 → signalFor w.1.col (plc r α c (t + 1)) β X k = signalFor w.1.col (plc r α c t) β X k := fun hk => by
    unfold signalFor; rw [D.column (t + 1) hk]
  obtain ⟨j, hj⟩ := fit_event D t
  have mem := mem_next D S.mem
  obtain ⟨p, q, pq, ⟨ip, iq⟩, mp, mq⟩ := S.pair D
  have ne_l : ∀ {k}, Inner w.1.n (plc r α c t k).1 → k ≠ l := fun hk h => hk b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
  have ne_l' : ∀ {k}, Inner w.1.n (plc r α c t k).1 → k ≠ l' := fun hk h => hk b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  have low : ∀ k, i ≠ k → Inner w.1.n (plc r α c t k).1 → (plc r α c (t + 1) k).2 ≤ rowOf w.1.col X k := fun k ik hk => le_next D (S.rows k ik hk).1.le (S.rows k ik hk).2
  have old : j ≠ i → (rowOf w.1.col X i + 3 / 4 ≤ (plc r α c (t + 1) i).2 ∧ rowOf w.1.col X i + 3 / 4 ≤ (tgt r α c (t + 1) i).2) ∧ ((plc r α c (t + 1) i).2 ≤ X - 1 ∧ (tgt r α c (t + 1) i).2 ≤ X - 1) := fun h => by
    rw [(hj i h.symm).1, (hj i h.symm).2]; exact ⟨S.raise, S.ceil⟩
  by_cases drop : ∃ k, i ≠ k ∧ Inner w.1.n (plc r α c t k).1 ∧ (plc r α c (t + 1) k).2 < rowOf w.1.col X k
  · -- an old target is carried out
    obtain ⟨k, ik, hk, h⟩ := drop
    obtain rfl : k = j := by
      by_contra kj
      rw [(hj k kj).1, (S.rows k ik hk).1] at h
      exact lt_irrefl _ h
    obtain ⟨⟨n1, n1'⟩, n2, n3, n4⟩ := S.near D
    obtain ⟨o1, o2⟩ := old ik.symm
    obtain ⟨a1, a2⟩ := hj l' (ne_l' hk).symm
    refine .inr (.inr ⟨k, ⟨mem, ⟨⟨by rw [a1]; exact n2, by rw [a2]; exact n3⟩, by rw [a1]; exact S.inn' D, .inl (by rw [a2]; exact n4.le)⟩, ⟨by rw [a1]; exact n1, by rw [a2]; exact n1'⟩, o2, fun k' ik' hk' => ?_,
      ⟨X, le_rfl, o1, p, q, pq, ⟨mem_next D mp, mem_next D mq⟩, low p ip mp.1, low q iq mq.1⟩, ik, D.inner _ hk, .inl h⟩, by rw [(hj l (ne_l hk).symm).1]; exact S.inn D⟩)
    have hk' := D.inner t hk'
    obtain ⟨e1, e2⟩ := S.rows k' ik' hk'
    by_cases kk : k' = k
    · subst kk
      rcases D.one t k' with ⟨γ, g0, g1, f1, f2⟩ | ⟨-, -, f1, -⟩
      · rw [f2]; exact ge_next D (by rw [e1]; exact e2) le_rfl
      · rw [f1, e1] at h; exact absurd h (lt_irrefl _)
    · rw [(hj k' kk).1, (hj k' kk).2, e1]; exact e2
  push Not at drop
  -- a look of a follower beside `i`, or of `l'`, changes nothing
  have quiet : r.Looks t j → i ≠ j → j ≠ l → tgt r α c (t + 1) j = plc r α c t j := fun hl ij jl => by
    obtain ⟨h0, -, hT⟩ := D.look hl
    by_cases at_ : plc r α c t l' = tgt r α c t l'
    · exact fitLooseRest_still tm (S.order D hue at_) (D.lead' t) (fun β p hp => D.third hp) S.mem.1.foll S.mem.2 S.raise.1 (fun k ik hk => (S.rows k ik (inner_of tm hk)).1) (at_.trans S.aim) ij jl hT
    · rcases tm.foll_or (j := j) with h | ⟨β, h⟩
      · rw [(S.alone O ht at_).stay j ij (inner_of tm h), h0]
      · rcases D.third h with ⟨-, h⟩ | ⟨-, h⟩
        · exact absurd h jl
        · subst h; exact absurd h0.symm at_
  have row : ∀ k, i ≠ k → Inner w.1.n (plc r α c (t + 1) k).1 → (plc r α c (t + 1) k).2 = rowOf w.1.col X k ∧ (tgt r α c (t + 1) k).2 ≤ rowOf w.1.col X k := fun k ik hk => by
    have hk := D.inner t hk
    refine ⟨le_antisymm (low k ik hk) (drop k ik hk), ?_⟩
    by_cases kj : k = j
    · subst kj
      rcases D.one t k with ⟨-, -, -, -, f2⟩ | ⟨hl, -, -, -⟩
      · rw [f2]; exact (S.rows k ik hk).2
      · rw [quiet hl ik (ne_l hk)]; exact (S.rows k ik hk).1.le
    · rw [(hj k kj).2]; exact (S.rows k ik hk).2
  have way : j ≠ l' → (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ plc r α c (t + 1) l' = onWay b' X (signalFor w.1.col (plc r α c (t + 1)) b' X i) s) ∧ tgt r α c (t + 1) l' = signalFor w.1.col (plc r α c (t + 1)) b' X i := fun h => by
    rw [sg S.mem.1, (hj l' h.symm).1, (hj l' h.symm).2]; exact ⟨S.way, S.aim⟩
  have mk : (∃ g, Mem (plc r α c t) b g ∧ ∃ s s' : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ s' ∧ s' ≤ 1) ∧ plc r α c (t + 1) l = onWay b X (signalFor w.1.col (plc r α c t) b X g) s ∧
      tgt r α c (t + 1) l = onWay b X (signalFor w.1.col (plc r α c t) b X g) s' ∧ (A → s = 0 ∧ s' = 0)) ∨ (plc r α c (t + 1) l = (b, X) ∧ 0 < offs b (tgt r α c (t + 1) l).1 ∧ (tgt r α c (t + 1) l).2 = X) →
      (∃ g, Mem (plc r α c (t + 1)) b g ∧ ∃ s s' : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ s' ∧ s' ≤ 1) ∧ plc r α c (t + 1) l = onWay b X (signalFor w.1.col (plc r α c (t + 1)) b X g) s ∧
      tgt r α c (t + 1) l = onWay b X (signalFor w.1.col (plc r α c (t + 1)) b X g) s' ∧ (A → s = 0 ∧ s' = 0)) ∨ (plc r α c (t + 1) l = (b, X) ∧ 0 < offs b (tgt r α c (t + 1) l).1 ∧ (tgt r α c (t + 1) l).2 = X) := fun h => by
    rcases h with ⟨g, hg, s, s', h⟩ | h
    · exact .inl ⟨g, mem_next D hg, s, s', by rw [sg hg.1]; exact h⟩
    · exact .inr h
  have top : j ≠ l → _ := fun h => mk (by rw [(hj l h.symm).1, (hj l h.symm).2]; exact S.top)
  by_cases ji : j = i
  · subst ji
    refine .inl ⟨mem, ⟨ge_next D S.raise.1 S.raise.2, ?_⟩, ⟨le_next D S.ceil.1 S.ceil.2, ?_⟩, row, (way il').1, (way il').2, top il⟩
    all_goals
      rcases D.one t j with ⟨-, -, -, -, e2⟩ | ⟨hl, h0, -, -⟩
      · rw [e2]; first | exact S.raise.2 | exact S.ceil.2
      · have h := S.look O n8 ht (fun h => wait ⟨h, h0⟩) hl
        first | exact h.1 | exact h.2
  by_cases jl : j = l
  · subst jl
    have go := fun h => (⟨mem, (old ji).1, (old ji).2, row, (way ll.symm).1, (way ll.symm).2, mk h⟩ : FitLooseRestSet r α c b b' X A j l' i (t + 1))
    rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, h0, e1, hT⟩
    · rcases S.top with ⟨g, hg, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, h1, h2, h3⟩ | h
      · refine .inl (go (.inl ⟨g, hg, s + γ * (s' - s), s', ⟨?_, ?_⟩, ⟨s0', s1'⟩, by rw [e1, h1, h2, mix_onWay], by rw [e2, h2], fun a => ?_⟩))
        · nlinarith [mul_nonneg g0 s0', mul_nonneg (sub_nonneg.2 g1) s0]
        · nlinarith [mul_nonneg g0 (sub_nonneg.2 s1'), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 s1)]
        · obtain ⟨a1, a2⟩ := h3 a
          exact ⟨by rw [a1, a2]; ring, a2⟩
      · have F : FitTop r α c b X j t := ⟨h.1, .inr h.2⟩
        rcases FitTop.move F D g0 e1 e2 with ⟨h1, -⟩ | ⟨h1, h2, h3⟩
        · exact .inl (go (.inr (by rw [h1, e2]; exact h)))
        · have h4 := rowOf_le w.1.col X p
          have pj := ne_l mp.1
          obtain ⟨h5, h6⟩ := S.rows p ip mp.1
          exact .inr (.inl ⟨h1, ⟨h2, h3⟩, by rw [(hj l' ll).1]; exact S.inn' D, p, D.inner _ mp.1, by rw [(hj p pj).1]; linarith, by rw [(hj p pj).2]; linarith⟩)
    · by_cases at_ : plc r α c t l' = tgt r α c t l'
      · obtain ⟨g, hg, og, s, s', s0, s1, s0', ss, h1, h2⟩ := fitLooseRest_back tm (S.order D hue at_) (D.lead t) (D.lead' t) D.ne S.mem.1.foll S.mem.2 S.raise.1 (fun k ik hk => (S.rows k ik (inner_of tm hk)).1) hT
        refine .inl (go (.inl ⟨g, ⟨inner_of tm hg, og⟩, s, s', ⟨s0, s1⟩, ⟨s0', ss.trans s1⟩, by rw [e1]; exact h1, h2, fun a => ?_⟩))
        have h3 : (plc r α c t j).1 = b := by
          rcases S.top with ⟨g', -, s₁, s₁', -, -, h3, -, h4⟩ | ⟨h3, -⟩
          · rw [h3, (h4 a).1, onWay_zero]
          · rw [h3]
        obtain rfl : s = 0 := (tm.way_facts (col := w.1.col) (Ξ := X) (D.lead t).1 hg og s0 s1).2.2.2.2.2.1 (by rw [← h1]; exact h3)
        exact ⟨rfl, le_antisymm ss s0'⟩
      · have top : plc r α c t j = (b, X) := by
          rcases S.top with ⟨g, hg, s, s', ⟨s0, -⟩, -, h1, -⟩ | ⟨h1, -⟩
          · obtain ⟨h4, h5, -⟩ := fitLooseRest_ray D X hg s
            rcases s0.eq_or_lt with h | h
            · rw [h1, ← h, onWay_zero]
            · exact absurd ⟨at_, h0, by rw [h1, h4]; exact mul_neg_of_pos_of_neg h h5⟩ soon
          · exact h1
        rcases S.look_top O ht at_ hl top with h | h
        · exact .inl (go (.inl ⟨p, mp, 0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, by rw [e1, onWay_zero, top], by rw [h, onWay_zero, top], fun _ => ⟨rfl, rfl⟩⟩))
        · exact .inl (go (.inr ⟨by rw [e1]; exact top, h⟩))
  by_cases jl' : j = l'
  · subst jl'
    left
    obtain ⟨s, s0, s1, h⟩ := S.way
    rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, h0, e1, -⟩
    · refine ⟨mem, (old ji).1, (old ji).2, row, ⟨s + γ * (1 - s), ?_, ?_, ?_⟩, by rw [sg S.mem.1, e2]; exact S.aim, top jl⟩
      · nlinarith [mul_nonneg g0 (sub_nonneg.2 s1)]
      · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 s1)]
      · rw [sg S.mem.1, e1, S.aim, h, ← mix_onWay, onWay_one]
    · exact ⟨mem, (old ji).1, (old ji).2, row, ⟨s, s0, s1, by rw [sg S.mem.1, e1]; exact h⟩, by rw [sg S.mem.1, quiet hl (Ne.symm ji) jl, ← h0]; exact S.aim, top jl⟩
  · exact .inl ⟨mem, (old ji).1, (old ji).2, row, (way jl').1, (way jl').2, top jl⟩

/-- **The state before the call leads in time to the end of the start, or to the late state within two epochs.** -/
theorem late (S : FitLooseRestSet r α c b b' X A l l' i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hue : ∃ f f', Inner w.1.n (plc r α c t f).1 ∧ Inner w.1.n (plc r α c t f').1 ∧ w.1.col f ≠ w.1.col f') (hE : r.EpochsBetween (lostEpochs J N + 1 + 1) t T) :
    ∃ u u' v, r.Epoch t u ∧ r.Epoch u u' ∧ t ≤ v ∧ v < u' ∧ FitLooseRestLate r α c b b' X A l l' i v := by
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
  by_contra no
  have none : ∀ {τ}, t ≤ τ → τ < u' → ¬ FitLooseRestLate r α c b b' X A l l' i τ := fun h1 h2 h => no ⟨u, u', _, E, E', h1, h2, h⟩
  have flag : ∀ {τ}, FitLooseRestSet r α c b b' X A l l' i τ → offs b (tgt r α c τ l).1 ≤ 0 → A → tgt r α c τ l = plc r α c τ l ∧ plc r α c τ l = (b, X) := fun S h a => by
    rcases S.top with ⟨g, -, s, s', -, -, h1, h2, h3⟩ | ⟨-, h1, -⟩
    · obtain ⟨rfl, rfl⟩ := h3 a
      exact ⟨by rw [h1, h2], by rw [h1, onWay_zero]⟩
    · linarith
  have stop : ∀ {τ}, t ≤ τ → τ < u' → FitLooseRestSet r α c b b' X A l l' i τ → ¬ (plc r α c τ l' = tgt r α c τ l' ∧ tgt r α c τ i = plc r α c τ i) := fun {τ} h1 h2 S h' => by
    by_cases o1 : ∃ k, i ≠ k ∧ Inner w.1.n (plc r α c τ k).1 ∧ (tgt r α c τ k).2 < (plc r α c τ k).2
    · exact none h1 h2 ⟨S, .inl ⟨h', .inl o1⟩⟩
    push Not at o1
    by_cases o2 : tgt r α c τ l ≠ plc r α c τ l ∧ offs b (tgt r α c τ l).1 ≤ 0
    · exact none h1 h2 ⟨S, .inl ⟨h', .inr ⟨fun a => o2.1 (flag S o2.2 a).1, o2⟩⟩⟩
    refine S.call_ends O hH hN (by omega) (hues τ) h'.1 h'.2 o1 ?_ (epochs_earlier h2.le E1)
    by_cases h0 : tgt r α c τ l = plc r α c τ l
    · exact .inl h0
    · exact .inr (not_le.1 fun h => o2 ⟨h0, h⟩)
  have soon : ∀ {τ}, t ≤ τ → τ < u' → FitLooseRestSet r α c b b' X A l l' i τ → ¬ (plc r α c τ l' ≠ tgt r α c τ l' ∧ tgt r α c τ l = plc r α c τ l ∧ offs b (plc r α c τ l).1 < 0) := fun h1 h2 S h =>
    none h1 h2 ⟨S, .inr ⟨fun a => by
      have h3 := h.2.2
      rw [(flag S (by rw [h.2.1]; exact h3.le) a).2, offs_base D.b0] at h3
      exact lt_irrefl _ h3, h⟩⟩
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
      · exact (F.ends O n8 hH hN hJ (fun h => by linarith) (epochs_earlier (by omega) hE)).elim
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

end FitLooseRestSet

end event

/-! ## 3. The first last step -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenReturns (offs_mix offs_inj)
open SevenRowGroups (offs_base)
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
open SevenLastHomeInFitLoose (FitLooseHues fitLoose_less)
open SevenLastHomeInFitLooseLeft (FitLooseLeftRest FitLooseLeftNoose InFitLooseLeft HomeFitLooseLeft fitLooseLeft_near over_or_homeFitLooseLeft)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {a : Fin w.1.m} {s s₀ t T N J : ℕ} {H X : ℝ}

/-- **`FitLooseLeftRest` with all followers beside the misreader exactly on their rows is `FitLooseRestSet`**, for `A` = `l` rests.  Old targets are allowed. -/
theorem fitLooseRest_set (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (hc : r.Looks t i) (V : Views w.1.col (plc r α c t) i a X) (hi : i ∈ halfOf (plc r α c t) b')
    (high : 3 / 4 ≤ gap w.1.col (plc r α c t) X i) (Q : SevenLastHomeInLure.Ready r α c b' b l' l i X t) (F : FitLooseLeftRest r α c b b' l i X t)
    (flat : ∀ k, i ≠ k → Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 = rowOf w.1.col X k) : FitLooseRestSet r α c b b' X (tgt r α c t l = plc r α c t l) l l' i t := by
  have D := O.duo
  have tm := P.team D P.le le_rfl
  have still : tgt r α c t i = plc r α c t i := (D.look hc).1
  have own := (abs_le.1 V.own.1).2
  have a1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  unfold row at own
  unfold gap at high
  obtain ⟨-, at_, h⟩ := F
  have X2 : (plc r α c t l).2 = X := congrArg Prod.snd at_
  refine ⟨⟨inner_of tm (mem_half.1 hi).1, (mem_half.1 hi).2⟩, ⟨by linarith, by rw [still]; linarith⟩, ⟨by linarith, by rw [still]; linarith⟩,
    fun k ik hk => ⟨flat k ik hk, by rw [← flat k ik hk]; exact (P.loose t P.le le_rfl).sink k hk⟩, ⟨0, le_rfl, zero_le_one, by rw [onWay_zero]; exact Prod.ext home' Q.1.1⟩, Q.1.2.1, .inl ?_⟩
  rcases h with inw | ⟨rest, -⟩
  · obtain ⟨g, hg, σ, s0, s1, h1, h2, -⟩ := SevenLastHomeInDrift.aim_point P.symm O.symm n8 hH.symm hN hE (congrArg Prod.fst at_) inw
    rw [X2] at h1 h2
    refine ⟨g, ⟨inner_of tm (mem_half.1 hg).1, (mem_half.1 hg).2⟩, 0, σ, ⟨le_rfl, zero_le_one⟩, ⟨s0.le, s1⟩, by rw [onWay_zero, at_], Prod.ext (offs_inj D.b0 ?_) ?_, fun h => ?_⟩
    · rw [h1]
      show _ = offs b (b + σ * ((signalFor w.1.col (plc r α c t) b X g).1 - b))
      rw [offs_mix D.b0, offs_base D.b0]; ring
    · rw [h2]
      show _ = X + σ * ((signalFor w.1.col (plc r α c t) b X g).2 - X)
      ring
    · rw [h, at_, offs_base D.b0] at inw; exact absurd inw (lt_irrefl _)
  · obtain ⟨p, -, hp, -, op, -, -⟩ := tm.served_two (D.lead t).1
    exact ⟨p, ⟨inner_of tm hp, op⟩, 0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, by rw [onWay_zero, at_], by rw [onWay_zero, rest, at_], fun _ => ⟨rfl, rfl⟩⟩

/-- **A follower `k` of the half of `l` is above its row for `X`**, by at most `1/4`.  Every other follower of this half is exactly on its row.  If the target of `l` is strictly inside and such a follower is under way, then it is nearer to `b` than `k`; if not, then the target of `k` is on its row or under it. -/
def FitLooseRestHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  ∃ k, Mem (plc r α c t) b k ∧ rowOf w.1.col X k < (plc r α c t k).2 ∧ (plc r α c t k).2 ≤ rowOf w.1.col X k + 1 / 4 ∧
    (∀ f, f ≠ k → Mem (plc r α c t) b f → (plc r α c t f).2 = rowOf w.1.col X f ∧
      (offs b (tgt r α c t l).1 < 0 → (tgt r α c t f).2 < (plc r α c t f).2 → |(plc r α c t f).1 - b| < |(plc r α c t k).1 - b|)) ∧
    (0 ≤ offs b (tgt r α c t l).1 → (tgt r α c t k).2 ≤ rowOf w.1.col X k)

/-- **What is left of `FitLooseLeftRest`**: every follower beside `i` in the half of `l'` is exactly on its row for `X`, and nearer than `i` if it is under way; and
`FitLooseRestHigh`, a follower of the half of `l` is above its row; or the late state `FitLooseRestLate` comes within two epochs. -/
def FitLooseRestLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  FitLooseLeftRest r α c b b' l i X t ∧
    (∀ k, i ≠ k → Mem (plc r α c t) b' k → (plc r α c t k).2 = rowOf w.1.col X k ∧ ((tgt r α c t k).2 < (plc r α c t k).2 → |(plc r α c t k).1 - b'| < |(plc r α c t i).1 - b'|)) ∧
    (FitLooseRestHigh r α c b l X t ∨ ∃ u u' v, r.Epoch t u ∧ r.Epoch u u' ∧ t ≤ v ∧ v < u' ∧ FitLooseRestLate r α c b b' X (tgt r α c t l = plc r α c t l) l l' i v)

/-- **`FitLooseLeftRest` at the first last step is `FitLooseRestLeft`** in a run that is not over up to `T`. -/
theorem fitLooseRest_left (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE₂ : r.EpochsBetween (lostEpochs J N + 1 + 1) t T)
    (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (hc : r.Looks t i) (V : Views w.1.col (plc r α c t) i a X) (hi : i ∈ halfOf (plc r α c t) b')
    (high : 3 / 4 ≤ gap w.1.col (plc r α c t) X i) (flat : ∀ f ∈ halfOf (plc r α c t) b', f ≠ i → gap w.1.col (plc r α c t) X f = 0) (Q : SevenLastHomeInLure.Ready r α c b' b l' l i X t)
    (F : FitLooseLeftRest r α c b b' l i X t) : FitLooseRestLeft r α c b b' l l' i X t := by
  have D := O.duo
  have tm := P.team D P.le le_rfl
  have mi : Mem (plc r α c t) b' i := ⟨inner_of tm (mem_half.1 hi).1, (mem_half.1 hi).2⟩
  have X1 : (plc r α c t l).1 = b := congrArg Prod.fst F.2.1
  have X2 : (plc r α c t l).2 = X := congrArg Prod.snd F.2.1
  have on : ∀ k, i ≠ k → Mem (plc r α c t) b' k → (plc r α c t k).2 = rowOf w.1.col X k := fun k ik mk => by
    have h := flat k (mem_half.2 ⟨mk.1.foll, mk.2⟩) ik.symm
    unfold gap at h; linarith
  refine ⟨F, fun k ik mk => ⟨on k ik mk, fitLooseLeft_near P O (by omega) hH hN hE home' inw mi (by rw [Q.1.1]; unfold gap at high; linarith) ik mk⟩, ?_⟩
  have ne : ∀ {k}, Mem (plc r α c t) b k → i ≠ k := fun mk h => by
    subst h
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol mk.1.foll) mk.2 mi.2)
  by_cases up : ∃ k, Mem (plc r α c t) b k ∧ rowOf w.1.col X k < (plc r α c t k).2
  · obtain ⟨k, mk, h⟩ := up
    have h1 := (abs_le.1 (V.others k (ne mk).symm mk.1.foll).1).2
    refine .inl ⟨k, mk, h, by unfold gap at h1; linarith, fun f fk mf => ⟨le_antisymm (not_lt.1 fun h2 => ?_) (Q.2 f (ne mf) mf.1).1, fun hl pend => ?_⟩, fun hl => ?_⟩
    · refine (not_both tm D.even (D.lead t).1 (D.lead' t).1 D.ne mf mk fk (ne mf).symm (ne mk).symm V).2 ⟨?_, ?_⟩ <;> unfold gap <;> linarith
    · exact fitLooseLeft_near P.symm O.symm (by omega) hH.symm hN hE X1 hl mk (by rw [X2]; exact h) fk.symm mf pend
    · exact ((Q.2 k (ne mk) mk.1).2 h).resolve_right fun h2 => absurd h2.2 (not_lt.2 hl)
  · push Not at up
    refine .inr ((fitLooseRest_set P O n8 hH hN hE home' hc V hi high Q F fun k ik hk => ?_).late O n8 hH hN hJ F.1 hE₂)
    have ho : Own b (plc r α c t k).1 ∨ Own b' (plc r α c t k).1 := by
      have hh : b' = -b := by
        rcases (base_even D.even).1 (D.lead 0).1 with h1 | h1 <;> rcases (base_even D.even).1 (D.lead' 0).1 with h2 | h2 <;> first
          | exact absurd (h2.trans h1.symm) D.ne
          | exact absurd (h1.trans h2.symm) D.ne
          | linarith
      unfold Own
      rw [hh]
      rcases le_total 0 ((plc r α c t k).1 * b) with h | h
      · exact .inl h
      · exact .inr (by linarith)
    rcases ho with h | h
    · exact le_antisymm (up k ⟨hk, h⟩) (Q.2 k ik hk).1
    · exact on k ik ⟨hk, h⟩

/-- **What is left of `FitLooseLeftNoose`**: `FitLooseRestLeft` in place of `FitLooseLeftRest` in case (1); case (2) is untouched. -/
def FitLooseRestNoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  FitLooseHues r α c t ∧
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f = 0) ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ (plc r α c t l').2 = X ∧
    ((i = j ∧ SevenLastHomeInLure.Ready r α c b' b l' l i X t ∧ CanFit r α c b l X t ∧ FitLooseRestLeft r α c b b' l l' i X t) ∨
      (i ∈ halfOf (plc r α c t) b ∧ SevenLastHomeInLure.Ready r α c b b' l l' i X t ∧ offs b (tgt r α c t l).1 < 0 ∧ (plc r α c t l).2 = (plc r α c t l').2 ∧
        (Shallow r α c b' j (plc r α c t l').2 t ∨
          ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g (plc r α c t l').2 v)))

/-- It is a part of `FitLooseLeftNoose`. -/
theorem FitLooseRestNoose.noose (h : FitLooseRestNoose r α c b b' l l' X t) : FitLooseLeftNoose r α c b b' l l' X t := by
  obtain ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  exact ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) id⟩

/-- **`FitLooseLeftNoose` leads in time to the end of the start, or it is `FitLooseRestNoose`.** -/
theorem over_or_fitLooseRestNoose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE₂ : r.EpochsBetween (lostEpochs J N + 1 + 1) t T)
    (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : FitLooseLeftNoose r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ FitLooseRestNoose r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  obtain ⟨h0, i, a, j, h1, V, ne, hj, up, oth, h7, h8, h⟩ := h
  refine .inr ⟨h0, i, a, j, h1, V, ne, hj, up, oth, h7, h8, h.imp (fun ⟨ij, Q, C, F⟩ => ⟨ij, Q, C, ?_⟩) id⟩
  exact fitLooseRest_left P O n8 hH hN hJ hE hE₂ home' inw h1.2.1 V (by rw [ij]; exact hj) h7 (fun f hf hfi => by rw [← h8]; exact oth f hf (by rw [← ij]; exact hfi)) Q F

/-! ## 4. The joined statements -/

/-- `InFitLooseLeft` with `FitLooseRestNoose` in place of `FitLooseLeftNoose`. -/
structure InFitLooseRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InFitLooseLeft r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Crest r α c b' l' X t ∧ FitLooseRestNoose r α c b b' l l' X t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- **`InFitLooseLeft` leads in time to the end of the start, or it is `InFitLooseRest`.** -/
theorem over_or_inFitLooseRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) (home' : (plc r α c t l').1 = b') (h : InFitLooseLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ InFitLooseRest r α c b b' l l' X t := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E3 : r.EpochsBetween (lostEpochs J N + 1 + 1) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs SevenLooseReturn.outEpochs lostEpochs; omega)
  have L := (fitLoose_less h.old.old).old.old
  rcases h.why with ⟨hf, hC, hS⟩ | h'
  · exact (over_or_fitLooseRestNoose D n8 hF hH hN hJ K st first E1 E3 home' L.inw hS).imp id fun h1 => ⟨h, .inl ⟨hf, hC, h1⟩⟩
  · exact .inr ⟨h, .inr h'⟩

/-- `HomeFitLooseLeft` with its second part cut down to `InFitLooseRest`; `OutRest` is untouched. -/
def HomeFitLooseRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InFitLooseRest r α c b b' l l' X t)

/-- It is a part of `HomeFitLooseLeft`. -/
theorem HomeFitLooseRest.left (h : HomeFitLooseRest r α c b b' l l' t) : HomeFitLooseLeft r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.old⟩

/-- **Case B with both leaders on their base columns, at least eight robots: over in time, or `HomeFitLooseRest` for one order of the two leaders.** -/
theorem over_or_homeFitLooseRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeFitLooseRest r α c b b' l l' t ∨ HomeFitLooseRest r α c b' b l' l t := by
  rcases over_or_homeFitLooseLeft D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inFitLooseRest D n8 hF hH hN hJ K st first hE home' h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inFitLooseRest D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE home h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInFitLooseRest

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
