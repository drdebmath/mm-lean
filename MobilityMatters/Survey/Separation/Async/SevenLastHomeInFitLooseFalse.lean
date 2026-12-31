module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInFitLooseCall

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: the false last signal after the right call

Hub task 8114, after 8092 (`SevenLastHomeInFitLooseCall.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: of the state `FitLooseCallHome` that 8092 left open, the false last signal of a **wrong** colour and the leaders called down too early (`FitLooseCallDown`) are settled, if two followers beside the misreader without an old target have different colours.  The false last signal of the **right** colour is left, and only at a time at which a robot looks and sees it.

**The state.**  *At the call*, at a time `v`: `l'` is at the signal point of the misreader `i` under the level `X`, `i` is at its target and `3/4` or more above its row, every other follower is exactly on its row for `X`.  A follower beside `i` can have an *old target*, under its row.  `K` is the set of those followers.

## Results

1. **After the call** (`fitLooseFalse_call`), every even `n ≥ 8`, any number of colours, every scheduler.  Let `K` have at least one and **at most `n - 7`** followers (one for `n = 8`), in any half; let `l` be at rest or aim outwards; and let two followers outside `K`, beside `i`, have different colours.  Then the start is over in time, unless `FitLooseFalseSeen` comes for one follower `k` of `K`:
   * `FitLooseFalseTrue`, **a last signal of the right colour at the wrong time**: both leaders are exactly on their base columns; `k` is under its row, at most `1/4`, with its target under the row; every follower is within `1/4` of its row; **the leader of the half of `k` has the colour of `k`**; and `k` is the closest follower of its colour in this half, nobody left out;
   * and at this time **a robot looks and sees a level**: it has a good view (`Snd`), or it is a follower that gets a new target.
2. **What is taken out of `FitLooseCallHome` is settled**, for such followers: `FitLooseCallShallow` if the leader of the half of `k` has another colour, or if `k` is the closest one only with a robot left out, or if no robot that looks sees a level; and **`FitLooseCallDown` in full** (item 2 of the task).
3. **The residual** (`over_or_homeFitLooseFalse`): `FitLooseFalseState` in place of `FitLooseCallState`.  It is `FitLooseCallState`, and `FitLooseFalseSeen` comes, or `FitLooseFalseOne`: all followers beside `i` without an old target have one colour.  In that second case `FitLooseCallHome` is left as it was.
   `FitLooseFalseSeen.call`, `FitLooseFalseLeft.call`, `FitLooseFalseNoose.call`, `InFitLooseFalse.call` and `HomeFitLooseFalse.call` give the containment in the old ones.

**A call with no old target and `l` at rest** is not a case here: `SevenLastHomeInFitLooseRest.FitLooseRestSet.call_ends` settles it (nothing old, `l` at its target or aiming outwards: the start ends).

## Why

* Let `k` of `K` move under its row.  Three followers rest exactly on their rows for `X`, so nobody reads another level (`fitLooseFalse_level`, `fitLooseFalse_views`): three callers with one offset would be two in one half that call one leader.
* **In a final view each follower off its row calls a leader of its own colour.**  So `k` calls the leader of its half.  A robot that knows the colour of this leader, that is, everybody but this leader itself, sees a level only if this colour is that of `k` (`FitLooseFalseHeld.still`, `FitLooseFalseHeld.sight`).
* So, without a right signal, the followers near their rows stay, `k` stays or sinks (`FitLooseFalseHeld.sink`), and **the leader of the other half never has a good view again**.  The leader of the half of `k` can take the colour of `k` for its own, and obey; it stays on its base column, and this does no harm:
  `SevenLastHomeAlone.blind_over` ends the start with one blind leader, one resting follower and no home line, and it does not ask for a leader that is up.  This is why the leaders may be down when `k` moves.
* **No service fits** (`fitLooseFalse_serve`): with a leader at `X - 1/3` or higher this is `fitLooseCall_serve`; if both are lower, neither is strictly inside, so nobody is signalled to, and followers of two colours near their rows for `X` are not all on the height or on their rows of another service.  The same two colours exclude a home line.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *In time* is `ht : t ≤ T`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); `hJ` is one for `J`; *Frame* is `hF : IsFrame`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Hues* is `hue` (two followers of different colours).
*Team* is `tm` (the team on its columns), `ho` its even size, *Bases* are `hb`, `hb'`, `ne` (two different bases).  *Held* is `S : FitLooseFalseHeld` at `t`.  *No right signal* is `no`: not `FitLooseFalseSeen`, at `t` or at all times named up to `T`.  *More* is `hE` with `lostEpochs J N + 1` epochs from `T₁` to `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`fitLooseFalse_call`** | `S : FitLooseRestSet` at `v`, Open, Eight, Bounds, `hJ`, Hues, `at_` (`l'` at its target), `hi` (`i` at its target), `few : FitLooseCallFew` (the old targets are those of `K`, one or more and at most `n - 7`, and `l` is at rest or aims outwards), No right signal from `v` to `T` for a follower of `K`, `two` (two followers beside `i`, not in `K`, of different colours), `hE` (`lostEpochs J N + 1` epochs from `v`) | PROVED: contradiction |
| **`over_or_homeFitLooseFalse`** | Duo, Eight, Frame, Bounds, `hJ`, Rooted, `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (the target of a leader is off its base column), `hE` (`crestEpochs` and twice `lostEpochs J N + 1` epochs) | PROVED: over in time, or `HomeFitLooseFalse` for one of the two leaders |
| `fitLooseFalse_state`, `fitLooseFalse_noose`, `fitLooseFalse_inFit` | `h` (`FitLooseCallState` at `v`, `FitLooseCallNoose`, `InFitLooseCall`, up to `T₁`), Open, Eight, Bounds, `hJ`, More; for the first also `vT : v ≤ T₁` and Hues at `v` | PROVED: `FitLooseFalseState`, `FitLooseFalseNoose`, `InFitLooseFalse`, up to `T` |
| `FitLooseFalseTrue.shallow`; `FitLooseFalseSeen.call` | `h`, the state named, Duo, `hk` (`k` is a follower) | PROVED: `FitLooseCallShallow`; `FitLooseCallHome` |
| `FitLooseFalseLeft.call`, `FitLooseFalseNoose.call`, `InFitLooseFalse.call`, `HomeFitLooseFalse.call` | `h`, the state named | PROVED: `FitLooseCallLeft`, `FitLooseCallNoose`, `InFitLooseCall`, `HomeFitLooseCall` |
| **`FitLooseFalseHeld.ends`**; `.ends_own` | Held, Open, Eight, Bounds, `hJ`, No right signal from `t` to `T`, `hE` (`lostEpochs J N` epochs); for `.ends_own` also `own` (`k` in the half of `l`) | PROVED: contradiction |
| `FitLooseFalseHeld.next` | Held, Open, Eight, In time, No right signal at `t` | PROVED: Held after one event |
| `FitLooseFalseHeld.still` | Held, Open, In time, No right signal at `t`, `hl` (`j` looks), `kj` (`j` is not `k`), `hj` (`j` is a follower), `near` (`j` within `1/4` of its row) | PROVED: the new target of `j` is its place |
| `FitLooseFalseHeld.sink` | Held, Open, Eight, In time, No right signal at `t`, `hl` (`k` looks) | PROVED: the new target of `k` is under its row |
| `FitLooseFalseHeld.sight` | Held, Duo, `hS` (`l'` has a good view) | PROVED: Team, both leaders on their base columns, a final phase for `X`; `k` in the half of `l'`, or `FitLooseFalseTrue` |
| `FitLooseFalseHeld.held_next`; `.lead_next` | Held, Open, In time; for the first also `h` (`l'` not strictly inside, with its target) | PROVED: the same for `l'` after one event; `FitLooseFalseLead` for `l'` after one event |
| `FitLooseFalseHeld.no_serve`; `.home` | Held, Duo, Team, `ko` (`o` is not `k`), `cf` (`o` sees the right colours of the other followers); for the first also `hc` (present colours); for the second `hS` (`o` sees a final phase) | PROVED: `o` sees no service; both leaders on their base columns |
| `FitLooseFalseHeld.no_home`, `.rows`, `.symm`; `.ne`; `.team` | Held; Held and `hj` (`j` in `F`); Duo and `out` (no leader outside) | PROVED: no home line, the rows of `F`, the leaders exchanged; `k` is not `j`; Team |
| `FitLooseFalseTrue.symm`, `FitLooseFalseSeen.symm` | `h` | PROVED: the leaders exchanged |
| `fitLooseFalse_serve` | Team, `ho`, Bases, `hl`, `hl'`, `third` (the two leaders), `lead`, `lead'` (each not strictly inside, or at `X - 1/3` or higher), `three` (three robots in `F`), `more` (four, or one leader not strictly inside), `rest` (`F` on its rows), `hk`, `ok`, `low` (`k`, not `o`, is a follower under its row), `hg`, `near`, `hj`, `gj` (`g` within `1/4` of its row, of another colour than `j` in `F`), `hc`, `cf` | PROVED: `o` sees no service |
| `fitLooseFalse_views` | Team, `ho`, Bases, `V : Views` of `o` for a level, `three`, `rest`, `own` (`o` takes its true colour for its own if it is in `F`) | PROVED: the level is `X` |
| `fitLooseFalse_level` | Team, `ho`, Bases, `pq`, `ps`, `qs`, `call` (three followers call with one offset `L`, each the closest one of its colour among them) | PROVED: contradiction |
| `fitLooseFalse_rank` | `h1`, `h2` (two ranks less than `1` apart) | PROVED: they are equal |
| `FitLooseFalseTrue`, `FitLooseFalseSeen`, `FitLooseFalseLead`, `FitLooseFalseHeld`, `FitLooseFalseOne`, `FitLooseFalseState`, `FitLooseFalseLeft`, `FitLooseFalseNoose`, `InFitLooseFalse`, `HomeFitLooseFalse` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **What follows `InFitLooseFalse`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InFitLooseRest`:
  * *case (1), `Ready`, `CanFit` and `FitLooseFalseLeft`*: a misread colour, `Crest`, the misreader is `j` itself, two follower colours, `l` at `(b, X)` with its target strictly inside (b) or at rest beside a follower under way (c), **and** one of these:
    * `FitLooseRestHigh` (item 5 of the task): a follower of the half of `l` is above its row for `X` at `t`.  Nothing new here;
    * at the call, one or more and at most `n - 7` old targets, `l` at rest or aiming outwards, and later **`FitLooseFalseSeen`**, the last signal of the right colour at the wrong time.  What the robot that sees it does next is not followed;
    * at the call, the same old targets and `l`, and **`FitLooseFalseOne`**: all followers beside `i` without an old target have one colour, with `FitLooseCallShallow` or `FitLooseCallDown` later, as in 8092;
    * at the call, **more than `n - 7` old targets** (two or more for `n = 8`; item 3 of the task): as in 8073, with `FitLooseLateMany` at the call or `FitLooseLateHome` later;
    * at the call, **`l` under way inwards** (only case (b); item 4 of the task), with or without old targets of followers: as in 8073, with `FitLooseLateMany` at the call or `FitLooseLateHome` later;
    * *too early* (only case (b)): `l` is at its target strictly inside and `l'` has not arrived.  Nothing new here.
  * *case (2), `Ready` for `l`*: as in `SevenLastHomeInFit.lean`, with `Shallow` or a later state `Fallen`, and two follower colours.  Nothing new here.
  * *no misread colour, `Perch`* with at least three colours and `PerchLeft`.  Nothing new here.
  None of them is shown to end, nor to be impossible, and no run with one of them is given.
* `FitLooseFalseSeen` is a condition on one state and the look at that time, but at a later time than `t`, so `FitLooseFalseState` depends on the run up to `T`; it is not shown that it can be reached.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeFitLooseFalse` as it is, for every even `n ≥ 8`.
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

namespace SevenLastHomeInFitLooseFalse

/-! ## 1. One view -/

section view

open SevenLastBadInside (Shown)
open SevenLastFalls (Views)
open SevenLastHomeInFitLooseCall (fitLooseCall_pigeon fitLooseCall_side fitLooseCall_serve)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c κ : Fin n → Fin m} {e : Fin n ≃ Fin n} {k l l' o p q s g j : Fin n} {a : Fin m} {b b' h L X Ξ : ℝ} {F : Finset (Fin n)}

/-- Two ranks less than `1` apart are equal. -/
theorem fitLooseFalse_rank {u v : ℕ} (h1 : (u : ℝ) - v < 1) (h2 : (v : ℝ) - u < 1) : u = v := by
  have h1 : (u : ℝ) < v + 1 := by linarith
  have h2 : (v : ℝ) < u + 1 := by linarith
  have h1 : u < v + 1 := by exact_mod_cast h1
  have h2 : v < u + 1 := by exact_mod_cast h2
  omega

/-- **Three followers do not all call with one offset `L`**: two of them are in one half, call one leader, and only the closest one of a colour calls. -/
theorem fitLooseFalse_level (tm : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (hb' : Base n b') (ne : b ≠ b') (pq : p ≠ q) (ps : p ≠ s) (qs : q ≠ s)
    (call : ∀ u, u = p ∨ u = q ∨ u = s → Foll n (x u).1 ∧ ∃ β P, Leads x β P ∧ κ P = col u ∧ Towards x β u L ∧ ∀ v, v = p ∨ v = q ∨ v = s → col v = col u → |(x u).1 - β| ≤ |(x v).1 - β|) : False := by
  have key : ∀ {β₀ β₁ u v}, Base n β₀ → Base n β₁ → β₀ ≠ β₁ → u ≠ v → (u = p ∨ u = q ∨ u = s) → (v = p ∨ v = q ∨ v = s) → Own β₀ (x u).1 → Own β₀ (x v).1 → False := by
    intro β₀ β₁ u v h0 h1 n01 uv hu hv ou ov
    obtain ⟨fu, β, P, hP, cP, tP, clP⟩ := call u hu
    obtain ⟨fv, β', P', hP', cP', tP', clP'⟩ := call v hv
    have bb : β = β' := by
      rcases tP with ⟨s1, w1⟩ | ⟨s1, w1⟩ <;> rcases tP' with ⟨s2, w2⟩ | ⟨s2, w2⟩
      · rw [own_unique hP.1 h0 (tm.onCol fu) w1 ou, own_unique hP'.1 h0 (tm.onCol fv) w2 ov]
      · exact absurd s1 s2.not_gt
      · exact absurd s1 s2.not_gt
      · by_contra hne
        rcases fitLooseCall_side (x := x) hP.1 hP'.1 hne u with h3 | h3
        · exact w1 h3
        · have e1 := own_unique hP'.1 h0 (tm.onCol fu) h3 ou
          exact w2 (by rw [e1]; exact ov)
    subst bb
    obtain rfl := tm.lead_one hP hP'
    have cc : col u = col v := cP.symm.trans cP'
    exact uv (SevenHaltSix.only_one tm ho hP.1 fu fv (clP v hv cc.symm) (clP' u hu cc))
  obtain ⟨u, v, uv, hu, hv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := fitLooseCall_pigeon (P := fun f => Own b (x f).1) (Q := fun f => Own b' (x f).1) (fitLooseCall_side hb hb' ne p) (fitLooseCall_side hb hb' ne q) (fitLooseCall_side hb hb' ne s) pq ps qs
  · exact key hb hb' ne uv hu hv h1 h2
  · exact key hb' hb ne.symm uv hu hv h1 h2

/-- **Three followers on their rows for `X` fix the level that a follower `o` reads**, also if `o` is one of them and takes its true colour for its own. -/
theorem fitLooseFalse_views (tm : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (hb' : Base n b') (ne : b ≠ b') (V : Views col x o a Ξ) (three : 3 ≤ F.card)
    (rest : ∀ j ∈ F, Foll n (x j).1 ∧ (x j).2 = rowOf col X j) (own : o ∈ F → a = col o) : Ξ = X := by
  obtain ⟨p, hp, q, hq, s, hs, pq, ps, qs⟩ := Finset.two_lt_card.1 (show 2 < F.card from three)
  by_contra hne
  have mem : ∀ {u}, u = p ∨ u = q ∨ u = s → u ∈ F := by rintro u (rfl | rfl | rfl) <;> assumption
  have gp : ∀ {u}, u ∈ F → gap col x Ξ u = X - Ξ := fun hu => by unfold gap; rw [(rest _ hu).2]; unfold rowOf row; ring
  have L0 : X - Ξ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  refine fitLooseFalse_level (κ := col) (L := X - Ξ) tm ho hb hb' ne pq ps qs fun u hu => ⟨(rest u (mem hu)).1, ?_⟩
  by_cases uo : u = o
  · subst uo
    have hu := mem hu
    obtain rfl := own hu
    have e1 : (x u).2 - row Ξ (rk (palette col) (col u)) = X - Ξ := gp hu
    obtain ⟨β, P, h1, h2, h3, h4⟩ := V.own.2 (by rw [e1]; exact L0)
    rw [e1] at h3
    refine ⟨β, P, h1, h2, h3, fun v hv hc => ?_⟩
    by_cases vu : v = u
    · rw [vu]
    · exact h4 v vu (rest v (mem hv)).1 hc
  · obtain ⟨β, P, h1, h2, h3, h4, h5⟩ := (V.others u uo (rest u (mem hu)).1).2 (by rw [gp (mem hu)]; exact L0)
    rw [gp (mem hu)] at h3
    refine ⟨β, P, h1, h2, h3, fun v hv hc => ?_⟩
    by_cases vo : v = o
    · subst vo; exact h5 ((own (mem hv)).trans hc)
    · exact h4 v vo (rest v (mem hv)).1 hc

/-- **No service fits**: `k` is under its row for `X`, three followers of `F` are on theirs, `g` is at most `1/4` off its row and has another colour than one of `F`; each leader is not strictly inside or at `X - 1/3` or higher, and one is not strictly inside or `F` has four robots.  `o` looks. -/
theorem fitLooseFalse_serve (tm : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (hb' : Base n b') (ne : b ≠ b') (hl : Leads x b l) (hl' : Leads x b' l') (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l'))
    (lead : 0 ≤ offs b (x l).1 ∨ X - 1 / 3 ≤ (x l).2) (lead' : 0 ≤ offs b' (x l').1 ∨ X - 1 / 3 ≤ (x l').2) (three : 3 ≤ F.card) (more : 4 ≤ F.card ∨ 0 ≤ offs b (x l).1 ∨ 0 ≤ offs b' (x l').1)
    (rest : ∀ j ∈ F, Foll n (x j).1 ∧ (x j).2 = rowOf col X j) (hk : Foll n (x k).1) (ok : o ≠ k) (low : (x k).2 < rowOf col X k)
    (hg : Foll n (x g).1) (near : |gap col x X g| ≤ 1 / 4) (hj : j ∈ F) (gj : col g ≠ col j) (hc : ∀ j, c j ∈ palette col) (cf : ∀ f, f ≠ o → Foll n (x f).1 → c f = col f) :
    ¬ InService n (palette col) (Shown x c h) Ξ := fun hS => by
  have mem : ∀ {j}, j ∈ F.erase o → o ≠ j ∧ j ∈ F := fun h => ⟨(Finset.ne_of_mem_erase h).symm, Finset.mem_of_mem_erase h⟩
  have h1 := Finset.pred_card_le_card_erase (s := F) (a := o)
  obtain ⟨u, hu, v, hv, uv⟩ := Finset.one_lt_card.1 (show 1 < (F.erase o).card by omega)
  obtain ⟨ou, hu⟩ := mem hu
  obtain ⟨ov, hv⟩ := mem hv
  have up : ∀ {β P}, Leads x β P → ¬ X - 1 / 3 ≤ (x P).2 := fun {β P} hP high => by
    rcases more with h3 | h3 | h3
    · obtain ⟨p, hp, q, hq, s, hs, pq, ps, qs⟩ := Finset.two_lt_card.1 (show 2 < (F.erase o).card by omega)
      exact fitLooseCall_serve (l₀ := l) tm ho hb hb' ne hP high hc cf hk ok low (rest p (mem hp).2).1 (rest q (mem hq).2).1 pq (mem hp).1 (mem hq).1 (rest p (mem hp).2).2 (rest q (mem hq).2).2
        (.inr ⟨s, ⟨ps, qs, (mem hs).1⟩, rest s (mem hs).2⟩) hS
    · exact fitLooseCall_serve tm ho hb hb' ne hP high hc cf hk ok low (rest u hu).1 (rest v hv).1 uv ou ov (rest u hu).2 (rest v hv).2 (.inl ⟨hl, h3⟩) hS
    · exact fitLooseCall_serve tm ho hb' hb ne.symm hP high hc cf hk ok low (rest u hu).1 (rest v hv).1 uv ou ov (rest u hu).2 (rest v hv).2 (.inl ⟨hl', h3⟩) hS
  have o1 := lead.resolve_right (up hl)
  have o2 := lead'.resolve_right (up hl')
  have good : ∀ f, Foll n (x f).1 → (x f).2 = Ξ + h ∨ (x f).2 = Ξ + h - ((rk (palette col) (c f) : ℝ) + 1 / 2) := fun f hf => by
    rcases hS.2.1 _ (Shown.mem f) hf with (h3 | h3) | ⟨β, hβ, hown, -, l₁, hl₁, hw, hpt⟩
    · have h3 : (x f).2 - h = Ξ := h3
      exact .inl (by linarith)
    · have h3 : (x f).2 - h = Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2) := h3
      exact .inr (by linarith)
    · exfalso
      obtain ⟨P, rfl⟩ := Shown.ex hl₁
      have h4 : offs β (sigOf n (palette col) β Ξ (((x f).1, (x f).2 - h), c f)).1 < 0 := (SevenRowGroups.sig_point tm.n5 ho hβ (tm.onCol hf) hown hf (rk_pos (hc f)) (rk_le _ _)).1
      have h5 : (x P).1 = (sigOf n (palette col) β Ξ (((x f).1, (x f).2 - h), c f)).1 := by
        have hpt : ((x P).1, (x P).2 - h) = sigOf n (palette col) β Ξ (((x f).1, (x f).2 - h), c f) := hpt
        rw [← hpt]
      rw [← h5] at h4
      rcases third β P ⟨hβ, hw⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have k0 : (0 : ℝ) ≤ rk (palette col) (col k) := Nat.cast_nonneg _
  have u0 : (0 : ℝ) ≤ rk (palette col) (col u) := Nat.cast_nonneg _
  have ek := good k hk
  rw [cf k ok.symm hk] at ek
  have eu := good u (rest u hu).1
  rw [cf u ou.symm (rest u hu).1, (rest u hu).2] at eu
  unfold rowOf row at low eu
  have D : X - ((rk (palette col) (col u) : ℝ) + 1 / 2) = Ξ + h := by
    rcases eu with h3 | h3
    · exact h3
    · exfalso
      rcases ek with h4 | h4 <;> linarith
  have one : ∀ f, Foll n (x f).1 → |gap col x X f| ≤ 1 / 4 → col f = col u := fun f hf hn => by
    obtain ⟨n1, n2⟩ := abs_le.1 hn
    unfold gap rowOf row at n1 n2
    refine rk_eq_of_mem (mem_palette col f) (mem_palette col u) ?_
    rcases good f hf with h3 | h3
    · exact fitLooseFalse_rank (by linarith) (by linarith)
    · exfalso
      have a1 : (4 : ℝ) * rk (palette col) (col f) ≤ 4 * rk (palette col) (col u) + 4 * rk (palette col) (c f) + 3 := by linarith
      have a2 : (4 : ℝ) * rk (palette col) (col u) + 4 * rk (palette col) (c f) + 1 ≤ 4 * rk (palette col) (col f) := by linarith
      have a1 : 4 * rk (palette col) (col f) ≤ 4 * rk (palette col) (col u) + 4 * rk (palette col) (c f) + 3 := by exact_mod_cast a1
      have a2 : 4 * rk (palette col) (col u) + 4 * rk (palette col) (c f) + 1 ≤ 4 * rk (palette col) (col f) := by exact_mod_cast a2
      omega
  exact gj ((one g hg near).trans (one j (rest j hj).1 (by unfold gap; rw [(rest j hj).2, sub_self, abs_zero]; norm_num)).symm)

end view

/-! ## 2. The follower `k` is under its row, whatever the leaders do -/

section held

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLastBadInside (Shown)
open SevenLastManyEight (mix_lt)
open SevenReturns (offs_mix)
open SevenRowGroups (offs_base)
open SevenSeenInside (seenBy)
open SevenLastHomeInPerchThree (Held)
open SevenLastHomeInStray (le_next ge_next)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInFitLooseCall (FitLooseCallShallow FitLooseCallHome fitLooseCall_final fitLooseCall_side)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k j p : Fin w.1.n} {t T N J : ℕ} {F : Finset (Fin w.1.n)}

/-- **A last signal of the right colour, given by the old target of `k`**: both leaders are exactly on their base columns; `k` is under its row for `X`, at most `1/4`, with its target under this row; every follower is within `1/4` of its row; the leader of the half of `k` has the colour of `k`; and `k` is the closest follower of its colour in this half, **nobody left out**. -/
def FitLooseFalseTrue (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' k : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t l).1 = b ∧ (plc r α c t l').1 = b') ∧ (rowOf w.1.col X k - 1 / 4 ≤ (plc r α c t k).2 ∧ (plc r α c t k).2 < rowOf w.1.col X k ∧ (tgt r α c t k).2 < rowOf w.1.col X k) ∧
    (∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) ∧
    ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = w.1.col k ∧ Own β (plc r α c t k).1 ∧ ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j = w.1.col k → |(plc r α c t k).1 - β| ≤ |(plc r α c t j).1 - β|

theorem FitLooseFalseTrue.symm (h : FitLooseFalseTrue r α c b b' X l l' k t) : FitLooseFalseTrue r α c b' b X l' l k t := ⟨h.1.symm, h.2⟩

/-- It is a part of `FitLooseCallShallow`. -/
theorem FitLooseFalseTrue.shallow (h : FitLooseFalseTrue r α c b b' X l l' k t) (D : Duo r α c e b b' l l') (hk : Inner w.1.n (plc r α c t k).1) : FitLooseCallShallow r α c b b' X l l' k t := by
  obtain ⟨h1, h2, h3, β, p, hp, -, h4, h5⟩ := h
  exact ⟨h1, h2, k, fun j _ hj => h3 j hj, β, (D.third hp).imp And.left And.left, ⟨hk, h4⟩, fun j _ hj => h5 j hj⟩

/-- **And it is seen**: at this time a robot `o` looks, and it has a good view (`Snd`; so for the leaders), or it is a follower that gets a new target. -/
def FitLooseFalseSeen (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' k : Fin w.1.n) (t : ℕ) : Prop :=
  FitLooseFalseTrue r α c b b' X l l' k t ∧ ∃ o, r.Looks t o ∧ (Snd w.1.col (plc r α c t) o ∨ (Inner w.1.n (plc r α c t o).1 ∧ tgt r α c (t + 1) o ≠ plc r α c t o))

theorem FitLooseFalseSeen.symm (h : FitLooseFalseSeen r α c b b' X l l' k t) : FitLooseFalseSeen r α c b' b X l' l k t := ⟨h.1.symm, h.2⟩

/-- It is a part of `FitLooseCallHome`. -/
theorem FitLooseFalseSeen.call (h : FitLooseFalseSeen r α c b b' X l l' k t) (D : Duo r α c e b b' l l') (hk : Inner w.1.n (plc r α c t k).1) : FitLooseCallHome r α c b b' X l l' k t := .inl (h.1.shallow D hk)

/-- **The leader `p` of the base `b`** is not strictly inside, with its target; or it is at `X - 1/3` or higher, with its target. -/
def FitLooseFalseLead (r : SepERun (axesAt δ) program w.1 w.junk) (α c b X : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  Held r α c b p t ∨ (X - 1 / 3 ≤ (plc r α c t p).2 ∧ X - 1 / 3 ≤ (tgt r α c t p).2)

/-- **The follower `k` is under its row for `X` with its target**; the followers in `F`, three or more, rest exactly on theirs; a follower `g` with another colour than one of them is within `1/4` of its row; and the leaders are as in `FitLooseFalseLead`.  No leader has to be up. -/
structure FitLooseFalseHeld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' k : Fin w.1.n) (F : Finset (Fin w.1.n)) (t : ℕ) : Prop where
  inn : Inner w.1.n (plc r α c t k).1
  low : (plc r α c t k).2 < rowOf w.1.col X k ∧ (tgt r α c t k).2 < rowOf w.1.col X k
  rest : ∀ j ∈ F, Inner w.1.n (plc r α c t j).1 ∧ (plc r α c t j).2 = rowOf w.1.col X j ∧ tgt r α c t j = plc r α c t j
  card : 3 ≤ F.card
  near : ∃ g, (k ≠ g ∧ Inner w.1.n (plc r α c t g).1) ∧ (|gap w.1.col (plc r α c t) X g| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X g| ≤ 1 / 4) ∧ ∃ j ∈ F, w.1.col g ≠ w.1.col j
  lead : FitLooseFalseLead r α c b X l t
  lead' : FitLooseFalseLead r α c b' X l' t
  more : 4 ≤ F.card ∨ Held r α c b l t ∨ Held r α c b' l' t

namespace FitLooseFalseHeld

theorem symm (S : FitLooseFalseHeld r α c b b' X l l' k F t) : FitLooseFalseHeld r α c b' b X l' l k F t := ⟨S.inn, S.low, S.rest, S.card, S.near, S.lead', S.lead, S.more.imp id Or.symm⟩

theorem ne (S : FitLooseFalseHeld r α c b b' X l l' k F t) {j : Fin w.1.n} (hj : j ∈ F) : k ≠ j := fun h => by
  subst h
  exact S.low.1.ne (S.rest k hj).2.1

/-- The robots of `F` in the form that the view lemmas want. -/
theorem rows (S : FitLooseFalseHeld r α c b b' X l l' k F t) : ∀ j ∈ F, Foll w.1.n (plc r α c t j).1 ∧ (plc r α c t j).2 = rowOf w.1.col X j := fun j hj => ⟨(S.rest j hj).1.foll, (S.rest j hj).2.1⟩

/-- There is no home line: two followers are at different heights. -/
theorem no_home (S : FitLooseFalseHeld r α c b b' X l l' k F t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h, -⟩
  obtain ⟨g, ⟨-, hg⟩, ⟨h1, -⟩, j, hj, gj⟩ := S.near
  obtain ⟨hj1, hj2, -⟩ := S.rest j hj
  obtain ⟨n1, n2⟩ := abs_le.1 h1
  rw [h j hj1] at hj2
  unfold gap at n1 n2
  rw [h g hg, hj2] at n1 n2
  unfold rowOf row at n1 n2
  exact gj (rk_eq_of_mem (mem_palette _ g) (mem_palette _ j) (fitLooseFalse_rank (by linarith) (by linarith)))

/-- No robot but `k` sees a service. -/
theorem no_serve (S : FitLooseFalseHeld r α c b b' X l l' k F t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) {o : Fin w.1.n} (ko : k ≠ o) {c' : Fin w.1.n → Fin w.1.m} {h Ξ : ℝ}
    (hc : ∀ j, c' j ∈ palette w.1.col) (cf : ∀ f, f ≠ o → Foll w.1.n (plc r α c t f).1 → c' f = w.1.col f) : ¬ InService w.1.n (palette w.1.col) (Shown (plc r α c t) c' h) Ξ := by
  obtain ⟨g, ⟨-, hg⟩, ⟨h1, -⟩, j, hj, gj⟩ := S.near
  exact fitLooseFalse_serve tm D.even (D.lead t).1 (D.lead' t).1 D.ne (D.lead t) (D.lead' t) (fun β p hp => D.third hp) (S.lead.imp And.left And.left) (S.lead'.imp And.left And.left) S.card
    (S.more.imp id (Or.imp And.left And.left)) S.rows S.inn.foll ko.symm S.low.1 hg.foll h1 hj gj hc cf

/-- A final view of a robot other than `k`: both leaders are on their base columns. -/
theorem home (S : FitLooseFalseHeld r α c b b' X l l' k F t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) {o : Fin w.1.n} (ko : k ≠ o) {c' : Fin w.1.n → Fin w.1.m} {h Ξ : ℝ}
    (cf : ∀ f, f ≠ o → Foll w.1.n (plc r α c t f).1 → c' f = w.1.col f) (hS : InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) c' h) Ξ) : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
  have h1 := Finset.pred_card_le_card_erase (s := F) (a := o)
  have h2 := S.card
  obtain ⟨u, hu, v, hv, uv⟩ := Finset.one_lt_card.1 (show 1 < (F.erase o).card by omega)
  obtain ⟨u1, u2⟩ := S.rows u (Finset.mem_of_mem_erase hu)
  obtain ⟨v1, v2⟩ := S.rows v (Finset.mem_of_mem_erase hv)
  exact (fitLooseCall_final tm D.even (D.lead t).1 (D.lead' t).1 D.ne S.inn.foll ko.symm S.low.1 u1 v1 uv (Finset.ne_of_mem_erase hu).symm (Finset.ne_of_mem_erase hv).symm u2 v2 cf hS).1.2

/-- The team is on its columns, if no leader is outside. -/
theorem team (D : Duo r α c e b b' l l') (out : ¬ ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1) : Team (plc r α c t) w.1.col e :=
  SevenLoosePending.team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩

/-- **A follower within `1/4` of its row that looks keeps its place as its target**, unless it sees a last signal of the right colour. -/
theorem still (S : FitLooseFalseHeld r α c b b' X l l' k F t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (no : ¬ FitLooseFalseSeen r α c b b' X l l' k t) (hl : r.Looks t j) (kj : k ≠ j)
    (hj : Inner w.1.n (plc r α c t j).1) (near : |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) : tgt r α c (t + 1) j = plc r α c t j := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  by_contra hz
  have out : ¬ ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1 := fun ⟨β, p, hp, h⟩ => hz (SevenLastInsideOld.out_still O ht hj hT hp h)
  have tm := team D out
  have hh : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
    rcases SevenLastBadInside.gate tm (O.no_wait ht) S.no_home hj.foll hT with h | ⟨c', hc, cf, Ξ, h | h⟩
    · exact absurd h hz
    · exact absurd h (S.no_serve D tm kj hc cf)
    · exact S.home D tm kj cf h
  rcases SevenLastDown.look_why tm D.even hj.foll hT hh with h | ⟨a, Ξ, V, -⟩
  · exact hz h
  obtain ⟨n1, n2⟩ := abs_le.1 near
  have aj : a = w.1.col j := by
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
  obtain rfl := fitLooseFalse_views tm D.even (D.lead t).1 (D.lead' t).1 D.ne V S.card S.rows fun _ => aj
  have neg : gap w.1.col (plc r α c t) Ξ k < 0 := by unfold gap; linarith [S.low.1]
  obtain ⟨h1, h2⟩ := V.others k kj S.inn.foll
  obtain ⟨β, p, hp, cp, tp, h3, h4⟩ := h2 neg.ne
  refine no ⟨⟨⟨hh b l (D.lead t), hh b' l' (D.lead' t)⟩, ⟨?_, S.low⟩, fun i hi => ?_, β, p, hp, cp, tp.elim And.right fun h => absurd h.1 neg.not_gt, fun i hi ci => ?_⟩, j, hl, .inr ⟨hj, hz⟩⟩
  · have := (abs_le.1 h1).1
    unfold gap at this
    linarith
  · by_cases ij : i = j
    · rw [ij]; exact near
    · exact (V.others i ij hi.foll).1
  · by_cases ij : i = j
    · subst ij; exact h4 (aj.trans ci)
    · exact h3 i ij hi.foll ci

/-- **A look of `k` keeps it under its row**, unless it sees its own signal and this has the right colour. -/
theorem sink (S : FitLooseFalseHeld r α c b b' X l l' k F t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (no : ¬ FitLooseFalseSeen r α c b b' X l l' k t) (hl : r.Looks t k) :
    (tgt r α c (t + 1) k).2 < rowOf w.1.col X k := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  by_cases hz : tgt r α c (t + 1) k = plc r α c t k
  · rw [hz]; exact S.low.1
  have out : ¬ ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1 := fun ⟨β, p, hp, h⟩ => hz (SevenLastInsideOld.out_still O ht S.inn hT hp h)
  have tm := team D out
  by_cases hh : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
  swap
  · push Not at hh
    obtain ⟨-, -, -, -, -, -, h⟩ := SevenLateSignals.gate_both tm (by omega) D.even (O.no_wait ht) S.no_home S.inn.foll hT hz hh
    exact h.trans_lt S.low.1
  rcases SevenLastDown.look_why tm D.even S.inn.foll hT hh with h | ⟨a, Ξ, V, γ, s, g0, g1, ez, hs⟩
  · exact absurd h hz
  obtain rfl := fitLooseFalse_views tm D.even (D.lead t).1 (D.lead' t).1 D.ne V S.card S.rows fun h => absurd rfl (S.ne h)
  have own := abs_le.1 V.own.1
  have low := S.low.1
  by_cases ha : a = w.1.col k
  · subst ha
    exfalso
    have neg : (plc r α c t k).2 - row Ξ (rk (palette w.1.col) (w.1.col k)) < 0 := sub_neg.2 low
    obtain ⟨β, p, hp, cp, tp, h1⟩ := V.own.2 neg.ne
    refine no ⟨⟨⟨hh b l (D.lead t), hh b' l' (D.lead' t)⟩, ⟨?_, S.low⟩, fun i hi => ?_, β, p, hp, cp, tp.elim And.right fun h => absurd h.1 neg.not_gt, fun i hi ci => ?_⟩, k, hl, .inr ⟨S.inn, hz⟩⟩
    · unfold rowOf; linarith [own.1]
    · by_cases ik : i = k
      · rw [ik]; exact V.own.1
      · exact (V.others i ik hi.foll).1
    · by_cases ik : i = k
      · rw [ik]
      · exact h1 i ik hi.foll ci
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

/-- **A good view of the leader `l'`** is that of a final phase for `X`, with both leaders on their base columns; and `k` calls `l'` in its own half, or it gives a last signal of the right colour to the other leader. -/
theorem sight (S : FitLooseFalseHeld r α c b b' X l l' k F t) (D : Duo r α c e b b' l l') (hS : Snd w.1.col (plc r α c t) l') :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ (∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) X) ∧
      (Own b' (plc r α c t k).1 ∨ FitLooseFalseTrue r α c b b' X l l' k t) := by
  have inn := SevenLastHomeOld.in_of_snd D hS
  have tm : Team (plc r α c t) w.1.col e := SevenLoosePending.team_le D fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [inn.1, inn.2]
  have kl : k ≠ l' := fun h => S.inn b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  have fl : ∀ {f}, Foll w.1.n (plc r α c t f).1 → f ≠ l' := fun hf h => by subst h; exact tm.not_foll (D.lead' t) hf
  obtain ⟨a, ha, -, Ξ, h1⟩ := hS
  have e1 : Shown (plc r α c t) (fun j => if j = l' then a else w.1.col j) 0 = seenBy w.1.col (plc r α c t) l' a := by
    unfold Shown; simp only [sub_zero]
  have hc : ∀ j, (fun j => if j = l' then a else w.1.col j) j ∈ palette w.1.col := fun j => by
    show (if j = l' then a else w.1.col j) ∈ _
    split_ifs
    · exact ha
    · exact mem_palette _ j
  have cf : ∀ f, f ≠ l' → Foll w.1.n (plc r α c t f).1 → (fun j => if j = l' then a else w.1.col j) f = w.1.col f := fun f hf _ => ite_eq_right hf
  have h1 : InService w.1.n (palette w.1.col) (Shown (plc r α c t) (fun j => if j = l' then a else w.1.col j) 0) Ξ ∨ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) (fun j => if j = l' then a else w.1.col j) 0) Ξ := by
    rw [e1]; exact h1
  rcases h1 with h1 | h1
  · exact absurd h1 (S.no_serve D tm kl hc cf)
  have hh := S.home D tm kl cf h1
  have cf' : ∀ f, Foll w.1.n (plc r α c t f).1 → (fun j => if j = l' then a else w.1.col j) f = w.1.col f := fun f hf => cf f (fl hf) hf
  have gp : ∀ {u}, u ∈ F → gap w.1.col (plc r α c t) (Ξ + 0) u = X - Ξ := fun hu => by unfold gap; rw [(S.rows _ hu).2]; unfold rowOf row; ring
  obtain rfl : Ξ = X := by
    by_contra hne
    have L0 : X - Ξ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    obtain ⟨p, hp, q, hq, s, hs, pq, ps, qs⟩ := Finset.two_lt_card.1 (show 2 < F.card from S.card)
    have mem : ∀ {u}, u = p ∨ u = q ∨ u = s → u ∈ F := by rintro u (rfl | rfl | rfl) <;> assumption
    refine fitLooseFalse_level (κ := fun j => if j = l' then a else w.1.col j) (L := X - Ξ) tm D.even (D.lead t).1 (D.lead' t).1 D.ne pq ps qs fun u hu => ⟨(S.rows u (mem hu)).1, ?_⟩
    obtain ⟨-, -, ⟨β, P, h2, h3, h4, h5⟩, -⟩ := SevenLastHomeInTop.calls_of cf' h1 (S.rows u (mem hu)).1 (by rw [gp (mem hu)]; exact L0)
    rw [gp (mem hu)] at h5
    exact ⟨β, P, h2, h3, h5, fun v hv => h4 v (S.rows v (mem hv)).1⟩
  refine ⟨tm, hh, ⟨a, ha, by rw [← e1]; exact h1⟩, ?_⟩
  have neg : gap w.1.col (plc r α c t) Ξ k < 0 := by unfold gap; linarith [S.low.1]
  obtain ⟨h2, -, ⟨β, p, hp, cp, cl, tp⟩, -⟩ := SevenLastHomeInTop.calls_of cf' h1 S.inn.foll (by rw [add_zero]; exact neg.ne)
  rw [add_zero] at h2 tp
  have oβ : Own β (plc r α c t k).1 := tp.elim And.right fun h => absurd h.1 neg.not_gt
  by_cases pl : p = l'
  · subst pl
    obtain rfl : β = b' := tm.lead_base hp (D.lead' t)
    exact .inl oβ
  refine .inr ⟨⟨hh b l (D.lead t), hh b' l' (D.lead' t)⟩, ⟨?_, S.low⟩, fun i hi => ?_, β, p, hp, (ite_eq_right pl).symm.trans cp, oβ, fun i hi => cl i hi.foll⟩
  · have := (abs_le.1 h2).1
    unfold gap at this
    linarith
  · have h3 := (h1.1 _ (Shown.mem i) hi.foll).1
    have h4 := SevenLastHomeInTop.off_shown (x := plc r α c t) (c := fun j => if j = l' then a else w.1.col j) (Z := Ξ) (v := 0) (cf' i hi.foll)
    rw [add_zero] at h4
    rw [← h4]; exact h3

/-- `l'` stays not strictly inside. -/
theorem held_next (S : FitLooseFalseHeld r α c b b' X l l' k F t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h : Held r α c b' l' t) : Held r α c b' l' (t + 1) := by
  have D := O.duo
  obtain ⟨h1, h2⟩ := h
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · refine ⟨?_, by rw [e2]; exact h2⟩
    rw [e1, SevenOver.part_fst, offs_mix D.b0']
    nlinarith [mul_nonneg g0 h2, mul_nonneg (sub_nonneg.2 g1) h1]
  refine ⟨by rw [e1]; exact h1, ?_⟩
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨tm, hh, ⟨a, ha, hI⟩, -⟩ := S.sight D hS
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) S.card)
    obtain ⟨u1, u2⟩ := S.rows u hu
    rw [(SevenHaltSix.final_look tm D.even (D.lead' t) hh hT (O.no_wait ht) ha hI ⟨u, u1, by unfold gap; rw [u2, sub_self]⟩).1, offs_base D.b0']
  · exact (le_min (by norm_num) h1).trans (D.bad_mono hl ⟨S.no_home, hS⟩).1

/-- **The leader `l'` stays not strictly inside, or high.** -/
theorem lead_next (S : FitLooseFalseHeld r α c b b' X l l' k F t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : FitLooseFalseLead r α c b' X l' (t + 1) := by
  have D := O.duo
  rcases S.lead' with h | ⟨h1, h2⟩
  · exact .inl (S.held_next O ht h)
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, h0, e1, hT⟩
  · exact .inr ⟨ge_next D h1 h2, by rw [e2]; exact h2⟩
  by_cases h3 : 0 ≤ offs b' (plc r α c t l').1
  · exact .inl (S.held_next O ht ⟨h3, by rw [h0]; exact h3⟩)
  have hS : ¬ Snd w.1.col (plc r α c t) l' := fun hS => h3 (by rw [(S.sight D hS).2.1 b' l' (D.lead' t), offs_base D.b0'])
  obtain ⟨W, ⟨-, hW⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (by linarith [not_le.1 h3]) S.no_home (O.no_wait ht) hS
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) S.card)
  obtain ⟨u1, u2, -⟩ := S.rest u hu
  have h4 := hW u u1
  have h5 := rowOf_le w.1.col X u
  have h6 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rcases h with h | ⟨h, -⟩ | ⟨-, -, h⟩
  · exfalso; linarith
  · exact .inr ⟨by rw [e1]; exact h1, by rw [h]; exact h1⟩
  · exfalso; linarith

/-- **One event** keeps the state, unless a robot sees a last signal of the right colour. -/
theorem next (S : FitLooseFalseHeld r α c b b' X l l' k F t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (no : ¬ FitLooseFalseSeen r α c b b' X l l' k t) : FitLooseFalseHeld r α c b b' X l l' k F (t + 1) := by
  have D := O.duo
  refine ⟨D.inner _ S.inn, ?_, fun j hj => ?_, S.card, ?_, S.symm.lead_next O.symm ht, S.lead_next O ht, S.more.imp id (Or.imp (S.symm.held_next O.symm ht) (S.held_next O ht))⟩
  · rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · refine ⟨?_, by rw [e2]; exact S.low.2⟩
      rw [e1, SevenOver.part_snd]
      exact mix_lt g0 g1 S.low.1 S.low.2
    · exact ⟨by rw [e1]; exact S.low.1, S.sink O n8 ht no hl⟩
  · obtain ⟨h1, h2, h3⟩ := S.rest j hj
    have h0 : |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 := by unfold gap; rw [h2, sub_self, abs_zero]; norm_num
    rcases D.one t j with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have h4 : plc r α c (t + 1) j = plc r α c t j := by rw [e1, h3, mix_self]
      exact ⟨D.inner _ h1, by rw [h4]; exact h2, by rw [e2, h4, h3]⟩
    · exact ⟨D.inner _ h1, by rw [e1]; exact h2, by rw [e1]; exact S.still O ht no hl (S.ne hj) h1 h0⟩
  · obtain ⟨g, ⟨kg, hg⟩, ⟨h1, h2⟩, h3⟩ := S.near
    refine ⟨g, ⟨kg, D.inner _ hg⟩, ?_, h3⟩
    rcases D.one t g with ⟨γ, -, -, -, e2⟩ | ⟨hl, -, e1, -⟩
    · obtain ⟨a1, a2⟩ := abs_le.1 h1
      obtain ⟨a3, a4⟩ := abs_le.1 h2
      unfold gap at a1 a2 a3 a4
      have a5 := le_next D (t := t) (k := g) (y := rowOf w.1.col X g + 1 / 4) (by linarith) (by linarith)
      have a6 := ge_next D (t := t) (k := g) (y := rowOf w.1.col X g - 1 / 4) (by linarith) (by linarith)
      unfold gap
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by rw [e2]; exact h2⟩
    · have h4 := S.still O ht no hl kg hg h1
      refine ⟨by rw [e1]; exact h1, ?_⟩
      unfold gap at h1 ⊢
      rw [h4]; exact h1

/-- The end, for `k` in the half of `l`: then `l'` is blind for ever. -/
theorem ends_own (S : FitLooseFalseHeld r α c b b' X l l' k F t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (own : Own b (plc r α c t k).1) (no : ∀ τ, t ≤ τ → τ ≤ T → ¬ FitLooseFalseSeen r α c b b' X l l' k τ)
    (hE : r.EpochsBetween (lostEpochs J N) t T) : False := by
  have D := O.duo
  have all : ∀ τ, t ≤ τ → τ ≤ T → FitLooseFalseHeld r α c b b' X l l' k F τ := fun τ hτ => by
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O n8 (by omega) (no τ hτ (by omega))
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) S.card)
  refine SevenLastHomeAlone.blind_over (g := u) (v := t) (y := rowOf w.1.col X u) O hH hN hJ (D.inner 0 (S.rest u hu).1) (fun τ h1 h2 => (all τ h1 h2).no_home) (fun τ h1 h2 hl hS => ?_) (fun τ h1 h2 => ?_)
    (epochs_fewer hE (by unfold lostEpochs SevenLastAloneAfter.darkEpochs; omega))
  · obtain ⟨tm, -, -, h | h⟩ := (all τ h1 h2).sight D hS
    · refine D.ne (own_unique (D.lead τ).1 (D.lead' τ).1 (tm.onCol (all τ h1 h2).inn.foll) ?_ h)
      rw [D.column τ S.inn]; exact own
    · exact no τ h1 h2 ⟨h, l', hl, .inl hS⟩
  · obtain ⟨-, h3, h4⟩ := (all τ h1 h2).rest u hu
    exact ⟨h3, by rw [h4]; exact h3⟩

/-- **From there the start ends in time**, unless a robot sees a last signal of the right colour. -/
theorem ends (S : FitLooseFalseHeld r α c b b' X l l' k F t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (no : ∀ τ, t ≤ τ → τ ≤ T → ¬ FitLooseFalseSeen r α c b b' X l l' k τ) (hE : r.EpochsBetween (lostEpochs J N) t T) : False := by
  have D := O.duo
  rcases fitLooseCall_side (x := plc r α c t) (D.lead t).1 (D.lead' t).1 D.ne k with h | h
  · exact S.ends_own O n8 hH hN hJ h no hE
  · exact S.symm.ends_own O.symm n8 hH.symm hN hJ h (fun τ h1 h2 h3 => no τ h1 h2 h3.symm) hE

end FitLooseFalseHeld

end held

/-! ## 3. After the call -/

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
open SevenLastHomeInFitLooseLate (fitLooseLateGhost FitLooseLateHold fitLooseLate_split)
open SevenLastHomeInPerchThree (Held)
open SevenLastHomeInFitLooseCall (fitLooseCallGhost fitLooseCall_in fitLooseCall_out fitLooseCall_wait fitLooseCall_part fitLooseCall_keep fitLooseCall_flat fitLooseCall_lead fitLooseCall_rest fitLooseCall_count fitLooseCall_ray FitLooseCallFew)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i k : Fin w.1.n} {t v T N J : ℕ} {A : Prop} {W : Fin w.1.n → Prop} {K : Finset (Fin w.1.n)}

/-- **What follows the right call with at most `n - 7` old targets**, `l` at rest or aiming outwards, if two followers beside `i` without an old target have different colours: the start is over in time, unless a robot sees a last signal of the right colour, given by an old target. -/
theorem fitLooseFalse_call (S : FitLooseRestSet r α c b b' X A l l' i v) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hue : ∃ f f', Inner w.1.n (plc r α c v f).1 ∧ Inner w.1.n (plc r α c v f').1 ∧ w.1.col f ≠ w.1.col f')
    (at_ : plc r α c v l' = tgt r α c v l') (hi : tgt r α c v i = plc r α c v i) (few : FitLooseCallFew r α c b l i K v)
    (no : ∀ k ∈ K, ∀ τ, v ≤ τ → τ ≤ T → ¬ FitLooseFalseSeen r α c b b' X l l' k τ) (two : ∃ f f', (i ≠ f ∧ f ∉ K ∧ Inner w.1.n (plc r α c v f).1) ∧ (i ≠ f' ∧ f' ∉ K ∧ Inner w.1.n (plc r α c v f').1) ∧ w.1.col f ≠ w.1.col f')
    (hE : r.EpochsBetween (lostEpochs J N + 1) v T) : False := by
  have D := O.duo
  have tm := S.team D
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
        have hE' : r.EpochsBetween (lostEpochs J N) (τ + 1) T := epochs_earlier (by omega) hE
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
        obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) B3)
        obtain ⟨g, ⟨gi, gK, hg⟩, gu⟩ : ∃ g, (i ≠ g ∧ g ∉ K ∧ Inner w.1.n (plc r α c v g).1) ∧ w.1.col g ≠ w.1.col u := by
          obtain ⟨f, f', hf, hf', hc⟩ := two
          by_cases h : w.1.col f = w.1.col u
          · exact ⟨f', hf', fun h' => hc (h.trans h'.symm)⟩
          · exact ⟨f, hf, h⟩
        have gk : g ≠ k := fun h => gK (h ▸ kK)
        obtain ⟨g1, g2⟩ := free g gi gK hg
        refine FitLooseFalseHeld.ends (k := k) (F := B) (t := τ + 1) ⟨D.inner _ hk, low, fun f hf => ?_, B3, ⟨g, ⟨gk.symm, D.inner _ hg⟩, ?_, u, hu, gu⟩, ?_, ?_, ?_⟩ O n8 hH hN hJ (fun σ h1 h2 => no k kK σ (by omega) h2) hE'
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
        · unfold Held at more ⊢
          rw [el.1, el.2, el'.1, el'.2]; exact more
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

/-! ## 4. The joined statements -/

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
open SevenLastHomeInFitLooseCall (FitLooseCallFew FitLooseCallState FitLooseCallLeft FitLooseCallNoose InFitLooseCall HomeFitLooseCall over_or_homeFitLooseCall)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {s t v T T₁ N J : ℕ} {H X : ℝ} {A : Prop}

/-- **All followers beside `i` without an old target have one colour.** -/
def FitLooseFalseOne (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (i : Fin w.1.n) (K : Finset (Fin w.1.n)) (v : ℕ) : Prop :=
  ∀ f f', (i ≠ f ∧ f ∉ K ∧ Inner w.1.n (plc r α c v f).1) → (i ≠ f' ∧ f' ∉ K ∧ Inner w.1.n (plc r α c v f').1) → w.1.col f = w.1.col f'

/-- **What is left of `FitLooseCallState`** at `v`: that state, and at the call, if at most `n - 7` followers beside `i` have old targets and `l` is at rest or aims outwards: a robot sees a last signal of the right colour given by one of these old targets, up to `T`; or all other followers beside `i` have one colour. -/
def FitLooseFalseState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (A : Prop) (l l' i : Fin w.1.n) (T v : ℕ) : Prop :=
  FitLooseCallState r α c b b' X A l l' i T v ∧ (plc r α c v l' = tgt r α c v l' → ∀ K, FitLooseCallFew r α c b l i K v → (∃ k ∈ K, ∃ τ, v ≤ τ ∧ τ ≤ T ∧ FitLooseFalseSeen r α c b b' X l l' k τ) ∨ FitLooseFalseOne r α c i K v)

/-- **`FitLooseCallState` is `FitLooseFalseState`** in a run that stays open for `lostEpochs J N + 1` epochs more. -/
theorem fitLooseFalse_state (h : FitLooseCallState r α c b b' X A l l' i T₁ v) (vT : v ≤ T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hue : ∃ f f', Inner w.1.n (plc r α c v f).1 ∧ Inner w.1.n (plc r α c v f').1 ∧ w.1.col f ≠ w.1.col f') (hE : r.EpochsBetween (lostEpochs J N + 1) T₁ T) :
    FitLooseFalseState r α c b b' X A l l' i T v := by
  have tT := epochs_le hE
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨⟨h1, fun at_ => (h2 at_).imp id fun ⟨τ, a1, a2, a3⟩ => ⟨τ, a1, a2.trans tT, a3⟩⟩, fun at_ K few => ?_⟩, fun at_ K few => ?_⟩
  · obtain ⟨k, kK, τ, a1, a2, a3⟩ := h3 at_ K few
    exact ⟨k, kK, τ, a1, a2.trans tT, a3⟩
  by_contra no
  rw [not_or] at no
  obtain ⟨no, two⟩ := no
  have hi : tgt r α c v i = plc r α c v i := by
    rcases h1.2 with ⟨⟨-, h1⟩, -⟩ | ⟨-, h1, -⟩
    exacts [h1, absurd at_ h1]
  refine fitLooseFalse_call h1.1 O n8 hH hN hJ hue at_ hi few (fun k kK τ h1 h2 h3 => no ⟨k, kK, τ, h1, h2, h3⟩) ?_ (epochs_earlier vT hE)
  unfold FitLooseFalseOne at two
  push Not at two
  exact two

/-- `FitLooseCallLeft` with `FitLooseFalseState` in place of `FitLooseCallState`. -/
def FitLooseFalseLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop :=
  FitLooseRestLeft r α c b b' l l' i X t ∧ (FitLooseRestHigh r α c b l X t ∨ ∃ v, t ≤ v ∧ v ≤ T ∧ FitLooseFalseState r α c b b' X (tgt r α c t l = plc r α c t l) l l' i T v)

theorem FitLooseFalseLeft.call (h : FitLooseFalseLeft r α c b b' l l' i X T t) : FitLooseCallLeft r α c b b' l l' i X T t :=
  ⟨h.1, h.2.imp id fun ⟨v, h1, h2, h3⟩ => ⟨v, h1, h2, h3.1⟩⟩

/-- `FitLooseCallNoose` with `FitLooseFalseLeft` in place of `FitLooseCallLeft` in case (1); case (2) is untouched. -/
def FitLooseFalseNoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop :=
  FitLooseHues r α c t ∧
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f = 0) ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ (plc r α c t l').2 = X ∧
    ((i = j ∧ SevenLastHomeInLure.Ready r α c b' b l' l i X t ∧ CanFit r α c b l X t ∧ FitLooseFalseLeft r α c b b' l l' i X T t) ∨
      (i ∈ halfOf (plc r α c t) b ∧ SevenLastHomeInLure.Ready r α c b b' l l' i X t ∧ offs b (tgt r α c t l).1 < 0 ∧ (plc r α c t l).2 = (plc r α c t l').2 ∧
        (Shallow r α c b' j (plc r α c t l').2 t ∨
          ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g (plc r α c t l').2 v)))

/-- It is a part of `FitLooseCallNoose`. -/
theorem FitLooseFalseNoose.call (h : FitLooseFalseNoose r α c b b' l l' X T t) : FitLooseCallNoose r α c b b' l l' X T t := by
  obtain ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  exact ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.call⟩) id⟩

/-- **`FitLooseCallNoose` is `FitLooseFalseNoose`** in a run that stays open for `lostEpochs J N + 1` epochs more. -/
theorem fitLooseFalse_noose (h : FitLooseCallNoose r α c b b' l l' X T₁ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (lostEpochs J N + 1) T₁ T) : FitLooseFalseNoose r α c b b' l l' X T t := by
  have D := O.duo
  obtain ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  refine ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun ⟨ij, Q, C, F, h⟩ => ⟨ij, Q, C, F, h.imp id fun ⟨v, v1, v2, S⟩ => ⟨v, v1, v2.trans (epochs_le hE), ?_⟩⟩) id⟩
  refine fitLooseFalse_state S v2 O n8 hH hN hJ ?_ hE
  obtain ⟨f, f', hf, hf', hc⟩ := F.1.1
  exact ⟨f, f', D.inner _ hf, D.inner _ hf', hc⟩

/-- `InFitLooseCall` with `FitLooseFalseNoose` in place of `FitLooseCallNoose`. -/
structure InFitLooseFalse (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop where
  old : InFitLooseRest r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Crest r α c b' l' X t ∧ FitLooseFalseNoose r α c b b' l l' X T t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- It is a part of `InFitLooseCall`. -/
theorem InFitLooseFalse.call (h : InFitLooseFalse r α c b b' l l' X T t) : InFitLooseCall r α c b b' l l' X T t :=
  ⟨h.old, h.why.imp (fun h => ⟨h.1, h.2.1, h.2.2.call⟩) id⟩

/-- **`InFitLooseCall` is `InFitLooseFalse`** in a run that stays open for `lostEpochs J N + 1` epochs more. -/
theorem fitLooseFalse_inFit (h : InFitLooseCall r α c b b' l l' X T₁ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (lostEpochs J N + 1) T₁ T) : InFitLooseFalse r α c b b' l l' X T t :=
  ⟨h.old, h.why.imp (fun h => ⟨h.1, h.2.1, fitLooseFalse_noose h.2.2 O n8 hH hN hJ hE⟩) id⟩

/-- `HomeFitLooseCall` with its second part cut down to `InFitLooseFalse`; `OutRest` is untouched. -/
def HomeFitLooseFalse (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (T t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InFitLooseFalse r α c b b' l l' X T t)

/-- It is a part of `HomeFitLooseCall`. -/
theorem HomeFitLooseFalse.call (h : HomeFitLooseFalse r α c b b' l l' T t) : HomeFitLooseCall r α c b b' l l' T t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.call⟩

/-- **Case B with both leaders on their base columns, at least eight robots: over in time, or `HomeFitLooseFalse` for one order of the two leaders.** -/
theorem over_or_homeFitLooseFalse (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1) + (lostEpochs J N + 1) + (lostEpochs J N + 1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeFitLooseFalse r α c b b' l l' T t ∨ HomeFitLooseFalse r α c b' b l' l T t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  rcases over_or_homeFitLooseCall D n8 hF hH hN hJ K st first St home home' off E₁ with ⟨v, h1, h2⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, h1.trans (epochs_le E₂), h2⟩
  · exact .inr (.inl ⟨X, R, h.imp id fun h => fitLooseFalse_inFit h O n8 hH hN hJ E₂⟩)
  · exact .inr (.inr ⟨X, R, h.imp id fun h => fitLooseFalse_inFit h O.symm n8 hH.symm hN hJ E₂⟩)

end time

end SevenLastHomeInFitLooseFalse

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
