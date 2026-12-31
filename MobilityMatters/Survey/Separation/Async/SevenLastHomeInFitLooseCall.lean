module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInFitLooseLate

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: old targets after the right call, and the false last signal

Hub task 8092, after 8073 (`SevenLastHomeInFitLooseLate.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: the state `FitLooseLateHome` that 8073 left open is cut down, for old targets of followers, to `FitLooseCallHome`.  No item of the task is closed in full.

**The state.**  *At the call*, at a time `v`: `l'` is at the signal point of the misreader `i` under the level `X`, `i` is at its target and `3/4` or more above its row, every other follower is exactly on its row for `X`.  A follower beside `i` can have an *old target*, under its row.

## Results

1. **After the call** (`fitLooseCall_call`), every even `n ≥ 8`, any number of colours, every scheduler.  Let `K` be the followers beside `i` with an old target, at least one and **at most `n - 7`** (one for `n = 8`, three for `n = 10`), in any half; and let `l` be at rest or aim outwards.  Then the start is over in time, unless `FitLooseCallHome` comes for one follower `k` of `K`.  This is one of two states; in both, **both leaders are exactly on their base columns**:
   * `FitLooseCallShallow`, **the false last signal**: `k` is under its row, at most `1/4`, with its target under the row, and it is **the closest follower of its colour in its half** (one follower `o` left out); every follower but `o` is within `1/4` of its row;
   * `FitLooseCallDown`: `k` is still exactly on its row with a target under it, every follower is within `1/4` of its row, and **both** leaders have their place or their target under `X - 1/3`: both are called down before `k` moves.
2. **What is taken out of `FitLooseLateHome` is settled**, for such `K` and `l`: `k` on its row while a leader still waits at `X`; `k` under its row while it is not the closest follower of its colour in its half.  The follower `k` is now one with an old target at the call.
3. **`FitLooseLateMany` alone is no reason any more** if at most `n - 7` followers have old targets and `l` is at rest or aims outwards; so for `n ≥ 10` two old targets are treated like one.
4. **The residual** (`over_or_homeFitLooseCall`): `FitLooseCallState` in place of `FitLooseLateState`.  `FitLooseCallHome.late`, `FitLooseCallLeft.late`, `FitLooseCallNoose.late`, `InFitLooseCall.late` and `HomeFitLooseCall.late` give the containment in the old ones.

## Why

* **While nobody in `K` moves**, the state is in order for `X` if the targets of `K` (and an outward target of `l`) are replaced by the places (`fitLooseCall_wait`).  When both leaders have come home it is a final phase, and it stays one (`fitLooseCall_flat`, `fitLooseCall_keep`).
* **In a final phase at most two followers call**, one for each base; so at least three followers outside `K` rest exactly on their rows (`fitLooseCall_rest`).
* **Then `k` moves under its row.**  Two followers exactly on their rows fix the level of a final phase for every other robot, wherever the leaders are (`fitLooseCall_final`): if the level were lower, both would call across, and only the closest one of a colour does; if it were higher, they and `k` would be three callers of one colour, two of them in one half.
  With the right level, `k` itself has to be a caller: at most `1/4` under its row and the closest one of its colour in its half.  A service fits only with both leaders at signal points, strictly inside (`fitLooseCall_serve`).
* So only `k` sees a level, and its own look leaves it under its row (`FitLooseCallSunk.look`).  If one leader is at `X - 1/3` or higher with its target, `SevenLastHomeInStray.alone_ends` with this leader ends the start (`FitLooseCallSunk.ends`, `fitLooseCall_moved`).

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *In time* is `ht : t ≤ T`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); `hJ` is one for `J`; *Frame* is `hF : IsFrame`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Hues* is `hue` (two followers of different colours).
*Team* is `tm` (the team on its columns), `ho` its even size, *Bases* are `hb`, `hb'`, `ne` (two different bases).  *Low k* is `hk`, `ok`, `low` (`k`, not the robot `o` that looks, is a follower under its row for `X`).  *Pair* is `hp`, `hq`, `pq`, `op`, `oq`, `ep`, `eq`: two followers, not `o`, exactly on their rows for `X`.  `cf`: `o` sees the right colours of the other followers.
*Lead* is `hl`, `high`: a leader at `X - 1/3` or higher.  *Final* is `F : Finish` for `X`.  *Third* is `third`: the leaders are those of the two bases.
*No signal* is `no`: the state is not `FitLooseCallShallow`, at `t` or at all times named up to `T`.  *More* is `hE` with `lostEpochs J N + 1` epochs from `T₁` to `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`fitLooseCall_call`** | `S : FitLooseRestSet` at `v`, Open, Eight, Bounds, `hJ`, Hues, `at_` (`l'` at its target), `hi` (`i` at its target), `few : FitLooseCallFew` (the old targets are those of `K`, one or more and at most `n - 7`, and `l` is at rest or aims outwards), `no` (no `FitLooseCallHome` from `v` to `T` for a follower of `K`), `hE` (`lostEpochs J N + 1` epochs from `v`) | PROVED: contradiction |
| **`over_or_homeFitLooseCall`** | Duo, Eight, Frame, Bounds, `hJ`, Rooted, `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (the target of a leader is off its base column), `hE` (`crestEpochs` and `lostEpochs J N + 1` more epochs) | PROVED: over in time, or `HomeFitLooseCall` for one of the two leaders |
| `fitLooseCall_state`, `fitLooseCall_noose`, `fitLooseCall_inFit` | `h` (`FitLooseLateState` at `v`, `FitLooseLateNoose`, `InFitLooseLate`, up to `T₁`), Open, Eight, Bounds, `hJ`, More; for the first also `vT : v ≤ T₁` and Hues at `v` | PROVED: `FitLooseCallState`, `FitLooseCallNoose`, `InFitLooseCall`, up to `T` |
| `FitLooseCallHome.late` | `h : FitLooseCallHome`, `hk` (`k` is a follower) | PROVED: `FitLooseLateHome` |
| `FitLooseCallLeft.late`, `FitLooseCallNoose.late`, `InFitLooseCall.late`, `HomeFitLooseCall.late` | `h`, the state named | PROVED: `FitLooseLateLeft`, `FitLooseLateNoose`, `InFitLooseLate`, `HomeFitLooseLate` |
| **`fitLooseCall_moved`** | Open, Eight, Bounds, `hJ`, `tm`, Final at `t` with the targets of `W` left out, `onlyW` (`W` has only followers of `K` and leaders), `kK` (`k` in `K`), `card` (`K` has at most `n - 7`), `top` (a leader in `W` is at `(β, X)` and aims outwards on this height), `hk` (`k` is a follower), `low` (`k` is under its row at `t + 1` with its target), `hj` (nobody else changes), `high` (`l'` at `X - 1/3` or higher with its target), No signal from `t + 1`, `hE` (`lostEpochs J N` epochs from `t + 1`) | PROVED: contradiction |
| **`FitLooseCallSunk.ends`** | `S : FitLooseCallSunk` at `t`, Open, Eight, Bounds, `hJ`, `U : Up` (`l'` at `X - 1/3` or higher, not outside), `inn` (`l` not outside), No signal from `t` to `T`, `hE` (`lostEpochs J N` epochs) | PROVED: contradiction |
| `FitLooseCallSunk.next`; `.look` | `S`, Open, Eight, In time, `A : Alone` (only `k` sees a level), No signal at `t`; for `.look` also `hl` (`k` looks) | PROVED: the state after one event; the new target of `k` is under its row |
| `FitLooseCallSunk.blank`; `.ne`; `FitLooseCallShallow.symm` | `S`, Duo, `U`, `tm`, No signal at `t`, `ko` (`o` is not `k`); `S`, `hj` (`j` in `F`); `h` | PROVED: `o` sees no level; `k` is not `j`; the leaders exchanged |
| **`fitLooseCall_final`** | Team, `ho`, Bases, Low k, Pair, `cf`, `hS` (`o` sees a final phase for some level) | PROVED: `k` at most `1/4` under its row and closest of its colour in its half, all but `o` within `1/4`, both leaders on their base columns |
| `fitLooseCall_serve` | Team, `ho`, Bases, Lead, `hc` (present colours), `cf`, Low k, Pair, `more` (the leader of `b` is not strictly inside, or a third follower like those of Pair), `hS` (`o` sees a service) | PROVED: contradiction |
| `fitLooseCall_wait`; `fitLooseCall_part` | Duo, `still` (no robot of `W` changes its place); for the first also `tm`, `h` (in order for `X`, the targets of `W` left out) | PROVED: in order after one event; the event is a move towards these targets |
| `fitLooseCall_keep` | Team before and after, `ho`, Final, `hC` (in order after the event), `hx` (every robot has moved towards its target) | PROVED: a final phase |
| `fitLooseCall_flat`; `fitLooseCall_lead` | `hS : Serve`, `rows` (all followers on their rows); Team, `ho`, Final, `hp` (`p` is a leader) | PROVED: a final phase; `p` is on its base column with its target, or on its way home while all followers rest |
| `fitLooseCall_rest`; `fitLooseCall_count` | Team, Third; for the first also `ho`, Final | PROVED: outside a set `Z` at least `n - 4 - |Z|` followers rest on their rows, `n - 2 - |Z|` if all followers do; there are at least `n - 2 - |Z|` followers |
| `fitLooseCall_ray`; `fitLooseCall_side`; `fitLooseCall_pigeon` | Team, `ho`, `hb`, `hk`, `own`, `s0`, `s1`; Bases; `hp`, `hq`, `hs`, `pq`, `ps`, `qs` | PROVED: a point of a ray is not outside and at `X - 1/3` or higher; each robot is on the side of one base; of three robots two are on one side |
| `fitLooseCall_in`; `fitLooseCall_out` | `h` (`j` in `W`; not in `W`) | PROVED: the value of `fitLooseCallGhost` |
| `FitLooseCallShallow`, `FitLooseCallDown`, `FitLooseCallHome`, `FitLooseCallSunk`, `fitLooseCallGhost`, `FitLooseCallFew`, `FitLooseCallState`, `FitLooseCallLeft`, `FitLooseCallNoose`, `InFitLooseCall`, `HomeFitLooseCall` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **What follows `InFitLooseCall`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InFitLooseRest`:
  * *case (1), `Ready`, `CanFit` and `FitLooseCallLeft`*: a misread colour, `Crest`, the misreader is `j` itself, two follower colours, `l` at `(b, X)` with its target strictly inside (b) or at rest beside a follower under way (c), **and** one of these:
    * `FitLooseRestHigh` (item 3 of the task): a follower of the half of `l` is above its row for `X` at `t`.  Nothing new here;
    * at the call, one or more and at most `n - 7` old targets, `l` at rest or aiming outwards, and later `FitLooseCallShallow` or `FitLooseCallDown`.  What a leader does after the false last signal is not followed;
    * at the call, **more than `n - 7` old targets** (two or more for `n = 8`): as in 8073, with `FitLooseLateMany` at the call or `FitLooseLateHome` later (item 2 of the task);
    * at the call, **`l` under way inwards** (only case (b)), with or without old targets of followers: as in 8073, with `FitLooseLateMany` at the call or `FitLooseLateHome` later;
    * *too early* (item 4 of the task, only case (b)): `l` is at its target strictly inside and `l'` has not arrived.  Nothing new here.
  * *case (2), `Ready` for `l`* (item 5 of the task): as in `SevenLastHomeInFit.lean`, with `Shallow` or a later state `Fallen`, and two follower colours.  Nothing new here.
  * *no misread colour, `Perch`* with at least three colours and `PerchLeft`.  Nothing new here.
  None of them is shown to end, nor to be impossible, and no run with one of them is given.
* `FitLooseCallHome` is a condition on one state, but at a later time than `t`, so `FitLooseCallState` depends on the run up to `T`; it is not shown that it can be reached.  In `FitLooseCallShallow` the colour of `k` need not be that of the leader of its half: a leader does not know its own colour.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeFitLooseCall` as it is, for every even `n ≥ 8`.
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

namespace SevenLastHomeInFitLooseCall

/-! ## 1. One view -/

section view

open SevenLastBadInside (Shown)
open SevenLastHomeInPerchThree (lead_le)
open SevenLastHomeInStray (Blank)
open SevenLastHomeInDrift (serve_ge)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {k l l₀ o p q s : Fin n} {b b' β h X Ξ : ℝ}

/-- Of three robots two are on one side. -/
theorem fitLooseCall_pigeon {P Q : Fin n → Prop} (hp : P p ∨ Q p) (hq : P q ∨ Q q) (hs : P s ∨ Q s) (pq : p ≠ q) (ps : p ≠ s) (qs : q ≠ s) :
    ∃ u v, u ≠ v ∧ (u = p ∨ u = q ∨ u = s) ∧ (v = p ∨ v = q ∨ v = s) ∧ ((P u ∧ P v) ∨ (Q u ∧ Q v)) := by
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> rcases hs with hs | hs <;>
    first
      | exact ⟨p, q, pq, by simp, by simp, .inl ⟨hp, hq⟩⟩
      | exact ⟨p, q, pq, by simp, by simp, .inr ⟨hp, hq⟩⟩
      | exact ⟨p, s, ps, by simp, by simp, .inl ⟨hp, hs⟩⟩
      | exact ⟨p, s, ps, by simp, by simp, .inr ⟨hp, hs⟩⟩
      | exact ⟨q, s, qs, by simp, by simp, .inl ⟨hq, hs⟩⟩
      | exact ⟨q, s, qs, by simp, by simp, .inr ⟨hq, hs⟩⟩

/-- Every robot is on the side of one of the two bases. -/
theorem fitLooseCall_side (hb : Base n b) (hb' : Base n b') (ne : b ≠ b') (f : Fin n) : Own b (x f).1 ∨ Own b' (x f).1 := by
  by_contra h
  push Not at h
  exact ne (not_own_one hb hb' h.1 h.2)

/-- **Two followers exactly on their rows for `X` fix the level of a final phase, if a third one is under its row**, wherever the leaders are.  The third one is then at most `1/4` under its row and the closest follower of its colour in its half, and both leaders are on their base columns. -/
theorem fitLooseCall_final (tm : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (hb' : Base n b') (ne : b ≠ b') (hk : Foll n (x k).1) (ok : o ≠ k) (low : (x k).2 < rowOf col X k)
    (hp : Foll n (x p).1) (hq : Foll n (x q).1) (pq : p ≠ q) (op : o ≠ p) (oq : o ≠ q) (ep : (x p).2 = rowOf col X p) (eq : (x q).2 = rowOf col X q)
    (cf : ∀ f, f ≠ o → Foll n (x f).1 → c f = col f) (hS : InFinal n (palette col) (Shown x c h) Ξ) :
    (rowOf col X k - 1 / 4 ≤ (x k).2 ∧ (∀ β p, Leads x β p → (x p).1 = β)) ∧ (∀ j, o ≠ j → Foll n (x j).1 → |gap col x X j| ≤ 1 / 4) ∧
      ∃ β, (β = b ∨ β = b') ∧ Own β (x k).1 ∧ ∀ j, o ≠ j → Foll n (x j).1 → col j = col k → |(x k).1 - β| ≤ |(x j).1 - β| := by
  have kp : k ≠ p := fun h => by subst h; exact low.ne ep
  have kq : k ≠ q := fun h => by subst h; exact low.ne eq
  have er : ∀ {j}, o ≠ j → Foll n (x j).1 → off (palette col) Ξ (((x j).1, (x j).2 - h), c j) = gap col x X j + (X - (Ξ + h)) := fun oj hj => by
    unfold off gap rowOf row; rw [cf _ oj.symm hj]; simp only; ring
  have gp : ∀ {j}, (x j).2 = rowOf col X j → gap col x X j = 0 := fun h => by unfold gap; rw [h, sub_self]
  have gk : gap col x X k < 0 := by unfold gap; linarith
  have close : ∀ {j β}, o ≠ j → Foll n (x j).1 → Closest n (Shown x c h) (((x j).1, (x j).2 - h), c j) β → ∀ i, o ≠ i → Foll n (x i).1 → col i = col j → |(x j).1 - β| ≤ |(x i).1 - β| :=
    fun oj hj hC i oi hi hc => hC _ (Shown.mem i) hi (by show c i = c _; rw [cf i oi.symm hi, cf _ oj.symm hj, hc])
  have down : ∀ {j β}, o ≠ j → Foll n (x j).1 → gap col x X j + (X - (Ξ + h)) < 0 → Base n β → Own β (x j).1 → ∀ i, o ≠ i → Foll n (x i).1 → col i = col j → |(x j).1 - β| ≤ |(x i).1 - β| := by
    intro j β oj hj neg hβ oβ
    obtain ⟨-, ⟨β₁, -, -, -, -, B1, c1, t1⟩, -⟩ := (hS.1 _ (Shown.mem j) hj).2 (by rw [er oj hj]; exact neg.ne)
    rw [er oj hj] at t1
    rcases t1 with ⟨-, t1⟩ | ⟨t1, -⟩
    · obtain rfl := own_unique hβ B1 (tm.onCol hj) oβ t1
      exact close oj hj c1
    · exact absurd t1 neg.not_gt
  have up : ∀ {j}, o ≠ j → Foll n (x j).1 → 0 < gap col x X j + (X - (Ξ + h)) → ∃ β, Base n β ∧ ¬ Own β (x j).1 ∧ ∀ i, o ≠ i → Foll n (x i).1 → col i = col j → |(x j).1 - β| ≤ |(x i).1 - β| := by
    intro j oj hj pos
    obtain ⟨-, ⟨β₁, -, -, -, -, B1, c1, t1⟩, -⟩ := (hS.1 _ (Shown.mem j) hj).2 (by rw [er oj hj]; exact pos.ne')
    rw [er oj hj] at t1
    rcases t1 with ⟨t1, -⟩ | ⟨-, t1⟩
    · exact absurd t1 pos.not_gt
    · exact ⟨β₁, B1, t1, close oj hj c1⟩
  have hue : ∀ {i j}, o ≠ i → o ≠ j → Foll n (x i).1 → Foll n (x j).1 → gap col x X i + (X - (Ξ + h)) ≠ 0 → gap col x X j + (X - (Ξ + h)) ≠ 0 → col i = col j := fun {i j} oi oj hi hj h1 h2 => by
    have h3 := ((hS.1 _ (Shown.mem j) hj).2 (by rw [er oj hj]; exact h2)).1 _ (Shown.mem i) hi (by rw [er oi hi]; exact h1)
    have h3 : c i = c j := h3
    rwa [cf i oi.symm hi, cf j oj.symm hj] at h3
  have L : X - (Ξ + h) = 0 := by
    rcases lt_trichotomy (X - (Ξ + h)) 0 with neg | h0 | pos
    · exfalso
      have all : ∀ {u}, u = k ∨ u = p ∨ u = q → (o ≠ u ∧ Foll n (x u).1) ∧ gap col x X u + (X - (Ξ + h)) < 0 := by
        rintro u (rfl | rfl | rfl)
        · exact ⟨⟨ok, hk⟩, by linarith⟩
        · exact ⟨⟨op, hp⟩, by rw [gp ep]; linarith⟩
        · exact ⟨⟨oq, hq⟩, by rw [gp eq]; linarith⟩
      obtain ⟨u, v, uv, hu, hv, h1⟩ := fitLooseCall_pigeon (P := fun f => Own b (x f).1) (Q := fun f => Own b' (x f).1) (fitLooseCall_side hb hb' ne k) (fitLooseCall_side hb hb' ne p) (fitLooseCall_side hb hb' ne q) kp kq pq
      obtain ⟨⟨ou, fu⟩, nu⟩ := all hu
      obtain ⟨⟨ov, fv⟩, nv⟩ := all hv
      have cc := hue ou ov fu fv nu.ne nv.ne
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact uv (SevenHaltSix.only_one tm ho hb fu fv (down ou fu nu hb h1 v ov fv cc.symm) (down ov fv nv hb h2 u ou fu cc))
      · exact uv (SevenHaltSix.only_one tm ho hb' fu fv (down ou fu nu hb' h1 v ov fv cc.symm) (down ov fv nv hb' h2 u ou fu cc))
    · exact h0
    · exfalso
      have pp : 0 < gap col x X p + (X - (Ξ + h)) := by rw [gp ep]; linarith
      have qq : 0 < gap col x X q + (X - (Ξ + h)) := by rw [gp eq]; linarith
      have cc := hue op oq hp hq pp.ne' qq.ne'
      obtain ⟨β₁, B1, n1, c1⟩ := up op hp pp
      obtain ⟨β₂, B2, n2, c2⟩ := up oq hq qq
      by_cases bb : β₁ = β₂
      · subst bb
        exact pq (SevenHaltSix.only_one tm ho B1 hp hq (c1 q oq hq cc.symm) (c2 p op hp cc))
      · have own : Own β₂ (x p).1 := by
          by_contra h
          exact bb (not_own_one B1 B2 n1 h)
        exact absurd (c2 p op hp cc) (not_le.2 (Three.own_closer B2 (tm.onCol hp) own n2))
  have ek : off (palette col) Ξ (((x k).1, (x k).2 - h), c k) = gap col x X k := by rw [er ok hk, L, add_zero]
  refine ⟨⟨?_, fun β p hβ => ?_⟩, fun j oj hj => ?_, ?_⟩
  · have h1 := (hS.1 _ (Shown.mem k) hk).1
    rw [ek] at h1
    have h1 := (abs_le.1 h1).1
    unfold gap at h1
    linarith
  · rcases hS.2 β hβ.1 _ (Shown.mem p) hβ.2 with ⟨-, h1, -⟩ | h1 | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact congrArg Prod.fst h1
    · exact h1
    · have h2 : (x k).2 - h = row Ξ (rk (palette col) (c k)) := h1 _ (Shown.mem k) hk
      have h3 : off (palette col) Ξ (((x k).1, (x k).2 - h), c k) = 0 := by unfold off; simp only; rw [h2, sub_self]
      exact absurd (ek.symm.trans h3) gk.ne
  · have h1 := (hS.1 _ (Shown.mem j) hj).1
    rwa [er oj hj, L, add_zero] at h1
  · have neg : gap col x X k + (X - (Ξ + h)) < 0 := by linarith
    rcases fitLooseCall_side (x := x) hb hb' ne k with h1 | h1
    · exact ⟨b, .inl rfl, h1, down ok hk neg hb h1⟩
    · exact ⟨b', .inr rfl, h1, down ok hk neg hb' h1⟩

/-- **No service fits, if a follower is under its row for `X`**: a leader is at `X - 1/3` or higher, two followers are exactly on their rows, and the other leader is not strictly inside or a third follower is exactly on its row. -/
theorem fitLooseCall_serve (tm : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (hb' : Base n b') (ne : b ≠ b') (hl : Leads x β l) (high : X - 1 / 3 ≤ (x l).2) (hc : ∀ j, c j ∈ palette col)
    (cf : ∀ f, f ≠ o → Foll n (x f).1 → c f = col f) (hk : Foll n (x k).1) (ok : o ≠ k) (low : (x k).2 < rowOf col X k)
    (hp : Foll n (x p).1) (hq : Foll n (x q).1) (pq : p ≠ q) (op : o ≠ p) (oq : o ≠ q) (ep : (x p).2 = rowOf col X p) (eq : (x q).2 = rowOf col X q)
    (more : (Leads x b l₀ ∧ 0 ≤ offs b (x l₀).1) ∨ ∃ s, (p ≠ s ∧ q ≠ s ∧ o ≠ s) ∧ Foll n (x s).1 ∧ (x s).2 = rowOf col X s) (hS : InService n (palette col) (Shown x c h) Ξ) : False := by
  have h1 := lead_le tm ho hl hc (.inl hS)
  have h2 := serve_ge hk hS
  rw [cf k ok.symm hk] at h2
  unfold rowOf row at low
  have sig : ∀ {j}, o ≠ j → Foll n (x j).1 → (x j).2 = rowOf col X j → ∀ β₀, Base n β₀ → Own β₀ (x j).1 → ∃ p, Leads x β₀ p ∧ x p = signalFor col x β₀ (Ξ + h) j := by
    intro j oj hj ej β₀ hβ oβ
    have cj := cf j oj.symm hj
    have rj := rowOf_le col X j
    rcases hS.2.1 _ (Shown.mem j) hj with (h3 | h3) | ⟨β₁, hb, hown, -, l₁, hl₁, hw, hpt⟩
    · have h3 : (x j).2 - h = Ξ := h3
      linarith
    · have h3 : (x j).2 - h = Ξ - ((rk (palette col) (c j) : ℝ) + 1 / 2) := h3
      rw [cj, ej] at h3
      unfold rowOf row at h3
      linarith
    · obtain ⟨p, rfl⟩ := Shown.ex hl₁
      obtain rfl : β₁ = β₀ := own_unique hb hβ (tm.onCol hj) hown oβ
      have hpt : ((x p).1, (x p).2 - h) = sigOf n (palette col) β₁ Ξ (((x j).1, (x j).2 - h), c j) := hpt
      rw [cj] at hpt
      have a1 : (x p).1 = (sigOf n (palette col) β₁ Ξ (((x j).1, (x j).2 - h), col j)).1 := by rw [← hpt]
      have a2 : (x p).2 - h = (sigOf n (palette col) β₁ Ξ (((x j).1, (x j).2 - h), col j)).2 := by rw [← hpt]
      exact ⟨p, ⟨hb, hw⟩, SevenLastBadInside.sigOf_eq a1 a2⟩
  have same : ∀ {i j β₀}, i ≠ j → (o ≠ i ∧ Foll n (x i).1 ∧ (x i).2 = rowOf col X i) → (o ≠ j ∧ Foll n (x j).1 ∧ (x j).2 = rowOf col X j) → Base n β₀ → Own β₀ (x i).1 → Own β₀ (x j).1 → False := by
    rintro i j β₀ ij ⟨oi, hi, ei⟩ ⟨oj, hj, ej⟩ hβ o1 o2
    obtain ⟨u, hu, h3⟩ := sig oi hi ei β₀ hβ o1
    obtain ⟨v, hv, h4⟩ := sig oj hj ej β₀ hβ o2
    obtain rfl := tm.lead_one hu hv
    exact ij (tm.signal_inj hβ hi o1 hj o2 zero_le_one le_rfl (by rw [onWay_one, ← h3, h4])).2
  rcases more with ⟨h0, h3⟩ | ⟨s, ⟨ps, qs, os⟩, hs, es⟩
  · have none : ∀ {j}, o ≠ j → Foll n (x j).1 → (x j).2 = rowOf col X j → ¬ Own b (x j).1 := fun {j} oj hj ej oβ => by
      obtain ⟨u, hu, h4⟩ := sig oj hj ej b hb oβ
      obtain rfl := tm.lead_one hu h0
      have h5 : offs b (signalFor col x b (Ξ + h) j).1 < 0 := (SevenRowGroups.sig_point tm.n5 ho hb (tm.onCol hj) oβ hj (rk_pos (mem_palette col j)) (rk_le _ _)).1
      rw [← h4] at h5
      linarith
    exact same pq ⟨op, hp, ep⟩ ⟨oq, hq, eq⟩ hb' ((fitLooseCall_side hb hb' ne p).resolve_left (none op hp ep)) ((fitLooseCall_side hb hb' ne q).resolve_left (none oq hq eq))
  · obtain ⟨u, v, uv, hu, hv, h3⟩ := fitLooseCall_pigeon (P := fun f => Own b (x f).1) (Q := fun f => Own b' (x f).1) (fitLooseCall_side hb hb' ne p) (fitLooseCall_side hb hb' ne q) (fitLooseCall_side hb hb' ne s) pq ps qs
    have all : ∀ {u}, u = p ∨ u = q ∨ u = s → o ≠ u ∧ Foll n (x u).1 ∧ (x u).2 = rowOf col X u := by
      rintro u (rfl | rfl | rfl)
      exacts [⟨op, hp, ep⟩, ⟨oq, hq, eq⟩, ⟨os, hs, es⟩]
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact same uv (all hu) (all hv) hb h3 h4
    · exact same uv (all hu) (all hv) hb' h3 h4

end view

/-! ## 2. The final phase -/

section finish

open Service (InOrder)
open SevenReturns (offs_end)
open SevenRowGroups (ne_zero)

variable {n m : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {k l l' p : Fin n} {b b' β X s : ℝ}

/-- A point of a ray is not outside. -/
theorem fitLooseCall_ray (tm : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (hk : Foll n (x k).1) (own : Own b (x k).1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    offs b (onWay b X (signalFor col x b X k) s).1 ≤ 0 ∧ X - 1 / 3 ≤ (onWay b X (signalFor col x b X k) s).2 := by
  obtain ⟨-, h1, -, h2, -⟩ := tm.way_facts (col := col) (Ξ := X) hb hk own s0 s1
  have b0 := ne_zero tm.n5 ho hb
  unfold Outside at h1
  rw [ite_eq_right b0] at h1
  rw [offs_end b0]
  exact ⟨not_lt.1 h1, h2.le⟩

/-- **A leader in the final phase**: it is on its base column with its target; or it is on its way home at `X - 1/3` or higher, and all followers rest on their rows. -/
theorem fitLooseCall_lead (tm : Team x col e) (ho : ¬ Odd n) (F : Finish col x y X) (hp : Leads x b p) :
    ((x p).1 = b ∧ (y p).1 = b) ∨ (((offs b (x p).1 ≤ 0 ∧ offs b (y p).1 ≤ 0) ∧ X - 1 / 3 ≤ (x p).2 ∧ X - 1 / 3 ≤ (y p).2) ∧ ∀ f, Foll n (x f).1 → (x f).2 = rowOf col X f ∧ y f = x f) := by
  rcases F.lead b p hp with ⟨-, h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', -⟩ | ⟨h, ⟨f, hf, of, s, s', s0', ss, s1, e1, e2⟩ | ⟨-, h1, h2, -⟩⟩
  · exact .inl ⟨by rw [h], by rw [h', h]⟩
  · exact .inl ⟨by rw [h], by rw [h', h]⟩
  · exact .inl ⟨h, h'⟩
  · obtain ⟨a1, a2⟩ := fitLooseCall_ray (X := X) tm ho hp.1 hf of (s0'.trans ss) s1
    obtain ⟨a3, a4⟩ := fitLooseCall_ray (X := X) tm ho hp.1 hf of s0' (ss.trans s1)
    exact .inr ⟨⟨⟨by rw [e1]; exact a1, by rw [e2]; exact a3⟩, by rw [e1]; exact a2, by rw [e2]; exact a4⟩, h⟩
  · exact .inl ⟨h1, h2⟩

/-- A service with all followers on their rows is a final phase. -/
theorem fitLooseCall_flat (hS : Serve col x y X) (rows : ∀ f, Foll n (x f).1 → (x f).2 = rowOf col X f) : Finish col x y X := by
  have rest : ∀ f, Foll n (x f).1 → y f = x f := fun f hf => by
    obtain ⟨h1, ⟨h2, -⟩ | ⟨h2, h3, -⟩⟩ := hS.foll f hf
    · exact h2
    · exact Prod.ext h1 (le_antisymm h3 (by rw [rows f hf]; exact h2))
  have g0 : ∀ f, Foll n (x f).1 → gap col x X f = 0 := fun f hf => by unfold gap; rw [rows f hf, sub_self]
  have g1 : ∀ f, Foll n (x f).1 → gap col y X f = 0 := fun f hf => by unfold gap; rw [rest f hf, rows f hf, sub_self]
  refine ⟨fun f hf => ⟨by rw [rest f hf], by rw [g0 f hf, abs_zero]; norm_num, by rw [g1 f hf, abs_zero]; norm_num⟩, fun f hf h => absurd (g0 f hf) h, fun f hf h => absurd (g1 f hf) h,
    fun f hf h => ?_, fun β p hp => ?_, fun f hf h => ?_⟩
  · rw [g0 f hf, g1 f hf] at h
    exact absurd h (by simp)
  · obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, e2, e3, -⟩ := hS.lead β p hp
    exact .inr (.inr (.inr ⟨fun f hf => ⟨rows f hf, rest f hf⟩, .inl ⟨f, hf, of, s, s', s0', not_lt.1 fun h => e3 h (rows f hf), s1, e1, e2⟩⟩))
  · exact absurd h (by rw [g0 f hf, g1 f hf]; simp)

/-- **The final phase does not become a service again**, but for one that is a final phase too: one event of a state in order. -/
theorem fitLooseCall_keep (tm : Team x col e) (tm' : Team x' col e) (ho : ¬ Odd n) (F : Finish col x y X) (hC : InOrder col x' y' X)
    (hx : ∀ g, ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ x' g = partWay (x g) (y g) γ) : Finish col x' y' X := by
  rcases hC.1 with ⟨hS, -⟩ | h
  swap
  · exact h
  have foll : ∀ {g}, Foll n (x' g).1 → Foll n (x g).1 := fun {g} hg => by
    rcases tm.foll_or (j := g) with h | ⟨β, h⟩
    · exact h
    · exact absurd hg (tm'.not_foll (tm'.lead_iff.2 (tm.lead_iff.1 h)))
  refine fitLooseCall_flat hS fun g hg => ?_
  by_contra hne
  have hg₀ := foll hg
  obtain ⟨γ, g0, g1, eg⟩ := hx g
  obtain ⟨-, b1, b2⟩ := F.foll g hg₀
  have near : (x' g).2 ≤ rowOf col X g + 1 / 4 := by
    unfold gap at b1 b2
    rw [eg, SevenOver.part_snd]
    exact SevenLastInside.mix_le g0 g1 (by linarith [(abs_le.1 b1).2]) (by linarith [(abs_le.1 b2).2])
  have r1 := rowOf_le col X g
  rcases (hS.foll g hg).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, p, hp, og, e1, -⟩
  · linarith
  · exact hne h
  have hp₀ : Leads x β p := tm.lead_iff.2 (tm'.lead_iff.1 hp)
  rcases fitLooseCall_lead tm ho F hp₀ with ⟨h1, h2⟩ | ⟨-, h⟩
  · obtain ⟨γ, -, -, ep⟩ := hx p
    have h3 : (x' p).1 = β := by rw [ep, SevenOver.part_fst, h1, h2]; ring
    rw [e1] at h3
    exact SevenMixed.sig_off hp.1 (tm'.onCol hg) og hg (rk_pos (mem_palette col g)) (rk_le _ _) h3
  · obtain ⟨h1, h2⟩ := h g hg₀
    exact hne (by rw [eg, h2, mix_self]; exact h1)

/-- The followers outside a set `Z` are at least `n - 2 - |Z|`. -/
theorem fitLooseCall_count (tm : Team x col e) (third : ∀ β p, Leads x β p → p = l ∨ p = l') (Z : Finset (Fin n)) : ∃ B : Finset (Fin n), n ≤ B.card + Z.card + 2 ∧ ∀ j ∈ B, j ∉ Z ∧ Foll n (x j).1 := by
  refine ⟨Finset.univ \ insert l (insert l' Z), ?_, fun j hj => ?_⟩
  · have h1 := Finset.le_card_sdiff (insert l (insert l' Z)) Finset.univ
    have h2 := Finset.card_insert_le l (insert l' Z)
    have h3 := Finset.card_insert_le l' Z
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  · have h := (Finset.mem_sdiff.1 hj).2
    simp only [Finset.mem_insert, not_or] at h
    refine ⟨h.2.2, (tm.foll_or (j := j)).resolve_right ?_⟩
    rintro ⟨β, hβ⟩
    exact (third β j hβ).elim h.1 h.2.1

/-- **In the final phase at most two followers call**: outside a set `Z` at least `n - 4 - |Z|` followers rest on their rows, and `n - 2 - |Z|` if a leader is on its way home. -/
theorem fitLooseCall_rest (tm : Team x col e) (ho : ¬ Odd n) (F : Finish col x y X) (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (Z : Finset (Fin n)) :
    ∃ A : Finset (Fin n), (n ≤ A.card + Z.card + 4 ∧ ((∀ f, Foll n (x f).1 → (x f).2 = rowOf col X f ∧ y f = x f) → n ≤ A.card + Z.card + 2)) ∧ ∀ j ∈ A, j ∉ Z ∧ Foll n (x j).1 ∧ (x j).2 = rowOf col X j ∧ y j = x j := by
  obtain ⟨B, hB, all⟩ := fitLooseCall_count tm (fun β p hp => (third β p hp).imp And.right And.right) Z
  obtain ⟨C, hC⟩ : ∃ C, C = B.filter fun j => ¬ ((x j).2 = rowOf col X j ∧ y j = x j) := ⟨_, rfl⟩
  have call : ∀ j ∈ C, Foll n (x j).1 ∧ ∃ β p, Leads x β p ∧ Caller col x β p j := fun j hj => by
    rw [hC] at hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    have hf := (all j h1).2
    refine ⟨hf, ?_⟩
    by_cases h3 : gap col x X j = 0
    · have h4 : gap col y X j ≠ 0 := fun h4 => by
        unfold gap at h3 h4
        exact h2 ⟨by linarith, Prod.ext (F.foll j hf).1 (by linarith)⟩
      obtain ⟨β, p, hp, h5, -⟩ := F.out j hf h4
      exact ⟨β, p, hp, h5⟩
    · obtain ⟨β, p, hp, h5, -⟩ := F.back j hf h3
      exact ⟨β, p, hp, h5⟩
  have two : C.card ≤ 2 := by
    by_contra h
    obtain ⟨u, hu, v, hv, w, hw, uv, uw, vw⟩ := Finset.two_lt_card.1 (not_le.1 h)
    have side : ∀ j ∈ C, (∃ p, Leads x b p ∧ Caller col x b p j) ∨ ∃ p, Leads x b' p ∧ Caller col x b' p j := fun j hj => by
      obtain ⟨-, β, p, hp, h⟩ := call j hj
      rcases third β p hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact .inl ⟨p, hp, h⟩
      · exact .inr ⟨p, hp, h⟩
    have one : ∀ {i j β}, i ≠ j → (∃ p, Leads x β p ∧ Caller col x β p i) → (∃ p, Leads x β p ∧ Caller col x β p j) → False := by
      rintro i j β ij ⟨p, hp, a1, a2, a3⟩ ⟨p', hp', b1, b2, b3⟩
      obtain rfl := tm.lead_one hp hp'
      exact ij (SevenHaltSix.only_one tm ho hp.1 a1 b1 (a3 j b1 b2) (b3 i a1 a2))
    obtain ⟨i, j, ij, -, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := fitLooseCall_pigeon (P := fun j => ∃ p, Leads x b p ∧ Caller col x b p j) (Q := fun j => ∃ p, Leads x b' p ∧ Caller col x b' p j) (side u hu) (side v hv) (side w hw) uv uw vw
    · exact one ij h1 h2
    · exact one ij h1 h2
  refine ⟨B \ C, ⟨?_, fun h => ?_⟩, fun j hj => ?_⟩
  · have := Finset.le_card_sdiff C B
    omega
  · have h0 : C = ∅ := by
      rw [hC, Finset.filter_eq_empty_iff]
      exact fun j hj => not_not.2 (h j (all j hj).2)
    rw [h0, Finset.sdiff_empty]
    omega
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hj
    obtain ⟨h3, h4⟩ := all j h1
    have h5 : (x j).2 = rowOf col X j ∧ y j = x j := by
      by_contra h
      exact h2 (by rw [hC]; exact Finset.mem_filter.2 ⟨h1, h⟩)
    exact ⟨h3, h4, h5⟩

end finish

/-! ## 3. The follower `k` is under its row -/

section sunk

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenReturns (offs_mix)
open SevenLastManyEight (mix_lt)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (Up Held)
open SevenLastHomeInStray (Alone Blank alone_ends look_cases)
open SevenLastHomeInCrestEight (lostEpochs not_both)
open SevenLastHomeInFitLooseLate (FitLooseLateHome)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k o : Fin w.1.n} {t T N J : ℕ} {F : Finset (Fin w.1.n)}

/-- **The false last signal**: both leaders are exactly on their base columns; the follower `k` is under its row for `X`, at most `1/4`, with its target under this row; every follower but at most one (`o`) is within `1/4` of its row; and `k` is in its half the closest follower of its colour (`o` left out). -/
def FitLooseCallShallow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' k : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t l).1 = b ∧ (plc r α c t l').1 = b') ∧ (rowOf w.1.col X k - 1 / 4 ≤ (plc r α c t k).2 ∧ (plc r α c t k).2 < rowOf w.1.col X k ∧ (tgt r α c t k).2 < rowOf w.1.col X k) ∧
    ∃ o, (∀ j, o ≠ j → Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) ∧
      ∃ β, (β = b ∨ β = b') ∧ Mem (plc r α c t) β k ∧ ∀ j, o ≠ j → Inner w.1.n (plc r α c t j).1 → w.1.col j = w.1.col k → |(plc r α c t k).1 - β| ≤ |(plc r α c t j).1 - β|

theorem FitLooseCallShallow.symm (h : FitLooseCallShallow r α c b b' X l l' k t) : FitLooseCallShallow r α c b' b X l' l k t := by
  obtain ⟨h1, h2, o, h3, β, h4, h5⟩ := h
  exact ⟨h1.symm, h2, o, h3, β, h4.symm, h5⟩

/-- **The leaders are called down too early**: `k` is still exactly on its row for `X`, with an old target under it; both leaders are exactly on their base columns, each with its place or its target under `X - 1/3`; and every follower is within `1/4` of its row. -/
def FitLooseCallDown (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' k : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t l).1 = b ∧ (plc r α c t l').1 = b') ∧ ((plc r α c t k).2 = rowOf w.1.col X k ∧ (tgt r α c t k).2 < rowOf w.1.col X k) ∧
    (∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) ∧
    ((plc r α c t l).2 < X - 1 / 3 ∨ (tgt r α c t l).2 < X - 1 / 3) ∧ ((plc r α c t l').2 < X - 1 / 3 ∨ (tgt r α c t l').2 < X - 1 / 3)

/-- What is left of `FitLooseLateHome` for the old target of `k`. -/
def FitLooseCallHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' k : Fin w.1.n) (t : ℕ) : Prop :=
  FitLooseCallShallow r α c b b' X l l' k t ∨ FitLooseCallDown r α c b b' X l l' k t

/-- It is a part of `FitLooseLateHome`. -/
theorem FitLooseCallHome.late (h : FitLooseCallHome r α c b b' X l l' k t) (hk : Inner w.1.n (plc r α c t k).1) : FitLooseLateHome r α c b b' X l l' t := by
  rcases h with ⟨h1, ⟨h2, h3, h4⟩, o, h5, -⟩ | ⟨h1, ⟨h2, h3⟩, h4, -⟩
  · exact ⟨h1, ⟨o, h5⟩, .inl ⟨k, hk, h2, h4⟩⟩
  · exact ⟨h1, ⟨k, fun j _ => h4 j⟩, .inl ⟨k, hk, by linarith, h3⟩⟩

/-- **The follower `k` is under its row for `X` with its target**, and the followers in `F` rest exactly on theirs: three of them, and four or the leader `l` is not strictly inside.  Nothing is asked of the other followers. -/
structure FitLooseCallSunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b X : ℝ) (l k : Fin w.1.n) (F : Finset (Fin w.1.n)) (t : ℕ) : Prop where
  inn : Inner w.1.n (plc r α c t k).1
  low : (plc r α c t k).2 < rowOf w.1.col X k ∧ (tgt r α c t k).2 < rowOf w.1.col X k
  rest : ∀ j ∈ F, Inner w.1.n (plc r α c t j).1 ∧ (plc r α c t j).2 = rowOf w.1.col X j ∧ tgt r α c t j = plc r α c t j
  card : 3 ≤ F.card
  more : 4 ≤ F.card ∨ Held r α c b l t

namespace FitLooseCallSunk

theorem ne (S : FitLooseCallSunk r α c b X l k F t) {j : Fin w.1.n} (hj : j ∈ F) : k ≠ j := fun h => by
  subst h
  exact S.low.1.ne (S.rest k hj).2.1

/-- Every robot but `k` sees no level, unless the state is `FitLooseCallShallow`. -/
theorem blank (S : FitLooseCallSunk r α c b X l k F t) (D : Duo r α c e b b' l l') (U : Up r α c b' X l' t) (tm : Team (plc r α c t) w.1.col e) (no : ¬ FitLooseCallShallow r α c b b' X l l' k t) (ko : k ≠ o) :
    Blank (plc r α c t) w.1.col o := fun c' h Ξ hc cf hS => by
  have hb := (D.lead t).1
  have hb' := (D.lead' t).1
  obtain ⟨p, q, pq, hp, hq, more⟩ : ∃ p q, p ≠ q ∧ (o ≠ p ∧ p ∈ F) ∧ (o ≠ q ∧ q ∈ F) ∧
      ((Leads (plc r α c t) b l ∧ 0 ≤ offs b (plc r α c t l).1) ∨ ∃ s, (p ≠ s ∧ q ≠ s ∧ o ≠ s) ∧ Foll w.1.n (plc r α c t s).1 ∧ (plc r α c t s).2 = rowOf w.1.col X s) := by
    have h1 := Finset.pred_card_le_card_erase (s := F) (a := o)
    have h2 := S.card
    have mem : ∀ {j}, j ∈ F.erase o → o ≠ j ∧ j ∈ F := fun h => ⟨(Finset.ne_of_mem_erase h).symm, Finset.mem_of_mem_erase h⟩
    rcases S.more with h3 | h3
    · obtain ⟨p, hp, q, hq, s, hs, pq, ps, qs⟩ := Finset.two_lt_card.1 (show 2 < (F.erase o).card by omega)
      exact ⟨p, q, pq, mem hp, mem hq, .inr ⟨s, ⟨ps, qs, (mem hs).1⟩, (S.rest s (mem hs).2).1.foll, (S.rest s (mem hs).2).2.1⟩⟩
    · obtain ⟨p, hp, q, hq, pq⟩ := Finset.one_lt_card.1 (show 1 < (F.erase o).card by omega)
      exact ⟨p, q, pq, mem hp, mem hq, .inl ⟨D.lead t, h3.1⟩⟩
  obtain ⟨p1, p2, -⟩ := S.rest p hp.2
  obtain ⟨q1, q2, -⟩ := S.rest q hq.2
  rcases hS with hS | hS
  · exact fitLooseCall_serve tm D.even hb hb' D.ne (D.lead' t) U.high.1 hc cf S.inn.foll ko.symm S.low.1 p1.foll q1.foll pq hp.1 hq.1 p2 q2 more hS
  · obtain ⟨⟨h1, h2⟩, h3, β, hβ, h4, h5⟩ := fitLooseCall_final tm D.even hb hb' D.ne S.inn.foll ko.symm S.low.1 p1.foll q1.foll pq hp.1 hq.1 p2 q2 cf hS
    exact no ⟨⟨h2 b l (D.lead t), h2 b' l' (D.lead' t)⟩, ⟨h1, S.low⟩, o, fun j oj hj => h3 j oj hj.foll, β, hβ, ⟨S.inn, h4⟩, fun j oj hj => h5 j oj hj.foll⟩

/-- **A look of `k` keeps it under its row**, unless the state is `FitLooseCallShallow`. -/
theorem look (S : FitLooseCallSunk r α c b X l k F t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (A : Alone r α c k t) (no : ¬ FitLooseCallShallow r α c b b' X l l' k t) (hl : r.Looks t k) :
    (tgt r α c (t + 1) k).2 < rowOf w.1.col X k := by
  have D := O.duo
  rcases look_cases O n8 ht A S.inn hl with h | ⟨tm, home | ⟨h, -⟩⟩
  · rw [h]; exact S.low.1
  swap
  · exact h.trans_lt S.low.1
  obtain ⟨h0, -, hT⟩ := D.look hl
  rcases SevenLastDown.look_why tm D.even S.inn.foll hT home with h | ⟨a, Ξ, V, γ, s, g0, g1, ez, hs⟩
  · rw [h]; exact S.low.1
  have gp : ∀ {j}, j ∈ F → gap w.1.col (plc r α c t) Ξ j = X - Ξ := fun hj => by
    unfold gap; rw [(S.rest _ hj).2.1]; unfold rowOf row; ring
  have nb : ¬ (X - Ξ < 0) ∧ ¬ (0 < X - Ξ) := by
    obtain ⟨p, hp, q, hq, s, hs, pq, ps, qs⟩ := Finset.two_lt_card.1 (show 2 < F.card from S.card)
    have hb := (D.lead t).1
    have hb' := (D.lead' t).1
    obtain ⟨u, v, uv, hu, hv, h3⟩ := fitLooseCall_pigeon (P := fun f => Own b (plc r α c t f).1) (Q := fun f => Own b' (plc r α c t f).1) (fitLooseCall_side hb hb' D.ne p) (fitLooseCall_side hb hb' D.ne q) (fitLooseCall_side hb hb' D.ne s) pq ps qs
    have all : ∀ {u}, u = p ∨ u = q ∨ u = s → u ∈ F := by rintro u (rfl | rfl | rfl) <;> assumption
    have h : ¬ (gap w.1.col (plc r α c t) Ξ u < 0 ∧ gap w.1.col (plc r α c t) Ξ v < 0) ∧ ¬ (0 < gap w.1.col (plc r α c t) Ξ u ∧ 0 < gap w.1.col (plc r α c t) Ξ v) := by
      have iu := (S.rest u (all hu)).1
      have iv := (S.rest v (all hv)).1
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact not_both tm D.even hb hb' D.ne ⟨iu, h3⟩ ⟨iv, h4⟩ uv (S.ne (all hu)).symm (S.ne (all hv)).symm V
      · exact not_both tm D.even hb' hb D.ne.symm ⟨iu, h3⟩ ⟨iv, h4⟩ uv (S.ne (all hu)).symm (S.ne (all hv)).symm V
    rw [gp (all hu), gp (all hv)] at h
    exact ⟨fun h' => h.1 ⟨h', h'⟩, fun h' => h.2 ⟨h', h'⟩⟩
  obtain rfl : Ξ = X := by linarith [not_lt.1 nb.1, not_lt.1 nb.2]
  have own := abs_le.1 V.own.1
  have low := S.low.1
  by_cases ha : a = w.1.col k
  · subst ha
    exfalso
    have neg : (plc r α c t k).2 - row Ξ (rk (palette w.1.col) (w.1.col k)) < 0 := sub_neg.2 low
    obtain ⟨β, p, hp, -, ht, h1⟩ := V.own.2 neg.ne
    have oβ : Own β (plc r α c t k).1 := by
      rcases ht with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h neg.not_gt
    refine no ⟨⟨home b l (D.lead t), home b' l' (D.lead' t)⟩, ⟨?_, S.low⟩, k, fun j kj hj => (V.others j kj.symm hj.foll).1, β, (D.third hp).imp And.left And.left, ⟨S.inn, oβ⟩, fun j kj hj => h1 j kj.symm hj.foll⟩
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

/-- **One event** keeps the state, unless it is `FitLooseCallShallow`. -/
theorem next (S : FitLooseCallSunk r α c b X l k F t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (A : Alone r α c k t) (no : ¬ FitLooseCallShallow r α c b b' X l l' k t) : FitLooseCallSunk r α c b X l k F (t + 1) := by
  have D := O.duo
  refine ⟨D.inner _ S.inn, ?_, fun j hj => ?_, S.card, S.more.imp id fun ⟨h1, h2⟩ => ?_⟩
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
  · have kl : k ≠ l := fun h => S.inn b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
    rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · refine ⟨?_, by rw [e2]; exact h2⟩
      rw [e1, SevenOver.part_fst, offs_mix D.b0]
      nlinarith [mul_nonneg g0 h2, mul_nonneg (sub_nonneg.2 g1) h1]
    · have h3 := (D.symm.bad_mono hl ⟨A.no_home, A.not_snd l kl⟩).1
      exact ⟨by rw [e1]; exact h1, (le_min (by norm_num) h1).trans h3⟩

/-- **From there the start ends in time**, unless the state `FitLooseCallShallow` comes. -/
theorem ends (S : FitLooseCallSunk r α c b X l k F t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (U : Up r α c b' X l' t) (inn : offs b (plc r α c t l).1 ≤ 0) (no : ∀ τ, t ≤ τ → τ ≤ T → ¬ FitLooseCallShallow r α c b b' X l l' k τ)
    (hE : r.EpochsBetween (lostEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) S.card)
  refine alone_ends O hH hN hJ (i := k) (k := p) (V := X) (fun τ => t ≤ τ ∧ FitLooseCallSunk r α c b X l k F τ) S.inn (S.rest p hp).1 (S.ne hp) (fun τ _ h => ?_) (fun τ hτ h U' tm o ko => h.2.blank D U' tm (no τ h.1 hτ) ko)
    (fun τ hτ h A => ⟨by omega, h.2.next O n8 hτ A (no τ h.1 hτ)⟩) ⟨le_rfl, S⟩ U (fun h => by linarith) hE
  obtain ⟨h1, h2, h3⟩ := h.2.rest p hp
  have h4 := rowOf_le w.1.col X p
  exact ⟨p, h1, by linarith, by rw [h3]; linarith⟩

end FitLooseCallSunk

end sunk

/-! ## 4. After the call, with one old target -/

section run

open Service (InOrder)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (Up Held)
open SevenLastHomeInStray (le_next)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInFit (FitTop FitExit fit_event fit_turn fit_inn)
open SevenLastHomeInFitLooseRest (FitLooseRestSet fitLooseRest_ray)
open SevenLastHomeInFitLooseLate (fitLooseLateGhost FitLooseLateHold fitLooseLate_split)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i k : Fin w.1.n} {t v T N J : ℕ} {A : Prop} {W : Fin w.1.n → Prop} {K : Finset (Fin w.1.n)}

/-- The targets, with those of the robots in `W` replaced by their places. -/
def fitLooseCallGhost (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (W : Fin w.1.n → Prop) (t : ℕ) : Fin w.1.n → ℝ × ℝ := fun j => if W j then plc r α c t j else tgt r α c t j

theorem fitLooseCall_in {j : Fin w.1.n} (h : W j) : fitLooseCallGhost r α c W t j = plc r α c t j := by unfold fitLooseCallGhost; exact ite_eq_left h

theorem fitLooseCall_out {j : Fin w.1.n} (h : ¬ W j) : fitLooseCallGhost r α c W t j = tgt r α c t j := by unfold fitLooseCallGhost; exact ite_eq_right h

/-- **While the robots in `W` wait with their old targets, the state stays in order**, those targets left out. -/
theorem fitLooseCall_wait (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (h : InOrder w.1.col (plc r α c t) (fitLooseCallGhost r α c W t) X)
    (still : ∀ j, W j → plc r α c (t + 1) j = plc r α c t j) :
    Team (plc r α c (t + 1)) w.1.col e ∧ InOrder w.1.col (plc r α c (t + 1)) (fitLooseCallGhost r α c W (t + 1)) X := by
  obtain ⟨j, hj⟩ := fit_event D t
  by_cases wj : W j
  · have h1 : plc r α c (t + 1) = plc r α c t := funext fun i => by
      by_cases ij : i = j
      · rw [ij]; exact still j wj
      · exact (hj i ij).1
    have h2 : fitLooseCallGhost r α c W (t + 1) = fitLooseCallGhost r α c W t := funext fun i => by
      by_cases wi : W i
      · rw [fitLooseCall_in wi, fitLooseCall_in wi, h1]
      · rw [fitLooseCall_out wi, fitLooseCall_out wi, (hj i fun h => wi (h ▸ wj)).2]
    rw [h1, h2]
    exact ⟨tm, h⟩
  rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, h0, e1, hT⟩
  · have h2 : fitLooseCallGhost r α c W (t + 1) = fitLooseCallGhost r α c W t := funext fun i => by
      by_cases wi : W i
      · rw [fitLooseCall_in wi, fitLooseCall_in wi, still i wi]
      · rw [fitLooseCall_out wi, fitLooseCall_out wi]
        by_cases ij : i = j
        · rw [ij, e2]
        · exact (hj i ij).2
    rw [h2]
    exact Service.inOrder_move tm h g0 g1 (by rw [fitLooseCall_out wj]; exact e1) fun i ij => (hj i ij).1
  · have h2 : fitLooseCallGhost r α c W (t + 1) = Function.update (fitLooseCallGhost r α c W t) j (tgt r α c (t + 1) j) := funext fun i => by
      by_cases ij : i = j
      · subst ij; rw [Function.update_self, fitLooseCall_out wj]
      rw [Function.update_of_ne ij]
      by_cases wi : W i
      · rw [fitLooseCall_in wi, fitLooseCall_in wi, still i wi]
      · rw [fitLooseCall_out wi, fitLooseCall_out wi, (hj i ij).2]
    rw [h2, e1]
    exact ⟨tm, fit_turn tm h (by rw [fitLooseCall_out wj]; exact h0) hT⟩

/-- Each event is a move towards the targets, with those of `W` left out. -/
theorem fitLooseCall_part (D : Duo r α c e b b' l l') (still : ∀ j, W j → plc r α c (t + 1) j = plc r α c t j) (g : Fin w.1.n) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c (t + 1) g = partWay (plc r α c t g) (fitLooseCallGhost r α c W t g) γ := by
  by_cases wg : W g
  · exact ⟨0, le_rfl, zero_le_one, by rw [fitLooseCall_in wg, mix_self, still g wg]⟩
  rw [fitLooseCall_out wg]
  rcases D.one t g with ⟨γ, g0, g1, e1, -⟩ | ⟨-, h0, e1, -⟩
  · exact ⟨γ, g0, g1, e1⟩
  · exact ⟨0, le_rfl, zero_le_one, by rw [h0, mix_self, e1]⟩

/-- **The followers beside the misreader `i` that have an old target are those in `K`**, at least one and at most `n - 7`; and `l` is at rest or aims outwards. -/
def FitLooseCallFew (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l i : Fin w.1.n) (K : Finset (Fin w.1.n)) (t : ℕ) : Prop :=
  (K.Nonempty ∧ K.card + 7 ≤ w.1.n) ∧ (∀ j ∈ K, i ≠ j ∧ Inner w.1.n (plc r α c t j).1 ∧ (tgt r α c t j).2 < (plc r α c t j).2) ∧
    (∀ j, i ≠ j → j ∉ K → Inner w.1.n (plc r α c t j).1 → ¬ (tgt r α c t j).2 < (plc r α c t j).2) ∧ (tgt r α c t l = plc r α c t l ∨ 0 < offs b (tgt r α c t l).1)

/-- **`k` moves in the final phase while the leader `l'` is still at `X - 1/3` or higher with its target**: the start is over in time, unless `FitLooseCallShallow` comes. -/
theorem fitLooseCall_moved (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (tm : Team (plc r α c t) w.1.col e) (F : Finish w.1.col (plc r α c t) (fitLooseCallGhost r α c W t) X)
    (onlyW : ∀ j, W j → j ∈ K ∨ j = l ∨ j = l') (kK : k ∈ K) (card : K.card + 7 ≤ w.1.n) (top : ∀ β p, Leads (plc r α c t) β p → W p → plc r α c t p = (β, X) ∧ 0 < offs β (tgt r α c t p).1 ∧ (tgt r α c t p).2 = X)
    (hk : Inner w.1.n (plc r α c t k).1) (low : (plc r α c (t + 1) k).2 < rowOf w.1.col X k ∧ (tgt r α c (t + 1) k).2 < rowOf w.1.col X k)
    (hj : ∀ j, j ≠ k → plc r α c (t + 1) j = plc r α c t j ∧ tgt r α c (t + 1) j = tgt r α c t j)
    (high : X - 1 / 3 ≤ (plc r α c t l').2 ∧ X - 1 / 3 ≤ (tgt r α c t l').2) (no : ∀ τ, t + 1 ≤ τ → τ ≤ T → ¬ FitLooseCallShallow r α c b b' X l l' k τ)
    (hE : r.EpochsBetween (lostEpochs J N) (t + 1) T) : False := by
  have D := O.duo
  have ne : ∀ {β p}, Leads (plc r α c t) β p → p ≠ k := fun hp h => hk _ hp.1 (by rw [← h]; exact hp.2)
  have facts : ∀ β p, β ≠ 0 → Leads (plc r α c t) β p → (offs β (plc r α c t p).1 ≤ 0 ∧ (offs β (tgt r α c t p).1 ≤ 0 ∨ (tgt r α c t p).2 = (plc r α c t p).2)) ∧
      (Held r α c β p t ∨ ∀ f, Foll w.1.n (plc r α c t f).1 → (plc r α c t f).2 = rowOf w.1.col X f ∧ fitLooseCallGhost r α c W t f = plc r α c t f) := fun β p b0 hp => by
    by_cases wp : W p
    · obtain ⟨h1, h2, h3⟩ := top β p hp wp
      exact ⟨⟨by rw [h1, offs_base b0], .inr (by rw [h1, h3])⟩, .inl ⟨by rw [h1, offs_base b0], h2.le⟩⟩
    · have h := fitLooseCall_lead tm D.even F hp
      rw [fitLooseCall_out wp] at h
      rcases h with ⟨h1, h2⟩ | ⟨⟨⟨h1, h2⟩, -⟩, h3⟩
      · exact ⟨⟨by rw [h1, offs_base b0], .inl (by rw [h2, offs_base b0])⟩, .inl ⟨by rw [h1, offs_base b0], by rw [h2, offs_base b0]⟩⟩
      · exact ⟨⟨h1, .inl h2⟩, .inr h3⟩
  obtain ⟨⟨a1, -⟩, a2⟩ := facts b l D.b0 (D.lead t)
  obtain ⟨⟨b1, b2⟩, -⟩ := facts b' l' D.b0' (D.lead' t)
  obtain ⟨B, ⟨B3, B4⟩, all⟩ := fitLooseCall_rest tm D.even F (fun β p hp => D.third hp) K
  have el := hj l (ne (D.lead t))
  have el' := hj l' (ne (D.lead' t))
  refine FitLooseCallSunk.ends (l := l) (l' := l') (F := B) (t := t + 1) ⟨D.inner _ hk, low, fun j hB => ?_, by omega, ?_⟩ O n8 hH hN hJ
    ⟨by rw [el'.1, el'.2]; exact high, by rw [el'.1]; exact b1, by rw [el'.1, el'.2]; exact b2⟩ (by rw [el.1]; exact a1) no hE
  · obtain ⟨h1, h2, h3, h4⟩ := all j hB
    have jk : j ≠ k := fun h => h1 (h ▸ kK)
    have wj : ¬ W j := fun h => by
      rcases onlyW j h with h | h | h
      · exact h1 h
      · subst h; exact tm.not_foll (D.lead t) h2
      · subst h; exact tm.not_foll (D.lead' t) h2
    rw [fitLooseCall_out wj] at h4
    rw [(hj j jk).1, (hj j jk).2]
    exact ⟨inner_of tm h2, h3, h4⟩
  · rcases a2 with h | h
    · exact .inr (by unfold Held; rw [el.1, el.2]; exact h)
    · have := B4 h
      exact .inl (by omega)

/-- **What follows the right call with at most `n - 7` old targets**, `l` at rest or aiming outwards: the start is over in time, unless the state `FitLooseCallHome` comes for a follower `k` with an old target. -/
theorem fitLooseCall_call (S : FitLooseRestSet r α c b b' X A l l' i v) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hue : ∃ f f', Inner w.1.n (plc r α c v f).1 ∧ Inner w.1.n (plc r α c v f').1 ∧ w.1.col f ≠ w.1.col f')
    (at_ : plc r α c v l' = tgt r α c v l') (hi : tgt r α c v i = plc r α c v i) (few : FitLooseCallFew r α c b l i K v)
    (no : ∀ k ∈ K, ∀ τ, v ≤ τ → τ ≤ T → ¬ FitLooseCallHome r α c b b' X l l' k τ) (hE : r.EpochsBetween (lostEpochs J N + 1) v T) : False := by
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
        have kl := nl kK
        have kl' := nl' kK
        obtain rfl : k = j := by_contra fun h => mk (hj k h).1
        have low : (plc r α c (τ + 1) k).2 < rowOf w.1.col X k ∧ (tgt r α c (τ + 1) k).2 < rowOf w.1.col X k :=
          ⟨lt_of_le_of_ne (le_next D k2.le k3.le) fun h => mk (Prod.ext (D.column (τ + 1) hk) (h.trans k2.symm)), by rw [k5]; exact k3⟩
        have hE' : r.EpochsBetween (lostEpochs J N) (τ + 1) T := epochs_earlier (by omega) hE
        have none : ∀ σ, τ + 1 ≤ σ → σ ≤ T → ¬ FitLooseCallShallow r α c b b' X l l' k σ := fun σ h1 h2 h => no k kK σ (by omega) h2 (.inl h)
        have el := hj l kl.symm
        have el' := hj l' kl'.symm
        rcases ph with Q | F
        · have U := Q.up D
          obtain ⟨B, B5, all⟩ := fitLooseCall_count tm (fun β p hp => (D.third hp).imp And.right And.right) (insert i K)
          have h1 := Finset.card_insert_le i K
          refine FitLooseCallSunk.ends (l := l) (l' := l') (F := B) (t := τ + 1) ⟨D.inner _ hk, low, fun f hf => ?_, by omega, .inl (by omega)⟩ O n8 hH hN hJ
            ⟨by rw [el'.1, el'.2]; exact U.high, by rw [el'.1]; exact U.inn, by rw [el'.1, el'.2]; exact U.way⟩ (by rw [el.1]; exact Q.inn D) none hE'
          obtain ⟨h2, h3⟩ := all f hf
          simp only [Finset.mem_insert, not_or] at h2
          have fi : i ≠ f := Ne.symm h2.1
          have fk : f ≠ k := fun h => h2.2 (h ▸ kK)
          have h3 := inner_of tm h3
          obtain ⟨-, h4⟩ := Q.rest f (by rw [hEd]; exact ⟨⟨fi, h2.2⟩, D.inner v h3⟩)
          rw [(hj f fk).1, (hj f fk).2]
          exact ⟨h3, (Q.rows f fi h3).1, h4⟩
        · have topl : W l → plc r α c τ l = (b, X) ∧ 0 < offs b (tgt r α c τ l).1 ∧ (tgt r α c τ l).2 = X := fun h => by
            obtain ⟨h1, h2⟩ := l1 h
            exact ⟨h1, by rw [h2]; exact wl h, by rw [h2]; exact (top h).2⟩
          have tops : ∀ β p, Leads (plc r α c τ) β p → W p → plc r α c τ p = (β, X) ∧ 0 < offs β (tgt r α c τ p).1 ∧ (tgt r α c τ p).2 = X := fun β p hp wp => by
            rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact topl wp
            · exact absurd wp wl'
          by_cases h' : X - 1 / 3 ≤ (plc r α c τ l').2 ∧ X - 1 / 3 ≤ (tgt r α c τ l').2
          · exact fitLooseCall_moved O n8 hH hN hJ tm F (fun j h => (onlyW j h).imp id .inl) kK card tops hk low hj h' none hE'
          by_cases h : X - 1 / 3 ≤ (plc r α c τ l).2 ∧ X - 1 / 3 ≤ (tgt r α c τ l).2
          · exact fitLooseCall_moved O.symm n8 hH.symm hN hJ tm F (fun j h => (onlyW j h).imp id .inr) kK card tops hk low hj h (fun σ h1 h2 h3 => none σ h1 h2 h3.symm) hE'
          have nwl : ¬ W l := fun h0 => by
            obtain ⟨h1, -, h2⟩ := topl h0
            exact h ⟨by rw [h1]; simp only; linarith, by rw [h2]; linarith⟩
          have base : (plc r α c τ l).1 = b ∧ (plc r α c τ l').1 = b' := by
            have h1 := fitLooseCall_lead tm D.even F (D.lead τ)
            have h2 := fitLooseCall_lead tm D.even F (D.lead' τ)
            rw [fitLooseCall_out nwl] at h1
            rw [fitLooseCall_out wl'] at h2
            exact ⟨(h1.resolve_right fun h1 => h h1.1.2).1, (h2.resolve_right fun h2 => h' h2.1.2).1⟩
          have dn : ∀ {p}, ¬ (X - 1 / 3 ≤ (plc r α c τ p).2 ∧ X - 1 / 3 ≤ (tgt r α c τ p).2) → (plc r α c τ p).2 < X - 1 / 3 ∨ (tgt r α c τ p).2 < X - 1 / 3 := fun h => by
            by_contra h1
            push Not at h1
            exact h h1
          exact no k kK τ hτ (by omega) (.inr ⟨base, ⟨k2, k3⟩, fun j hj => (F.foll j hj.foll).2.1, dn h, dn h'⟩)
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
open SevenLastHomeInFitLooseLate (FitLooseLateState FitLooseLateLeft FitLooseLateNoose InFitLooseLate HomeFitLooseLate over_or_homeFitLooseLate)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {s t v T T₁ N J : ℕ} {H X : ℝ} {A : Prop}

/-- **What is left of the late state** at `v`: `FitLooseLateState`, and at the call, if at most `n - 7` followers beside `i` have old targets and `l` is at rest or aims outwards, the state `FitLooseCallHome` comes up to `T` for one of these followers. -/
def FitLooseCallState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (A : Prop) (l l' i : Fin w.1.n) (T v : ℕ) : Prop :=
  FitLooseLateState r α c b b' X A l l' i T v ∧ (plc r α c v l' = tgt r α c v l' → ∀ K, FitLooseCallFew r α c b l i K v → ∃ k ∈ K, ∃ τ, v ≤ τ ∧ τ ≤ T ∧ FitLooseCallHome r α c b b' X l l' k τ)

/-- **`FitLooseLateState` is `FitLooseCallState`** in a run that stays open for `lostEpochs J N + 1` epochs more. -/
theorem fitLooseCall_state (h : FitLooseLateState r α c b b' X A l l' i T₁ v) (vT : v ≤ T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hue : ∃ f f', Inner w.1.n (plc r α c v f).1 ∧ Inner w.1.n (plc r α c v f').1 ∧ w.1.col f ≠ w.1.col f') (hE : r.EpochsBetween (lostEpochs J N + 1) T₁ T) :
    FitLooseCallState r α c b b' X A l l' i T v := by
  have tT := epochs_le hE
  refine ⟨⟨h.1, fun at_ => (h.2 at_).imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2.trans tT, h3⟩⟩, fun at_ K few => ?_⟩
  by_contra no
  have hi : tgt r α c v i = plc r α c v i := by
    rcases h.1.2 with ⟨⟨-, h1⟩, -⟩ | ⟨-, h1, -⟩
    exacts [h1, absurd at_ h1]
  exact fitLooseCall_call h.1.1 O n8 hH hN hJ hue at_ hi few (fun k kK τ h1 h2 h3 => no ⟨k, kK, τ, h1, h2, h3⟩) (epochs_earlier vT hE)

/-- `FitLooseLateLeft` with `FitLooseCallState` in place of `FitLooseLateState`. -/
def FitLooseCallLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop :=
  FitLooseRestLeft r α c b b' l l' i X t ∧ (FitLooseRestHigh r α c b l X t ∨ ∃ v, t ≤ v ∧ v ≤ T ∧ FitLooseCallState r α c b b' X (tgt r α c t l = plc r α c t l) l l' i T v)

theorem FitLooseCallLeft.late (h : FitLooseCallLeft r α c b b' l l' i X T t) : FitLooseLateLeft r α c b b' l l' i X T t :=
  ⟨h.1, h.2.imp id fun ⟨v, h1, h2, h3⟩ => ⟨v, h1, h2, h3.1⟩⟩

/-- `FitLooseLateNoose` with `FitLooseCallLeft` in place of `FitLooseLateLeft` in case (1); case (2) is untouched. -/
def FitLooseCallNoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop :=
  FitLooseHues r α c t ∧
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f = 0) ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ (plc r α c t l').2 = X ∧
    ((i = j ∧ SevenLastHomeInLure.Ready r α c b' b l' l i X t ∧ CanFit r α c b l X t ∧ FitLooseCallLeft r α c b b' l l' i X T t) ∨
      (i ∈ halfOf (plc r α c t) b ∧ SevenLastHomeInLure.Ready r α c b b' l l' i X t ∧ offs b (tgt r α c t l).1 < 0 ∧ (plc r α c t l).2 = (plc r α c t l').2 ∧
        (Shallow r α c b' j (plc r α c t l').2 t ∨
          ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g (plc r α c t l').2 v)))

/-- It is a part of `FitLooseLateNoose`. -/
theorem FitLooseCallNoose.late (h : FitLooseCallNoose r α c b b' l l' X T t) : FitLooseLateNoose r α c b b' l l' X T t := by
  obtain ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  exact ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.late⟩) id⟩

/-- **`FitLooseLateNoose` is `FitLooseCallNoose`** in a run that stays open for `lostEpochs J N + 1` epochs more. -/
theorem fitLooseCall_noose (h : FitLooseLateNoose r α c b b' l l' X T₁ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (lostEpochs J N + 1) T₁ T) : FitLooseCallNoose r α c b b' l l' X T t := by
  have D := O.duo
  obtain ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  refine ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun ⟨ij, Q, C, F, h⟩ => ⟨ij, Q, C, F, h.imp id fun ⟨v, v1, v2, S⟩ => ⟨v, v1, v2.trans (epochs_le hE), ?_⟩⟩) id⟩
  refine fitLooseCall_state S v2 O n8 hH hN hJ ?_ hE
  obtain ⟨f, f', hf, hf', hc⟩ := F.1.1
  exact ⟨f, f', D.inner _ hf, D.inner _ hf', hc⟩

/-- `InFitLooseLate` with `FitLooseCallNoose` in place of `FitLooseLateNoose`. -/
structure InFitLooseCall (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop where
  old : InFitLooseRest r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Crest r α c b' l' X t ∧ FitLooseCallNoose r α c b b' l l' X T t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- It is a part of `InFitLooseLate`. -/
theorem InFitLooseCall.late (h : InFitLooseCall r α c b b' l l' X T t) : InFitLooseLate r α c b b' l l' X T t :=
  ⟨h.old, h.why.imp (fun h => ⟨h.1, h.2.1, h.2.2.late⟩) id⟩

/-- **`InFitLooseLate` is `InFitLooseCall`** in a run that stays open for `lostEpochs J N + 1` epochs more. -/
theorem fitLooseCall_inFit (h : InFitLooseLate r α c b b' l l' X T₁ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (lostEpochs J N + 1) T₁ T) : InFitLooseCall r α c b b' l l' X T t :=
  ⟨h.old, h.why.imp (fun h => ⟨h.1, h.2.1, fitLooseCall_noose h.2.2 O n8 hH hN hJ hE⟩) id⟩

/-- `HomeFitLooseLate` with its second part cut down to `InFitLooseCall`; `OutRest` is untouched. -/
def HomeFitLooseCall (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (T t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InFitLooseCall r α c b b' l l' X T t)

/-- It is a part of `HomeFitLooseLate`. -/
theorem HomeFitLooseCall.late (h : HomeFitLooseCall r α c b b' l l' T t) : HomeFitLooseLate r α c b b' l l' T t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.late⟩

/-- **Case B with both leaders on their base columns, at least eight robots: over in time, or `HomeFitLooseCall` for one order of the two leaders.** -/
theorem over_or_homeFitLooseCall (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1) + (lostEpochs J N + 1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeFitLooseCall r α c b b' l l' T t ∨ HomeFitLooseCall r α c b' b l' l T t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  rcases over_or_homeFitLooseLate D n8 hF hH hN hJ K st first St home home' off E₁ with ⟨v, h1, h2⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, h1.trans (epochs_le E₂), h2⟩
  · exact .inr (.inl ⟨X, R, h.imp id fun h => fitLooseCall_inFit h O n8 hH hN hJ E₂⟩)
  · exact .inr (.inr ⟨X, R, h.imp id fun h => fitLooseCall_inFit h O.symm n8 hH.symm hN hJ E₂⟩)

end time

end SevenLastHomeInFitLooseCall

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
