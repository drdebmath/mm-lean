module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInPerch
public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightRest

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Perch` is over in time, but for three states

Hub task 7867, after 7856 (`SevenLastHomeInPerch.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: `Perch` at a first last step leads in time to the end of the start, unless one of three states written out below (`PerchLeft`) occurs.  That these three do not occur, or that
the start ends from them, is NOT proved.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`): both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside.  `j` is the farthest follower of the half of `l'` and is at most `1/4` above its row for `X`.  The others of this half, the *companions* of `j`, are on their rows or just
below.  The half of `l` is on its rows.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

**`over_or_perchLeft`**: from `Perch` at the first last step `t` after a rest the start is over in time, or `PerchLeft` holds, which is one of

1. **`Shallow`**, a condition on the state at `t`: a companion of `j` has a target at most `7/12` under its row for `X`;
2. **`l` looks at `t` and has not the colour of `j`**, a condition on `t` too (by `Perch.hue`, `l` has the colour of `j` or looks);
3. **`Fallen`**, a condition on one state at a time `v` after `t` and before the end of an epoch that starts at `t`: no leader is or aims strictly inside, neither is up (`Up`: at `X - 1/3` or higher with its target, not outside, and with its target not outside or level), and a companion is not yet more than `7/12` under its row.

**`over_or_homePerchThree`** puts this into the residual of case B: `InPerchThree` replaces `InPerchMany`.  So `Perch` is **not** removed from the residual; it stays there with `PerchLeft` as one more condition.

## Why

* **Two sunk companions make every view blind** (`shut_of`).  If a leader is at `X - 1/3` or higher, a service or final phase that some robot reads has a level `Ξ ≥ X - 1/3` (`lead_le`), and each follower is at most `1/4` under its row for `Ξ` (`foll_ge`).  A companion more than `7/12` under its row for `X` does not fit, and with
  two of them one is not the robot that looks.  Then no follower moves again, and `SevenLastManyEightRest.blind_ends` ends the start.
* **The companions sink within one epoch**: each one's next look finds it at its old target.  Until then its new targets stay low (`foll_look`).  With both leaders on their base columns the level that a follower reads is the level of a good view (`same_level`: else each of five followers is the closest one of its colour to one of two bases, in two
  ways, and there are only four places).  This level is between `X - 1/3` and `X + 1/4`; so a sunk companion reads a later colour than its own and goes lower.  The only exception is a call of `l` across, and `j`, which has the colour of `l` and is nearer to `l`, forbids it.
* **The leader that is up** (`Up.next`).  In a good view it does not sink and does not go outside, or it is on its base column and stays on it (`lead_look`).  In a view that is not good it goes level outwards.  If it gets outside it is in the state `SevenLastManyEightRest.Off`, from which every view is blind.
  If it is called down on its base column, the other leader may still be up; if not, this is `Fallen`.
* **At `t`** `l'` is up: a leader on its base column at `X` with its target strictly inside aims at `X - 1/3` or higher (`aim_high`, from the history since the rest).

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), and `ht` is `t ≤ T`.  *Bounds'* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`);
*Bounds* are also `hJ` (a lower bound for `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Exit* is `hE` with
`SevenLooseReturn.outEpochs N` epochs from `t` to `T`, *Blind time* is `hE'` with `1 + restEpochs J N` epochs.  *Team* is `tm : Team` with `ho` (`n` even).  *Seen* is `S : Sight3` (no follower above `X - 1`, one at `X - 3/2` or lower, two of different colours, some leader at `X - 1/3` or higher and not outside).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchThree`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs` | PROVED: over in time, or `HomePerchThree` for one of the two leaders |
| **`over_or_perchLeft`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, Exit, Blind time, Home, Inside, `h : Perch` | PROVED: over in time, or `PerchLeft` |
| `over_or_three` | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, Exit, Blind time, Home, `h : HomePerchMany` | PROVED: over in time, or `HomePerchThree` |
| `HomePerchThree.many` | `h : HomePerchThree` | PROVED: `HomePerchMany` holds |
| **`State.falls`** | Open, `8 ≤ n`, Bounds, `S : State` and `U : OneUp` at `t`, `E` (an epoch from `t` to `u`), `hE` (`restEpochs J N` epochs from `u` to `T`) | PROVED: `Fallen` between `t` and `u` |
| `state_of_perch` | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, Inside, `h : Perch`, `deep` (not `Shallow`), `hue` (`l` has the colour of `j`) | PROVED: `State` and `OneUp` at `t`, for two companions |
| `aim_high` | Open, `8 ≤ n`, Bounds', Rooted, Exit, `home'`, Inside | PROVED: the target of `l'` is at most `1/3` lower than `l'` |
| `State.next` | Open, `8 ≤ n`, `ht`, `S : State`, `U : OneUp` | PROVED, one event: the state again with a leader up or a companion not sunk, or a leader is outside (`Off`) |
| `State.foll` | Open, `8 ≤ n`, `ht`, `S : State`, `U` (some leader is up) | PROVED, one event of the followers |
| `State.blind` | Duo, `S : State`, `U` (some leader is up), `L : Sunk2` | PROVED, one state: every view is blind |
| `State.sight` | `S : State`, `U` (some leader is up) | PROVED, one state: Seen |
| `Up.next`, `Held.next` | Open, `ht`, Seen, `U` (`l'` is `Up`; `l'` is `Held`) | PROVED, one event of a leader |
| `Sight3.rim` | Duo, Seen, `h` (the same statement at `t`) | PROVED, one event: from `2/5` or farther out a leader does not aim nearer |
| `Sight3.look` | Open, `ht`, Seen, `hl` (`l'` looks), `hS` (its view is good) | PROVED, one look |
| `Sight3.no_home` | Seen | PROVED, one state: no home line |
| `Trio.at` | Duo, `R : Trio` at `t` | PROVED: `Trio` at each time |
| `OneUp.ex`; `row_deep` | Duo, `U : OneUp`; none | PROVED |
| **`shut_of`** | Team, `hq` (a leader), `hi` (at `X - 1/3` or higher), `fg`, `hf`, `hg` (two followers), `lf`, `lg` (more than `7/12` under their rows) | PROVED, one state: no level fits any view |
| **`foll_look`** | Team, `8 ≤ n`, `hW`, `hH` (no waiting line, no home line), `home` (both leaders on their base columns), `hi`, `hT` (a look of a follower `i`), `hq`, `high` (a leader at `X - 1/3` or higher), `ceil` (all followers at `X - 1` or lower), `hg`, `gi`, `lg` (another follower not above its row) | PROVED, one look: the new target is at most `X - 1`; a follower more than `7/12` under its row keeps this, or it calls across |
| **`same_level`** | Team, `8 ≤ n`, `home`, `V : Views` at the level `Y`, `hc`, `cf` (the view shows the followers but `i` with their colours, and only colours of the team), `h` (it is a service or a final phase under `Ξ`), `below` (no follower is as high as `Ξ`) | PROVED, one view: the two levels are one |
| **`lead_look`** | Team, `hp`, `hT` (a look of a leader), `hH`, `hW` (no home line, no waiting line), `hS` (its view is good), `hq`, `above` (some leader is higher than all followers), `hf`, `hg`, `fg` (two followers of different colours) | PROVED, one look |
| `lead_le` | Team, `hq` (a leader), `hc` (colours of the team), `h` (a service or a final phase under `Ξ`) | PROVED, one view: the leader is not above `Ξ` |
| `foll_ge` | `hf` (a follower), `h` (a service or a final phase under `Ξ`) | PROVED, one view: at most `1/4` under its row |
| `nearer` | `ho` (`n` even), `h1`, `h2`, `ne` (the two bases), `hu`, `hu'` (two columns), `h` | PROVED: numbers |
| `Up`, `Held`, `Sight3`, `Trio`, `Aims`, `State`, `Sunk2`, `OneUp`, `Fallen`, `Shallow`, `PerchLeft`, `InPerchThree`, `HomePerchThree` | | DEFINED |

## Simulation, evidence and no proof

A script of this task (floating point, tolerance `1e-9`, about 9 minutes of computing time) looked for `Perch` at first last steps, `n = 8`: none with two colours, 132 states with three, 5137 with four; so `Perch` does seem to occur with three colours.  From these states 373883 random continuations were run, all moves in full.  In each of
them a leader was outside after at most 3 epochs.  In all of these states the companions had targets more than `7/12` under their rows, so `Shallow` was not seen; in 6 continuations both leaders were called down first, so states like `Fallen` seem to occur.  All states come from one script, with `l` of the colour of `j`
and `j` as the robot of the last step, so the second state above was not looked for; and moves that stop early were not tried in the continuations.

## Not covered here

* **`Fallen`**: that the start is over in time from it is not proved.  The difficulty is that the level that is read can sink once both leaders are lower.
* **`Shallow`**: not shown to be impossible, and not shown to end.
* **`l` looks at `t` and has another colour than `j`**: the same.
* No run that reaches `Perch`, or one of these three states, is given in Lean, and no run that is never over.
* **A foreign colour is read** (`Foreign`): not treated, kept as it is in `InPerchMany`.
* **The target of `l'` outside** (`OutRest`): not treated, kept in `HomePerchThree` as it is.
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

namespace SevenLastHomeInPerchThree

/-! ## 1. One view -/

section view

open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd)
open SevenLastFalls (Views)
open SevenLastBadInside (Shown)
open SevenSeenService (halfOf mem_half)
open SevenLastManyEightRest (Shut foll_le)
open SevenRowGroups (offs_base)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {f g i j p q : Fin n} {a : Fin m} {b β v X Y Ξ ρ : ℝ} {z : ℝ × ℝ}

/-- In a service or a final phase under `Ξ` no leader is above `Ξ`. -/
theorem lead_le (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (hc : ∀ j, c j ∈ palette col)
    (h : InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) : (x q).2 - v ≤ Ξ := by
  have hw : Wide (((x q).1, (x q).2 - v), c q).1.1 β := hq.2
  have ray : Reach n (palette col) (Shown x c v) β Ξ ((x q).1, (x q).2 - v) → (x q).2 - v ≤ Ξ := by
    rintro (h | ⟨q', hq', hf, hw', ⟨s, s0, s1, -, h2⟩, -⟩)
    · exact (congrArg Prod.snd h).le
    · obtain ⟨j, rfl⟩ := Shown.ex hq'
      have h3 : (sigOf n (palette col) β Ξ (((x j).1, (x j).2 - v), c j)).2 < Ξ :=
        (SevenRowGroups.sig_point tm.n5 ho hq.1 (tm.onCol hf) hw' hf (rk_pos (hc j)) (rk_le _ _)).2.1
      have h2 : (x q).2 - v - Ξ = s * ((sigOf n (palette col) β Ξ (((x j).1, (x j).2 - v), c j)).2 - Ξ) := h2
      nlinarith
  have k0 : (0 : ℝ) ≤ rk (palette col) (c q) := Nat.cast_nonneg _
  rcases h with h | h
  · exact ray (h.2.2 β hq.1 _ (Shown.mem q) hw)
  rcases h.2 β hq.1 _ (Shown.mem q) hw with ⟨-, -, h1⟩ | h1 | ⟨-, -, h1, -⟩ | ⟨-, h1 | ⟨-, -, -, h1⟩⟩
  · have h1 : (x q).2 - v = Ξ - ((rk (palette col) (c q) : ℝ) + 1 / 2) := h1
    linarith
  · exact (congrArg Prod.snd h1).le
  · exact h1
  · exact ray h1
  · exact h1

/-- In a service or a final phase no follower is more than `1/4` under its row. -/
theorem foll_ge (hf : Foll n (x f).1) (h : InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) :
    Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2) - 1 / 4 ≤ (x f).2 - v := by
  have k0 : (0 : ℝ) ≤ rk (palette col) (c f) := Nat.cast_nonneg _
  rcases h with h | h
  · rcases h.2.1 _ (Shown.mem f) hf with (h2 | h2) | ⟨-, -, -, ⟨h2, -⟩, -⟩
    · have h2 : (x f).2 - v = Ξ := h2
      linarith
    · have h2 : (x f).2 - v = Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2) := h2
      linarith
    · have h2 : Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2) < (x f).2 - v := h2
      linarith
  · have h2 : |(x f).2 - v - (Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (h.1 _ (Shown.mem f) hf).1
    linarith [(abs_le.1 h2).1]

/-- **A leader at `X - 1/3` or higher, and two followers more than `7/12` under their rows for `X`: no level fits.** -/
theorem shut_of (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (hi : X - 1 / 3 ≤ (x q).2) (fg : f ≠ g) (hf : Foll n (x f).1) (hg : Foll n (x g).1)
    (lf : (x f).2 < rowOf col X f - 7 / 12) (lg : (x g).2 < rowOf col X g - 7 / 12) : Shut x col := by
  intro i c v Ξ hc cf hS
  have h1 := lead_le tm ho hq hc hS
  have key : ∀ k, k ≠ i → Foll n (x k).1 → ¬ (x k).2 < rowOf col X k - 7 / 12 := fun k ki hk hl => by
    have h2 := foll_ge hk hS
    rw [cf k ki hk] at h2
    unfold rowOf row at hl
    linarith
  by_cases h : f = i
  · exact key g (fun h' => fg (h.trans h'.symm)) hg lg
  · exact key f h hf lf

/-- **One look of a leader in a good view**, all followers lower than some leader and two of them of different colours: on its base column it stays on it; else it does not sink and does not go outside. -/
theorem lead_look (tm : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (hT : Turn col x p ρ z) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x p)
    (hq : Leads x b q) (above : ∀ f, Foll n (x f).1 → (x f).2 < (x q).2) (hf : Foll n (x f).1) (hg : Foll n (x g).1) (fg : col f ≠ col g) :
    ((x p).1 = β ∧ z.1 = β) ∨ ((x p).1 ≠ β ∧ (x p).2 ≤ z.2 ∧ offs β z.1 ≤ 0) := by
  have hn := tm.n5
  have hb := SevenRowGroups.ne_zero hn ho hp.1
  have ne : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf h => tm.not_foll hp (h ▸ hf)
  obtain ⟨d, hd, hN, Ξ, hI⟩ := id hS
  have hin : ∀ b l, Leads x b l → offs b (x l).1 ≤ 0 := fun b l hl => not_lt.1 fun h => SevenMixed.out_not_snd hl h (SevenRowGroups.ne_zero hn ho hl.1) p hS
  have hin' : ∀ b l, Leads x b l → ¬ Outside b (x l).1 := fun b l hl => (hN b hl.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) hl.2).2
  have still : z = x p → ((x p).1 = β ∧ z.1 = β) ∨ ((x p).1 ≠ β ∧ (x p).2 ≤ z.2 ∧ offs β z.1 ≤ 0) := fun h => by
    rw [h]
    by_cases h1 : (x p).1 = β
    · exact .inl ⟨h1, h1⟩
    · exact .inr ⟨h1, le_rfl, hin β p hp⟩
  have eS : SevenSeenInside.seenBy col x p d = Shown x (fun j => if j = p then d else col j) 0 := by
    unfold Shown
    refine Finset.image_congr fun j _ => ?_
    simp only [sub_zero]
  have hc : ∀ j, (if j = p then d else col j) ∈ palette col := fun j => by split_ifs; exacts [hd, mem_palette col j]
  have hI' : InService n (palette col) (SevenSeenInside.seenBy col x p d) Ξ ∨ InFinal n (palette col) (SevenSeenInside.seenBy col x p d) Ξ := hI
  have top : ∀ {b q}, Leads x b q → (x q).2 ≤ Ξ := fun hq => by
    have := hI'
    rw [eS] at this
    linarith [lead_le tm ho hq hc this]
  -- a ray under `Ξ`, not outwards
  have ray : ∀ (f : Fin n) (s s' : ℝ), Foll n (x f).1 → Own β (x f).1 → 0 ≤ s' → s' ≤ s → x p = onWay β Ξ (signalFor col x β Ξ f) s → z = onWay β Ξ (signalFor col x β Ξ f) s' →
      ((x p).1 = β ∧ z.1 = β) ∨ ((x p).1 ≠ β ∧ (x p).2 ≤ z.2 ∧ offs β z.1 ≤ 0) := fun f s s' hf hw s0 ss e1 e2 => by
    obtain ⟨g1, g2, -, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) hn ho hp.1 (tm.onCol hf) hw hf (rk_pos (mem_palette col f)) (rk_le (palette col) (col f))
    have g1 : offs β (signalFor col x β Ξ f).1 < 0 := g1
    have g2 : (signalFor col x β Ξ f).2 < Ξ := g2
    have o : ∀ u, offs β (onWay β Ξ (signalFor col x β Ξ f) u).1 = u * offs β (signalFor col x β Ξ f).1 := fun u => by
      show offs β (β + u * (_ - β)) = _
      rw [SevenReturns.offs_mix hb, offs_base hb]; ring
    rcases (s0.trans ss).eq_or_lt with h0 | h0
    · have h1 : s' = 0 := le_antisymm (ss.trans h0.ge) s0
      left
      rw [e1, e2, ← h0, h1]
      constructor <;> show β + 0 * _ = β <;> ring
    · refine .inr ⟨fun h => ?_, ?_, ?_⟩
      · have := o s
        rw [← e1, h, offs_base hb] at this
        exact absurd this.symm (mul_neg_of_pos_of_neg h0 g1).ne
      · rw [e1, e2]
        show Ξ + s * (_ - Ξ) ≤ Ξ + s' * (_ - Ξ)
        nlinarith
      · rw [e2, o]; exact mul_nonpos_of_nonneg_of_nonpos s0 g1.le
  rcases hI' with hI | hF
  · obtain ⟨h1, h2⟩ := SevenSeenService.serve_of tm hp hI
    have h3 := SevenLastHeld.order_look tm (⟨.inl ⟨h1, h2⟩, SevenSeenService.serve_notLow tm h1⟩ : Service.InOrder col x x Ξ) hT rfl
    rcases h3.1 with ⟨S', -⟩ | F
    · obtain ⟨f, hf, hw, s, s', s0, s1, s0', s1', e1, e2, h4, -⟩ := S'.lead β p hp
      rw [Function.update_self] at e2
      rcases le_or_gt s' s with ss | ss
      · exact ray f s s' hf hw s0' ss e1 e2
      have low := (above f hf).trans_le (top hq)
      rcases (S'.foll f hf).2 with ⟨-, h5 | h5⟩ | ⟨-, -, -, b₁, l₁, hl, hw', -, h5⟩
      · exact absurd h5 low.ne
      · exact absurd h5 (h4 ss)
      · obtain rfl := own_unique hp.1 hl.1 (tm.onCol hf) hw hw'
        obtain rfl := tm.lead_one hp hl
        rw [Function.update_self] at h5
        exact still h5
    · rcases F.lead β p hp with ⟨-, -, h4⟩ | ⟨-, h4⟩ | ⟨h4, h5, -⟩ | ⟨-, ⟨f, hf, hw, s, s', s0, ss, -, e1, e2⟩ | ⟨-, h4, h5, -⟩⟩
      · rw [Function.update_self] at h4; exact still h4
      · rw [Function.update_self] at h4; exact still h4
      · rw [Function.update_self] at h5; exact .inl ⟨h4, h5⟩
      · rw [Function.update_self] at e2; exact ray f s s' hf hw s0 ss e1 e2
      · rw [Function.update_self] at h5; exact .inl ⟨h4, h5⟩
  · have hex : ∃ k, Foll n (x k).1 ∧ gap col x Ξ k = 0 := by
      by_contra no
      push Not at no
      exact fg (((hF.1 _ (SevenSeenInside.mem_seenBy (ne hg)) hg).2 (no g hg)).1 _ (SevenSeenInside.mem_seenBy (ne hf)) hf (no f hf))
    obtain ⟨zt, γ, g0, g1, ez, -, h⟩ := SevenSeenOver.lead_go tm ho hp hT hH hW hin' hd hF hex
    have z1 : zt.1 = β → (x p).1 = β → z.1 = β := fun h h' => by
      rw [ez, SevenOver.part_fst, h, h']; ring
    by_cases h1 : (x p).1 = β
    · refine .inl ⟨h1, z1 ?_ h1⟩
      rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [h]
      · exact h
    · rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · refine .inr ⟨h1, ?_, ?_⟩
        · rw [ez, SevenOver.part_snd, h]
          have := mul_nonneg g0 (sub_nonneg.2 (top hp))
          show (x p).2 ≤ (x p).2 + γ * (Ξ - (x p).2)
          linarith
        · rw [ez, SevenOver.part_fst, h]
          show offs β (_ + γ * (β - _)) ≤ 0
          rw [SevenReturns.offs_mix hb, offs_base hb]
          nlinarith [hin β p hp]
      · exact absurd h h1

/-- **Two readings of a follower are one**: both leaders on their base columns, `n ≥ 8`; the level `Y` that `i` reads is the level `Ξ` of the view that it has found good, if no follower is as high as `Ξ`. -/
theorem same_level (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (home : ∀ b l, Leads x b l → (x l).1 = b) (V : Views col x i a Y) (hc : ∀ j, c j ∈ palette col)
    (cf : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f) (h : InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ)
    (below : ∀ f, Foll n (x f).1 → (x f).2 - v < Ξ) : Y = Ξ + v := by
  by_contra hne
  have o : ∀ f, f ≠ i → Foll n (x f).1 → off (palette col) Ξ (((x f).1, (x f).2 - v), c f) = gap col x (Ξ + v) f := fun f fi hf => by
    unfold off gap rowOf row
    rw [cf f fi hf]
    show (x f).2 - v - _ = _
    ring
  -- each other follower off its row under `Ξ` is the closest one of one colour
  have offΞ : ∀ f, f ≠ i → Foll n (x f).1 → gap col x (Ξ + v) f ≠ 0 → (∃ β, Base n β ∧ ∀ k, k ≠ i → Foll n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β|) ∧
      ∀ k, k ≠ i → Foll n (x k).1 → gap col x (Ξ + v) k ≠ 0 → col k = col f := fun f fi hf h0 => by
    rcases h with h | h
    · exfalso
      rcases h.2.1 _ (Shown.mem f) hf with (h2 | h2) | ⟨b, hb, hw, -, l, hl, hlw, hlp⟩
      · exact absurd h2 (below f hf).ne
      · rw [← o f fi hf] at h0
        have h2 : (x f).2 - v = row Ξ (rk (palette col) (c f)) := h2
        exact h0 (sub_eq_zero.2 h2)
      · obtain ⟨j, rfl⟩ := Shown.ex hl
        have h4 := (SevenRowGroups.sig_point tm.n5 ho hb (tm.onCol hf) hw hf (rk_pos (hc f)) (rk_le _ _) (Ξ := Ξ)).1
        have h5 := congrArg Prod.fst hlp
        have h5 : (x j).1 = (sigOf n (palette col) b Ξ (((x f).1, (x f).2 - v), c f)).1 := h5
        have h4 : offs b (sigOf n (palette col) b Ξ (((x f).1, (x f).2 - v), c f)).1 < 0 := h4
        rw [← h5, home b j ⟨hb, hlw⟩, SevenOver.offs_self] at h4
        exact lt_irrefl _ h4
    · rw [← o f fi hf] at h0
      obtain ⟨h1, ⟨β, l, -, -, -, hb, cl, -⟩, -⟩ := (h.1 _ (Shown.mem f) hf).2 h0
      refine ⟨⟨β, hb, fun k ki hk hkc => cl _ (Shown.mem k) hk ?_⟩, fun k ki hk hk0 => ?_⟩
      · show c k = c f
        rw [cf k ki hk, cf f fi hf]; exact hkc
      · rw [← o k ki hk] at hk0
        have := h1 _ (Shown.mem k) hk hk0
        have this : c k = c f := this
        rwa [cf k ki hk, cf f fi hf] at this
  -- each other follower on its row under `Ξ` is the closest one of the colour of a leader
  have offY : ∀ f, f ≠ i → Foll n (x f).1 → gap col x (Ξ + v) f = 0 → ∃ β p, Leads x β p ∧ col p = col f ∧ ∀ k, k ≠ i → Foll n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β| :=
    fun f fi hf h0 => by
      obtain ⟨β, p, h1, h2, -, h3, -⟩ := (V.others f fi hf).2 fun h => hne (by unfold gap rowOf row at h h0; linarith)
      exact ⟨β, p, h1, h2, h3⟩
  obtain ⟨b, hb⟩ := Team.base_ex n
  have hb0 : Base n (-b) := (base_even ho).2 (by rcases (base_even ho).1 hb with h | h <;> [right; left] <;> linarith)
  have ne : b ≠ -b := fun h => SevenRowGroups.ne_zero tm.n5 ho hb (by linarith)
  have two : ∀ β, Base n β → β = b ∨ β = -b := fun β h => by
    rcases (base_even ho).1 h with h | h <;> rcases (base_even ho).1 hb with h' | h' <;> [left; right; right; left] <;> linarith
  -- five followers and four boxes
  have cardS : 5 ≤ ((halfOf x b ∪ halfOf x (-b)).erase i).card := by
    have h1 := SevenLateSignals.half_three tm ho n8 hb
    have h2 := SevenLateSignals.half_three tm ho n8 hb0
    have h3 : Disjoint (halfOf x b) (halfOf x (-b)) := Finset.disjoint_left.2 fun f h4 h5 =>
      ne (own_unique hb hb0 (tm.onCol (mem_half.1 h4).1) (mem_half.1 h4).2 (mem_half.1 h5).2)
    have h4 := Finset.card_union_of_disjoint h3
    have h5 := Finset.pred_card_le_card_erase (s := halfOf x b ∪ halfOf x (-b)) (a := i)
    omega
  have memS : ∀ f ∈ (halfOf x b ∪ halfOf x (-b)).erase i, f ≠ i ∧ Foll n (x f).1 := fun f hf => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hf
    rcases Finset.mem_union.1 h2 with h | h
    · exact ⟨h1, (mem_half.1 h).1⟩
    · exact ⟨h1, (mem_half.1 h).1⟩
  have box : ∀ f, ∃ t : Bool × Bool, f ≠ i → Foll n (x f).1 → (t.1 = true ↔ gap col x (Ξ + v) f = 0) ∧
      (∀ k, k ≠ i → Foll n (x k).1 → col k = col f → |(x f).1 - (if t.2 then b else -b)| ≤ |(x k).1 - (if t.2 then b else -b)|) ∧
      (t.1 = true → ∃ p, Leads x (if t.2 then b else -b) p ∧ col p = col f) := fun f => by
    by_cases h1 : f ≠ i ∧ Foll n (x f).1
    · obtain ⟨fi, hf⟩ := h1
      by_cases h0 : gap col x (Ξ + v) f = 0
      · obtain ⟨β, p, hp, hpc, cl⟩ := offY f fi hf h0
        rcases two β hp.1 with rfl | rfl
        · exact ⟨(true, true), fun _ _ => ⟨by simp [h0], by simpa using cl, fun _ => ⟨p, by simpa using hp, hpc⟩⟩⟩
        · exact ⟨(true, false), fun _ _ => ⟨by simp [h0], by simpa using cl, fun _ => ⟨p, by simpa using hp, hpc⟩⟩⟩
      · obtain ⟨⟨β, hβ, cl⟩, -⟩ := offΞ f fi hf h0
        rcases two β hβ with rfl | rfl
        · exact ⟨(false, true), fun _ _ => ⟨by simp [h0], by simpa using cl, fun h => by simp at h⟩⟩
        · exact ⟨(false, false), fun _ _ => ⟨by simp [h0], by simpa using cl, fun h => by simp at h⟩⟩
    · exact ⟨(true, true), fun h h' => absurd ⟨h, h'⟩ h1⟩
  choose B hB using box
  obtain ⟨f, hf, g, hg, fg, eB⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := (Finset.univ : Finset (Bool × Bool))) (f := B)
    ((show (Finset.univ : Finset (Bool × Bool)).card < 5 by decide).trans_le cardS) (fun f _ => Finset.mem_coe.2 (Finset.mem_univ (B f)))
  obtain ⟨fi, hf⟩ := memS f hf
  obtain ⟨gi, hg⟩ := memS g hg
  obtain ⟨a1, a2, a3⟩ := hB f fi hf
  obtain ⟨b1, b2, b3⟩ := hB g gi hg
  rw [← eB] at b1 b2 b3
  have hcol : col f = col g := by
    by_cases ht : (B f).1 = true
    · obtain ⟨p, hp, hpc⟩ := a3 ht
      obtain ⟨p', hp', hpc'⟩ := b3 ht
      obtain rfl := tm.lead_one hp hp'
      exact hpc.symm.trans hpc'
    · exact (offΞ g gi hg fun h => ht (b1.2 h)).2 f fi hf fun h => ht (a1.2 h)
  have hbase : Base n (if (B f).2 then b else -b) := by split_ifs; exacts [hb, hb0]
  exact fg (SevenHaltSix.only_one tm ho hbase hf hg (a2 g gi hg hcol.symm) (b2 f fi hf hcol))

/-- **One look of a follower `i` with both leaders on their base columns, one of them at `X - 1/3` or higher**, all followers at `X - 1` or lower, and another follower `g` not above its row for `X`.
It stays; or its new target is at most `X - 1` or below its place; and if it was more than `7/12` under its row for `X` it is so again, unless it calls across a leader of the colour that it reads. -/
theorem foll_look (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (home : ∀ b l, Leads x b l → (x l).1 = b) (hi : Foll n (x i).1)
    (hT : Turn col x i ρ z) (hq : Leads x b q) (high : X - 1 / 3 ≤ (x q).2) (ceil : ∀ f, Foll n (x f).1 → (x f).2 ≤ X - 1) (hg : Foll n (x g).1) (gi : g ≠ i) (lg : (x g).2 ≤ rowOf col X g) :
    z.2 ≤ X - 1 ∧ ((x i).2 < rowOf col X i - 7 / 12 → z.2 < rowOf col X i - 7 / 12 ∨ ∃ a β p, Leads x β p ∧ col p = a ∧ ¬ Own β (x i).1 ∧ SevenLastDown.Closest x col a i β) := by
  rcases SevenLastDown.look_why tm ho hi hT home with rfl | ⟨a, Y, V, γ, s, g0, g1, ez, hs⟩
  · exact ⟨ceil i hi, fun h => .inl h⟩
  rcases SevenLastBadInside.gate tm hW hH hi hT with rfl | ⟨c, hc, cf, Ξ, hS⟩
  · exact ⟨ceil i hi, fun h => .inl h⟩
  have h1 := lead_le tm ho hq hc hS
  have hY := same_level tm ho n8 home V hc cf hS fun f hf => by linarith [ceil f hf]
  have h2 : Y ≤ X + 1 / 4 := by
    have := (abs_le.1 (V.others g gi hg).1).1
    unfold gap rowOf row at this
    unfold rowOf row at lg
    linarith
  have ra : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos V.mem
  have s4 : s ≤ 1 / 4 := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have mix : ∀ B : ℝ, (x i).2 ≤ B → row Y (rk (palette col) a) + s ≤ B → z.2 ≤ B := fun B u1 u2 => by
    rw [ez]; nlinarith [mul_nonneg g0 (sub_nonneg.2 u2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 u1)]
  refine ⟨mix _ (ceil i hi) (by unfold row; linarith), fun low => ?_⟩
  by_cases h : ∃ β p, Leads x β p ∧ col p = a ∧ ¬ Own β (x i).1 ∧ SevenLastDown.Closest x col a i β
  · obtain ⟨β, p, h⟩ := h
    exact .inr ⟨a, β, p, h⟩
  have s0 : s ≤ 0 := by
    rcases hs with ⟨h', -⟩ | ⟨-, h'⟩ | ⟨h', -⟩
    · linarith
    · exact absurd h' h
    · exact h'.le
  have own := (abs_le.1 V.own.1).1
  have rr : (rk (palette col) (col i) : ℝ) + 1 ≤ rk (palette col) a := by
    have : rk (palette col) (col i) < rk (palette col) a := by
      by_contra hcon
      have : (rk (palette col) a : ℝ) ≤ rk (palette col) (col i) := by exact_mod_cast not_lt.1 hcon
      unfold row at own
      unfold rowOf row at low
      linarith
    exact_mod_cast this
  left
  refine (mix (max (x i).2 (rowOf col X i - 3 / 4)) (le_max_left _ _) (le_trans ?_ (le_max_right _ _))).trans_lt (max_lt low (by linarith))
  unfold rowOf row
  linarith

/-- Of two columns the one nearer to one end base is farther from the other one. -/
theorem nearer {b' u u' : ℝ} (ho : ¬ Odd n) (h1 : Base n b) (h2 : Base n b') (ne : b ≠ b') (hu : OnCol n u) (hu' : OnCol n u') (h : |u - b'| < |u' - b'|) : |u' - b| < |u - b| := by
  obtain ⟨u1, u2⟩ := abs_le.1 (onCol_abs hu)
  obtain ⟨u3, u4⟩ := abs_le.1 (onCol_abs hu')
  have hb := SevenLastHomeWide.bases ho h1 h2 ne
  subst hb
  rcases (base_even ho).1 h1 with rfl | rfl
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h
    linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h
    linarith

end view

/-! ## 2. One event -/

section event

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix)
open SevenLastManyEight (mix_gt mix_lt)
open SevenLastManyEightRest (Blind Off rim_next)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g j k p : Fin w.1.n} {t T : ℕ}

/-- **The leader `p` of the base `b` is up**: at `X - 1/3` or higher with its target and not outside, and its target is not outside or level. -/
structure Up (r : SepERun (axesAt δ) program w.1 w.junk) (α c b X : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop where
  high : X - 1 / 3 ≤ (plc r α c t p).2 ∧ X - 1 / 3 ≤ (tgt r α c t p).2
  inn : offs b (plc r α c t p).1 ≤ 0
  way : offs b (tgt r α c t p).1 ≤ 0 ∨ (tgt r α c t p).2 = (plc r α c t p).2

/-- **The leader `p` of the base `b` is not strictly inside**, nor is its target. -/
def Held (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop := 0 ≤ offs b (plc r α c t p).1 ∧ 0 ≤ offs b (tgt r α c t p).1

/-- What the leaders need to see: no follower is above `X - 1`, one is at `X - 3/2` or lower, two have different colours, and some leader is at `X - 1/3` or higher and not outside. -/
structure Sight3 (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) : Prop where
  ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1
  deep : ∃ k, Inner w.1.n (plc r α c t k).1 ∧ (plc r α c t k).2 ≤ X - 3 / 2
  hues : ∃ k k', Inner w.1.n (plc r α c t k).1 ∧ Inner w.1.n (plc r α c t k').1 ∧ w.1.col k ≠ w.1.col k'
  top : ∃ β q, Leads (plc r α c t) β q ∧ X - 1 / 3 ≤ (plc r α c t q).2 ∧ offs β (plc r α c t q).1 ≤ 0

theorem Sight3.no_home (S : Sight3 r α c X t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h, h', -⟩
  obtain ⟨k, hk, k1⟩ := S.deep
  obtain ⟨β, q, hq, q1, q2⟩ := S.top
  have h1 := h k hk
  obtain ⟨-, h2⟩ := h' β q hq
  linarith

/-- A look of a leader in a good view, in the run. -/
theorem Sight3.look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (S : Sight3 r α c X t) (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l') :
    ((plc r α c t l').1 = b' ∧ (tgt r α c (t + 1) l').1 = b') ∨
      ((plc r α c t l').1 ≠ b' ∧ (plc r α c t l').2 ≤ (tgt r α c (t + 1) l').2 ∧ offs b' (tgt r α c (t + 1) l').1 ≤ 0) := by
  have D := O.duo
  have tm := team_le D fun β p hp => not_lt.1 fun h => SevenMixed.out_not_snd hp h (SevenRowGroups.ne_zero D.n5 D.even hp.1) l' hS
  obtain ⟨k, k', hk, hk', hc⟩ := S.hues
  obtain ⟨β, q, hq, q1, -⟩ := S.top
  exact lead_look tm D.even (D.lead' t) (D.look hl).2.2 S.no_home (O.no_wait ht) hS hq (fun f hf => by linarith [S.ceil f (SevenLooseHalt.inner_of tm hf)]) hk.foll hk'.foll hc

/-- **One event of a leader that is up**: it is up again; or it has left its base outwards, level, `X - 1/3` or higher; or it was called on its base column, by a look in a good view. -/
theorem Up.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (S : Sight3 r α c X t) (U : Up r α c b' X l' t) : Up r α c b' X l' (t + 1) ∨
    ((0 < offs b' (plc r α c (t + 1) l').1 ∧ 0 < offs b' (tgt r α c (t + 1) l').1) ∧ X - 1 / 3 ≤ (plc r α c (t + 1) l').2 ∧ (tgt r α c (t + 1) l').2 = (plc r α c (t + 1) l').2) ∨
    (Snd w.1.col (plc r α c t) l' ∧ plc r α c (t + 1) = plc r α c t ∧ Held r α c b' l' (t + 1)) := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := U
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · have x1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1, SevenOver.part_fst, offs_mix D.b0']
    have x2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1, SevenOver.part_snd]
    have h1 : X - 1 / 3 ≤ (plc r α c (t + 1) l').2 := by
      rw [x2]; nlinarith [mul_nonneg g0 (sub_nonneg.2 u2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 u1)]
    rcases le_or_gt (offs b' (tgt r α c t l').1) 0 with h | h
    · refine .inl ⟨⟨h1, by rw [e2]; exact u2⟩, ?_, .inl (by rw [e2]; exact h)⟩
      rw [x1]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (neg_nonneg.2 u3), mul_nonneg g0 (neg_nonneg.2 h)]
    · have h2 := u4.resolve_left (not_le.2 h)
      have h3 : (tgt r α c (t + 1) l').2 = (plc r α c (t + 1) l').2 := by rw [e2, x2, h2]; ring
      rcases le_or_gt (offs b' (plc r α c (t + 1) l').1) 0 with h4 | h4
      · exact .inl ⟨⟨h1, by rw [e2]; exact u2⟩, h4, .inr h3⟩
      · exact .inr (.inl ⟨⟨h4, by rw [e2]; exact h⟩, h1, h3⟩)
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · rcases S.look O ht hl hS with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
    · exact .inr (.inr ⟨hS, e1, by rw [e1, h1, offs_base D.b0'], by rw [h2, offs_base D.b0']⟩)
    · exact .inl ⟨⟨by rw [e1]; exact u1, u1.trans h1⟩, by rw [e1]; exact u3, .inl h2⟩
  · obtain ⟨W, ⟨-, hm⟩, h1⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (by linarith) S.no_home (O.no_wait ht) hS
    obtain ⟨k, hk, k1⟩ := S.deep
    have := hm k hk
    rcases h1 with h1 | ⟨h1, -⟩ | ⟨-, -, h1⟩
    · linarith
    · exact .inl ⟨⟨by rw [e1]; exact u1, by rw [h1]; exact u1⟩, by rw [e1]; exact u3, .inr (by rw [h1, e1])⟩
    · linarith

/-- One event of a leader that is not strictly inside, while some leader is up. -/
theorem Held.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (S : Sight3 r α c X t) (U : Held r α c b' l' t) : Held r α c b' l' (t + 1) := by
  have D := O.duo
  obtain ⟨u1, u2⟩ := U
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · refine ⟨?_, by rw [e2]; exact u2⟩
    rw [e1, SevenOver.part_fst, offs_mix D.b0']
    nlinarith [mul_nonneg (sub_nonneg.2 g1) u1, mul_nonneg g0 u2]
  refine ⟨by rw [e1]; exact u1, ?_⟩
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · have h0 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' l' hS) u1
    have h1 : (plc r α c t l').1 = b' := SevenReturns.offs_inj D.b0' (by rw [h0, offs_base D.b0'])
    rcases S.look O ht hl hS with ⟨-, h2⟩ | ⟨h2, -⟩
    · rw [h2, offs_base D.b0']
    · exact absurd h1 h2
  · exact (le_min (by norm_num) u1).trans (D.bad_mono hl ⟨S.no_home, hS⟩).1

/-- One event: a leader at `2/5` or farther out does not aim nearer. -/
theorem Sight3.rim (D : Duo r α c e b b' l l') (S : Sight3 r α c X t) (h : 2 / 5 ≤ offs b' (plc r α c t l').1 → 2 / 5 ≤ offs b' (tgt r α c t l').1) :
    2 / 5 ≤ offs b' (plc r α c (t + 1) l').1 → 2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  by_cases hS : Snd w.1.col (plc r α c t) l'
  swap
  · exact rim_next D S.no_home hS h
  have h0 : offs b' (plc r α c t l').1 ≤ 0 := not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' l' hS
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, -, e1, -⟩
  · rw [e2, e1, SevenOver.part_fst, offs_mix D.b0']
    intro h1
    by_contra h2
    exact absurd h1 (not_le.2 (mix_lt g0 g1 (by linarith) (not_le.1 h2)))
  · rw [e1]; intro h1; linarith

/-- **The three followers of the half of `l'`, in columns and colours**: `j` is farther from `b'` than `f` and `g`, that is, nearer to `b`; `l` has the colour of `j`; some follower has another colour. -/
structure Trio (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l j f g : Fin w.1.n) (t : ℕ) : Prop where
  ij : Inner w.1.n (plc r α c t j).1
  inf : Inner w.1.n (plc r α c t f).1 ∧ Own b' (plc r α c t f).1 ∧ |(plc r α c t j).1 - b| < |(plc r α c t f).1 - b|
  ing : Inner w.1.n (plc r α c t g).1 ∧ Own b' (plc r α c t g).1 ∧ |(plc r α c t j).1 - b| < |(plc r α c t g).1 - b|
  ne : f ≠ g
  hue : w.1.col l = w.1.col j
  other : ∃ k, Inner w.1.n (plc r α c t k).1 ∧ w.1.col k ≠ w.1.col j

/-- Followers keep their columns. -/
theorem Trio.at (D : Duo r α c e b b' l l') (R : Trio r α c b b' l j f g t) (t' : ℕ) : Trio r α c b b' l j f g t' := by
  obtain ⟨h1, ⟨h2, h3, h4⟩, ⟨h5, h6, h7⟩, h8, h9, k, h10, h11⟩ := R
  refine ⟨D.inner _ h1, ⟨D.inner _ h2, ?_, ?_⟩, ⟨D.inner _ h5, ?_, ?_⟩, h8, h9, k, D.inner _ h10, h11⟩
  · rw [D.column t' h2]; exact h3
  · rw [D.column t' h2, D.column t' h1]; exact h4
  · rw [D.column t' h5]; exact h6
  · rw [D.column t' h5, D.column t' h1]; exact h7

/-- The follower `k` is not above its row for `X`, and its target is more than `7/12` under this row. -/
def Aims (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (k : Fin w.1.n) (t : ℕ) : Prop :=
  (plc r α c t k).2 ≤ rowOf w.1.col X k ∧ (tgt r α c t k).2 < rowOf w.1.col X k - 7 / 12

/-- **The state that is followed.** -/
structure State (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j f g : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  trio : Trio r α c b b' l j f g t
  ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 ∧ (tgt r α c t k).2 ≤ X - 1
  af : Aims r α c X f t
  ag : Aims r α c X g t
  rim : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1
  rim' : 2 / 5 ≤ offs b' (plc r α c t l').1 → 2 / 5 ≤ offs b' (tgt r α c t l').1
  lead : Up r α c b X l t ∨ Held r α c b l t
  lead' : Up r α c b' X l' t ∨ Held r α c b' l' t

/-- The row of a follower is `3/2` or more under the level. -/
theorem row_deep (X : ℝ) (k : Fin w.1.n) : rowOf w.1.col X k ≤ X - 3 / 2 := by
  have := SevenLastBadInside.rank_ge w.1.col k
  unfold rowOf row; linarith

theorem State.sight (S : State r α c b b' l l' j f g X t) (U : ∃ β q, Leads (plc r α c t) β q ∧ Up r α c β X q t) : Sight3 r α c X t := by
  obtain ⟨β, q, hq, U⟩ := U
  obtain ⟨k, h1, h2⟩ := S.trio.other
  exact ⟨fun k hk => (S.ceil k hk).1, ⟨f, S.trio.inf.1, S.af.1.trans (row_deep X f)⟩, ⟨k, j, h1, S.trio.ij, h2⟩, ⟨β, q, hq, U.high.1, U.inn⟩⟩

/-- **One event of the followers**, while some leader is up. -/
theorem State.foll (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : State r α c b b' l l' j f g X t) (U : ∃ β q, Leads (plc r α c t) β q ∧ Up r α c β X q t) :
    (∀ k, Inner w.1.n (plc r α c (t + 1) k).1 → (plc r α c (t + 1) k).2 ≤ X - 1 ∧ (tgt r α c (t + 1) k).2 ≤ X - 1) ∧ Aims r α c X f (t + 1) ∧ Aims r α c X g (t + 1) := by
  have D := O.duo
  have V := S.sight U
  obtain ⟨β₀, q, hq, U⟩ := U
  -- a look of a follower
  have look : ∀ k g', Inner w.1.n (plc r α c t k).1 → r.Looks t k → Inner w.1.n (plc r α c t g').1 → g' ≠ k → (plc r α c t g').2 ≤ rowOf w.1.col X g' →
      (tgt r α c (t + 1) k).2 ≤ (plc r α c t k).2 ∨ ((tgt r α c (t + 1) k).2 ≤ X - 1 ∧ ((plc r α c t k).2 < rowOf w.1.col X k - 7 / 12 → (tgt r α c (t + 1) k).2 < rowOf w.1.col X k - 7 / 12 ∨
        ∃ a β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ ¬ Own β (plc r α c t k).1 ∧ SevenLastDown.Closest (plc r α c t) w.1.col a k β)) := fun k g' hk hl hg gk lg => by
    obtain ⟨-, -, hT⟩ := D.look hl
    by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
    · obtain ⟨β, p, hp, h⟩ := out
      exact .inl (by rw [SevenLastInsideOld.out_still O ht hk hT hp h])
    have tm := team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩
    by_cases hz : tgt r α c (t + 1) k = plc r α c t k
    · exact .inl (by rw [hz])
    by_cases home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
    · exact .inr (foll_look tm D.even n8 (O.no_wait ht) V.no_home home hk.foll hT hq U.high.1 (fun f hf => V.ceil f (SevenLooseHalt.inner_of tm hf)) hg.foll gk lg)
    · push Not at home
      obtain ⟨-, -, -, -, -, -, h⟩ := SevenLateSignals.gate_both tm (by omega) D.even (O.no_wait ht) V.no_home hk.foll hT hz home
      exact .inl h
  have mix : ∀ {B u v γ : ℝ}, 0 ≤ γ → γ ≤ 1 → u ≤ B → v ≤ B → u + γ * (v - u) ≤ B := fun g0 g1 h1 h2 => by
    nlinarith [mul_nonneg g0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)]
  have aims : ∀ k g', (k = f ∧ g' = g) ∨ (k = g ∧ g' = f) → Aims r α c X k (t + 1) := fun k g' h => by
    have T3 := S.trio
    obtain ⟨hk, hg, gk, ow, nj, A, lg⟩ : Inner w.1.n (plc r α c t k).1 ∧ Inner w.1.n (plc r α c t g').1 ∧ g' ≠ k ∧ Own b' (plc r α c t k).1 ∧ |(plc r α c t j).1 - b| < |(plc r α c t k).1 - b| ∧
        Aims r α c X k t ∧ (plc r α c t g').2 ≤ rowOf w.1.col X g' := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨T3.inf.1, T3.ing.1, T3.ne.symm, T3.inf.2.1, T3.inf.2.2, S.af, S.ag.1⟩
      · exact ⟨T3.ing.1, T3.inf.1, T3.ne, T3.ing.2.1, T3.ing.2.2, S.ag, S.af.1⟩
    rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · exact ⟨by rw [e1, SevenOver.part_snd]; exact mix g0 g1 A.1 (by linarith [A.2]), by rw [e2]; exact A.2⟩
    have lk : (plc r α c t k).2 < rowOf w.1.col X k - 7 / 12 := by rw [← e0]; exact A.2
    refine ⟨by rw [e1]; exact A.1, ?_⟩
    rcases look k g' hk hl hg gk lg with h | ⟨-, h⟩
    · exact h.trans_lt lk
    refine (h lk).resolve_right ?_
    rintro ⟨a, β, p, hp, hc, hw, cl⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (cl j (fun h => by rw [h] at nj; exact lt_irrefl _ nj) T3.ij.foll (T3.hue.symm.trans hc)) (not_le.2 nj)
    · exact hw ow
  refine ⟨fun k hk => ?_, aims f g (.inl ⟨rfl, rfl⟩), aims g f (.inr ⟨rfl, rfl⟩)⟩
  have hk := D.inner t hk
  obtain ⟨a1, a2⟩ := S.ceil k hk
  rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · exact ⟨by rw [e1, SevenOver.part_snd]; exact mix g0 g1 a1 a2, by rw [e2]; exact a2⟩
  refine ⟨by rw [e1]; exact a1, ?_⟩
  obtain ⟨g', hg, gk, lg⟩ : ∃ g', Inner w.1.n (plc r α c t g').1 ∧ g' ≠ k ∧ (plc r α c t g').2 ≤ rowOf w.1.col X g' := by
    by_cases h : f = k
    · exact ⟨g, S.trio.ing.1, fun h' => S.trio.ne (h.trans h'.symm), S.ag.1⟩
    · exact ⟨f, S.trio.inf.1, h, S.af.1⟩
  rcases look k g' hk hl hg gk lg with h | ⟨h, -⟩
  · exact h.trans a1
  · exact h

/-- Both companions are more than `7/12` under their rows for `X`. -/
def Sunk2 (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (f g : Fin w.1.n) (t : ℕ) : Prop :=
  (plc r α c t f).2 < rowOf w.1.col X f - 7 / 12 ∧ (plc r α c t g).2 < rowOf w.1.col X g - 7 / 12

/-- **Then every view is blind** while some leader is up. -/
theorem State.blind (D : Duo r α c e b b' l l') (S : State r α c b b' l l' j f g X t) (U : ∃ β q, Leads (plc r α c t) β q ∧ Up r α c β X q t) (L : Sunk2 r α c X f g t) : Blind r α c t := by
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · exact .inl out
  obtain ⟨β, q, hq, U⟩ := U
  exact .inr (shut_of (team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩) D.even hq U.high.1 S.trio.ne S.trio.inf.1.foll S.trio.ing.1.foll L.1 L.2)

/-- One leader is up. -/
def OneUp (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop := Up r α c b X l t ∨ Up r α c b' X l' t

theorem OneUp.ex (D : Duo r α c e b b' l l') (U : OneUp r α c b b' X l l' t) : ∃ β q, Leads (plc r α c t) β q ∧ Up r α c β X q t :=
  U.elim (fun h => ⟨b, l, D.lead t, h⟩) fun h => ⟨b', l', D.lead' t, h⟩

/-- **One event of the state**: the state again, and a leader is up or not both companions are far under their rows; or a leader has left its base outwards (`Off`, after which the start is over in time). -/
theorem State.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : State r α c b b' l l' j f g X t) (U : OneUp r α c b b' X l l' t) :
    (State r α c b b' l l' j f g X (t + 1) ∧ (OneUp r α c b b' X l l' (t + 1) ∨ ¬ Sunk2 r α c X f g (t + 1))) ∨
      (∃ Y, Off r α c b b' Y l l' f (t + 1)) ∨ ∃ Y, Off r α c b' b Y l' l f (t + 1) := by
  have D := O.duo
  have V := S.sight (U.ex D)
  obtain ⟨s1, s2, s3⟩ := S.foll O n8 ht (U.ex D)
  have rim := V.rim D.symm S.rim
  have rim' := V.rim D S.rim'
  have T3 := S.trio.at D (t + 1)
  have low : ∀ {Y}, X - 1 / 3 ≤ Y → (plc r α c (t + 1) f).2 < Y - 3 / 4 ∧ (tgt r α c (t + 1) f).2 < Y - 3 / 4 := fun h => by
    have := row_deep (w := w) X f
    exact ⟨by linarith [s2.1], by linarith [s2.2]⟩
  -- a leader called down: not both companions were far under their rows
  have called : ∀ p, Snd w.1.col (plc r α c t) p → plc r α c (t + 1) = plc r α c t → ¬ Sunk2 r α c X f g (t + 1) := fun p hS e1 L => by
    unfold Sunk2 at L
    rw [e1] at L
    exact (S.blind D (U.ex D) L).not_snd D p hS
  have st : ∀ {β β' : ℝ} {p p' : Fin w.1.n}, Opn r α c e β β' p p' T → Up r α c β' X p' t ∨ Held r α c β' p' t → Up r α c β' X p' (t + 1) ∨
      ((0 < offs β' (plc r α c (t + 1) p').1 ∧ 0 < offs β' (tgt r α c (t + 1) p').1) ∧ X - 1 / 3 ≤ (plc r α c (t + 1) p').2 ∧ (tgt r α c (t + 1) p').2 = (plc r α c (t + 1) p').2) ∨
      (Held r α c β' p' (t + 1) ∧ (Up r α c β' X p' t → ¬ Sunk2 r α c X f g (t + 1))) := fun {β β' p p'} O' h => by
    by_cases hU : Up r α c β' X p' t
    · rcases hU.next O' ht V with h | h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨h3, fun _ => called _ h1 h2⟩)
    · exact .inr (.inr ⟨(h.resolve_left hU).next O' ht V, fun h => absurd h hU⟩)
  rcases st O S.lead' with a | ⟨a1, a2, a3⟩ | ⟨a, a'⟩
  · rcases st O.symm S.lead with d | ⟨d1, d2, d3⟩ | ⟨d, -⟩
    · exact .inl ⟨⟨T3, s1, s2, s3, rim, rim', .inl d, .inl a⟩, .inl (.inr a)⟩
    · exact .inr (.inr ⟨_, d1, rim', T3.inf.1, low d2, .inl ⟨rfl, d3⟩⟩)
    · exact .inl ⟨⟨T3, s1, s2, s3, rim, rim', .inr d, .inl a⟩, .inl (.inr a)⟩
  · exact .inr (.inl ⟨_, a1, rim, T3.inf.1, low a2, .inl ⟨rfl, a3⟩⟩)
  · rcases st O.symm S.lead with d | ⟨d1, d2, d3⟩ | ⟨d, d'⟩
    · exact .inl ⟨⟨T3, s1, s2, s3, rim, rim', .inl d, .inr a⟩, .inl (.inl d)⟩
    · exact .inr (.inr ⟨_, d1, rim', T3.inf.1, low d2, .inl ⟨rfl, d3⟩⟩)
    · exact .inl ⟨⟨T3, s1, s2, s3, rim, rim', .inr d, .inr a⟩, .inr (U.elim d' a')⟩

end event

/-! ## 3. The run -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half below far)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest)
open SevenLastHomeInRest (Past)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInPerch (Early InPerchMany HomePerchMany)
open SevenLastManyEight (mix_lt)
open SevenLastManyEightRest (Off blind_ends restEpochs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j f g : Fin w.1.n} {s t u T N J : ℕ} {H X : ℝ}

/-- **The later state that is left**: the state of `State.next`, but both leaders have been called down, or were never up (each is `Held`, none is `Up`), and one of the companions `f`, `g` of `j` is not yet more than `7/12` under its row for `X`. -/
structure Fallen (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j f g : Fin w.1.n) (X : ℝ) (v : ℕ) : Prop where
  state : State r α c b b' l l' j f g X v
  held : Held r α c b l v ∧ Held r α c b' l' v
  down : ¬ OneUp r α c b b' X l l' v
  slow : ¬ Sunk2 r α c X f g v

/-- **From the state with a leader up, a run that is not over up to `T` passes through `Fallen` within one epoch.** -/
theorem State.falls (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : State r α c b b' l l' j f g X t) (U : OneUp r α c b b' X l l' t) (E : r.Epoch t u) (hE : r.EpochsBetween (restEpochs J N) u T) :
    ∃ v, t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g X v := by
  have D := O.duo
  have huT := epochs_le hE
  by_contra no
  obtain ⟨vf, f1, f2, -, f4, -⟩ := SevenLooseCut.next_look D E f
  obtain ⟨vg, g1, g2, -, g4, -⟩ := SevenLooseCut.next_look D E g
  -- a companion is far under its row from its next look on
  have keep : ∀ {k v τ}, v ≤ τ + 1 → plc r α c v k = tgt r α c t k → (tgt r α c t k).2 < rowOf w.1.col X k - 7 / 12 → (tgt r α c τ k).2 < rowOf w.1.col X k - 7 / 12 →
      (v ≤ τ → (plc r α c τ k).2 < rowOf w.1.col X k - 7 / 12) → (plc r α c (τ + 1) k).2 < rowOf w.1.col X k - 7 / 12 := fun {k v τ} h1 h2 h3 h4 h5 => by
    rcases h1.lt_or_eq with h | h
    · rcases D.one τ k with ⟨γ, a0, a1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, SevenOver.part_snd]; exact mix_lt a0 a1 (h5 (by omega)) h4
      · rw [e1]; exact h5 (by omega)
    · rw [← h, h2]; exact h3
  have main : ∀ τ, t ≤ τ → τ ≤ T → (State r α c b b' l l' j f g X τ ∧ OneUp r α c b b' X l l' τ ∧ (vf ≤ τ → (plc r α c τ f).2 < rowOf w.1.col X f - 7 / 12) ∧
      (vg ≤ τ → (plc r α c τ g).2 < rowOf w.1.col X g - 7 / 12)) ∨ (∃ Y, Off r α c b b' Y l l' f τ) ∨ ∃ Y, Off r α c b' b Y l' l f τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      refine fun _ => .inl ⟨S, U, fun h => ?_, fun h => ?_⟩
      · obtain rfl := le_antisymm h f1
        rw [f4]; exact S.af.2
      · obtain rfl := le_antisymm h g1
        rw [g4]; exact S.ag.2
    | succ τ hτ ih =>
      intro hT
      have ht : τ ≤ T := by omega
      rcases ih ht with ⟨S', U', l1, l2⟩ | ⟨Y, F⟩ | ⟨Y, F⟩
      · rcases S'.next O n8 ht U' with ⟨S₁, h⟩ | h
        · have k1 : vf ≤ τ + 1 → _ := fun h => keep h f4 S.af.2 S'.af.2 l1
          have k2 : vg ≤ τ + 1 → _ := fun h => keep h g4 S.ag.2 S'.ag.2 l2
          by_cases hU : OneUp r α c b b' X l l' (τ + 1)
          · exact .inl ⟨S₁, hU, k1, k2⟩
          have hs := h.resolve_left hU
          refine absurd ⟨τ + 1, by omega, ?_, S₁, ⟨S₁.lead.resolve_left fun h => hU (.inl h), S₁.lead'.resolve_left fun h => hU (.inr h)⟩, hU, hs⟩ no
          by_contra hv
          exact hs ⟨k1 (by omega), k2 (by omega)⟩
        · exact .inr h
      · exact .inr (.inl ⟨Y, F.next O ht⟩)
      · exact .inr (.inr ⟨Y, F.next O.symm ht⟩)
  refine blind_ends O hH hN hJ (fun τ h1 h2 => ?_) hE
  rcases main τ (by omega) h2 with ⟨S', U', l1, l2⟩ | ⟨Y, F⟩ | ⟨Y, F⟩
  · exact ⟨(S'.sight (U'.ex D)).no_home, S'.blind D (U'.ex D) ⟨l1 (by omega), l2 (by omega)⟩⟩
  · exact ⟨F.no_home O h2, F.blind D⟩
  · exact ⟨F.no_home O.symm h2, F.blind D.symm⟩

/-- **A companion of `j` has a target that is not far under its row**: by at most `7/12`. -/
def Shallow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  ∃ f ∈ halfOf (plc r α c t) b', f ≠ j ∧ rowOf w.1.col X f - 7 / 12 ≤ (tgt r α c t f).2

/-- **A leader on its base column at `X` with its target strictly inside, at a first last step, aims at `X - 1/3` or higher.** -/
theorem aim_high (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) : (plc r α c t l').2 - 1 / 3 ≤ (tgt r α c t l').2 := by
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have R := SevenLastHomeInside.raw_of (N := N) O n6 (O.rels hH).1 (O.rels hH).2 (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex (P.team D le_rfl P.le) (D.cells s₀) n6 D.even (D.lead' s₀).1
  have F := R.flow V.mem V.min hq
  have p0 : -offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0', neg_zero]
  have p1 : 0 < -offs b' (tgt r α c t l').1 := neg_pos.2 inw
  rcases F.leg P.le le_rfl with ⟨⟨h, -⟩, -⟩ | ⟨w₀, -, w2, -, mv, way⟩
  · have h : -offs b' (tgt r α c t l').1 = -offs b' (plc r α c t l').1 := h
    linarith
  obtain ⟨γ, c0, c1, e1, e2, -⟩ := way t w2.le le_rfl
  rw [p0] at e1
  rcases mv with ⟨h, -⟩ | ⟨X₁, g, hg, σ, σ', s0, s1, s0', s1', ⟨a1, a2⟩, ⟨a3, a4⟩, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · rw [h] at e1 p1; linarith
  · obtain ⟨A0, d0, d1, -⟩ := F.sg.nums hg
    rw [a1, a3] at e1
    have s2 : 0 < σ' := by
      rw [a3] at p1
      exact pos_of_mul_pos_left p1 A0.le
    have e3 : (1 - γ) * σ + γ * σ' = 0 := by
      have : ((1 - γ) * σ + γ * σ') * SevenLooseCut.inA w.1.col (plc r α c s₀) b' g = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right A0.ne'
    have e4 : γ = 0 := by
      have h1 := mul_nonneg (sub_nonneg.2 c1) s0
      have h2 := mul_nonneg c0 s0'
      have h3 : γ * σ' = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_right s2.ne'
    have e5 : σ = 0 := by rw [e4] at e3; linarith
    rw [e4, a2, e5] at e2
    rw [a4, e2]
    nlinarith
  · rw [h] at e2 ⊢
    linarith
  · rw [h] at e1 p1; linarith

/-- **`Perch` at a first last step is the followed state with `l'` up**, if `l` has the colour of `j` and `f`, `g` have targets more than `7/12` under their rows. -/
theorem state_of_perch (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (deep : ¬ Shallow r α c b' j X t) (hue : w.1.col l = w.1.col j) :
    ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ State r α c b b' l l' j f g X t ∧ OneUp r α c b b' X l l' t := by
  have D := O.duo
  have hb := D.lead t
  have hb' := D.lead' t
  have tm : Team (plc r α c t) w.1.col e := 
    SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have inn : ∀ {β k}, k ∈ halfOf (plc r α c t) β → Inner w.1.n (plc r α c t k).1 := fun hk => inner_of tm (mem_half.1 hk).1
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))
  have gp : ∀ (x : Fin w.1.n → ℝ × ℝ) k, gap w.1.col x X k = (x k).2 - rowOf w.1.col X k := fun _ _ => rfl
  -- two companions of `j`
  obtain ⟨f, hf, g, hg, fg⟩ : ∃ f ∈ (halfOf (plc r α c t) b').erase j, ∃ g ∈ (halfOf (plc r α c t) b').erase j, f ≠ g := by
    have h1 := SevenLateSignals.half_three tm D.even n8 hb'.1
    have h2 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b') (a := j)
    exact Finset.one_lt_card.1 (by omega)
  obtain ⟨fj, hf⟩ := Finset.mem_erase.1 hf
  obtain ⟨gj, hg⟩ := Finset.mem_erase.1 hg
  have low : ∀ k ∈ halfOf (plc r α c t) b', k ≠ j → Aims r α c X k t := fun k hk kj => by
    refine ⟨?_, not_le.1 fun h' => deep ⟨k, hk, kj, h'⟩⟩
    have h1 : gap w.1.col (plc r α c t) X k ≤ 0 := by
      rcases h.mates k hk kj with h1 | ⟨⟨-, h1⟩, -⟩
      · exact h1.le
      · exact h1.le
    rw [gp] at h1; linarith
  have near : ∀ k ∈ halfOf (plc r α c t) b', k ≠ j → |(plc r α c t j).1 - b| < |(plc r α c t k).1 - b| := fun k hk kj => by
    exact nearer D.even hb.1 hb'.1 D.ne (tm.onCol (mem_half.1 hk).1) (tm.onCol (mem_half.1 h.mem).1) (h.last k hk kj)
  have ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 := fun k hk => by
    have h1 := row_deep (w := w) X k
    rcases SevenLastCaseOne.half_own D (plc r α c t k).1 with ho | ho
    · have := (h.rows k (mem_half.2 ⟨hk.foll, ho⟩)).1
      rw [gp] at this; linarith
    · by_cases kj : k = j
      · have := h.up.2.2
        rw [gp] at this
        rw [kj] at h1 ⊢; linarith
      · linarith [(low k (mem_half.2 ⟨hk.foll, ho⟩) kj).1]
  obtain ⟨k, hk⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (SevenLateSignals.half_three tm D.even n8 hb.1))
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have up : Up r α c b' X l' t := ⟨⟨by rw [h.level]; linarith, by rw [← h.level]; exact aim_high O n8 hH hN K st first hE home' inw⟩, o'.le, .inl inw.le⟩
  exact ⟨f, g, hf, hg, fj, gj, ⟨⟨inn h.mem, ⟨inn hf, (mem_half.1 hf).2, near f hf fj⟩, ⟨inn hg, (mem_half.1 hg).2, near g hg gj⟩, fg, hue, k, inn hk, (h.rows k hk).2⟩,
    fun k hk => ⟨ceil k hk, (sink k hk).trans (ceil k hk)⟩, low f hf fj, low g hg gj, fun h => by linarith, fun h => by linarith, .inr ⟨o.ge, h.aim⟩, .inl up⟩, .inr up⟩

/-! ## 4. What is left of `Perch` -/

/-- **What is left of `Perch` at `t`**: a companion of `j` has a target at most `7/12` under its row; or `l` looks at `t` and has not the colour of `j`; or within one epoch both leaders are called down (`Fallen`, for two companions `f`, `g` of `j`). -/
def PerchLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  Shallow r α c b' j X t ∨ (w.1.col l ≠ w.1.col j ∧ r.Looks t l) ∨
    ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g X v

/-- **`Perch` at a first last step: over in time or `PerchLeft`**, every even `n ≥ 8` and any number of colours. -/
theorem over_or_perchLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchLeft r α c b b' l l' j X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr ?_
  by_cases deep : Shallow r α c b' j X t
  · exact .inl deep
  by_cases hue : w.1.col l = w.1.col j
  swap
  · exact .inr (.inl ⟨hue, h.hue.resolve_left hue⟩)
  obtain ⟨f, g, hf, hg, fj, gj, S, U⟩ := state_of_perch O n8 hH hN K st first hE home home' inw h deep hue
  obtain ⟨u, ⟨u', E, hu⟩, hE'⟩ := epochs_add 1 hE'
  have hu : u' ≤ u := hu
  obtain ⟨v, v1, v2, F⟩ := S.falls O n8 hH hN hJ U E (epochs_earlier hu hE')
  exact .inr (.inr ⟨f, g, hf, hg, fj, gj, u', v, E, v1, v2, F⟩)

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, and the state is `Perch` with `PerchLeft`. -/
structure InPerchThree (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomePerchThree (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchThree r α c b b' l l' X t)

/-- It is part of `HomePerchMany`. -/
theorem HomePerchThree.many (h : HomePerchThree r α c b b' l l' t) : HomePerchMany r α c b b' l l' t := by
  obtain ⟨X, R, h | h⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr h.old⟩]

/-- `HomePerchMany` at the first last step: over in time or `HomePerchThree`. -/
theorem over_or_three (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchMany r α c b b' l l' t) : (∃ v ≤ T, Over r α c v) ∨ HomePerchThree r α c b b' l l' t := by
  obtain ⟨X, R, h | h⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  rcases id h.why with h1 | ⟨h1, h2, h3, h4, j, hP⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchLeft D n8 hF hH hN hJ K st first hE hE' home home' h.old.old.old.old.old.old.old.old.old.inw hP).imp id fun h5 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩

/-- **Case B with both leaders home, the residual with `InPerchThree` for `InPerchMany`.** -/
theorem over_or_homePerchThree (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchThree r α c b b' l l' t ∨ HomePerchThree r α c b' b l' l t := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E2 : r.EpochsBetween (1 + restEpochs J N) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs restEpochs; omega)
  rcases SevenLastHomeInPerch.over_or_homePerchMany D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_three D n8 hF hH hN hJ K st first E1 E2 home home' h).imp id .inl
  · exact (over_or_three D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E1 E2 home' home h).imp id .inr

end time

end SevenLastHomeInPerchThree

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
