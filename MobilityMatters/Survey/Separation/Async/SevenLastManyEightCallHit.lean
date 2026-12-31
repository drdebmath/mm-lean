module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCallLast

/-!
# Even teams, C1 with three or more colours: the other leader goes off its top while its half rests

Hub task 8005, after 7983 (`SevenLastManyEightCallLast.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: the residual `CallLastLeft` becomes smaller.  Of item (1) of the task, the exact hit, the part with
`l'` in `O` is closed; the part with `l'` not in `O` is open.  None of the cases 1 to 5 is closed in full, so the join keeps an alternative.**

## The result, inside `Cast`

At the first departure `v` from the common height `Ξ` let `l`, `l'` be the leaders of the halves of `b`, `b'`, and `O` the set of the robots with old targets.  **`CallHitGoes`** is a condition on the places and targets at `v`: `l'` is in `O`
(it is on top with an old target under its home line, or has left the top already), and one of these holds:

* **`CallHitOrder`**: every follower of the half of `b'` rests at `Ξ`; those of the half of `b` are at `Ξ` or lower and do not rise; and of two of them the farther one rests at `Ξ`, or the nearer one is on its row for `Ξ` or lower;
* **`Guarded`** (task 7847), at `v`: beside every robot two followers of the half of `b'` rest at `Ξ` (they may be the same), the first of the last colour, or the two of different colours.  The other followers may be anywhere in the band of `PartedOff`.

**Such a departure is over within `restEpochs` epochs** (`CallHitGoes.ends`), girt team or not, for either leader.  **Nothing is asked of the leader `l`**: it may stop on a signal point for a waiting follower `g`, of the right rank or a wrong one, and call.

So **the exact hit of task 7983 is over if `l'` is in `O`** (`callHit_exact`): there all followers but `g` rest at `Ξ` and `g` is the nearest of its half, so the halves are in order.  What is left of 3b and 3c with all other followers at rest has `l'`, with its
target, on the ray of a follower of its half (`callHit_read`).  In the same way the states of 3a, and of 3b and 3c with another follower under way, are taken out in which `l'` is in `O` and `CallHitOrder` or `Guarded` holds.

## Why

* A robot looks only at its target.  So `l'` does not look before it is under its home line, which is within one epoch; until then it is on top or outside, on no signal point, and no follower of its half is called.  They stay at `Ξ`.
* While they are there, a service that fits has the level `Ξ` and `l'` on top (`callHit_top`).  So once `l'` is under its home line nothing fits any more, and the start is over by `dark_over`.
* No final phase fits at any time, also while followers of the half of `b` are under way (`callHit_rows`): beside the viewer a follower of the half of `b'` is at `Ξ`, so the level is at least `5/4` above `Ξ`, and a follower on its row for `Ξ` or lower is too low
  for it.  By the order at most one follower beside the viewer is not at `Ξ`; but two followers have the last colour and two others have two other colours.
* The order is kept (`CallHitState.next`): a follower leaves `Ξ` only if it is called in a service of the level `Ξ`, and then every nearer one is exactly on its row (`callHit_look`); and followers only sink.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so `False` as a conclusion
says that the start is over up to `T`.  *Now* is `ht : t ≤ T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.
*Eight* is `n8 : 8 ≤ n`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F`.  *Off* is `V : PartedOff` at `v` with the set `O`; *Level* is `hΞ : H ≤ Ξ`; *Down* is `dn : PartedCallsDown` for `g`.  *State* is `M : CallHitState`; *Some* is `some` (the half of `b'` has a follower).
For one state: *Team* is `tm`, `ho` (`n` even); *Bases* are `hb`, `ne` (`b` is a base and `b' ≠ b`); *Leads* is `hl` (`l'` leads the half of `b'`); *Places* is `P : CallHitX`; *Spot* is `hu` (`l'` is on or under its home line, not inside); *Colours* are `last`, `kin`,
`hues` (`a` has the last rank, two followers have it, and there are two other colours); *Shown* is `hc`, `cf` (the shown colours are in the palette, and right for all followers but `i`).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`CallHitGoes.ends`** | Open, Eight, Low, Sizes, Cast, Off, Level, `A : CallHitGoes` at `v`, `restEpochs` epochs from `v` | PROVED here, over time: `False`; the part `Guarded` is `Held.ends` of task 7847 |
| **`callHit_exact`** | Open, Eight, Low, Sizes, Cast, Off, Level, Down, `rest` (all followers but `g` rest at `Ξ`), `near` (`g` is the nearest of its half), `hl' : l' ∈ O`, `restEpochs` epochs from `v` | PROVED here, over time: `False` |
| **`callHit_free`** | Open, Eight, Low, Sizes, Cast, Off, Level, `restEpochs` epochs from `v` | PROVED here, over time: `CallHitFree` |
| **`callHit_over_or`** | Duo, Eight, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callEpochs` epochs from `v` | PROVED here, over time: over, or `CallHitLeft` |
| **`callHit_over_or_never`** | Duo, Eight, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `CallHitLeft` are OPEN |
| **`CallHitLeft.old`** | `h` (the new residual) | PROVED here: containment in the one of task 7983 |
| **`callHit_read`** | Duo, Off, Down, `rest` (all followers but `g` rest at `Ξ` or on their rows), `hl : l ∉ O`, `aim` (the target of `l` is not the signal point for `g`), `h : ¬ CallRestAlone`, `h' : ¬ CallLastAlone`, `h'' : ¬ CallHitGoes` | PROVED here, one state: `l'` is not in `O`, and is on a ray of its half |
| `callHit_order` | Duo, Off, Down, `rest` (all followers but `g` rest at `Ξ`), `near` | PROVED here, one state: `CallHitOrder` |
| `callHit_spot` | Duo, Off, `hl' : l' ∈ O` | PROVED here, one state |
| `CallHitState.ends` | Open, Eight, Low, Sizes, Cast, Some, State at `s`, `restEpochs` epochs from `s` | PROVED here, over time: `False` |
| `CallHitState.next` | Open, Now, Eight, Cast, Some, State | PROVED here, one event |
| `CallHitState.foll` | Open, Now, Eight, Cast, State, `hi` (a follower) | PROVED here, one event |
| `CallHitState.blind` | Duo, Eight, Cast, State, `hu` (`l'` is strictly under its home line), Some | PROVED here, one state |
| `CallHitOrder.at` | Duo, `M : CallHitOrder`, Team at `t` | PROVED here, one state: Places |
| `callHit_mate` | Duo, `hf` (a follower) | PROVED here |
| `callHit_look` | Team, Eight, Bases, Leads, Places, Spot, Colours, `hW`, `hH` (no complete break, no home line), `hi` (a follower), `hT` (its *Look*) | PROVED here, one *Look* |
| `callHit_top` | Team, Eight, Bases, Leads, Places, Spot, Colours, Shown, `hS` (a service or a final phase fits) | PROVED here, one state |
| `callHit_rows` | Team, Eight, Bases, `hb'` (`b'` is a base), Places, Colours, `h` (all followers but `i` are within `1/4` of rows) | PROVED here, one state: `False` |
| `CallHitX`, `CallHitOrder`, `CallHitState`, `CallHitGoes`, `CallHitFree`, `CallHitLeft` | | DEFINED |
| `CallHitLeft` does not occur, or the start is over in time after it | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches `CallHitGoes` or `CallHitLeft` is given in Lean, and none is known to us; no run was searched.  It is not proved either that a state `CallHitGoes` is not over already at `v`.  Every row marked PROVED is a proof; there is no computation in this file.

## Not covered here

* **`CallHitLeft`.**  At the first departure `v` none of `CallRayAlone`, `CallRestAlone`, `CallLastAlone`, `CallLastFallen` holds for a follower that has left downwards, `CallLastGone` and `CallHitGoes` hold for no leader, and one of these holds:
  1. **the team is girt at no `θ > H - 1/4`**, both halves taken together;
  2. **nobody stays above**: a follower has left downwards, more than `1/2` above its row, and no other is above it with place and target; or only leaders have left, and no follower rests at `Ξ`;
  3. **a follower `g` has left downwards, and one stays above it**, no second follower of its half waits so, and one of these holds:
     (3a) the target of its leader `l` is the signal point for `g`, and
       another follower has an old target too;
       or `l'` or its target is strictly inside its base column (but for the part (ray) of task 7925);
       or `l'` is in `O` with its target on its base column, at most one follower of its half is at `Ξ`, and `CallLastFallen` fails;
     (3b, 3c) the target of `l` is another point of the ray to the signal point for `g`, or on the ray of a nearer follower, and
       another follower is under way, or rests neither at `Ξ` nor on its row;
       or **the exact hit** of `callLast_read`, now only with `l'` not in `O`: `l'` is, with its target, on the ray of a follower of its half (it may be on top); all others rest at `Ξ`, `g` is the nearest of its half, and `l`, when it breaks from its target, can stop on
       a signal point for `g` of a rank larger than its own;
     (`callRest_read` of task 7942 lists also `l ∈ O`; `PartedCalls`, a part of case 3, excludes it.)
     In time `g` is called (task 7892); what follows that call is open in all of these;
  4. **a follower has left upwards**: a follower that waits at `Ξ` or lower, more than `1/2` above its row, is called in time, and what follows is open; if nobody waits so, nothing is said;
  5. **the one follower that is not plain has left**, with a target at most `1/2` above its row for `Ξ`.
  In 1 to 5 the states with a leader in `O` whose half is `Guarded`, or for which `CallHitOrder` holds, are taken out; those with a leader in `O` whose half fails both are left.
* **Why the exact hit with `l'` on its ray is not closed** (hand remarks, not theorems).  There `l'` may look before it has left the ray.  `g`, called for the wrong rank, can stop exactly on its own row; `l`, on its way sideways, can stop exactly on the ray of the next
  follower; then a service fits a view again, with an old target of `g` under its row, and `l'` can go on and call.  What follows is open.  If `l'` has no good view at its first *Look* after `v`, it leaves its ray downwards or outwards; that nothing fits after that is
  not proved here.
* So `callHit_over_or` and `callHit_over_or_never` keep an alternative.  Its cases 3 and 4 speak, as in task 7892, also of a later time up to `T`; what is taken out here are conditions on the state at `v` alone.
* `CallHitLeft` does not repeat the conditions of `OldLoose` on times after `t`.
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.  `HomeState` (task 7909) is another task too.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callEpochs` epochs left before `T`: `callHit_over_or_never` says nothing about it.
* **Positions outside `Sinks` or `Sides`**: a follower of another colour that starts above its row or under `H`, or has another target than `H` (but for the one follower `u` of `Late`); a leader strictly inside its base column.
* `LeaderLeft`; starts that are not `RestRooted`.
* An admitted run with three colours that is never over: none was found and none is claimed.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.
* The printed program.
-/

@[expose] public section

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

namespace SevenLastManyEightCallHit

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point)
open SevenLastBadInside (Shown others_of)
open SevenLastManyEightRest (restEpochs foll_le)
open SevenLastManyEightCommon (Mate lead_in_service)
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastManyEightLook (Cast Sides Sinks mix_ge mix_le)
open SevenLastManyEightCalls (UnderLine UnderLine.mix UnderLine.sink UnderLine.weak not_underLine_top callEpochs)
open SevenLastManyEightOld (Stays Guarded Held no_line)
open SevenLastManyEightMove (shown_eq over_or_loose)
open SevenLastManyEightLoose
open SevenLastManyEightParted
open SevenLastManyEightPartedCalls
open SevenLastManyEightAfterCall
open SevenLastManyEightCallRay
open SevenLastManyEightCallRest
open SevenLastManyEightCallLast

/-! ## 1. Places: one half at `Ξ`, the other one in order -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' Ξ Y v X ρ : ℝ} {l' i : Fin n} {c : Fin n → Fin m} {a : Fin m} {z : ℝ × ℝ}

/-- **The places of the followers**: those of the half of `b'` are at `Ξ`; no follower is above `Ξ`; and of two followers of the half of `b` the farther one is at `Ξ`, or the nearer one is on its row for `Ξ` or lower. -/
structure CallHitX (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b b' Ξ : ℝ) : Prop where
  half : ∀ f, Foll n (x f).1 → Own b' (x f).1 → (x f).2 = Ξ
  ceil : ∀ f, Foll n (x f).1 → (x f).2 ≤ Ξ
  line : ∀ j k, (Foll n (x j).1 ∧ Own b (x j).1) → (Foll n (x k).1 ∧ Own b (x k).1) → |(x j).1 - b| < |(x k).1 - b| → (x k).2 = Ξ ∨ (x j).2 ≤ rowOf col Ξ j

/-- **No rows fit** within `1/4` to all followers but one. -/
theorem callHit_rows (P : CallHitX x col b b' Ξ) (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hb : Base n b) (hb' : Base n b') (ne : b' ≠ b)
    (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (kin : ∃ h h', ((Foll n (x h).1 ∧ col h = a) ∧ Foll n (x h').1 ∧ col h' = a) ∧ h ≠ h')
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f')
    (h : ∀ f, f ≠ i → Foll n (x f).1 → |(x f).2 - (Y - ((rk (palette col) (col f) : ℝ) + 1 / 2))| ≤ 1 / 4) : False := by
  -- the level is far above `Ξ`
  obtain ⟨p, -, -, pi, -, ⟨hp, op⟩, -⟩ := others_of tm ho n8 hb' i
  have hY : Ξ + 5 / 4 ≤ Y := by
    have h1 := (abs_le.1 (h p pi hp)).1
    have h2 := (abs_le.1 (h p pi hp)).2
    have h3 : (1 : ℝ) ≤ rk (palette col) (col p) := by exact_mod_cast rk_pos (mem_palette col p)
    rw [P.half p hp op] at h1 h2
    linarith
  have up : ∀ j, j ≠ i → Foll n (x j).1 → ¬ (x j).2 ≤ rowOf col Ξ j := fun j ji hj k => by
    have h1 := (abs_le.1 (h j ji hj)).1
    have h2 : rowOf col Ξ j = Ξ - ((rk (palette col) (col j) : ℝ) + 1 / 2) := rfl
    linarith
  -- of two followers beside `i` one is at `Ξ`
  have pair : ∀ j k, j ≠ i → k ≠ i → j ≠ k → Foll n (x j).1 → Foll n (x k).1 → (x j).2 = Ξ ∨ (x k).2 = Ξ := fun j k ji ki jk hj hk => by
    have h0 := SevenRowGroups.ne_zero tm.n5 ho hb
    rcases SevenLevels.own_or hb h0 hb' ne (x j).1 with oj | oj
    swap
    · exact .inl (P.half j hj oj)
    rcases SevenLevels.own_or hb h0 hb' ne (x k).1 with ok | ok
    swap
    · exact .inr (P.half k hk ok)
    rcases lt_trichotomy |(x j).1 - b| |(x k).1 - b| with q | q | q
    · exact .inr ((P.line j k ⟨hj, oj⟩ ⟨hk, ok⟩ q).resolve_right (up j ji hj))
    · exact absurd (tm.foll_inj hj hk (parted_col_of_dist ho hb (tm.onCol hj) (tm.onCol hk) q)) jk
    · exact .inl ((P.line k j ⟨hk, ok⟩ ⟨hj, oj⟩ q).resolve_right (up k ki hk))
  obtain ⟨f, f', ⟨⟨hf, fa⟩, hf', fa'⟩, nf⟩ := hues
  obtain ⟨g, g', ⟨⟨hg, ga⟩, hg', ga'⟩, ng⟩ := kin
  -- a follower of the last colour at `Ξ`: one of a smaller rank would be above `Ξ`
  have clash : ∀ q, q ≠ i → Foll n (x q).1 → col q = a → (x q).2 ≠ Ξ := fun q qi hq qa qΞ => by
    obtain ⟨d, di, hd, da⟩ : ∃ d, d ≠ i ∧ Foll n (x d).1 ∧ col d ≠ a := by
      by_cases k : f = i
      · exact ⟨f', fun k' => nf (by rw [k, k']), hf', fa'⟩
      · exact ⟨f, k, hf, fa⟩
    have h1 := (abs_le.1 (h q qi hq)).2
    have h2 := (abs_le.1 (h d di hd)).1
    have h3 : (rk (palette col) (col d) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast last d hd da
    rw [qΞ, qa] at h1
    linarith [P.ceil d hd]
  have main : ∀ q, q ≠ i → Foll n (x q).1 → col q = a → f ≠ i → f' ≠ i → False := fun q qi hq qa fi fi' => by
    have h1 := clash q qi hq qa
    have k1 := (pair q f qi fi (fun k => fa (by rw [← k, qa])) hq hf).resolve_left h1
    have k2 := (pair q f' qi fi' (fun k => fa' (by rw [← k, qa])) hq hf').resolve_left h1
    have h2 := abs_le.1 (h f fi hf)
    have h3 := abs_le.1 (h f' fi' hf')
    rw [k1] at h2
    rw [k2] at h3
    exact nf (SevenLastFalls.rk_close (mem_palette col f) (mem_palette col f') (abs_lt.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩))
  by_cases gi : g = i
  · exact main g' (fun k => ng (by rw [gi, k])) hg' ga' (fun k => fa (by rw [k, ← gi, ga])) (fun k => fa' (by rw [k, ← gi, ga]))
  by_cases gi' : g' = i
  · exact main g gi hg ga (fun k => fa (by rw [k, ← gi', ga'])) (fun k => fa' (by rw [k, ← gi', ga']))
  · rcases pair g g' gi gi' ng hg hg' with k | k
    · exact clash g gi hg ga k
    · exact clash g' gi' hg' ga' k

/-- **What fits**, when the leader `l'` is on or under its home line and not inside: only a service of the level `Ξ`, with `l'` on top. -/
theorem callHit_top (P : CallHitX x col b b' Ξ) (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hb : Base n b) (ne : b' ≠ b) (hl : Leads x b' l')
    (hu : 0 ≤ offs b' (x l').1 ∧ (x l').2 ≤ Ξ + min (offs b' (x l').1) (2 / 5) / 4)
    (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (kin : ∃ h h', ((Foll n (x h).1 ∧ col h = a) ∧ Foll n (x h').1 ∧ col h' = a) ∧ h ≠ h')
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f')
    (hc : ∀ j, c j ∈ palette col) (cf : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f)
    (hS : InService n (palette col) (Shown x c v) X ∨ InFinal n (palette col) (Shown x c v) X) :
    (InService n (palette col) (Shown x c v) X ∧ X + v = Ξ) ∧ x l' = (b', Ξ) := by
  rcases hS with hS | hS
  swap
  · refine (callHit_rows (i := i) (Y := X + v) P tm ho n8 hb hl.1 ne last kin hues fun f hf h => ?_).elim
    have h1 : |(x f).2 - v - (X - ((rk (palette col) (c f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hS.1 _ (Shown.mem f) h).1
    rw [cf f hf h] at h1
    rwa [show (x f).2 - (X + v - ((rk (palette col) (col f) : ℝ) + 1 / 2)) = (x f).2 - v - (X - ((rk (palette col) (col f) : ℝ) + 1 / 2)) by ring]
  have h1 := lead_in_service tm ho hl hu.1 hc hS
  obtain ⟨k, -, -, -, -, ⟨hk, ok⟩, -⟩ := others_of tm ho n8 hl.1 i
  have h2 := foll_le hk (.inl hS)
  rw [P.half k hk ok] at h2
  have h3 := hu.2
  rw [h1] at h3
  have h3 : X + v ≤ Ξ + min (offs b' b') (2 / 5) / 4 := h3
  rw [SevenOver.offs_self, min_eq_left (by norm_num)] at h3
  have h4 : X + v = Ξ := by linarith
  exact ⟨⟨hS, h4⟩, by rw [h1, h4]⟩

/-- **One look of a follower**: it stays; or it is of the half of `b` and goes down, not lower than `κ + 2` under `Ξ`, and if it was at `Ξ`, every nearer follower of its half is exactly on its row. -/
theorem callHit_look (P : CallHitX x col b b' Ξ) (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hb : Base n b) (ne : b' ≠ b) (hl : Leads x b' l')
    (hu : 0 ≤ offs b' (x l').1 ∧ (x l').2 ≤ Ξ + min (offs b' (x l').1) (2 / 5) / 4)
    (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (kin : ∃ h h', ((Foll n (x h).1 ∧ col h = a) ∧ Foll n (x h').1 ∧ col h' = a) ∧ h ≠ h')
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f')
    (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) :
    z = x i ∨ (¬ Own b' (x i).1 ∧ (Ξ - (palette col).card - 2 ≤ z.2 ∧ z.2 ≤ (x i).2) ∧
      ((x i).2 = Ξ → ∀ j, Foll n (x j).1 → Own b (x j).1 → |(x j).1 - b| < |(x i).1 - b| → (x j).2 = rowOf col Ξ j)) := by
  rcases SevenLastBadInside.gate tm hW hH hi hT with h | ⟨cc, hc, cf, X, hS⟩
  · exact .inl h
  obtain ⟨⟨hS, eX⟩, top⟩ := callHit_top P tm ho n8 hb ne hl hu last kin hues hc cf hS
  rcases SevenSeenService.foll_look tm hW hH hi hT with h | home | ⟨β, p, hp, o, Ξ', k, k1, k2, e1, mates, z0, z1, z2⟩
  · exact .inl h
  · rcases SevenLastFalls.look_read tm ho hi hT home with h | ⟨a', X', V, -⟩
    · exact .inl h
    · exact (callHit_rows (i := i) (Y := X') P tm ho n8 hb hl.1 ne last kin hues fun f hf h => (V.others f hf h).1).elim
  obtain ⟨s1, s2, s3, -⟩ := sig_point (Ξ := Ξ') tm.n5 ho hp.1 (tm.onCol hi) o hi k1 k2
  rw [← e1] at s1 s2 s3
  have out : ¬ Own b' (x i).1 := fun o' => by
    obtain rfl := own_unique hp.1 hl.1 (tm.onCol hi) o o'
    obtain rfl := tm.lead_one hp hl
    rw [top] at s1
    have s1 : offs β β < 0 := s1
    rw [SevenOver.offs_self] at s1
    exact lt_irrefl _ s1
  have rch := partedCalls_reach tm ho hp hc hS
  rw [eX] at rch
  have r1 : (Ξ - (x p).2) ^ 2 ≤ (1 / 3) ^ 2 := by nlinarith [sq_nonneg (offs β (x p).1)]
  have r2 := abs_le.1 (abs_le_of_sq_le_sq r1 (by norm_num))
  have h2 : row Ξ' k = Ξ' - ((k : ℝ) + 1 / 2) := rfl
  have h3 : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  refine .inr ⟨out, ⟨by linarith [r2.2], z2⟩, fun iΞ j hj oj near => ?_⟩
  obtain rfl : b = β := own_unique hb hp.1 (tm.onCol hi) ((SevenLevels.own_or hb (SevenRowGroups.ne_zero tm.n5 ho hb) hl.1 ne _).resolve_right out) o
  have ji : j ≠ i := fun h => by rw [h] at near; exact lt_irrefl _ near
  have cj := cf j ji hj
  rcases mates j hj oj ji with q | q
  · -- the level that is read is `Ξ`
    have e2 : Ξ' = Ξ := le_antisymm (by rw [← q]; exact P.ceil j hj) (by rw [← iΞ]; exact z0)
    rw [e2] at e1
    have := near_rows tm ho hc hp hi o k1 k2 (by rw [eX]; exact e1) hj oj near hS
    rw [eX, cj] at this
    exact this
  · rcases svc_any tm hp hj oj hS with h | h | ⟨-, h⟩
    · exfalso
      rw [eX] at h
      have h5 := row_below (col := col) Ξ' (col j) (mem_palette _ _)
      have h6 : rowOf col Ξ' j = row Ξ' (rk (palette col) (col j)) := rfl
      linarith [r2.1]
    · rw [eX, cj] at h; exact h
    · exfalso
      rw [e1] at h
      have := (one_signal hp.1 (tm.onCol hi) (tm.onCol hj) o oj hi hj k1 k2 (rk_pos (hc j)) (rk_le _ _) h).2
      rw [this] at near
      exact lt_irrefl _ near

end places

/-! ## 2. The state, over time -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v : ℕ} {O : Finset (Fin w.1.n)}

/-- **The order of the two halves** at the time `t`: every follower of the half of `b'` rests at `Ξ`; those of the half of `b` go down, from `Ξ` or lower; and of two of them the farther one rests at `Ξ`, or the nearer one is on its row for `Ξ` or lower. -/
structure CallHitOrder (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (t : ℕ) : Prop where
  half : ∀ k, Mate r α c b' k → Stays r α c b' Ξ k t
  sink : ∀ f, Mate r α c b f → (tgt r α c t f).2 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ Ξ
  line : ∀ j k, Mate r α c b j → Mate r α c b k → |(plc r α c 0 j).1 - b| < |(plc r α c 0 k).1 - b| → Stays r α c b Ξ k t ∨ (plc r α c t j).2 ≤ rowOf w.1.col Ξ j

/-- **The state of this file**: `l'` is on or under its home line to `Ξ`, not inside, and goes to a point under it; the halves are in order; no follower goes lower than `κ + 2` under `Ξ`.  Nothing is asked of the leader `l`. -/
structure CallHitState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop where
  spot : 0 ≤ offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 ≤ Ξ + min (offs b' (plc r α c t l').1) (2 / 5) / 4
  aim : UnderLine b' Ξ (tgt r α c t l')
  order : CallHitOrder r α c b b' Ξ t
  deep : ∀ f, Inner w.1.n (plc r α c 0 f).1 → Ξ - (palette w.1.col).card - 2 ≤ (plc r α c t f).2 ∧ Ξ - (palette w.1.col).card - 2 ≤ (tgt r α c t f).2

/-- Every follower is of one of the two halves. -/
theorem callHit_mate (D : Duo r α c e b b' l l') {f : Fin w.1.n} (hf : Inner w.1.n (plc r α c 0 f).1) : Mate r α c b f ∨ Mate r α c b' f :=
  (SevenLevels.own_or (D.lead 0).1 D.b0 (D.lead' 0).1 D.ne.symm _).imp (⟨hf, ·⟩) (⟨hf, ·⟩)

/-- The places of such a state. -/
theorem CallHitOrder.at (D : Duo r α c e b b' l l') (M : CallHitOrder r α c b b' Ξ t) (tm : Team (plc r α c t) w.1.col e) : CallHitX (plc r α c t) w.1.col b b' Ξ := by
  have inn : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c 0 f).1 := fun h => D.inner 0 (inner_of tm h)
  have mate : ∀ {β f}, Foll w.1.n (plc r α c t f).1 → Own β (plc r α c t f).1 → Mate r α c β f := fun {β f} h o => ⟨inn h, by rw [← D.column t (inn h)]; exact o⟩
  refine ⟨fun f hf o => (M.half f (mate hf o)).2.1, fun f hf => ?_, fun j k hj hk near => ?_⟩
  · rcases callHit_mate D (inn hf) with h | h
    · exact (M.sink f h).2
    · exact (M.half f h).2.1.le
  · rw [D.column t (inn hj.1), D.column t (inn hk.1)] at near
    exact (M.line j k (mate hj.1 hj.2) (mate hk.1 hk.2) near).imp (fun h => h.2.1) id

/-- **Once `l'` is strictly under its line** there is no homecoming, and it has no good view. -/
theorem CallHitState.blind (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (M : CallHitState r α c b b' Ξ l' t) (hu : UnderLine b' Ξ (plc r α c t l'))
    (some : ∃ k, Mate r α c b' k) : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' := by
  constructor
  · rintro ⟨H', h1, h2, -⟩
    obtain ⟨k, hk⟩ := some
    obtain rfl : H' = Ξ := (h1 k (hk.at D t).1).symm.trans (M.order.half k hk).2.1
    obtain ⟨⟨-, h3⟩, h4⟩ := h2 b' l' (D.lead' t)
    have h5 := hu.2
    rw [h4, min_eq_left h3] at h5
    exact lt_irrefl _ h5
  intro hS
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  obtain ⟨last, kin, hues⟩ := callRest_cast_foll D C tm
  obtain ⟨d, hd, -, X, h⟩ := hS
  rw [← shown_eq] at h
  have top := (callHit_top (i := l') (M.order.at D tm) tm D.even n8 (D.lead t).1 D.ne.symm (D.lead' t) M.spot last kin hues
    (fun j => by split_ifs; exacts [hd, mem_palette _ _]) (fun f hf _ => ite_eq_right hf) h).2
  rw [top] at hu
  exact not_underLine_top hu

/-- **One event for the followers**: the target is kept; or the follower is of the half of `b`, rests, and goes down; and if it was at `Ξ`, every nearer follower of its half is on its row. -/
theorem CallHitState.foll (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (M : CallHitState r α c b b' Ξ l' t)
    {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c 0 i).1) :
    tgt r α c (t + 1) i = tgt r α c t i ∨ (¬ Mate r α c b' i ∧ plc r α c (t + 1) = plc r α c t ∧
      (Ξ - (palette w.1.col).card - 2 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) ∧
      ((plc r α c t i).2 = Ξ → ∀ j, Mate r α c b j → |(plc r α c 0 j).1 - b| < |(plc r α c 0 i).1 - b| → (plc r α c t j).2 = rowOf w.1.col Ξ j)) := by
  have D := Op.duo
  have hi' := D.inner t hi
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact .inl e2
  rw [e0]
  by_cases h : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := h
    exact .inl (SevenLastMono.out_stay Op ht hi' hT hp h)
  have ins : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => not_lt.1 fun h1 => h ⟨β, p, hp, h1⟩
  have tm := team_le D ins
  obtain ⟨last, kin, hues⟩ := callRest_cast_foll D C tm
  rcases callHit_look (M.order.at D tm) tm D.even n8 (D.lead t).1 D.ne.symm (D.lead' t) M.spot last kin hues (Op.no_wait ht) (no_line D.n5 D.even (D.lead' t) ins).1 hi'.foll hT
    with h | ⟨h1, h2, h3⟩
  · exact .inl h
  · refine .inr ⟨fun hm => h1 (hm.at D t).2, e1, h2, fun iΞ j mj near => h3 iΞ j (mj.at D t).1.foll (mj.at D t).2 ?_⟩
    rwa [D.column t mj.1, D.column t hi]

/-- **One event**; and once `l'` is strictly under its line it stays there. -/
theorem CallHitState.next (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (some : ∃ k, Mate r α c b' k) (M : CallHitState r α c b b' Ξ l' t) :
    CallHitState r α c b b' Ξ l' (t + 1) ∧ (UnderLine b' Ξ (plc r α c t l') → UnderLine b' Ξ (plc r α c (t + 1) l')) := by
  have D := Op.duo
  have lead : (0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ (plc r α c (t + 1) l').2 ≤ Ξ + min (offs b' (plc r α c (t + 1) l').1) (2 / 5) / 4) ∧
      UnderLine b' Ξ (tgt r α c (t + 1) l') ∧ (UnderLine b' Ξ (plc r α c t l') → UnderLine b' Ξ (plc r α c (t + 1) l')) := by
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e2]
      rcases g0.eq_or_lt with rfl | g0
      · rw [e1, show partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' by unfold partWay; simp]
        exact ⟨M.spot, M.aim, id⟩
      · have h : UnderLine b' Ξ (plc r α c (t + 1) l') := by rw [e1]; exact .mix D.b0' M.spot M.aim g0 g1
        exact ⟨h.weak, M.aim, fun _ => h⟩
    · have hu := M.aim
      rw [e0] at hu
      have h := D.bad_mono hl (M.blind D n8 C hu some)
      rw [e1]
      exact ⟨M.spot, hu.sink h.1 h.2, id⟩
  -- the height after the event
  have way : ∀ i, ∃ γ : ℝ, (0 ≤ γ ∧ γ ≤ 1) ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 + γ * ((tgt r α c t i).2 - (plc r α c t i).2) := fun i => by
    obtain ⟨γ, c0, c1, h⟩ := callRay_event D t i
    exact ⟨γ, ⟨c0, c1⟩, by rw [h]; rfl⟩
  have stay : ∀ {β k}, Stays r α c β Ξ k t → (plc r α c (t + 1) k).2 = Ξ := fun {β k} h => by
    obtain ⟨γ, -, h1⟩ := way k
    rw [h1, h.2.1, h.2.2]; ring
  have fall : ∀ f, Mate r α c b f → (plc r α c (t + 1) f).2 ≤ (plc r α c t f).2 := fun f mf => by
    obtain ⟨γ, ⟨c0, c1⟩, h1⟩ := way f
    rw [h1]; exact mix_le c0 c1 le_rfl (M.order.sink f mf).1
  refine ⟨⟨lead.1, lead.2.1, ⟨fun k mk => ?_, fun f mf => ?_, fun j k mj mk near => ?_⟩, fun f hf => ?_⟩, lead.2.2⟩
  · have h := M.order.half k mk
    exact ⟨mk, stay h, by rw [(M.foll Op ht n8 C mk.1).resolve_right fun h => h.1 mk]; exact h.2.2⟩
  · refine ⟨?_, (fall f mf).trans (M.order.sink f mf).2⟩
    rcases M.foll Op ht n8 C mf.1 with h | ⟨-, h1, h2, -⟩
    · obtain ⟨γ, ⟨c0, c1⟩, h1⟩ := way f
      rw [h, h1]; exact mix_ge c0 c1 (M.order.sink f mf).1 le_rfl
    · rw [h1]; exact h2.2
  · rcases M.order.line j k mj mk near with h | h
    · rcases M.foll Op ht n8 C mk.1 with h1 | ⟨-, -, -, h1⟩
      · exact .inl ⟨mk, stay h, by rw [h1]; exact h.2.2⟩
      · exact .inr ((fall j mj).trans (h1 h.2.1 j mj near).le)
    · exact .inr ((fall j mj).trans h)
  · obtain ⟨h1, h2⟩ := M.deep f hf
    obtain ⟨γ, ⟨c0, c1⟩, h3⟩ := way f
    refine ⟨by rw [h3]; exact mix_ge c0 c1 h1 h2, ?_⟩
    rcases M.foll Op ht n8 C hf with h | ⟨-, -, h, -⟩
    · rw [h]; exact h2
    · exact h.1

/-- **From such a state the start is over in time**, whatever the leader `l` does. -/
theorem CallHitState.ends (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (some : ∃ k, Mate r α c b' k) (M : CallHitState r α c b b' Ξ l' s)
    (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have run : ∀ t, s ≤ t → t ≤ T → CallHitState r α c b b' Ξ l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => M
    | succ t ht ih => exact fun hT => ((ih (by omega)).next Op (by omega) n8 C some).1
  obtain ⟨u₁, ⟨u₂, E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u₂ ≤ u₁ := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E l'
  have under : ∀ t, v ≤ t → t ≤ T → UnderLine b' Ξ (plc r α c t l') := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; rw [v4]; exact M.aim
    | succ t ht ih => exact fun hT => ((run t (by omega) (by omega)).next Op (by omega) n8 C some).2 (ih (by omega))
  have A := (run u₁ (by omega) uT).aim
  have B := under u₁ (by omega) uT
  have m1 := min_le_right (offs b' (plc r α c u₁ l').1) (2 / 5)
  have m2 := min_le_right (offs b' (tgt r α c u₁ l').1) (2 / 5)
  obtain ⟨k, mk⟩ := some
  have dark : ∀ τ, u₁ ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ¬ Snd w.1.col (plc r α c τ) l' := fun τ h1 h2 => (run τ (by omega) h2).blind D n8 C (under τ (by omega) h2) ⟨k, mk⟩
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := k) (y := Ξ) (F := Ξ - (palette w.1.col).card - 2) D Op.frame hH hN hJ mk.1
    ⟨fun τ h1 h2 => (dark τ h1 h2).1, fun τ h1 h2 => (dark τ h1 h2).2, fun τ h1 h2 i hi => ((run τ (by omega) h2).deep i (D.inner 0 hi)).1,
      fun τ h1 h2 => ((run τ (by omega) h2).order.half k mk).2⟩
    ⟨by linarith [B.2, hH.1], by linarith [A.2, hH.1]⟩ hE
  exact Op.opn u₀ h1 h2

/-! ## 3. The departures that are over -/

/-- **A leader of the set `O`** is on or under its home line, not inside, and goes to a point under it. -/
theorem callHit_spot (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (hl' : l' ∈ O) :
    (0 ≤ offs b' (plc r α c v l').1 ∧ (plc r α c v l').2 ≤ Ξ + min (offs b' (plc r α c v l').1) (2 / 5) / 4) ∧ UnderLine b' Ξ (tgt r α c v l') := by
  by_cases top : plc r α c v l' = (b', Ξ)
  · refine ⟨?_, V.lead.2 hl'⟩
    rw [top]
    show 0 ≤ offs b' b' ∧ Ξ ≤ Ξ + min (offs b' b') (2 / 5) / 4
    rw [SevenOver.offs_self]; norm_num
  · have h := callLast_left D V hl' top
    exact ⟨h.1.weak, h.2⟩

/-- **The other leader goes off and its half is at rest**, a condition on the state at `v`: `l'` is in `O`, on top or not any more; and the halves are in order (`CallHitOrder`), or two followers beside every robot guard the half of `l'` (`Guarded`,
the state of task 7847).  Nothing is asked of `l`. -/
def CallHitGoes (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) : Prop :=
  l' ∈ O ∧ (CallHitOrder r α c b b' Ξ v ∨ Guarded r α c b' Ξ a v)

/-- **These departures are over in time.** -/
theorem CallHitGoes.ends (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hΞ : H ≤ Ξ)
    (A : CallHitGoes r α c b b' Ξ a l' O v) (hE : r.EpochsBetween (restEpochs J N) v T) : False := by
  have D := Op.duo
  obtain ⟨hl', A⟩ := A
  obtain ⟨sp, aim⟩ := callHit_spot D V hl'
  rcases A with A | A
  · obtain ⟨k, -, -, -, -, ⟨hk, ok⟩, -⟩ := others_of V.row.1 D.even n8 (D.lead' 0).1 l
    exact CallHitState.ends Op n8 hH hN hJ C ⟨k, callRay_true D V hk ok⟩ ⟨sp, aim, A, fun f hf => ⟨(V.band f hf).1.1, (V.band f hf).2.1⟩⟩ hE
  · refine Held.ends Op hH hN hJ C ⟨sp, aim, fun f hf => ?_, A⟩ hE
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := V.band f hf
    exact ⟨⟨h1, by linarith⟩, h3, by linarith⟩

/-- **All followers but `g` at rest at `Ξ`**, and `g` the nearest of its half, gone downwards: the halves are in order. -/
theorem callHit_order (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c v f = plc r α c v f ∧ (plc r α c v f).2 = Ξ)
    (near : ∀ k, Mate r α c b k → |(plc r α c 0 g).1 - b| ≤ |(plc r α c 0 k).1 - b|) : CallHitOrder r α c b b' Ξ v := by
  have fall := callRest_fall D V dn
  obtain ⟨-, ⟨mg, -, -⟩, lt, -⟩ := dn
  have st : ∀ {β f}, Mate r α c β f → f ≠ g → Stays r α c β Ξ f v := fun mf fg => ⟨mf, (rest _ mf.1 fg).2, by rw [(rest _ mf.1 fg).1]; exact (rest _ mf.1 fg).2⟩
  refine ⟨fun k mk => st mk fun h => ?_, fun f mf => ?_, fun j k mj mk h => .inl (st mk fun h' => ?_)⟩
  · rw [h] at mk
    exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 (parted_on_col D mg.1) mg.2 mk.2)
  · by_cases fg : f = g
    · rw [fg]; exact ⟨fall, lt.le⟩
    · have h := rest f mf.1 fg
      rw [h.1]; exact ⟨le_rfl, h.2.le⟩
  · rw [h'] at h
    exact absurd h (not_lt.2 (near j mj))

/-- **The exact hit of task 7983 with `l'` in `O` is over in time**, for a follower `g` of any colour and whatever `l` does. -/
theorem callHit_exact (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hΞ : H ≤ Ξ) (dn : PartedCallsDown r α c Ξ b O v g)
    (rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c v f = plc r α c v f ∧ (plc r α c v f).2 = Ξ)
    (near : ∀ k, Mate r α c b k → |(plc r α c 0 g).1 - b| ≤ |(plc r α c 0 k).1 - b|) (hl' : l' ∈ O) (hE : r.EpochsBetween (restEpochs J N) v T) : False :=
  CallHitGoes.ends Op n8 hH hN hJ C V hΞ ⟨hl', .inl (callHit_order Op.duo V dn rest near)⟩ hE

/-- **What is left of the cases 3b and 3c when all other followers rest at `Ξ` or on their rows** and `l` is not in `O`: beside what `callLast_read` of task 7983 says, **`l'` is not in `O`**; it is, with its target, on the ray to the signal point for a
follower `f` of its half (or on top, the end of this ray). -/
theorem callHit_read (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c v f = plc r α c v f ∧ ((plc r α c v f).2 = Ξ ∨ (plc r α c v f).2 = rowOf w.1.col Ξ f))
    (hl : l ∉ O) (aim : tgt r α c v l ≠ signalFor w.1.col (plc r α c v) b Ξ g) (h : ¬ CallRestAlone r α c b b' Ξ l l' O v g) (h' : ¬ CallLastAlone r α c b Ξ l O v g)
    (h'' : ¬ CallHitGoes r α c b b' Ξ a l' O v) :
    l' ∉ O ∧ ∃ f s s', Mate r α c b' f ∧ ((0 ≤ s ∧ s ≤ 1) ∧ 0 ≤ s' ∧ s' ≤ 1) ∧ plc r α c v l' = onWay b' Ξ (signalFor w.1.col (plc r α c v) b' Ξ f) s ∧
      tgt r α c v l' = onWay b' Ξ (signalFor w.1.col (plc r α c v) b' Ξ f) s' := by
  obtain ⟨all, near, -⟩ := callLast_read D V dn rest hl aim h h'
  have hl' : l' ∉ O := fun k => h'' ⟨k, .inl (callHit_order D V dn (fun f hf fg => ⟨(rest f hf fg).1, all f hf fg⟩) near)⟩
  obtain ⟨f, s, s', mf, h1, h2, h3, -⟩ := V.ray D hl'
  exact ⟨hl', f, s, s', mf, h1, h2, h3⟩

/-! ## 4. The smaller residual -/

/-- **`CallHitGoes` holds for neither leader**: a condition on the state at `v`. -/
def CallHitFree (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) : Prop :=
  ¬ CallHitGoes r α c b b' Ξ a l' O v ∧ ¬ CallHitGoes r α c b' b Ξ a l O v

/-- **In a start that stays open `CallHitFree` holds at every departure**, girt team or not. -/
theorem callHit_free (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hΞ : H ≤ Ξ) (hE : r.EpochsBetween (restEpochs J N) v T) :
    CallHitFree r α c b b' Ξ a l l' O v :=
  ⟨fun A => A.ends Op n8 hH hN hJ C V hΞ hE, fun A => A.ends Op.symm n8 hH.symm hN hJ C.symm (V.symm Op.duo) hΞ hE⟩

/-- **The residual**: `CallLastLeft` of task 7983, with `CallHitFree` at the departure. -/
def CallHitLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
    CallRayRest r α c b b' H Ξ a l l' O v T ∧ CallRestFree r α c b b' Ξ l l' O v ∧ CallLastFree r α c b b' Ξ l l' O v ∧ CallHitFree r α c b b' Ξ a l l' O v

/-- **Containment**: the new residual implies the one of task 7983. -/
theorem CallHitLeft.old (h : CallHitLeft r α c b b' H Ξ a e l l' s t T) : CallLastLeft r α c b b' H Ξ a e l l' s t T := by
  obtain ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, -⟩ := h
  exact ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8⟩

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callEpochs` epochs, or in the first two epochs a leader calls and `CallHitLeft` holds. -/
theorem callHit_over_or (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callEpochs J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallHitLeft r α c b b' H Ξ a e l l' s t T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have Op : Opn r α c e b b' l l' T := ⟨D, hF, by push Not at hO; exact hO⟩
  obtain ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V⟩ := (over_or_loose D n8 hF hH hN hJ C S F hk hE).resolve_left hO
  obtain ⟨u, hE₀, hE⟩ := epochs_add 1 hE
  obtain ⟨u', E, hu⟩ := epochs_earlier h2.le hE₀
  have hu : u' ≤ u := hu
  have top := V.move.call.early.top
  obtain ⟨f, hf, of⟩ := V.move.old
  obtain ⟨q, qu, W⟩ := LooseOff.of D C top ⟨f, of⟩ E
  obtain ⟨hl, hl'⟩ := lead_of_loose D V
  have W' := PartedOff.of D C F' top W ⟨f, hf, of⟩ hl hl'
  have hE₂ : r.EpochsBetween (2 + restEpochs J N) q T :=
    epochs_earlier (qu.trans hu) (epochs_fewer hE (by unfold SevenLastManyEightAligned.lateEpochs darkEpochs; omega))
  have hE₃ : r.EpochsBetween (1 + restEpochs J N) q T := epochs_fewer hE₂ (by omega)
  have hE₄ : r.EpochsBetween (restEpochs J N) q T := epochs_fewer hE₃ (by omega)
  have P := parted_state_of_off Op hH hN hJ C W' hE₄
  refine .inr ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V.move, u', q, _, E, ⟨W.after, qu⟩, P, W', ⟨callRay_free Op n8 hH hN hJ C W' hE₃, ?_⟩, callRest_free Op n8 hH hN hJ C W' hE₂, callLast_free Op n8 hH hN hJ C W' hE₄,
    callHit_free Op n8 hH hN hJ C W' h3.1 hE₄⟩
  by_cases girt : ∀ θ, H - 1 / 4 < θ → ¬ LooseGuards r α c θ a q
  · exact .inl girt
  push Not at girt
  obtain ⟨θ, hθ, G⟩ := girt
  exact (partedCalls_rest Op hH hN hJ C P W' h3.2 hE₄).imp id (Or.imp id (Or.imp (fun ⟨β, p, g, k1, k2, k3⟩ => ⟨β, p, g, k1, ⟨k2, callRay_single Op hH hN hJ C W' h3.2 hθ G k1 k2.1.2.1 k2.2.1 hE₄⟩, k3⟩) id))

/-- **The join, from a rest**, `n ≥ 8`: as `callLast_over_or_never`, with `CallHitLeft` in place of `CallLastLeft`. -/
theorem callHit_over_or_never (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callEpochs J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallHitLeft r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (callLast_over_or_never D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (callHit_over_or D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs
end SevenLastManyEightCallHit
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
