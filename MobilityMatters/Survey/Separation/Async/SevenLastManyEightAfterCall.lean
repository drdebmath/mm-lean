module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightPartedCalls

/-!
# Even teams, C1 with three or more colours: case 3a with a free other half is over in time

Hub task 7908, after 7892 (`SevenLastManyEightPartedCalls.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result.  A part of case 3a is over in time, and the residual is smaller by it.  None of 3a, 3b, 3c is closed in full,
so the join keeps an alternative.**

## The result, inside `Cast`

At the first departure `v` from the common height `Ξ` a follower `g` with an old target has left downwards.  Let `l` be the leader of its half and `l'` the other one.  `AfterCallAlone`, a condition on the places and targets at `v`, says:

* `g` is the only **follower** with an old target (`l'` may have one);
* the target of `l` is the signal point for `g` (this is 3a);
* `l'` is, with its target, not strictly inside its base column;
* every follower of the half of `l'` stands at `Ξ`.

**Then the start is over within `1 + restEpochs` epochs** (`AfterCallAlone.ends`), for `g` of any colour, and the team need not be girt.  As long as `l` is short of the point and `l'` is on top, the state is not over yet
(`AfterCallWalk.not_over`), so this takes out states that are not over already.  The new residual `AfterCallLeft` implies the old one (`AfterCallLeft.old`).

## What the robots do up to the call and after it

* **The leader `l` at the call.**  In the model a target is the point where the move really ends, so `l` does not look before it stands on the signal point for `g`, and it is called there with the true rank and level.  A leader that is stopped short has another target;
  that is 3b.
* **Before the call no view fits** (`AfterCallWalk.shut`, `.no_final`).  The leader `l'` on top fixes the level of every service at `Ξ`, and `l` is strictly inside the circle on which the signal points of `Ξ` are.  So every follower keeps its target, `g` too
  (`AfterCallWalk.foll`).
* **The other half.**  If `l'` rests on top when `l` arrives, the state is in order: the start is over.  If `l'` has looked before, it had a bad view, and its target is under its home line.  Then either it is still on top when `l` arrives; the service goes on
  and `g` is called, until `l'` leaves (`TopServed` of task 7840); or it has left before.  Once it has left, no view fits any more (`Dim` of task 7840), and the start is over.
* **Other old targets** of followers are excluded by the hypothesis; what they do is open.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so what has it is a step
of a proof by contradiction, and `False` as a conclusion says that the start is over up to `T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are
`hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F`.  *Walk* is `W : AfterCallWalk`.  *Three* is `three` (beside every robot the half of `l'` has another follower), *Two* is `two` (the half of `l`
has a follower besides `g`); both hold for `n ≥ 8`.  *Short* is `short` (`l` is not on the signal point yet).  *Off* is `V : PartedOff` at `v` with the set `O`; *Down* is `dn : PartedCallsDown` for `g`; *Alone* is `A : AfterCallAlone`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`AfterCallAlone.ends`** | Open, `8 ≤ n`, Low, Sizes, Cast, Off, Down, Alone at `v`, `1 + restEpochs` epochs from `v` | PROVED here, over time: `False` |
| **`AfterCallWalk.ends`** | Open, Low, Sizes, Cast, Three, Two, Walk at `s`, `1 + restEpochs` epochs from `s` | PROVED here, over time: `False` |
| **`afterCall_three`** | Open, `8 ≤ n`, Low, Sizes, Cast, Off, `hp` (`p` leads `β`), `h : PartedCallsThree`, `1 + restEpochs` epochs from `v` | PROVED here, over time: `AfterCallThree` |
| **`afterCall_over_or`** | Duo, `8 ≤ n`, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callEpochs` epochs from `v` | PROVED here, over time: over, or `AfterCallLeft` |
| **`afterCall_over_or_never`** | Duo, `8 ≤ n`, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `AfterCallLeft` are OPEN |
| `AfterCallAlone.walk` | Duo, Off, Down, Alone | PROVED here, one state: Walk, or `l'` has left the top |
| `afterCall_read` | `h : ¬ AfterCallAlone` | PROVED here, one state |
| `AfterCallLeft.old`, `AfterCallRest.old` | `h` (the new residual) | PROVED here: containment in the old one |
| `AfterCallWalk.next` | Open, `t ≤ T`, Cast, Three, Walk, Two, Short | PROVED here, one event |
| `AfterCallWalk.foll` | the same, and `hi` (a follower) | PROVED here, one event |
| `AfterCallWalk.arrived` | Duo, Cast, Walk, `there` (`l` is on the point) | PROVED here, one state |
| `AfterCallWalk.not_over`, `AfterCallWalk.blind` | Duo, Cast, Three, Walk, Short | PROVED here, one state |
| `AfterCallWalk.shut` | Duo, Walk, Short, `hc` (the shown colours are colours of the team), `cg` (that of `g` is right) | PROVED here, one state |
| `AfterCallWalk.no_final` | Duo, Cast, Three, Walk, `cf` (the shown colours of all followers but `i` are right) | PROVED here, one state |
| `AfterCallWalk.no_rows` | Duo, Cast, Three, Walk, `h` (all followers but `i` are within `1/4` of rows) | PROVED here, one state: `False` |
| `AfterCallWalk.team`, `AfterCallWalk.inside` | Duo, Walk | PROVED here, one state |
| `AfterCallWalk.le` | Walk, `hf` (a follower) | PROVED here, one state |
| `afterCall_dim_ends` | Open, Low, Sizes, Cast, Three, `M : Dim` at `s`, `darkEpochs` epochs | PROVED here, over time: `False` |
| `afterCall_point` | Duo, `hg` (`g` in the half of `l`) | PROVED here |
| `afterCall_no_rows` | `at_`, `top`, `one` (the heights), `last`, `kin`, `hues` (the colours, from Cast), `h` | PROVED here, one state: `False` |
| `afterCall_dist` | `hn : 5 ≤ n`, `ho : ¬ Odd n`, `hb` (a base), `hu`, `o`, `hf` (a follower's column of its half), `h1`, `h2` (a rank from `1` to `κ`) | PROVED here |
| `AfterCallPoint`, `AfterCallWalk`, `AfterCallAlone`, `AfterCallThree`, `AfterCallRest`, `AfterCallLeft` | | DEFINED |
| `AfterCallLeft` does not occur, or the start is over in time after it | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches `Sinks`, `AfterCallWalk`, `AfterCallAlone` or `AfterCallLeft` is given in Lean, and none is known to us; no run was searched.  Every row marked PROVED is a proof; there is no computation in this file.

## Not covered here

* **`AfterCallLeft`.**  At the first departure `v` one of these holds:
  1. **the team is girt at no `θ > H - 1/4`**, both halves taken together;
  2. **nobody stays above**: a follower has left downwards, more than `1/2` above its row, and no other is above it with place and target; or only leaders have left, and no follower rests at `Ξ`;
  3. **a follower `g` has left downwards, and one stays above it**, and one of these holds (`afterCall_read`):
     (3a) the target of its leader is the signal point for `g`, and another follower has an old target too; or the other leader, or its target, is strictly inside its base column; or a follower of the other half is not at `Ξ`;
     (3b) `g` has a lower colour than `a`, and its leader is on the ray to the signal point for `g`, but its target is another point of the ray;
     (3c) the leader is on the ray of a nearer follower.
     In time `g` is called (task 7892); what follows that call is open in all of these;
  4. **a follower has left upwards**: a follower that waits at `Ξ` or lower, more than `1/2` above its row, is called in time, and what follows is open; if nobody waits so, nothing is said;
  5. **the one follower that is not plain has left**, with a target at most `1/2` above its row for `Ξ`.
* So `afterCall_over_or` and `afterCall_over_or_never` keep an alternative.  Its cases 3 and 4 speak, as in task 7892, also of a later time up to `T`; the part taken out is a condition on the state at `v` alone.
* `AfterCallLeft` keeps a team that is not girt also if `AfterCallAlone` holds, although `AfterCallAlone.ends` needs no girth: the residual is larger there than the theorems require.
* `AfterCallLeft` does not repeat the conditions of `OldLoose` on times after `t`.
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callEpochs` epochs left before `T`: `afterCall_over_or_never` says nothing about it.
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

namespace SevenLastManyEightAfterCall

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point)
open SevenLastBadInside (Shown others_of)
open SevenLastManyEightRest (restEpochs)
open SevenLastManyEightCommon (Mate lead_in_service)
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastManyEightLook (Cast Sides Sinks mix_ge mix_le)
open SevenLastManyEightCalls (UnderLine UnderLine.mix UnderLine.sink not_underLine_top TopServed Dim callEpochs)
open SevenLastManyEightMove (shown_eq over_or_loose)
open SevenLastManyEightLoose
open SevenLastManyEightParted
open SevenLastManyEightPartedCalls

/-! ## 1. Places -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b Ξ Y u s : ℝ} {i g : Fin n} {a : Fin m} {κ q : ℕ}

/-- A point of the ray to a signal point is at the distance `s/3` from `(b, Ξ)`. -/
theorem afterCall_dist (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (o : Own b u) (hf : Foll n u) (h1 : 1 ≤ q) (h2 : q ≤ κ) :
    (offs b (onWay b Ξ (sig n κ b Ξ u q) s).1) ^ 2 + (Ξ - (onWay b Ξ (sig n κ b Ξ u q) s).2) ^ 2 = s ^ 2 / 9 := by
  have h := (sig_point (Ξ := Ξ) hn ho hb hu o hf h1 h2).2.2.2
  rw [parted_offs_ray (SevenRowGroups.ne_zero hn ho hb)]
  have e2 : Ξ - (onWay b Ξ (sig n κ b Ξ u q) s).2 = s * (Ξ - (sig n κ b Ξ u q).2) := by
    show Ξ - (Ξ + s * ((sig n κ b Ξ u q).2 - Ξ)) = _; ring
  rw [e2]
  linear_combination s ^ 2 * h

/-- **No rows fit** within `1/4` to all followers but one, if beside every robot a follower is at `Ξ`, none is above, and all but one are at `Ξ` or on their rows for `Ξ`. -/
theorem afterCall_no_rows (at_ : ∀ i, ∃ k, k ≠ i ∧ Foll n (x k).1 ∧ (x k).2 = Ξ) (top : ∀ f, Foll n (x f).1 → (x f).2 ≤ Ξ)
    (one : ∀ f, Foll n (x f).1 → f ≠ g → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f)
    (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (kin : ∃ h h', ((Foll n (x h).1 ∧ col h = a) ∧ Foll n (x h').1 ∧ col h' = a) ∧ h ≠ h')
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f')
    (h : ∀ f, f ≠ i → Foll n (x f).1 → |(x f).2 - (Y - ((rk (palette col) (col f) : ℝ) + 1 / 2))| ≤ 1 / 4) : False := by
  obtain ⟨k, ki, hk, kΞ⟩ := at_ i
  have h0 := abs_le.1 (h k ki hk)
  rw [kΞ] at h0
  have k1 : (1 : ℝ) ≤ rk (palette col) (col k) := by exact_mod_cast rk_pos (mem_palette col k)
  have off : ∀ f, f ≠ i → f ≠ g → Foll n (x f).1 → col f = col k := fun f fi fg hf => by
    have h1 := abs_le.1 (h f fi hf)
    rcases one f hf fg with h2 | h2
    · rw [h2] at h1
      refine rk_eq_of_mem (mem_palette col f) (mem_palette col k) (le_antisymm ?_ ?_)
      · have : (rk (palette col) (col f) : ℝ) < rk (palette col) (col k) + 1 := by linarith [h1.1, h1.2, h0.1, h0.2]
        exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
      · have : (rk (palette col) (col k) : ℝ) < rk (palette col) (col f) + 1 := by linarith [h1.1, h1.2, h0.1, h0.2]
        exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    · have h2 : (x f).2 = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2) := h2
      rw [h2] at h1
      linarith [h1.1, h1.2, h0.1, h0.2]
  obtain ⟨p, p', ⟨⟨hp, pa⟩, hp', pa'⟩, np⟩ := kin
  obtain ⟨f, f', ⟨⟨hf, fa⟩, hf', fa'⟩, nf⟩ := hues
  by_cases ka : col k = a
  · have key : ∀ f, Foll n (x f).1 → col f ≠ a → f = i := fun f hf fa => by
      by_contra fi
      by_cases fg : f = g
      · have h1 := abs_le.1 (h f fi hf)
        have h2 : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) (col k) := by rw [ka]; exact_mod_cast last f hf fa
        linarith [top f hf, h1.1, h0.2]
      · exact fa ((off f fi fg hf).trans ka)
    exact nf (by rw [key f hf fa, key f' hf' fa'])
  · have key : ∀ p, Foll n (x p).1 → col p = a → p = i ∨ p = g := fun p hp pa => by
      by_contra hn
      push Not at hn
      exact ka ((off p hn.1 hn.2 hp).symm.trans pa)
    have both : ∀ f, col f ≠ a → f ≠ i ∧ f ≠ g := fun f fa => by
      rcases key p hp pa with rfl | rfl <;> rcases key p' hp' pa' with h3 | h3
      · exact absurd h3.symm np
      · exact ⟨fun q => fa (by rw [q]; exact pa), fun q => fa (by rw [q, ← h3]; exact pa')⟩
      · exact ⟨fun q => fa (by rw [q, ← h3]; exact pa'), fun q => fa (by rw [q]; exact pa)⟩
      · exact absurd h3.symm np
    exact nf ((off f (both f fa).1 (both f fa).2 hf).trans (off f' (both f' fa').1 (both f' fa').2 hf').symm)

end places

/-! ## 2. The leader `l` is on its way to the signal point for `g` -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ θ β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g j p : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v u : ℕ} {O : Finset (Fin w.1.n)}

/-- The signal point for the follower `g`, of its true rank and the level `Ξ`. -/
def AfterCallPoint (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (g : Fin w.1.n) : ℝ × ℝ :=
  sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 (rk (palette w.1.col) (w.1.col g))

/-- **The leader `l` goes to the signal point for `g`**, places and targets at the one time `t`: it is on the ray, and the point is its target.  The follower `g` is under `Ξ` and more than `1/2` above its row, with its target, and does
not rise; all other followers rest, at `Ξ` or on their rows, the nearer ones of the half of `l` on their rows, those of the half of `l'` at `Ξ`; and `l'` stands on top, with its target there or under its home line. -/
structure AfterCallWalk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' g : Fin w.1.n) (t : ℕ) : Prop where
  rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f)
  wait : Mate r α c b g ∧ (rowOf w.1.col Ξ g + 1 / 2 < (plc r α c t g).2 ∧ (plc r α c t g).2 < Ξ) ∧ rowOf w.1.col Ξ g + 1 / 2 < (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ (plc r α c t g).2
  near : ∀ k, Mate r α c b k → |(plc r α c 0 k).1 - b| < |(plc r α c 0 g).1 - b| → (plc r α c t k).2 = rowOf w.1.col Ξ k
  mate : ∀ k, Mate r α c b' k → (plc r α c t k).2 = Ξ
  top : plc r α c t l' = (b', Ξ) ∧ (tgt r α c t l' = (b', Ξ) ∨ UnderLine b' Ξ (tgt r α c t l'))
  way : ∃ s, (0 ≤ s ∧ s ≤ 1) ∧ plc r α c t l = onWay b Ξ (AfterCallPoint r α c b Ξ g) s ∧ tgt r α c t l = AfterCallPoint r α c b Ξ g

/-- The signal point is inside the base column of `l`. -/
theorem afterCall_point (D : Duo r α c e b b' l l') (hg : Mate r α c b g) :
    offs b (AfterCallPoint r α c b Ξ g).1 < 0 ∧ (AfterCallPoint r α c b Ξ g).2 < Ξ ∧ Ξ - 1 / 3 ≤ (AfterCallPoint r α c b Ξ g).2 ∧
      (offs b (AfterCallPoint r α c b Ξ g).1) ^ 2 + (Ξ - (AfterCallPoint r α c b Ξ g).2) ^ 2 = 1 / 9 :=
  sig_point D.n5 D.even (D.lead 0).1 (parted_on_col D hg.1) hg.2 hg.1.foll (rk_pos (mem_palette _ _)) (rk_le _ _)

theorem AfterCallWalk.inside (D : Duo r α c e b b' l l') (W : AfterCallWalk r α c b b' Ξ l l' g t) : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => by
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨s, ⟨s0, -⟩, h, -⟩ := W.way
    rw [h, parted_offs_ray D.b0]
    exact mul_nonpos_of_nonneg_of_nonpos s0 (afterCall_point D W.wait.1).1.le
  · rw [W.top.1]; exact (SevenOver.offs_self β).le

theorem AfterCallWalk.team (D : Duo r α c e b b' l l') (W : AfterCallWalk r α c b b' Ξ l l' g t) : Team (plc r α c t) w.1.col e := team_le D (W.inside D)

theorem AfterCallWalk.le (W : AfterCallWalk r α c b b' Ξ l l' g t) {f : Fin w.1.n} (hf : Inner w.1.n (plc r α c 0 f).1) : (plc r α c t f).2 ≤ Ξ := by
  by_cases fg : f = g
  · rw [fg]; exact W.wait.2.1.2.le
  · rcases (W.rest f hf fg).2 with h | h
    · exact h.le
    · linarith [rowOf_le w.1.col Ξ f]

/-- **No service fits before `l` stands on the point**, if the shown colour of `g` is right: `l'` on top fixes the level at `Ξ`. -/
theorem AfterCallWalk.shut (D : Duo r α c e b b' l l') (W : AfterCallWalk r α c b b' Ξ l l' g t) (short : plc r α c t l ≠ AfterCallPoint r α c b Ξ g) {cc : Fin w.1.n → Fin w.1.m} {V X : ℝ}
    (hc : ∀ j, cc j ∈ palette w.1.col) (cg : cc g = w.1.col g) : ¬ InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X := fun hI => by
  have tm := W.team D
  have hX : Ξ = X + V := congrArg Prod.snd (W.top.1.symm.trans (lead_in_service tm D.even (D.lead' t) (by rw [W.top.1]; exact (SevenOver.offs_self b').ge) hc hI))
  have hg := W.wait.1.at D t
  rcases svc_any tm (D.lead t) hg.1.foll hg.2 hI with h | h | ⟨-, h⟩
  · linarith [W.wait.2.1.2]
  · rw [cg, ← hX] at h
    have h : (plc r α c t g).2 = rowOf w.1.col Ξ g := h
    linarith [W.wait.2.1.1]
  · rw [cg, ← hX, D.column t W.wait.1.1] at h
    exact short h

/-- No rows fit then. -/
theorem AfterCallWalk.no_rows (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (three : ∀ i, ∃ k, Mate r α c b' k ∧ k ≠ i) (W : AfterCallWalk r α c b b' Ξ l l' g t) {i : Fin w.1.n} {Y : ℝ}
    (h : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → |(plc r α c t f).2 - (Y - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2))| ≤ 1 / 4) : False := by
  have tm := W.team D
  have inn : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c 0 f).1 := fun h => D.inner 0 (inner_of tm h)
  refine afterCall_no_rows (a := a) (g := g) (Ξ := Ξ) (fun i => ?_) (fun f hf => W.le (inn hf)) (fun f hf fg => (W.rest f (inn hf) fg).2) (fun f hf h => C.last f ⟨inn hf, h⟩) ?_ ?_ h
  · obtain ⟨k, hk, ki⟩ := three i
    exact ⟨k, ki, (hk.at D t).1.foll, W.mate k hk⟩
  · obtain ⟨h, h', ⟨h1, h2⟩, ne⟩ := C.kin
    exact ⟨h, h', ⟨⟨(D.inner t h1.1).foll, h1.2⟩, (D.inner t h2.1).foll, h2.2⟩, ne⟩
  · obtain ⟨h, h', ⟨h1, h2⟩, ne⟩ := C.hues
    exact ⟨h, h', ⟨⟨(D.inner t h1.1).foll, h1.2⟩, (D.inner t h2.1).foll, h2.2⟩, ne⟩

/-- No final phase fits then. -/
theorem AfterCallWalk.no_final (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (three : ∀ i, ∃ k, Mate r α c b' k ∧ k ≠ i) (W : AfterCallWalk r α c b b' Ξ l l' g t) {i : Fin w.1.n}
    {cc : Fin w.1.n → Fin w.1.m} {V X : ℝ} (cf : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) :
    ¬ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X := fun hF => by
  refine W.no_rows (i := i) (Y := X + V) D C three fun f hf h => ?_
  have h1 : |(plc r α c t f).2 - V - (X - ((rk (palette w.1.col) (cc f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hF.1 _ (Shown.mem f) h).1
  rw [cf f hf h] at h1
  rwa [show (plc r α c t f).2 - (X + V - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) = (plc r α c t f).2 - V - (X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) by ring]

/-- **Before `l` stands on the point** there is no homecoming, and no leader has a good view. -/
theorem AfterCallWalk.blind (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (three : ∀ i, ∃ k, Mate r α c b' k ∧ k ≠ i) (W : AfterCallWalk r α c b b' Ξ l l' g t)
    (short : plc r α c t l ≠ AfterCallPoint r α c b Ξ g) : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ∀ β p, Leads (plc r α c t) β p → ¬ Snd w.1.col (plc r α c t) p := by
  have hg := (W.wait.1.at D t).1
  constructor
  · rintro ⟨H', h1, -⟩
    obtain ⟨k, hk, -⟩ := three l
    linarith [h1 g hg, h1 k (hk.at D t).1, W.mate k hk, W.wait.2.1.2]
  · rintro β p hp ⟨d, hd, -, X, h⟩
    rw [← shown_eq] at h
    rcases h with h | h
    · exact W.shut D short (fun j => by split_ifs; exacts [hd, mem_palette _ _]) (ite_eq_right fun h' : g = p => hg β hp.1 (h' ▸ hp.2)) h
    · exact W.no_final (i := p) D C three (fun f hf _ => ite_eq_right hf) h

/-- **Such a state is not over**, so the theorem below takes out states of the residual that are not over already. -/
theorem AfterCallWalk.not_over (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (three : ∀ i, ∃ k, Mate r α c b' k ∧ k ≠ i) (W : AfterCallWalk r α c b b' Ξ l l' g t)
    (short : plc r α c t l ≠ AfterCallPoint r α c b Ξ g) : ¬ Over r α c t := by
  obtain ⟨hH, hS⟩ := W.blind D C three short
  rintro (h | h | ⟨H', h1, -⟩)
  · have k := h.2 (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩
    simp only [zero_mul, add_zero] at k
    refine hS b l (D.lead t) ⟨w.1.col l, mem_palette _ _, ?_⟩
    have e : (fun j => (plc r α c t j, if j = l then w.1.col l else w.1.col j)) = fun j => (plc r α c t j, w.1.col j) := by
      funext j; split_ifs with hj
      · rw [hj]
      · rfl
    rw [e]; exact k
  · have k : offs b' (plc r α c t l').1 = 2 / 5 := (h b' l' (D.lead' t)).1.1
    rw [W.top.1, show offs b' ((b', Ξ) : ℝ × ℝ).1 = 0 from SevenOver.offs_self b'] at k
    norm_num at k
  · exact hH (SevenMixed.home_x.1 ⟨H', h1⟩)

/-- **Before `l` stands on the point every follower keeps its target**: `g` too, whatever its colour is. -/
theorem AfterCallWalk.foll (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (three : ∀ i, ∃ k, Mate r α c b' k ∧ k ≠ i) (W : AfterCallWalk r α c b b' Ξ l l' g t)
    (two : ∃ k, Mate r α c b k ∧ k ≠ g) (short : plc r α c t l ≠ AfterCallPoint r α c b Ξ g) {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c 0 i).1) :
    tgt r α c (t + 1) i = tgt r α c t i := by
  have D := Op.duo
  have hi' := D.inner t hi
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact e2
  rw [e0]
  have tm := W.team D
  have hW := Op.no_wait ht
  have hB := (W.blind D C three short).1
  rcases SevenLastBadInside.gate tm hW hB hi'.foll hT with h | ⟨cc, hc, cf, X, hS⟩
  · exact h
  rcases hS with hS | hS
  swap
  · exact (W.no_final D C three cf hS).elim
  have hg := W.wait.1.at D t
  by_cases ig : i = g
  swap
  · exact (W.shut D short hc (cf g (Ne.symm ig) hg.1.foll) hS).elim
  subst ig
  rcases SevenSeenService.foll_look tm hW hB hi'.foll hT with h | home | ⟨β, p, hp, o, Y, q, k1, k2, e1, h2, -⟩
  · exact h
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a', X', V, -⟩
    · exact h
    · exact (W.no_rows (i := i) (Y := X') D C three fun f hf h => (V.others f hf h).1).elim
  exfalso
  obtain rfl := own_unique hp.1 (D.lead t).1 (tm.onCol hi'.foll) o hg.2
  obtain rfl := tm.lead_one hp (D.lead t)
  have hX : Ξ = X + (plc r α c t i).2 :=
    congrArg Prod.snd (W.top.1.symm.trans (lead_in_service tm D.even (D.lead' t) (by rw [W.top.1]; exact (SevenOver.offs_self b').ge) hc hS))
  have XY := partedCalls_level tm D.even hp hc hS ⟨hi'.foll, o⟩ k1 k2 e1
  obtain ⟨s, ⟨s0, s1⟩, e3, -⟩ := W.way
  have pt := afterCall_point (Ξ := Ξ) D W.wait.1
  have sp := sig_point (Ξ := Y) D.n5 D.even hp.1 (tm.onCol hi'.foll) o hi'.foll k1 k2
  have low : (plc r α c t p).2 ≤ Ξ := by rw [e3]; show Ξ + s * (_ - Ξ) ≤ Ξ; nlinarith [pt.2.1]
  obtain ⟨k, hk, ki⟩ := two
  have hk' := hk.at D t
  have eY : Y = Ξ := by
    have h3 := sp.2.2.1
    rw [← e1] at h3
    rcases h2 k hk'.1.foll hk'.2 ki with h4 | h4 <;> rcases (W.rest k hk.1 ki).2 with h5 | h5
    · rw [← h4, h5]
    · linarith [rowOf_le w.1.col Ξ k]
    · linarith [rowOf_le w.1.col Y k]
    · have h6 : (plc r α c t k).2 = Y - ((rk (palette w.1.col) (w.1.col k) : ℝ) + 1 / 2) := h4
      have h7 : (plc r α c t k).2 = Ξ - ((rk (palette w.1.col) (w.1.col k) : ℝ) + 1 / 2) := h5
      linarith
  have h3 := sp.2.2.2
  rw [eY] at h3 e1
  rw [← e1, e3] at h3
  have h4 := afterCall_dist (Ξ := Ξ) (s := s) D.n5 D.even hp.1 (parted_on_col D W.wait.1.1) W.wait.1.2 W.wait.1.1.foll (rk_pos (mem_palette w.1.col i)) (rk_le (palette w.1.col) _)
  have h5 : s ^ 2 / 9 = 1 / 9 := h4.symm.trans h3
  have h6 : s = 1 := by nlinarith
  exact short (by rw [e3, h6, onWay_one])

/-- **One event** before `l` stands on the point: it is still on its way, or there; or `l'` has left the top. -/
theorem AfterCallWalk.next (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (three : ∀ i, ∃ k, Mate r α c b' k ∧ k ≠ i) (W : AfterCallWalk r α c b b' Ξ l l' g t)
    (two : ∃ k, Mate r α c b k ∧ k ≠ g) (short : plc r α c t l ≠ AfterCallPoint r α c b Ξ g) :
    AfterCallWalk r α c b b' Ξ l l' g (t + 1) ∨ Dim r α c b' Ξ l' (t + 1) := by
  have D := Op.duo
  have keep : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → tgt r α c (t + 1) f = tgt r α c t f := fun hf => W.foll Op ht C three two short hf
  have go : ∀ i, ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) γ := fun i => by
    rcases D.one t i with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
    · exact ⟨γ, g0, g1, e1⟩
    · exact ⟨0, le_rfl, zero_le_one, by rw [e1]; unfold partWay; simp⟩
  have still : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → plc r α c (t + 1) f = plc r α c t f := fun f hf fg => by
    obtain ⟨γ, -, -, h⟩ := go f
    rw [h, (W.rest f hf fg).1, mix_self]
  have rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c (t + 1) f = plc r α c (t + 1) f ∧ ((plc r α c (t + 1) f).2 = Ξ ∨ (plc r α c (t + 1) f).2 = rowOf w.1.col Ξ f) :=
    fun f hf fg => by rw [still f hf fg, keep hf]; exact W.rest f hf fg
  obtain ⟨mg, ⟨g1, g2⟩, g3, g4⟩ := W.wait
  have hw : (rowOf w.1.col Ξ g + 1 / 2 < (plc r α c (t + 1) g).2 ∧ (plc r α c (t + 1) g).2 < Ξ) ∧ rowOf w.1.col Ξ g + 1 / 2 < (tgt r α c (t + 1) g).2 ∧
      (tgt r α c (t + 1) g).2 ≤ (plc r α c (t + 1) g).2 := by
    obtain ⟨γ, c0, c1, h⟩ := go g
    have h : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + γ * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [h]; rfl
    have h1 := mix_ge c0 c1 g4 le_rfl
    have h2 := mix_le c0 c1 le_rfl g4
    rw [keep mg.1, h]
    exact ⟨⟨g3.trans_le h1, h2.trans_lt g2⟩, g3, h1⟩
  have mate : ∀ k, Mate r α c b' k → k ≠ g := fun k hk h => by
    have := W.mate k hk
    rw [h] at this; linarith
  have mate' : ∀ k, Mate r α c b' k → (plc r α c (t + 1) k).2 = Ξ := fun k hk => by rw [still k hk.1 (mate k hk)]; exact W.mate k hk
  have walk : plc r α c (t + 1) l' = (b', Ξ) → (tgt r α c (t + 1) l' = (b', Ξ) ∨ UnderLine b' Ξ (tgt r α c (t + 1) l')) → AfterCallWalk r α c b b' Ξ l l' g (t + 1) := fun h1 h2 => by
    refine ⟨rest, ⟨mg, hw⟩, fun k hk nk => ?_, mate', ⟨h1, h2⟩, ?_⟩
    · rw [still k hk.1 fun h => by rw [h] at nk; exact lt_irrefl _ nk]; exact W.near k hk nk
    · obtain ⟨s, ⟨s0, s1⟩, e1, e2⟩ := W.way
      obtain ⟨γ, c0, c1, h⟩ := go l
      refine ⟨s + γ * (1 - s), ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
      · rw [h, e1, e2]
        refine Prod.ext ?_ ?_
        · show b + s * (_ - b) + γ * (_ - (b + s * (_ - b))) = b + (s + γ * (1 - s)) * (_ - b); ring
        · show Ξ + s * (_ - Ξ) + γ * (_ - (Ξ + s * (_ - Ξ))) = Ξ + (s + γ * (1 - s)) * (_ - Ξ); ring
      · rcases D.one t l with ⟨-, -, -, -, h⟩ | ⟨-, h, -, -⟩
        · rw [h]; exact e2
        · exact absurd (h.symm.trans e2) short
  obtain ⟨t1, t2⟩ := W.top
  rcases D.one t l' with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rcases t2 with t2 | t2
    · exact .inl (walk (by rw [e1, t1, t2, mix_self]) (.inl (by rw [e2]; exact t2)))
    rcases c0.eq_or_lt with rfl | c0
    · exact .inl (walk (by rw [e1, t1]; unfold partWay; simp) (.inr (by rw [e2]; exact t2)))
    refine .inr ⟨⟨?_, by rw [e2]; exact t2⟩, fun k hk => ⟨mate' k hk, by rw [(rest k hk.1 (mate k hk)).1]; exact mate' k hk⟩, fun f hf => ?_, g, fun f hf fg => ?_⟩
    · rw [e1, t1]
      refine .mix D.b0' ?_ t2 c0 c1
      show 0 ≤ offs b' b' ∧ Ξ ≤ Ξ + min (offs b' b') (2 / 5) / 4
      rw [SevenOver.offs_self]; norm_num
    · by_cases fg : f = g
      · subst fg; exact ⟨⟨by linarith [hw.1.1], hw.1.2.le⟩, by linarith [hw.2.1], hw.2.2.trans hw.1.2.le⟩
      · have h := rest f hf fg
        have h1 := rowOf_le w.1.col Ξ f
        rw [h.1]
        rcases h.2 with h | h <;> rw [h] <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have h := rest f hf fg
      exact ⟨by rw [h.1], h.2⟩
  · obtain ⟨hH, hS⟩ := W.blind D C three short
    obtain ⟨h1, h2⟩ := D.bad_mono hl ⟨hH, hS b' l' (D.lead' t)⟩
    refine .inl (walk (by rw [e1]; exact t1) ?_)
    rw [t1] at h1 h2
    have h1 : min (2 / 5) (offs b' b') ≤ _ := h1
    have h2 : _ ≤ Ξ := h2
    rw [SevenOver.offs_self, min_eq_right (by norm_num)] at h1
    by_cases h3 : (tgt r α c (t + 1) l').2 < Ξ + min (offs b' (tgt r α c (t + 1) l').1) (2 / 5) / 4
    · exact .inr ⟨h1, h3⟩
    left
    have h4 : (0 : ℝ) ≤ min (offs b' (tgt r α c (t + 1) l').1) (2 / 5) := le_min h1 (by norm_num)
    have h5 : min (offs b' (tgt r α c (t + 1) l').1) (2 / 5) = 0 := by linarith [not_lt.1 h3]
    have h6 : offs b' (tgt r α c (t + 1) l').1 = 0 := by
      rcases min_choice (offs b' (tgt r α c (t + 1) l').1) (2 / 5) with h | h <;> rw [h] at h5
      · exact h5
      · norm_num at h5
    exact Prod.ext (SevenReturns.offs_inj D.b0' (by rw [h6, SevenOver.offs_self])) (by show _ = Ξ; linarith [not_lt.1 h3])

/-- **When `l` stands on the point**, the state would be a service in order, were the target of `l'` on top. -/
theorem AfterCallWalk.arrived (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (W : AfterCallWalk r α c b b' Ξ l l' g t) (there : plc r α c t l = AfterCallPoint r α c b Ξ g) :
    Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', Ξ)) Ξ := by
  have tm := W.team D
  have inn : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c 0 f).1 := fun h => D.inner 0 (inner_of tm h)
  have up : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → Function.update (tgt r α c t) l' (b', Ξ) f = tgt r α c t f := fun h => Function.update_of_ne (parted_not_lead D h).2 _ _
  have ne : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
  have ul : Function.update (tgt r α c t) l' (b', Ξ) l = plc r α c t l := by
    obtain ⟨-, -, -, h⟩ := W.way
    rw [Function.update_of_ne ne, h, there]
  have hg := W.wait.1.at D t
  have sg : plc r α c t l = signalFor w.1.col (plc r α c t) b Ξ g := by rw [there]; unfold AfterCallPoint signalFor; rw [D.column t W.wait.1.1]
  have pt := afterCall_point (Ξ := Ξ) D W.wait.1
  have gr := W.wait.2
  refine ⟨.inl ⟨⟨?_, fun f hf => ?_, fun β p hp => ?_⟩, fun β p hp => ?_⟩, fun β p hp _ hβ => ?_⟩
  · obtain ⟨h, h', ⟨h1, h2⟩, ne⟩ := C.hues
    exact ⟨h, h', (D.inner t h1.1).foll, (D.inner t h2.1).foll, ne⟩
  · rw [up (inn hf)]
    refine ⟨SevenLastManyEightCalls.target_on_column D (inn hf) t, ?_⟩
    by_cases fg : f = g
    · subst fg
      exact .inr ⟨by linarith [gr.2.1], gr.2.2, gr.1.2.le, b, l, D.lead t, hg.2, sg, ul⟩
    · exact .inl (W.rest f (inn hf) fg)
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨g, hg.1.foll, hg.2, 1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, by rw [onWay_one]; exact sg, by rw [onWay_one, ul]; exact sg,
        fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · obtain ⟨f, hf, hfo, -⟩ := tm.served_ne hp.1 p
      exact ⟨f, hf, hfo, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero]; exact W.top.1, by rw [onWay_zero, Function.update_self],
        fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h : OrdAt w.1.col (plc r α c t) β Ξ (plc r α c t p) := by
        rw [sg, ← onWay_one β Ξ (signalFor w.1.col (plc r α c t) β Ξ g)]
        refine ordAt_ray tm hp.1 hg.1.foll hg.2 zero_le_one le_rfl fun _ k hk ok nk => W.near k (Mate.of D ⟨inner_of tm hk, ok⟩) ?_
        rwa [D.column t (inn hk), D.column t W.wait.1.1] at nk
      rw [ul]; exact ⟨h, h⟩
    · rw [Function.update_self, W.top.1]; exact ⟨ordAt_base tm hp.1, ordAt_base tm hp.1⟩
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := pt.1
      rw [← there, hβ, SevenOver.offs_self] at h
      exact absurd h (lt_irrefl _)
    · rw [W.top.1]; exact Service.row_card_le _ _

/-- **After `l'` has left the top** the start is over in time. -/
theorem afterCall_dim_ends (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (three : ∀ i, ∃ k, Mate r α c b' k ∧ k ≠ i) (M : Dim r α c b' Ξ l' s)
    (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have dim : ∀ t, s ≤ t → t ≤ T → Dim r α c b' Ξ l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => M
    | succ t ht ih => exact fun hT => (ih (by omega)).next Op (by omega) C three
  obtain ⟨k, hk, -⟩ := three l
  have m1 := min_le_right (offs b' (plc r α c s l').1) (2 / 5)
  have m2 := min_le_right (offs b' (tgt r α c s l').1) (2 / 5)
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := k) (y := Ξ) (F := Ξ - (palette w.1.col).card - 1 / 2) D Op.frame hH hN hJ hk.1
    ⟨fun τ h1 h2 => ((dim τ h1 h2).blind D C three).1, fun τ h1 h2 => ((dim τ h1 h2).blind D C three).2.not_snd D l',
      fun τ h1 h2 i hi => by
        have h3 := ((dim τ h1 h2).band i (D.inner 0 hi)).1.1
        have h4 : rowOf w.1.col Ξ i = Ξ - ((rk (palette w.1.col) (w.1.col i) : ℝ) + 1 / 2) := rfl
        have h5 : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
        linarith,
      fun τ h1 h2 => (dim τ h1 h2).mate k hk⟩
    ⟨by linarith [M.under.1.2, hH.1], by linarith [M.under.2.2, hH.1]⟩ hE
  exact Op.opn u₀ h1 h2

/-- **The way of `l` to the signal point for `g` ends the start in time**, for `g` of any colour. -/
theorem AfterCallWalk.ends (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (three : ∀ i, ∃ k, Mate r α c b' k ∧ k ≠ i) (two : ∃ k, Mate r α c b k ∧ k ≠ g)
    (W : AfterCallWalk r α c b b' Ξ l l' g s) (hE : r.EpochsBetween (1 + restEpochs J N) s T) : False := by
  have D := Op.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨-, -, -, aim⟩ := W.way
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E l
  rw [aim] at v4
  have stop : ∀ t, t ≤ v → AfterCallWalk r α c b b' Ξ l l' g t → plc r α c t l ≠ AfterCallPoint r α c b Ξ g := fun t ht W there => by
    have h := W.arrived D C there
    rcases W.top.2 with k | k
    · rw [← k, Function.update_eq_self] at h
      exact Op.opn t (by omega) (parted_over_of_order D ⟨W.team D, h⟩)
    · exact TopServed.ends Op hH hN hJ C three ⟨W.top.1, k, W.team D, h, W.mate⟩ (epochs_earlier (by omega) hE)
  have run : ∀ t, s ≤ t → t ≤ v → AfterCallWalk r α c b b' Ξ l l' g t ∨ Dim r α c b' Ξ l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl W
    | succ t ht ih =>
      intro hT
      rcases ih (by omega) with h | h
      · exact h.next Op (by omega) C three two (stop t (by omega) h)
      · exact .inr (h.next Op (by omega) C three)
  rcases run v v1 le_rfl with h | h
  · exact stop v le_rfl h v4
  · obtain ⟨u₁, h1, h2⟩ := epochs_add 1 hE
    exact afterCall_dim_ends Op hH hN hJ C three h (epochs_earlier (by have := epochs_le h1; omega) h2)

/-! ## 3. The part of case 3a that is over -/

/-- **Case 3a with a free other half**, a condition on the state at `v`: `g` is the only follower of `O`; the target of `l` is the signal point for `g`; `l'` is, with its target, not strictly inside its base column (it may be in `O`);
and every follower of the half of `l'` stands at `Ξ`. -/
def AfterCallAlone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) (g : Fin w.1.n) : Prop :=
  (∀ f ∈ O, Inner w.1.n (plc r α c 0 f).1 → f = g) ∧ tgt r α c v l = signalFor w.1.col (plc r α c v) b Ξ g ∧
    (0 ≤ offs b' (plc r α c v l').1 ∧ 0 ≤ offs b' (tgt r α c v l').1) ∧ ∀ k, Mate r α c b' k → (plc r α c v k).2 = Ξ

/-- **Such a departure is a way to the signal point for `g`**, or `l'` has left the top. -/
theorem AfterCallAlone.walk (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g) (A : AfterCallAlone r α c b b' Ξ l l' O v g) :
    AfterCallWalk r α c b b' Ξ l l' g v ∨ Dim r α c b' Ξ l' v := by
  obtain ⟨only, aim, ⟨o1, o2⟩, mate⟩ := A
  obtain ⟨hg, ⟨mg, hi, hi'⟩, pl, lt⟩ := dn
  have hb := (D.lead v).1
  have hgv := mg.at D v
  have aim' : tgt r α c v l = AfterCallPoint r α c b Ξ g := by rw [aim]; unfold AfterCallPoint signalFor; rw [D.column v mg.1]
  have pt := afterCall_point (Ξ := Ξ) D mg
  have ne : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
  have hl : l ∉ O := fun h => by
    have := (V.lead.1 h).1
    rw [aim'] at this; linarith [pt.1]
  obtain ⟨tm, hC⟩ := V.row
  have sp : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → (PartedSpot r α c b b' Ξ l l' O v f).1 = (plc r α c v f).1 := fun hf => (parted_spot_foll D hf).1
  have ff : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → Foll w.1.n (PartedSpot r α c b b' Ξ l l' O v f).1 := fun hf => by rw [sp hf]; exact (D.inner v hf).foll
  have es : ∀ {f} β, Inner w.1.n (plc r α c 0 f).1 → signalFor w.1.col (PartedSpot r α c b b' Ξ l l' O v) β Ξ f = signalFor w.1.col (plc r α c v) β Ξ f := fun β hf => by
    unfold signalFor; rw [sp hf]
  have own : ∀ {f}, Mate r α c b f → Own b (PartedSpot r α c b b' Ξ l l' O v f).1 := fun hf => by rw [sp hf.1]; exact (hf.at D v).2
  have out : ∀ {f}, f ∉ O → PartedSpot r α c b b' Ξ l l' O v f = plc r α c v f ∧ PartedAim r α c b b' Ξ l l' O v f = tgt r α c v f := fun h => by
    unfold PartedSpot PartedAim; exact ⟨ite_eq_right h, ite_eq_right h⟩
  obtain ⟨S, Ao⟩ : Serve w.1.col (PartedSpot r α c b b' Ξ l l' O v) (PartedAim r α c b b' Ξ l l' O v) Ξ ∧ Ord w.1.col (PartedSpot r α c b b' Ξ l l' O v) (PartedAim r α c b b' Ξ l l' O v) Ξ := by
    rcases hC.1 with h | F'
    · exact h
    exfalso
    have h1 := (abs_le.1 (F'.foll g (ff mg.1)).2.1).2
    unfold gap at h1
    rw [(parted_spot_foll D mg.1).2 hg] at h1
    linarith [rowOf_le w.1.col Ξ g]
  have ldl : Leads (PartedSpot r α c b b' Ξ l l' O v) b l := ⟨hb, by rw [(out hl).1]; exact (D.lead v).2⟩
  -- two rays of the half of `l` meet only on top
  have same : ∀ {f} {s : ℝ}, Mate r α c b f → 0 ≤ s → s ≤ 1 → tgt r α c v l = onWay b Ξ (signalFor w.1.col (plc r α c v) b Ξ f) s → 1 = s ∧ g = f := fun {f s} hf s0 s1 h => by
    refine ray_one (Ξ := Ξ) tm hb (ff mg.1) (own mg) (ff hf.1) (own hf) one_pos le_rfl s0 s1 ?_
    rw [es b mg.1, es b hf.1, onWay_one, ← h, aim]
  -- the other followers
  have rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c v f = plc r α c v f ∧ ((plc r α c v f).2 = Ξ ∨ (plc r α c v f).2 = rowOf w.1.col Ξ f) := fun f hf fg => by
    have fO : f ∉ O := fun h => fg (only f h hf)
    have h := (S.foll f (ff hf)).2
    rw [(out fO).1, (out fO).2] at h
    refine h.resolve_right ?_
    rintro ⟨-, -, -, β, q, hq, oq, h1, h2⟩
    have oq : Own β (PartedSpot r α c b b' Ξ l l' O v f).1 := by rw [sp hf]; exact oq
    have sg := sig_point (Ξ := Ξ) D.n5 D.even hq.1 (tm.onCol (ff hf)) oq (ff hf) (rk_pos (mem_palette w.1.col f)) (rk_le (palette w.1.col) _)
    have h1 : PartedSpot r α c b b' Ξ l l' O v q = sig w.1.n (palette w.1.col).card β Ξ (PartedSpot r α c b b' Ξ l l' O v f).1 (rk (palette w.1.col) (w.1.col f)) := h1
    rw [← h1] at sg
    rcases Settle.inner_or D.n5 (D.cells 0) q with iq | ⟨β', iq⟩
    · exact inner_of tm (ff iq) β hq.1 hq.2
    rcases D.third iq with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · obtain rfl : β = b := wide_unique D.n5 hq.1 hb hq.2 ldl.2
      rw [(out hl).1, (out hl).2] at h2
      rw [(out hl).1] at h1
      refine fg (same (s := 1) (Mate.of D ⟨D.inner v hf, by rw [← sp hf]; exact oq⟩) zero_le_one le_rfl ?_).2.symm
      rw [onWay_one, h2, h1, ← es β hf]; rfl
    · by_cases qO : q ∈ O
      · have h3 : PartedSpot r α c b b' Ξ l q O v q = (b', Ξ) := by unfold PartedSpot PartedTop; rw [ite_eq_left qO, ite_eq_right ne.symm, ite_eq_left rfl]
        have := sg.2.1
        rw [h3] at this
        exact lt_irrefl _ this
      · rw [(out qO).1] at sg
        obtain rfl : β = b' := wide_unique D.n5 hq.1 (D.lead' v).1 (by have := hq.2; rwa [(out qO).1] at this) (D.lead' v).2
        linarith [sg.1]
  have mate_ne : ∀ k, Mate r α c b' k → k ≠ g := fun k hk h => by have := mate k hk; rw [h] at this; linarith
  obtain ⟨γ, c0, c1, y, -⟩ := V.height D hg mg.1
  have fall : (tgt r α c v g).2 ≤ (plc r α c v g).2 := by rw [y]; nlinarith
  -- the leader `l`
  obtain ⟨f, s, s', mf, ⟨⟨s0, s1⟩, s0', s1'⟩, e1, e2, -⟩ := (V.symm D).ray D.symm hl
  obtain ⟨-, rfl⟩ := same mf s0' s1' e2
  have eS : signalFor w.1.col (plc r α c v) b Ξ g = AfterCallPoint r α c b Ξ g := aim.symm.trans aim'
  have walk : plc r α c v l' = (b', Ξ) → (tgt r α c v l' = (b', Ξ) ∨ UnderLine b' Ξ (tgt r α c v l')) → AfterCallWalk r α c b b' Ξ l l' g v := fun h1 h2 => by
    refine ⟨rest, ⟨mg, ⟨hi, pl⟩, hi', fall⟩, fun k hk nk => ?_, mate, ⟨h1, h2⟩, s, ⟨s0, s1⟩, by rw [e1, eS], aim'⟩
    have kg : k ≠ g := fun h => by rw [h] at nk; exact lt_irrefl _ nk
    have h := (Ao b l ldl).2 g (ff mg.1) (own mg) 1 one_pos le_rfl (by rw [onWay_one, (out hl).2, es b mg.1]; exact aim) k (ff hk.1) (own hk)
      (by rw [sp hk.1, sp mg.1, D.column v hk.1, D.column v mg.1]; exact nk)
    rwa [(out fun h => kg (only k h hk.1)).1] at h
  by_cases hl' : l' ∈ O
  · have under := V.lead.2 hl'
    obtain ⟨-, γ, c0, c1, h⟩ := V.way l' hl'
    have ht : PartedTop r α c b b' Ξ l l' v l' = (b', Ξ) := by unfold PartedTop; rw [ite_eq_right ne.symm, ite_eq_left rfl]
    rw [ht] at h
    rcases c0.eq_or_lt with rfl | c0
    · exact .inl (walk (by rw [h]; unfold partWay; simp) (.inr under))
    refine .inr ⟨⟨?_, under⟩, fun k hk => ⟨mate k hk, by rw [(rest k hk.1 (mate_ne k hk)).1]; exact mate k hk⟩, fun f hf => ?_, g, fun f hf fg => ?_⟩
    · rw [h]
      refine .mix D.b0' ?_ under c0 c1
      show 0 ≤ offs b' b' ∧ Ξ ≤ Ξ + min (offs b' b') (2 / 5) / 4
      rw [SevenOver.offs_self]; norm_num
    · by_cases fg : f = g
      · subst fg; exact ⟨⟨by linarith, pl.le⟩, by linarith, lt.le⟩
      · have h := rest f hf fg
        have h1 := rowOf_le w.1.col Ξ f
        rw [h.1]
        rcases h.2 with h | h <;> rw [h] <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have h := rest f hf fg
      exact ⟨by rw [h.1], h.2⟩
  · obtain ⟨f', q, q', mf', ⟨⟨q0, -⟩, q0', -⟩, e3, e4, -⟩ := V.ray D hl'
    have h3 := (afterCall_point (Ξ := Ξ) D.symm mf').1
    have eS' : signalFor w.1.col (plc r α c v) b' Ξ f' = AfterCallPoint r α c b' Ξ f' := by unfold AfterCallPoint signalFor; rw [D.column v mf'.1]
    rw [eS'] at e3 e4
    rw [e3, parted_offs_ray D.b0'] at o1
    rw [e4, parted_offs_ray D.b0'] at o2
    have z1 : q = 0 := by nlinarith
    have z2 : q' = 0 := by nlinarith
    rw [z1, onWay_zero] at e3
    rw [z2, onWay_zero] at e4
    exact .inl (walk e3 (.inl e4))

/-- **Case 3a with a free other half is over in time**, for a follower `g` of any colour, girt team or not. -/
theorem AfterCallAlone.ends (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (A : AfterCallAlone r α c b b' Ξ l l' O v g) (hE : r.EpochsBetween (1 + restEpochs J N) v T) : False := by
  have D := Op.duo
  have tm := V.row.1
  have half : ∀ {β}, Base w.1.n β → ∀ i, ∃ k, Mate r α c β k ∧ k ≠ i := fun {β} hβ i => by
    obtain ⟨f, f', ne, fi, fi', ⟨hf, of⟩, hf', of'⟩ := others_of tm D.even n8 hβ i
    have key : ∀ {f}, Foll w.1.n (PartedSpot r α c b b' Ξ l l' O v f).1 → Own β (PartedSpot r α c b b' Ξ l l' O v f).1 → Mate r α c β f := fun {f} hf of => by
      rcases Settle.inner_or D.n5 (D.cells 0) f with h | ⟨β', h⟩
      · exact Mate.of D ⟨D.inner v h, by rw [← (parted_spot_foll D h).1]; exact of⟩
      exfalso
      have h1 := inner_of tm hf
      have hs : (PartedSpot r α c b b' Ξ l l' O v f).1 = β' ∨ PartedSpot r α c b b' Ξ l l' O v f = plc r α c v f := by
        unfold PartedSpot
        split_ifs
        · left
          unfold PartedTop
          rcases D.third h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [ite_eq_left rfl]
          · have ne : l ≠ f := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
            rw [ite_eq_right ne.symm, ite_eq_left rfl]
        · exact .inr rfl
      rcases hs with hs | hs
      · refine hf β' h.1 ?_
        rw [hs]; unfold Near; norm_num
      · rw [hs] at h1
        exact D.inner 0 h1 β' h.1 h.2
    exact ⟨f, key hf of, fi⟩
  rcases A.walk D V dn with W | M
  · exact W.ends Op hH hN hJ C (half (D.lead' 0).1) (half (D.lead 0).1 g) hE
  · obtain ⟨u, h1, h2⟩ := epochs_add 1 hE
    obtain ⟨u', h3, h4⟩ := epochs_add 1 h2
    exact afterCall_dim_ends Op hH hN hJ C (half (D.lead' 0).1) M (epochs_earlier ((epochs_le h1).trans (epochs_le h3)) h4)

/-! ## 4. The smaller residual, and the join -/

/-- **Case 3 without the part that is over**: for the other leader `p'` with its base `β'`, `AfterCallAlone` does not hold. -/
def AfterCallThree (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) (β : ℝ) (p g : Fin w.1.n) : Prop :=
  PartedCallsThree r α c Ξ a O v β p g ∧ ∀ β' p', PartedCallsLead b b' l l' β' p' → p' ≠ p → ¬ AfterCallAlone r α c β β' Ξ p p' O v g

/-- **What the excluded part leaves of case 3**, read: another follower has an old target; or the target of `l` is not the signal point for `g` (3b, 3c); or `l'` or its target is strictly inside; or a follower of the half of `l'` is not at `Ξ`. -/
theorem afterCall_read (h : ¬ AfterCallAlone r α c b b' Ξ l l' O v g) :
    (∃ f ∈ O, Inner w.1.n (plc r α c 0 f).1 ∧ f ≠ g) ∨ tgt r α c v l ≠ signalFor w.1.col (plc r α c v) b Ξ g ∨ (offs b' (plc r α c v l').1 < 0 ∨ offs b' (tgt r α c v l').1 < 0) ∨
      ∃ k, Mate r α c b' k ∧ (plc r α c v k).2 ≠ Ξ := by
  by_contra no
  push Not at no
  exact h ⟨no.1, no.2.1, no.2.2.1, no.2.2.2⟩

/-- **What is left at a departure `v`**: as `PartedCallsRest` of task 7892, with `AfterCallThree` in place of `PartedCallsThree`. -/
def AfterCallRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v T : ℕ) : Prop :=
  (∀ θ, H - 1 / 4 < θ → ¬ LooseGuards r α c θ a v) ∨ PartedCallsTwo r α c b b' Ξ l l' O v ∨
    (∃ β p g, PartedCallsLead b b' l l' β p ∧ AfterCallThree r α c b b' Ξ a l l' O v β p g ∧ ∀ θ, H - 1 / 4 < θ → LooseGuards r α c θ a v → PartedCallsLater r α c Ξ θ a v T β p g) ∨
    (∃ h, PartedCallsFour r α c Ξ O v h ∧ ∀ β p j, PartedCallsLead b b' l l' β p → PartedCallsHigh r α c Ξ β v j → (plc r α c v j).2 ≤ Ξ → (tgt r α c v j).2 ≤ Ξ →
      ∀ θ, H - 1 / 4 < θ → LooseGuards r α c θ a v → PartedCallsLater r α c Ξ θ a v T β p j) ∨
    ∃ g, PartedCallsFive r α c H Ξ a O v g

/-- The new residual is contained in the old one. -/
theorem AfterCallRest.old (h : AfterCallRest r α c b b' H Ξ a l l' O v T) : PartedCallsRest r α c b b' H Ξ a l l' O v T :=
  h.imp id (Or.imp id (Or.imp (fun ⟨β, p, g, h1, h2, h3⟩ => ⟨β, p, g, h1, h2.1, h3⟩) id))

/-- **Case 3 in time**, in a start that stays open: `AfterCallAlone` does not hold. -/
theorem afterCall_three (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hp : PartedCallsLead b b' l l' β p)
    (h : PartedCallsThree r α c Ξ a O v β p g) (hE : r.EpochsBetween (1 + restEpochs J N) v T) : AfterCallThree r α c b b' Ξ a l l' O v β p g := by
  refine ⟨h, fun β' p' hp' ne A => ?_⟩
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ne rfl
  · exact A.ends Op n8 hH hN hJ C V h.1 hE
  · exact A.ends Op.symm n8 hH.symm hN hJ C.symm (V.symm Op.duo) h.1 hE
  · exact ne rfl

/-- **The residual**: as `PartedCallsLeft` of task 7892, with `AfterCallRest`. -/
def AfterCallLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
    AfterCallRest r α c b b' H Ξ a l l' O v T

/-- **Containment**: the new residual implies the one of task 7892. -/
theorem AfterCallLeft.old (h : AfterCallLeft r α c b b' H Ξ a e l l' s t T) : PartedCallsLeft r α c b b' H Ξ a e l l' s t T := by
  obtain ⟨h1, u, v, O, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, u, v, O, h2, h3, h4, h5, h6.old⟩

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callEpochs` epochs, or in the first two epochs a leader calls and `AfterCallLeft` holds. -/
theorem afterCall_over_or (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callEpochs J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ AfterCallLeft r α c b b' H Ξ a e l l' s t T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have Op : Opn r α c e b b' l l' T := ⟨D, hF, by push Not at hO; exact hO⟩
  obtain ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V⟩ := (over_or_loose D n8 hF hH hN hJ C S F hk hE).resolve_left hO
  obtain ⟨u, hE₀, hE⟩ := epochs_add 1 hE
  obtain ⟨T', hE₁, hE₂⟩ := epochs_add _ hE
  obtain ⟨u', E, hu⟩ := epochs_earlier h2.le hE₀
  have hu : u' ≤ u := hu
  have top := V.move.call.early.top
  obtain ⟨f, hf, of⟩ := V.move.old
  obtain ⟨q, qu, W⟩ := LooseOff.of D C top ⟨f, of⟩ E
  obtain ⟨hl, hl'⟩ := lead_of_loose D V
  have W' := PartedOff.of D C F' top W ⟨f, hf, of⟩ hl hl'
  have hE₂ := epochs_earlier (by have := epochs_le hE₁; omega : q ≤ T') hE₂
  have hE₃ : r.EpochsBetween (1 + restEpochs J N) q T :=
    epochs_earlier (qu.trans hu) (epochs_fewer hE (by unfold SevenLastManyEightAligned.lateEpochs darkEpochs; omega))
  have P := parted_state_of_off Op hH hN hJ C W' hE₂
  refine .inr ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V.move, u', q, _, E, ⟨W.after, qu⟩, P, W', ?_⟩
  exact (partedCalls_rest Op hH hN hJ C P W' h3.2 hE₂).imp id (Or.imp id (Or.imp (fun ⟨β, p, g, k1, k2, k3⟩ => ⟨β, p, g, k1, afterCall_three Op n8 hH hN hJ C W' k1 k2 hE₃, k3⟩) id))

/-- **The join, from a rest**, `n ≥ 8`: as `partedCalls_over_or_never`, with `AfterCallLeft` in place of `PartedCallsLeft`. -/
theorem afterCall_over_or_never (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callEpochs J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ AfterCallLeft r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (partedCalls_over_or_never D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (afterCall_over_or D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs

end SevenLastManyEightAfterCall
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
