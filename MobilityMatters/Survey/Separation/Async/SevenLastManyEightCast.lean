module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCalls

/-!
# Even teams, C1 with three or more colours: colours outside `Cast`, for followers that are close together

Hub task 7848, after 7840 (`SevenLastManyEightCalls.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: for colours outside `Cast`, among them leaders of different colours, the start is over in time
from the state `Bunch` with all followers at rest.  That a run from `EightLeft` reaches such a state is NOT proved, and in simulated runs it is rare.**

## The colours: `Graded`

Leave out any robot `i` and any `g`: some follower `k` is left, and some follower `f ≠ i` (it may be `g`) has a colour of lower rank than `k`.  **Nothing is asked of the leaders.**

* It holds for the colours of `Cast` (`graded_of_cast`); if no colour is worn by all followers but two (`graded_of_spread`); and if three followers wear one colour and two others lower ones (`graded_of_top`).
* **First pattern: leaders of different colours.**  It is taken first because `call_ends` (task 7840) uses `Cast` only through the colours of the followers, so it carries over with one new lemma, `shut_graded`; and because it is the only pattern
  outside `Cast` in the simulated states below.
* **Second pattern: fewer than two followers of the colour of the leaders**, none included, or a colour of the leaders that is not the last.  The same theorems hold.  So do they for other followers of one colour, if three followers have the
  last colour and two or more a lower one.
* By hand, with no theorem: for `n = 8` it fails exactly if some colour is worn by four or more followers and at most one follower wears a lower one, for instance ranks `2 2 2 2 1 3`.

## The state: `Bunch`

`Bunch` at `H`: places and targets of all followers are in `[H - 1, H + 1/2)`, and in `[H, H + 1/2)` for all but at most one.  It takes the place of `Sinks`; the followers need not head for one height.

* In a view that changes the height of a follower, or in a final phase, all other followers are within `1/4` of their rows.  For `k`, `f` of `Graded` this puts `f` at least `1/2` above `k` (`Bunch.apart`).  So followers keep their targets
  (`Bunch.keep`), and a good view of a leader shows everybody at one height with both leaders on top (`Bunch.view`).
* So the state lasts until a leader calls (`bunch_lasts`), after one epoch all followers rest (`bunch_rests`), and without a call the start is over in time (`bunch_quiet_ends`).
* At a call at the height `Ξ` with all followers at rest, let `l'` leave the top.  All followers but one are at `Ξ` or on their rows and none is above `Ξ`.  If `k` is on its row, no final phase fits a follower at `Ξ`; if `k` is at `Ξ`, then `f`
  would be above `Ξ` (`shut_graded`).  The rest is as in task 7840.

## Which patterns occur at a first last step from `EightLeft`

**Computation, evidence and no proof** (exact arithmetic, rules of the revision, `n = 8`, about two CPU-minutes for all runs).  The scripted runs of task 7805, over all colourings, reach C1 in 308 states with three colours and in 5944 with four.
These scripts are one family of runs; whether `RemainsMany` holds in the states was not checked.

| Colours at C1 | three colours | four colours |
|---|---|---|
| leaders of one colour: always the last one, on two or more followers, and the colours of `Cast` | 128 | 864 |
| leaders of different colours, each worn by a follower, `Graded` | 112 | 5080 |
| leaders of different colours, each worn by a follower, not `Graded` | 68 | 0 |
| a colour of a leader that no follower wears | 0 | 0 |

From the `Graded` states outside `Cast`, 160037 random continuations with three colours and 59856 with four all got over, in at most 8 epochs.  A state `Bunch` with `Sides`, up to and including the end, was met in none of the first and in 511 of
the second (in 483 of them with the followers at rest and no leader climbing).  So `Bunch` is far from what most runs do after C1.

In Lean only this: if at `EightLeft` no follower wears a colour of a leader, then all followers but the called one are exactly on their rows (`eight_bare`).  It is not shown that this is impossible.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction, and
`False` as a conclusion says that the start is over up to `T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.
*Graded* is `G`, *Sides* is `S` (no leader is, or goes, strictly inside), *Bunch* is `B`, *no call* is `nc : ¬ Calling` (at `t`, or at all times from `s` to before `v`, with `hv : v ≤ T`), *three* says that beside every robot there is a follower
of the half of `l'`, *still* says that all followers rest.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`over_of_bunch`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, Graded, Sides, Bunch, still, `low` (both leaders `BunchLow`) at `s`, `castEpochs` epochs | PROVED here, over time: over, no alternative |
| **`over_or_old_graded`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, Graded, Sides, Bunch at `s`, `hk` (an epoch from `s` to `k'`), `castEpochs` epochs from `s` | PROVED here, over time: over, or `OldCall` before `k'`, which is OPEN |
| **`over_or_never_bunched`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time, from `over_or_never_common`; `LeaderLeft` and `EightLeft` are OPEN |
| **`graded_call_ends`** | Open, `8 ≤ n`, Low, Sizes, Graded, `top : Tops`, still, `hl` (`l` rests), `hl'` (the target of `l'` is `UnderLine`) at `s`, `restEpochs` epochs | PROVED here, over time: `False` |
| `graded_rest_call_ends` | Open, `8 ≤ n`, Low, Sizes, Graded, Sides, `top : Tops`, `look` (a leader looks), still, `n1`, `n2` (the leader that does not look does not climb), `restEpochs` epochs | PROVED here, over time: `False` |
| `bunch_quiet_ends` | Open, Low, Sizes, Graded, Sides, Bunch at `s`, no call from `s` to before `T`, `quietEpochs` epochs | PROVED here, over time: `False` |
| `bunch_first_call` | Open, Low, Sizes, Graded, Sides, Bunch at `s`, `castEpochs` epochs | PROVED here, over time |
| `bunch_slant_quiet` | Open, Low, Sizes, `still` (all followers rest at `Ξ` from `τ` on), `view` (a good view of `l'` shows `Tops`), `blind` (no look of `l'` has a good view), `L : OnLine`, `V : Slant` at `τ`, `restEpochs` epochs | PROVED here, over time: `False` |
| `bunch_way_on` | Open, `E` (an epoch from `s` to `k'`), `h1`, `h2` (`k' ≤ v ≤ T`), `flat`, `blind` from `s` to `v` | PROVED here, over time |
| `graded_served_ends` | Open, Low, Sizes, Graded, three, `L : TopServed` at `s`, `restEpochs` epochs | PROVED here, over time: `False` |
| `bunch_lasts` | Open, Graded, Sides, Bunch at `s`, no call | PROVED here, over time |
| `bunch_rests` | the same, `hk` (an epoch from `s` to `k'`) | PROVED here, over time |
| `bunch_low_on` | the same as `bunch_lasts`, `h1`, `h2` (`s ≤ q < v`), `hl` (`l'` looks at `q`, or is `BunchLow` at `q`) | PROVED here, over time |
| `Bunch.keep`, `Bunch.next` | Open, `t ≤ T`, Graded, Sides, Bunch; for `keep` also `hi` (a follower) | PROVED here, one event |
| `bunch_side_quiet`, `bunch_look_quiet`, `bunch_low_next` | Open, Graded, Sides, Bunch, no call at `t`; `hl` (`l'` looks) for the second; `h` (`l'` looks or is `BunchLow`) for the third | PROVED here, one event |
| `dim_next` | Open, `t ≤ T`, `hb` (no home line, and `Blind`), `M : Dim` | PROVED here, one event |
| `dim_blind` | Duo, Graded, three, `M : Dim` | PROVED here, one state |
| `Bunch.view` | Open, Graded, Sides, Bunch, `hp` (a leader), `hS` (its good view) | PROVED here, one state |
| `Bunch.apart` | Graded, Bunch | PROVED here, one state |
| `shut_graded` | `tm : Team`, `n` even, `hl`, `hu` (`l'` leads `b'` and is `UnderLine`), `at_` (beside every robot a follower at `Ξ`), `top` (no follower above `Ξ`), `one` (all followers but one at `Ξ` or on their rows), `G` (the colours) | PROVED here, one state |
| `eight_bare` | Duo, `h : EightLeft`, `bare` (no follower wears a colour of a leader) | PROVED here, one state; a necessary condition only |
| `graded_of_cast`; `graded_of_spread`; `graded_of_top` | `C : Cast`; `h` (beside any two robots two followers of different colours); `hi`, `lo` (three followers of the colour `a`, two of lower rank) | PROVED here, colours only |
| `tops_line`; `graded_rows_apart` | `top : Tops`; `hk`, `hf`, `lt`, `h`, `h'` (two heights and two rows) | PROVED here |
| `IsFol`, `Graded`, `Bunch`, `BunchLow`, `quietEpochs`, `castEpochs` | | DEFINED |
| From `EightLeft` with `Graded` colours a bunch with `Sides` is reached in time | | OPEN |

No run that reaches `Bunch` or `EightLeft` is given in Lean.  Every row marked PROVED is a proof; the only computations are the simulations above.

## Not covered here

* **That `EightLeft` leads to `Bunch` with `Sides`**, for any colours.  By the simulation most runs get over without such a state, so another state is needed for them.
* **Colours that are not `Graded`**: for `n = 8`, four or more followers of one colour and at most one follower of a lower one.  This includes 68 of the 180 simulated states with three colours outside `Cast`, and within "other followers of one
  colour only" the case of two followers of the last colour and four of a lower one, and that of five and one.
* **Followers farther apart than `Bunch` allows**: for colours outside `Cast` nothing is proved about the state `Sinks`, where followers come down to `H` from their rows; a second follower may leave its height there if the leaders have different
  colours (by hand).
* **`OldCall`** (task 7847): a call in the first epoch from a bunch with a follower under way or a leader that climbs.  `over_or_old_graded` keeps it; `over_of_bunch` excludes it by its hypotheses.
* A leader strictly inside its base column at the start of the bunch; a bunch with fewer than `castEpochs` epochs left before `T`.
* **Which colours can occur at `EightLeft`, as a theorem** (item 3 of the task): only `eight_bare` and the table of simulated states.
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

namespace SevenLastManyEightCast

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLastBadInside (Shown)
open SevenLastMono (out_stay)
open SevenLastFalls (Views look_read)
open SevenLastManyEightRest (restEpochs Shut Blind foll_le)
open SevenLastManyEightCommon (Mate lead_in_service mem_pal)
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastManyEightLook (Cast Sides lead_view lands mix_ge mix_le)
open SevenLastManyEightAligned (Tops Calling Homeward OnLine Flat Way Lost Slant over_of_homeward home_level)
open SevenLastManyEightCalls (UnderLine TopServed Dim ClimbsOff OldCall order_top not_underLine_top target_on_column)

/-! ## 1. One view -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b' Ξ X H : ℝ} {l' i k f u p : Fin n} {a : Fin m}

/-- **No level fits** once the leader `l'` is under its line to `Ξ`, if beside any robot `i` and any `g` there are a follower `k` and a follower `f ≠ i` of a lower colour.  As `SevenLastManyEightCalls.shut_under`, which asks for the
colours of `Cast`. -/
theorem shut_graded (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b' l') (hu : UnderLine b' Ξ (x l')) (at_ : ∀ i, ∃ k, k ≠ i ∧ Foll n (x k).1 ∧ (x k).2 = Ξ)
    (top : ∀ f, Foll n (x f).1 → (x f).2 ≤ Ξ) (one : ∃ g, ∀ f, Foll n (x f).1 → f ≠ g → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f)
    (G : ∀ i g, ∃ k f, (Foll n (x k).1 ∧ Foll n (x f).1) ∧ (k ≠ i ∧ k ≠ g ∧ f ≠ i) ∧ rk (palette col) (col f) < rk (palette col) (col k)) : Shut x col := by
  intro i c v X hc cf hS
  obtain ⟨k₀, ki, hk₀, kΞ⟩ := at_ i
  rcases hS with hS | hS
  · have h1 := lead_in_service tm ho hl hu.1 hc hS
    have h2 := foll_le hk₀ (.inl hS)
    have h3 := hu.2
    rw [h1] at h3
    have h3 : X + v < Ξ + min (offs b' b') (2 / 5) / 4 := h3
    rw [SevenOver.offs_self, min_eq_left (by norm_num)] at h3
    linarith
  have ht : ∀ f, f ≠ i → Foll n (x f).1 → |(x f).2 - v - (X - ((rk (palette col) (col f) : ℝ) + 1 / 2))| ≤ 1 / 4 := fun f hf h => by
    have h1 : |(x f).2 - v - (X - ((rk (palette col) (c f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hS.1 _ (Shown.mem f) h).1
    rwa [cf f hf h] at h1
  obtain ⟨g, hg⟩ := one
  obtain ⟨k, f, ⟨hk, hf⟩, ⟨n1, n2, n3⟩, lt⟩ := G i g
  have h0 := abs_le.1 (ht k₀ ki hk₀)
  have h1 := abs_le.1 (ht k n1 hk)
  have h2 := abs_le.1 (ht f n3 hf)
  have k1 : (1 : ℝ) ≤ rk (palette col) (col k₀) := by exact_mod_cast rk_pos (mem_palette col k₀)
  have lt : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) (col k) := by exact_mod_cast lt
  rw [kΞ] at h0
  rcases hg k hk n2 with h3 | h3
  · linarith [h1.2, h2.1, top f hf]
  · have h5 : rowOf col Ξ k = Ξ - ((rk (palette col) (col k) : ℝ) + 1 / 2) := rfl
    linarith [h0.2, h1.1]

/-- Two followers of different ranks, the one of the higher rank not under `H`, and the other one under `H + 1/2`, are not both within `1/4` of their rows. -/
theorem graded_rows_apart {y y' ρ ρ' : ℝ} (hk : H ≤ y) (hf : y' < H + 1 / 2) (lt : ρ' + 1 ≤ ρ) (h : |y - (X - (ρ + 1 / 2))| ≤ 1 / 4) (h' : |y' - (X - (ρ' + 1 / 2))| ≤ 1 / 4) : False := by
  linarith [(abs_le.1 h).2, (abs_le.1 h').1]

end places

/-! ## 2. The colours and the state -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' p i f : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v τ k' : ℕ}

/-- `f` is a follower. -/
def IsFol (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (f : Fin w.1.n) : Prop := Inner w.1.n (plc r α c 0 f).1

/-- **The colours**, of the followers only: leave out any robot `i` and any `g`; some follower `k` is left, and some follower `f ≠ i`, perhaps `g`, has a colour of lower rank than `k`. -/
def Graded (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) : Prop :=
  ∀ i g, ∃ k f, (IsFol r α c k ∧ IsFol r α c f) ∧ (k ≠ i ∧ k ≠ g ∧ f ≠ i) ∧ rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) (w.1.col k)

/-- **No colour is worn by all followers but two**: beside any two robots there are two followers of different colours.  Nothing is asked of the colours of the leaders. -/
theorem graded_of_spread (h : ∀ i g, ∃ f f', (IsFol r α c f ∧ IsFol r α c f') ∧ (f ≠ i ∧ f ≠ g ∧ f' ≠ i ∧ f' ≠ g) ∧ w.1.col f ≠ w.1.col f') : Graded r α c := by
  intro i g
  obtain ⟨f, f', ⟨hf, hf'⟩, ⟨n1, n2, n3, n4⟩, ne⟩ := h i g
  rcases Nat.lt_trichotomy (rk (palette w.1.col) (w.1.col f)) (rk (palette w.1.col) (w.1.col f')) with h | h | h
  · exact ⟨f', f, ⟨hf', hf⟩, ⟨n3, n4, n1⟩, h⟩
  · exact absurd (rk_eq_of_mem (mem_pal _ f) (mem_pal _ f') h) ne
  · exact ⟨f, f', ⟨hf, hf'⟩, ⟨n1, n2, n3⟩, h⟩

/-- **Three followers of one colour `a` and two of lower colours**, whatever the other robots wear. -/
theorem graded_of_top (hi : ∃ h₁ h₂ h₃, (IsFol r α c h₁ ∧ IsFol r α c h₂ ∧ IsFol r α c h₃) ∧ (w.1.col h₁ = a ∧ w.1.col h₂ = a ∧ w.1.col h₃ = a) ∧ h₁ ≠ h₂ ∧ h₁ ≠ h₃ ∧ h₂ ≠ h₃)
    (lo : ∃ f f', (IsFol r α c f ∧ IsFol r α c f') ∧ f ≠ f' ∧ rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) a ∧ rk (palette w.1.col) (w.1.col f') < rk (palette w.1.col) a) :
    Graded r α c := by
  intro i g
  obtain ⟨h₁, h₂, h₃, ⟨m1, m2, m3⟩, ⟨c1, c2, c3⟩, n12, n13, n23⟩ := hi
  obtain ⟨f, f', ⟨hf, hf'⟩, ne, lt, lt'⟩ := lo
  obtain ⟨k, hk, ck, ki, kg⟩ : ∃ k, IsFol r α c k ∧ w.1.col k = a ∧ k ≠ i ∧ k ≠ g := by
    by_cases q1 : h₁ ≠ i ∧ h₁ ≠ g
    · exact ⟨h₁, m1, c1, q1⟩
    by_cases q2 : h₂ ≠ i ∧ h₂ ≠ g
    · exact ⟨h₂, m2, c2, q2⟩
    refine ⟨h₃, m3, c3, ?_⟩
    by_contra q3
    by_cases a1 : h₁ = i <;> by_cases a2 : h₂ = i <;> by_cases a3 : h₃ = i <;> simp_all
  obtain ⟨j, hj, ji, lj⟩ : ∃ j, IsFol r α c j ∧ j ≠ i ∧ rk (palette w.1.col) (w.1.col j) < rk (palette w.1.col) a := by
    by_cases q : f = i
    · exact ⟨f', hf', fun h => ne (q.trans h.symm), lt'⟩
    · exact ⟨f, hf, q, lt⟩
  exact ⟨k, j, ⟨hk, hj⟩, ⟨ki, kg, ji⟩, by rw [ck]; exact lj⟩

/-- The colours of `Cast` are `Graded`. -/
theorem graded_of_cast (C : Cast r α c l l' a) : Graded r α c := by
  intro i g
  by_cases h : ∃ k, (Inner w.1.n (plc r α c 0 k).1 ∧ w.1.col k = a) ∧ k ≠ i ∧ k ≠ g
  · obtain ⟨k, hk, ki, kg⟩ := h
    obtain ⟨f, hf, fi⟩ := C.foe i
    exact ⟨k, f, ⟨hk.1, hf.1⟩, ⟨ki, kg, fi⟩, by rw [hk.2]; exact C.last f hf⟩
  push Not at h
  obtain ⟨h₁, h₂, ⟨m1, m2⟩, n12⟩ := C.kin
  have out : ∀ j, w.1.col j ≠ a → j ≠ i ∧ j ≠ g := fun j hj => by
    have q1 := h h₁ m1
    have q2 := h h₂ m2
    constructor
    · rintro rfl
      have a1 : h₁ ≠ j := fun q => hj (q ▸ m1.2)
      have a2 : h₂ ≠ j := fun q => hj (q ▸ m2.2)
      exact n12 ((q1 a1).trans (q2 a2).symm)
    · rintro rfl
      have a1 : h₁ = i := by by_contra q; exact hj (q1 q ▸ m1.2)
      have a2 : h₂ = i := by by_contra q; exact hj (q2 q ▸ m2.2)
      exact n12 (a1.trans a2.symm)
  obtain ⟨f, f', ⟨hf, hf'⟩, ne⟩ := C.hues
  rcases Nat.lt_trichotomy (rk (palette w.1.col) (w.1.col f)) (rk (palette w.1.col) (w.1.col f')) with q | q | q
  · exact ⟨f', f, ⟨hf'.1, hf.1⟩, ⟨(out f' hf'.2).1, (out f' hf'.2).2, (out f hf.2).1⟩, q⟩
  · exact absurd (rk_eq_of_mem (mem_pal _ f) (mem_pal _ f') q) ne
  · exact ⟨f, f', ⟨hf.1, hf'.1⟩, ⟨(out f hf.2).1, (out f hf.2).2, (out f' hf'.2).1⟩, q⟩

/-- **The followers are close together, places and targets**: in `[H, H + 1/2)`, but for at most one, `u`, which may be lower, down to `H - 1`. -/
def Bunch (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) : Prop :=
  ∃ u, ∀ f, IsFol r α c f → ((H - 1 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 < H + 1 / 2) ∧ H - 1 ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 < H + 1 / 2) ∧
    (f ≠ u → H ≤ (plc r α c t f).2 ∧ H ≤ (tgt r α c t f).2)

/-- In a bunch two followers, both not `i`, are not near their rows for one level. -/
theorem Bunch.apart (G : Graded r α c) (B : Bunch r α c H t) (i : Fin w.1.n) :
    ¬ ∃ X, ∀ f, f ≠ i → IsFol r α c f → |(plc r α c t f).2 - (X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2))| ≤ 1 / 4 := by
  rintro ⟨X, h⟩
  obtain ⟨u, B⟩ := B
  obtain ⟨k, f, ⟨hk, hf⟩, ⟨n1, n2, n3⟩, lt⟩ := G i u
  exact graded_rows_apart ((B k hk).2 n2).1 (B f hf).1.1.2 (by exact_mod_cast lt) (h k n1 hk) (h f n3 hf)

/-- **A follower keeps its target**, whatever the colours of the leaders are. -/
theorem Bunch.keep (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (G : Graded r α c) (S : Sides r α c b b' l l' t) (B : Bunch r α c H t) (hi : IsFol r α c i) :
    tgt r α c (t + 1) i = tgt r α c t i := by
  have D := O.duo
  have hi := D.inner t hi
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact e2
  rw [e0]
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact out_stay O ht hi hT hp h
  have hin : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
    intro β p hp
    have h4 := hin β p hp
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact SevenHaltSix.base_of_offs D.b0 (le_antisymm h4 S.1.1)
    · exact SevenHaltSix.base_of_offs D.b0' (le_antisymm h4 S.2.1)
  refine (look_read (team_le D hin) D.even hi.foll hT home).resolve_right ?_
  rintro ⟨a', X, V, -⟩
  refine B.apart G i ⟨X, fun f fi hf => ?_⟩
  have h0 := (V.others f fi (D.inner t hf).foll).1
  rw [SevenLastFalls.gap_eq] at h0
  rwa [show (plc r α c t f).2 - (X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) = (plc r α c t f).2 + rk (palette w.1.col) (w.1.col f) + 1 / 2 - X by ring]

theorem Bunch.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (G : Graded r α c) (S : Sides r α c b b' l l' t) (B : Bunch r α c H t) : Bunch r α c H (t + 1) := by
  have D := O.duo
  have keep := fun i hi => B.keep O ht G S (i := i) hi
  obtain ⟨u, B⟩ := B
  refine ⟨u, fun f hf => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := B f hf
  rw [keep f hf]
  rcases D.one t f with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
  · have y : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + γ * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [e1]; rfl
    rw [y]
    exact ⟨⟨⟨mix_ge g0 g1 h1 h3, SevenLastManyEight.mix_lt g0 g1 h2 h4⟩, h3, h4⟩, fun h => ⟨mix_ge g0 g1 (h5 h).1 (h5 h).2, (h5 h).2⟩⟩
  · rw [e1]; exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩

/-- **A good view of a leader**: everybody is at one height, both leaders on top. -/
theorem Bunch.view (O : Opn r α c e b b' l l' T) (G : Graded r α c) (S : Sides r α c b b' l l' t) (B : Bunch r α c H t) {β : ℝ}
    (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) : ∃ Ξ, Tops r α c b b' Ξ l l' t := by
  have D := O.duo
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  have np : ∀ {k}, IsFol r α c k → k ≠ p := fun hk h => D.inner t hk β hp.1 (h ▸ hp.2)
  have side : ∀ β q, Leads (plc r α c t) β q → 0 ≤ offs β (plc r α c t q).1 := by
    intro β q hq
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact S.1.1
    · exact S.2.1
  obtain ⟨a', -, Ξ, h | ⟨L, ⟨f, -, hf, ef⟩, all⟩⟩ := lead_view tm D.even hp side hS
  · exact absurd ⟨Ξ, fun f fp hf => (h.1 (plc r α c t f, w.1.col f) (Finset.mem_image.2 ⟨f, Finset.mem_univ _, by simp only [fp, ite_false]⟩) (D.inner t hf).foll).1⟩ (B.apart G p)
  obtain ⟨u, B⟩ := B
  have top := (B f (D.inner 0 (SevenLooseHalt.inner_of tm hf))).1.1.2
  refine ⟨Ξ, fun g hg => (all g (np (D.inner 0 hg)) hg.foll).resolve_right fun h => ?_, L _ _ (D.lead t), L _ _ (D.lead' t)⟩
  have k1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_pal w.1.col g)
  linarith [(B g (D.inner 0 hg)).1.1.1]

/-! ## 3. Until a leader calls -/

/-- The target of the leader `q` is not above its place. -/
def BunchLow (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (q : Fin w.1.n) (t : ℕ) : Prop := (tgt r α c t q).2 ≤ (plc r α c t q).2

/-- **One look of a leader that does not call**: not strictly inside, and not above its place. -/
theorem bunch_look_quiet (O : Opn r α c e b b' l l' T) (G : Graded r α c) (S : Sides r α c b b' l l' t) (B : Bunch r α c H t) (nc : ¬ Calling r α c b b' l l' t) (hl : r.Looks t l') :
    0 ≤ offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hS : ¬ Snd w.1.col (plc r α c t) l' := fun hS => nc ⟨B.view O G S (D.lead' t) hS, .inr hl⟩
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  swap
  · have h := D.bad_mono hl ⟨hH, hS⟩
    exact ⟨(le_min (by norm_num) S.2.1).trans h.1, h.2⟩
  obtain ⟨H', hH⟩ := hH
  obtain ⟨H₂, h₂, β, g0, g1, hz⟩ := SevenLastMono.home_look D.n5 (D.lead' t) hH hT
  obtain ⟨⟨h1, -⟩, h3⟩ := h₂.2.1 b' l' (D.lead' t)
  rw [hz]
  refine ⟨?_, ?_⟩
  · show 0 ≤ offs b' (_ + β * (b' - _))
    rw [offs_mix D.b0', SevenOver.offs_self]
    nlinarith [mul_nonneg (sub_nonneg.2 g1) S.2.1]
  · show (plc r α c t l').2 + β * (H₂ - (plc r α c t l').2) ≤ _
    nlinarith

theorem bunch_side_quiet (O : Opn r α c e b b' l l' T) (G : Graded r α c) (S : Sides r α c b b' l l' t) (B : Bunch r α c H t) (nc : ¬ Calling r α c b b' l l' t) :
    0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have D := O.duo
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e2, e1]
    refine ⟨?_, S.2.2⟩
    show 0 ≤ offs b' (_ + γ * (_ - _))
    rw [offs_mix D.b0']
    exact mix_ge g0 g1 S.2.1 S.2.2
  · rw [e1]; exact ⟨S.2.1, (bunch_look_quiet O G S B nc hl).1⟩

theorem bunch_low_next (O : Opn r α c e b b' l l' T) (G : Graded r α c) (S : Sides r α c b b' l l' t) (B : Bunch r α c H t) (nc : ¬ Calling r α c b b' l l' t)
    (h : r.Looks t l' ∨ BunchLow r α c l' t) : BunchLow r α c l' (t + 1) := by
  have D := O.duo
  unfold BunchLow at h ⊢
  by_cases hl : r.Looks t l'
  · rw [(D.look hl).2.1]; exact (bunch_look_quiet O G S B nc hl).2
  have h := h.resolve_left hl
  rcases D.one t l' with ⟨γ, -, g1, e1, e2⟩ | ⟨h', -⟩
  · rw [e2, e1]
    show _ ≤ (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2)
    nlinarith
  · exact absurd h' hl

/-- **The state lasts while no leader calls**, and all followers keep their targets. -/
theorem bunch_lasts (O : Opn r α c e b b' l l' T) (G : Graded r α c) (S : Sides r α c b b' l l' s) (B : Bunch r α c H s) (hv : v ≤ T)
    (nc : ∀ t, s ≤ t → t < v → ¬ Calling r α c b b' l l' t) : ∀ t, s ≤ t → t ≤ v → (Sides r α c b b' l l' t ∧ Bunch r α c H t) ∧ ∀ i, IsFol r α c i → tgt r α c t i = tgt r α c s i := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => ⟨⟨S, B⟩, fun _ _ => rfl⟩
  | succ t ht ih =>
    intro h
    obtain ⟨⟨S, B⟩, k⟩ := ih (by omega)
    have nc := nc t ht (by omega)
    exact ⟨⟨⟨bunch_side_quiet O.symm G S.symm B fun h => nc h.symm, bunch_side_quiet O G S B nc⟩, B.next O (by omega) G S⟩, fun i hi => (B.keep O (by omega) G S hi).trans (k i hi)⟩

/-- A leader that has looked, or did not aim above its place, does not aim above its place until somebody calls. -/
theorem bunch_low_on (O : Opn r α c e b b' l l' T) (G : Graded r α c) (S : Sides r α c b b' l l' s) (B : Bunch r α c H s) (hv : v ≤ T)
    (nc : ∀ t, s ≤ t → t < v → ¬ Calling r α c b b' l l' t) {q : ℕ} (h1 : s ≤ q) (h2 : q < v) (hl : r.Looks q l' ∨ BunchLow r α c l' q) : BunchLow r α c l' v := by
  have : ∀ t, q + 1 ≤ t → t ≤ v → BunchLow r α c l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨S', B'⟩ := (bunch_lasts O G S B hv nc q h1 h2.le).1
      exact bunch_low_next O G S' B' (nc q h1 h2) hl
    | succ t ht ih =>
      intro hT
      obtain ⟨S', B'⟩ := (bunch_lasts O G S B hv nc t (by omega) (by omega)).1
      exact bunch_low_next O G S' B' (nc t (by omega) (by omega)) (.inr (ih (by omega)))
  exact this v h2 le_rfl

/-- **After one epoch without a call all followers rest.** -/
theorem bunch_rests (O : Opn r α c e b b' l l' T) (G : Graded r α c) (S : Sides r α c b b' l l' s) (B : Bunch r α c H s) (hk : r.Epoch s k') (hv : v ≤ T)
    (nc : ∀ t, s ≤ t → t < v → ¬ Calling r α c b b' l l' t) : ∀ t, k' ≤ t → t ≤ v → ∀ i, IsFol r α c i → (plc r α c t i).2 = (tgt r α c s i).2 ∧ (tgt r α c t i).2 = (tgt r α c s i).2 := by
  intro t ht tv i hi
  have D := O.duo
  have s1 := hk.1
  have aim : ∀ t, s ≤ t → t ≤ v → (tgt r α c t i).2 = (tgt r α c s i).2 := fun t h1 h2 => by rw [(bunch_lasts O G S B hv nc t h1 h2).2 i hi]
  refine ⟨?_, aim t (by omega) tv⟩
  induction t, ht using Nat.le_induction with
  | base => exact lands D hk fun t h1 h2 => aim t h1 (by omega)
  | succ t ht ih =>
    have h3 := ih (by omega)
    rcases D.one t i with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_snd, h3, aim t (by omega) (by omega)]; ring
    · rw [e1]; exact h3

/-! ## 4. No call for long is impossible -/

/-- **From the moment when `l'` leaves its home line downwards**, with all followers at rest at `Ξ`: without a call the start is over in time. -/
theorem bunch_slant_quiet (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (still : ∀ t, τ ≤ t → t ≤ T → ∀ f, IsFol r α c f → (plc r α c t f).2 = Ξ ∧ (tgt r α c t f).2 = Ξ)
    (view : ∀ t, τ ≤ t → t ≤ T → Snd w.1.col (plc r α c t) l' → ∃ Ξ', Tops r α c b b' Ξ' l l' t) (blind : ∀ t, τ ≤ t → t < T → r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l')
    (L : OnLine r α c b' Ξ l' τ) (V : Slant r α c b' Ξ l' (plc r α c τ l') τ) (hE : r.EpochsBetween (restEpochs J N) τ T) : False := by
  have D := O.duo
  have flat : ∀ t, τ ≤ t → t ≤ T → Flat r α c Ξ t := fun t h1 h2 f hf => (still t h1 h2 f (D.inner 0 hf)).1
  have run : ∀ t, τ ≤ t → t ≤ T → Slant r α c b' Ξ l' (plc r α c τ l') t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => V
    | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) (flat t ht (by omega)) (blind t ht (by omega)) L.2
  have hE : r.EpochsBetween (1 + darkEpochs J N) τ T := hE
  obtain ⟨k₁, ⟨k₁', E, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : k₁' ≤ k₁ := h1
  have kT := epochs_le hE
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E l'
  have lost : ∀ t, v ≤ t → t ≤ T → Lost r α c b' Ξ l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => by unfold Lost; rw [v4]; exact V.1
    | succ t ht ih => exact fun h => (ih (by omega)).next O (run t (by omega) (by omega))
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  have B := lost k₁ (by omega) kT
  have V₁ := (run k₁ (by omega) kT).1
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨u₀, h3, h4⟩ := dark_over (k := g) (y := Ξ) (F := Ξ) D O.frame hH hN hJ hg
    ⟨fun t h1 h2 => by
        rintro ⟨H', h⟩
        obtain rfl := home_level D (flat t (by omega) h2) h
        exact (lost t (by omega) h2).2.ne (h.2.1 b' l' (D.lead' t)).2,
      fun t h1 h2 hS => by
        obtain ⟨Ξ', top⟩ := view t (by omega) h2 hS
        obtain rfl : Ξ' = Ξ := (top.1 g (D.inner t hg)).symm.trans (still t (by omega) h2 g hg).1
        have h := (lost t (by omega) h2).2
        rw [top.2.2] at h
        have h : Ξ' < Ξ' + offs b' b' / 4 := h
        rw [SevenOver.offs_self] at h; linarith,
      fun t h1 h2 i hi => (flat t (by omega) h2 i hi).ge,
      fun t h1 h2 => still t (by omega) h2 g hg⟩
    ⟨by linarith [B.1.2, B.2, hH.1], by linarith [V₁.1.2, V₁.2, hH.1]⟩ hE
  exact O.opn u₀ h3 h4

/-- The way of a leader one epoch after all followers have come to rest at one height. -/
theorem bunch_way_on (O : Opn r α c e b b' l l' T) (E : r.Epoch s k') (h1 : k' ≤ v) (h2 : v ≤ T) (flat : ∀ t, s ≤ t → t ≤ v → Flat r α c Ξ t)
    (blind : ∀ t, s ≤ t → t < v → r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l') : Way r α c b' Ξ l' v := by
  obtain ⟨q, q1, q2, q3, -⟩ := SevenLooseCut.next_look O.duo E l'
  have : ∀ t, q + 1 ≤ t → t ≤ v → Way r α c b' Ξ l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .look O (by omega) (flat q q1 (by omega)) q3 (blind q q1 (by omega) q3)
    | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) (flat t (by omega) (by omega)) (blind t (by omega) (by omega))
  exact this v (by omega) le_rfl

theorem tops_line (top : Tops r α c b b' Ξ l l' t) : OnLine r α c b Ξ l t ∧ OnLine r α c b' Ξ l' t := by
  constructor
  · unfold OnLine; rw [top.2.1]; show (0 ≤ offs b b ∧ offs b b ≤ 2 / 5) ∧ Ξ = Ξ + offs b b / 4; rw [SevenOver.offs_self]; norm_num
  · unfold OnLine; rw [top.2.2]; show (0 ≤ offs b' b' ∧ offs b' b' ≤ 2 / 5) ∧ Ξ = Ξ + offs b' b' / 4; rw [SevenOver.offs_self]; norm_num

/-- The epochs of `bunch_quiet_ends`. -/
def quietEpochs (J N : ℕ) : ℕ := 1 + (1 + (darkEpochs J N + restEpochs J N))

/-- **If no leader calls, the start is over in time.** -/
theorem bunch_quiet_ends (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (G : Graded r α c) (S : Sides r α c b b' l l' s) (B : Bunch r α c H s)
    (nc : ∀ t, s ≤ t → t < T → ¬ Calling r α c b b' l l' t) (hE : r.EpochsBetween (quietEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨k₁, ⟨k₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : k₁' ≤ k₁ := h1
  obtain ⟨k₂, ⟨k₂', E₂, h2⟩, hE⟩ := epochs_add 1 hE
  have h2 : k₂' ≤ k₂ := h2
  obtain ⟨k₃, hD, hR⟩ := epochs_add _ hE
  have s1 := E₁.1
  have s2 := E₂.1
  have s3 := epochs_le hD
  have s4 := epochs_le hR
  have st := bunch_lasts O G S B le_rfl nc
  have rest := bunch_rests O G S B E₁ le_rfl nc
  have view : ∀ t, s ≤ t → t ≤ T → ∀ {β p}, Leads (plc r α c t) β p → Snd w.1.col (plc r α c t) p → ∃ Ξ, Tops r α c b b' Ξ l l' t :=
    fun t h1 h2 {β p} hp hS => (st t h1 h2).1.2.view O G (st t h1 h2).1.1 hp hS
  have blind' : ∀ t, s ≤ t → t < T → r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l' := fun t h1 h2 hl hS => nc t h1 h2 ⟨view t h1 h2.le (D.lead' t) hS, .inr hl⟩
  have blind : ∀ t, s ≤ t → t < T → r.Looks t l → ¬ Snd w.1.col (plc r α c t) l := fun t h1 h2 hl hS => nc t h1 h2 ⟨view t h1 h2.le (D.lead t) hS, .inl hl⟩
  by_cases hc : ∃ v, k₂ ≤ v ∧ v ≤ k₃ ∧ ∃ Ξ, Flat r α c Ξ v ∧ OnLine r α c b Ξ l v ∧ OnLine r α c b' Ξ l' v
  · obtain ⟨v, v1, v2, Ξ, F, L, L'⟩ := hc
    have still : ∀ t, k₁ ≤ t → t ≤ T → ∀ f, IsFol r α c f → (plc r α c t f).2 = Ξ ∧ (tgt r α c t f).2 = Ξ := fun t h3 h4 f hf => by
      have h5 := (rest v (by omega) (by omega) f hf).1.symm.trans (F f (D.inner v hf))
      rw [← h5]; exact rest t (by omega) h4 f hf
    have flat : ∀ t, k₁ ≤ t → t ≤ v → Flat r α c Ξ t := fun t h1 h2 f hf => (still t h1 (by omega) f (D.inner 0 hf)).1
    have way' := bunch_way_on O E₂ (by omega : k₂' ≤ v) (by omega) flat fun t h1 h2 => blind' t (by omega) (by omega)
    have way := bunch_way_on O.symm E₂ (by omega : k₂' ≤ v) (by omega) flat fun t h1 h2 => blind t (by omega) (by omega)
    have hR := epochs_earlier v2 hR
    by_cases h' : Homeward r α c b' Ξ l' v
    · by_cases h : Homeward r α c b Ξ l v
      · exact O.opn v (by omega) (over_of_homeward D F (fun f hf => (still v (by omega) (by omega) f (D.inner 0 hf)).2) L L' h h')
      · exact bunch_slant_quiet O.symm hH.symm hN hJ (fun t h1 h2 => still t (by omega) h2) (fun t h1 h2 hS => (view t (by omega) h2 (D.lead t) hS).imp fun _ h => h.symm)
          (fun t h1 h2 => blind t (by omega) h2) L (way.slant L h) hR
    · exact bunch_slant_quiet O hH hN hJ (fun t h1 h2 => still t (by omega) h2) (fun t h1 h2 hS => view t (by omega) h2 (D.lead' t) hS)
        (fun t h1 h2 => blind' t (by omega) h2) L' (way'.slant L' h') hR
  push Not at hc
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun g => IsFol r α c g) (fun g => (tgt r α c s g).2)
    (by obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0); exact ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩⟩)
  have hj := (Finset.mem_filter.1 hj).2
  obtain ⟨-, hrel⟩ := O.rels hH
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := (hrel k₂ (by omega)).2 j (D.inner _ hj)
  have ej := (rest k₂ (by omega) (by omega) j hj).1
  obtain ⟨u₀, h3, h4⟩ := dark_over (k := j) (y := (tgt r α c s j).2) (F := (tgt r α c s j).2) D O.frame hH hN hJ hj
    ⟨fun t h1 h2 => by
        rintro ⟨H', h⟩
        exact hc t h1 h2 H' h.1 (h.2.1 b l (D.lead t)) (h.2.1 b' l' (D.lead' t)),
      fun t h1 h2 hS => by
        obtain ⟨Ξ, top⟩ := view t (by omega) (by omega) (D.lead' t) hS
        exact hc t h1 h2 Ξ top.1 (tops_line top).1 (tops_line top).2,
      fun t h1 h2 i hi => by
        rw [(rest t (by omega) (by omega) i (D.inner 0 hi)).1]
        exact hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, D.inner 0 hi⟩),
      fun t h1 h2 => rest t (by omega) (by omega) j hj⟩
    ⟨by linarith, by linarith⟩ hD
  exact O.opn u₀ (by omega) h4

/-! ## 5. The call -/

/-- After `l'` has left the top there is no home line and no good view, for colours as in `Graded`. -/
theorem dim_blind (D : Duo r α c e b b' l l') (G : Graded r α c) (three : ∀ i, ∃ k, Mate r α c b' k ∧ k ≠ i) (M : Dim r α c b' Ξ l' t) :
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ Blind r α c t := by
  constructor
  · rintro ⟨H', h1, h2, -⟩
    obtain ⟨k, hk, -⟩ := three l
    obtain rfl : H' = Ξ := (h1 k (hk.at D t).1).symm.trans (M.mate k hk).1
    obtain ⟨⟨-, h3⟩, h4⟩ := h2 b' l' (D.lead' t)
    have h5 := M.under.1.2
    rw [h4, min_eq_left h3] at h5
    exact lt_irrefl _ h5
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · exact .inl out
  have tm : Team (plc r α c t) w.1.col e := team_le D fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
  have inn : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c 0 f).1 := fun h => D.inner 0 (SevenLooseHalt.inner_of tm h)
  refine .inr (shut_graded tm D.even (D.lead' t) M.under.1 (fun i => ?_) (fun f hf => (M.band f (inn hf)).1.2) ?_ fun i g => ?_)
  · obtain ⟨k, hk, ki⟩ := three i
    exact ⟨k, ki, (hk.at D t).1.foll, (M.mate k hk).1⟩
  · obtain ⟨g, hg⟩ := M.one
    exact ⟨g, fun f hf fg => (hg f (inn hf) fg).2⟩
  · obtain ⟨k, f, ⟨hk, hf⟩, h⟩ := G i g
    exact ⟨k, f, ⟨(D.inner t hk).foll, (D.inner t hf).foll⟩, h⟩

/-- One event, from the blindness alone. -/
theorem dim_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hb : (¬ ∃ H, HomeX (plc r α c t) H) ∧ Blind r α c t) (M : Dim r α c b' Ξ l' t) : Dim r α c b' Ξ l' (t + 1) := by
  have D := O.duo
  obtain ⟨hH, hB⟩ := hb
  have keep : ∀ g, Inner w.1.n (plc r α c 0 g).1 → tgt r α c (t + 1) g = tgt r α c t g := fun g hg => hB.stay O ht hH (D.inner t hg)
  have go : ∀ g, ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ (plc r α c (t + 1) g).2 = (plc r α c t g).2 + γ * ((tgt r α c t g).2 - (plc r α c t g).2) := fun g => by
    rcases D.one t g with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
    · exact ⟨γ, g0, g1, by rw [e1]; rfl⟩
    · exact ⟨0, le_rfl, zero_le_one, by rw [e1]; ring⟩
  refine ⟨?_, fun g hg => ?_, fun g hg => ?_, ?_⟩
  · obtain ⟨u1, u2⟩ := M.under
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]
      refine ⟨?_, u2⟩
      rcases g0.eq_or_lt with rfl | g0
      · rw [show partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' by unfold partWay; simp]; exact u1
      · exact .mix D.b0' u1.weak u2 g0 g1
    · have h := D.bad_mono hl ⟨hH, hB.not_snd D l'⟩
      rw [e1]
      exact ⟨u1, u1.sink h.1 h.2⟩
  · obtain ⟨h1, h2⟩ := M.mate g hg
    obtain ⟨γ, -, -, h3⟩ := go g
    rw [h3, keep g hg.1, h1, h2]; exact ⟨by ring, rfl⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := M.band g hg
    obtain ⟨γ, g0, g1, h5⟩ := go g
    rw [h5, keep g hg]
    exact ⟨⟨mix_ge g0 g1 h1 h3, mix_le g0 g1 h2 h4⟩, h3, h4⟩
  · obtain ⟨g, hg⟩ := M.one
    refine ⟨g, fun f hf fg => ?_⟩
    obtain ⟨h1, h2⟩ := hg f hf fg
    obtain ⟨γ, -, -, h3⟩ := go f
    rw [h3, keep f hf, h1, sub_self, mul_zero, add_zero]; exact ⟨rfl, h2⟩

/-- From the moment of a call with `l'` about to leave the top the start is over in time. -/
theorem graded_served_ends (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (G : Graded r α c) (three : ∀ i, ∃ k, Mate r α c b' k ∧ k ≠ i) (L : TopServed r α c b' Ξ e l' s)
    (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have run : ∀ t, s ≤ t → t ≤ T → TopServed r α c b' Ξ e l' t ∨ Dim r α c b' Ξ l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl L
    | succ t ht ih =>
      intro hT
      rcases ih (by omega) with h | h
      · exact h.next D three
      · exact .inr (dim_next O (by omega) (dim_blind D G three h) h)
  obtain ⟨u₁, ⟨u₂, E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u₂ ≤ u₁ := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E l'
  have dim : ∀ t, v ≤ t → t ≤ T → Dim r α c b' Ξ l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      refine (run v v1 (by omega)).resolve_left fun h => ?_
      have := L.aim
      rw [← v4, h.top] at this
      exact not_underLine_top this
    | succ t ht ih => exact fun hT => dim_next O (by omega) (dim_blind D G three (ih (by omega))) (ih (by omega))
  obtain ⟨k, hk, -⟩ := three l
  have B := (dim u₁ (by omega) uT).under
  have m1 := min_le_right (offs b' (plc r α c u₁ l').1) (2 / 5)
  have m2 := min_le_right (offs b' (tgt r α c u₁ l').1) (2 / 5)
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := k) (y := Ξ) (F := Ξ - (palette w.1.col).card - 1 / 2) D O.frame hH hN hJ hk.1
    ⟨fun τ h1 h2 => (dim_blind D G three (dim τ (by omega) h2)).1, fun τ h1 h2 => (dim_blind D G three (dim τ (by omega) h2)).2.not_snd D l',
      fun τ h1 h2 i hi => by
        have h3 := ((dim τ (by omega) h2).band i (D.inner 0 hi)).1.1
        have h4 : rowOf w.1.col Ξ i = Ξ - ((rk (palette w.1.col) (w.1.col i) : ℝ) + 1 / 2) := rfl
        have h5 : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
        linarith,
      fun τ h1 h2 => (dim τ (by omega) h2).mate k hk⟩
    ⟨by linarith [B.1.2, hH.1], by linarith [B.2.2, hH.1]⟩ hE
  exact O.opn u₀ h1 h2

/-- **`call_ends` of task 7840 for `Graded` colours**: a call at a common height while all followers and `l` rest and `l'` heads for a point under its home line ends the start.  Nothing is asked of the colours of the leaders. -/
theorem graded_call_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (G : Graded r α c) (top : Tops r α c b b' Ξ l l' s)
    (still : ∀ f, IsFol r α c f → tgt r α c s f = plc r α c s f) (hl : tgt r α c s l = plc r α c s l) (hl' : UnderLine b' Ξ (tgt r α c s l'))
    (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have D := O.duo
  have home : ∀ β p, Leads (plc r α c s) β p → plc r α c s p = (β, Ξ) := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact top.2.1
    · exact top.2.2
  have tm : Team (plc r α c s) w.1.col e := team_le D fun β p hp => by rw [home β p hp]; exact (SevenOver.offs_self β).le
  have hy : Function.update (tgt r α c s) l' (b', Ξ) = plc r α c s := by
    funext i
    by_cases hi : i = l'
    · rw [hi, Function.update_self, top.2.2]
    rw [Function.update_of_ne hi]
    rcases tm.foll_or i with hf | ⟨β, hf⟩
    · exact still i (D.inner 0 (SevenLooseHalt.inner_of tm hf))
    · rcases D.third hf with ⟨-, rfl⟩ | ⟨-, h⟩
      · exact hl
      · exact absurd h hi
  obtain ⟨f, g, ⟨hf, hg⟩, -, lt⟩ := G l l
  refine graded_served_ends O hH hN hJ G (fun i => ?_) ⟨top.2.2, hl', tm, ?_, fun g hg => top.1 g (hg.at D s).1⟩ hE
  · obtain ⟨f, -, -, fi, -, ⟨hf, of⟩, -⟩ := SevenLastBadInside.others_of tm D.even n8 (D.lead' s).1 i
    exact ⟨f, Mate.of D ⟨SevenLooseHalt.inner_of tm hf, of⟩, fi⟩
  · rw [hy]
    exact order_top tm ⟨f, g, (D.inner s hf).foll, (D.inner s hg).foll, fun h => by rw [h] at lt; exact lt_irrefl _ lt⟩ (fun f hf => top.1 f (SevenLooseHalt.inner_of tm hf)) home

/-- **A call while all followers rest and the leader that does not look does not climb ends the start.** -/
theorem graded_rest_call_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (G : Graded r α c) (S : Sides r α c b b' l l' s) (top : Tops r α c b b' Ξ l l' s)
    (look : r.Looks s l ∨ r.Looks s l') (still : ∀ f, IsFol r α c f → tgt r α c s f = plc r α c s f)
    (n1 : r.Looks s l → ¬ ClimbsOff r α c b' Ξ l' s) (n2 : r.Looks s l' → ¬ ClimbsOff r α c b Ξ l s) (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have D := O.duo
  have rest : tgt r α c s l = plc r α c s l → tgt r α c s l' = plc r α c s l' → False := fun h h' => by
    obtain ⟨L, L'⟩ := tops_line top
    refine O.opn s (epochs_le hE) (over_of_homeward D top.1 (fun f hf => by rw [still f (D.inner 0 hf)]; exact top.1 f hf) L L' ?_ ?_)
    · unfold Homeward; rw [h]; exact ⟨⟨L.1.1, le_rfl⟩, L.2⟩
    · unfold Homeward; rw [h']; exact ⟨⟨L'.1.1, le_rfl⟩, L'.2⟩
  have way : ∀ {β q}, 0 ≤ offs β (tgt r α c s q).1 → ¬ ClimbsOff r α c β Ξ q s → tgt r α c s q = (β, Ξ) ∨ UnderLine β Ξ (tgt r α c s q) := fun {β q} h0 h => by
    by_cases h1 : tgt r α c s q = (β, Ξ)
    · exact .inl h1
    · exact .inr ⟨h0, not_le.1 fun h2 => h ⟨h0, h2, h1⟩⟩
  rcases look with h | h
  · have hl := (D.look h).1
    rcases way S.2.2 (n1 h) with h' | h'
    · exact rest hl (h'.trans top.2.2.symm)
    · exact graded_call_ends O n8 hH hN hJ G top still hl h' hE
  · have hl := (D.look h).1
    rcases way S.1.2 (n2 h) with h' | h'
    · exact rest (h'.trans top.2.1.symm) hl
    · exact graded_call_ends O.symm n8 hH.symm hN hJ G top.symm still hl h' hE

/-! ## 6. The results -/

/-- The epochs of the results. -/
def castEpochs (J N : ℕ) : ℕ := quietEpochs J N + restEpochs J N

/-- With enough epochs a leader calls, and there is a first call. -/
theorem bunch_first_call (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (G : Graded r α c) (S : Sides r α c b b' l l' s) (B : Bunch r α c H s) (hE : r.EpochsBetween (castEpochs J N) s T) :
    ∃ t, (s ≤ t ∧ t ≤ T) ∧ Calling r α c b b' l l' t ∧ (∀ q, s ≤ q → q < t → ¬ Calling r α c b b' l l' q) ∧ r.EpochsBetween (restEpochs J N) t T := by
  obtain ⟨T', hE₁, hE₂⟩ := epochs_add _ hE
  have t1 := epochs_le hE₂
  have hc : ∃ t, s ≤ t ∧ t < T' ∧ Calling r α c b b' l l' t := by
    by_contra no
    push Not at no
    exact bunch_quiet_ends (T := T') ⟨O.duo, O.frame, fun u hu => O.opn u (by omega)⟩ hH hN hJ G S B (fun t h1 h2 => no t h1 h2) hE₁
  obtain ⟨g1, g2, g3⟩ := Nat.find_spec hc
  exact ⟨Nat.find hc, ⟨g1, by omega⟩, g3, fun q h1 h2 h3 => Nat.find_min hc h2 ⟨h1, by omega, h3⟩, epochs_earlier (by omega) hE₂⟩

/-- **From a bunch at rest the start is over in time, with no alternative.**  Every even `n ≥ 8`; the followers rest, not at one height perhaps, their colours are `Graded`, and no leader is, or goes, inside, or aims above its place.  The
colours of the leaders are arbitrary: different ones, not the last one, or worn by no follower. -/
theorem over_of_bunch (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (G : Graded r α c) (S : Sides r α c b b' l l' s) (B : Bunch r α c H s) (still : ∀ f, IsFol r α c f → tgt r α c s f = plc r α c s f)
    (low : BunchLow r α c l s ∧ BunchLow r α c l' s) (hE : r.EpochsBetween (castEpochs J N) s T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨t, ⟨t1, t2⟩, ⟨⟨Ξ, top⟩, look⟩, first, hR⟩ := bunch_first_call O hH hN hJ G S B hE
  have st := bunch_lasts O G S B t2 first
  have rest : ∀ q, s ≤ q → q ≤ t → ∀ f, IsFol r α c f → plc r α c q f = plc r α c s f := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => exact fun _ _ _ => rfl
    | succ q hq ih =>
      intro h f hf
      have h3 := ih (by omega) f hf
      rcases D.one q f with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, (st q hq (by omega)).2 f hf, still f hf, h3, mix_self]
      · rw [e1, h3]
  have sunk' : BunchLow r α c l' t := by
    rcases t1.eq_or_lt with h | h
    · rw [← h]; exact low.2
    · exact bunch_low_on O G S B t2 first le_rfl h (.inr low.2)
  have sunk : BunchLow r α c l t := by
    rcases t1.eq_or_lt with h | h
    · rw [← h]; exact low.1
    · exact bunch_low_on O.symm G S.symm B t2 (fun q h1 h2 h => first q h1 h2 h.symm) le_rfl h (.inr low.1)
  exact graded_rest_call_ends O n8 hH hN hJ G (st t t1 le_rfl).1.1 top look (fun f hf => by rw [(st t t1 le_rfl).2 f hf, rest t t1 le_rfl f hf]; exact still f hf)
    (fun _ V => V.high D.b0' (congrArg Prod.snd top.2.2) sunk') (fun _ V => V.high D.b0 (congrArg Prod.snd top.2.1) sunk) hR

/-- **From any bunch**, followers under way or not: over in time, or in the **first** epoch a leader calls at a common height as `SevenLastManyEightCalls.OldCall` says. -/
theorem over_or_old_graded (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (G : Graded r α c) (S : Sides r α c b b' l l' s) (B : Bunch r α c H s) (hk : r.Epoch s k') (hE : r.EpochsBetween (castEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, (s ≤ t ∧ t < k') ∧ (Sides r α c b b' l l' t ∧ Bunch r α c H t) ∧ OldCall r α c b b' Ξ l l' s t := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨t, ⟨t1, t2⟩, ⟨⟨Ξ, top⟩, look⟩, first, hR⟩ := bunch_first_call O hH hN hJ G S B hE
  have first' : ∀ q, s ≤ q → q < t → ¬ Calling r α c b' b l' l q := fun q h1 h2 h => first q h1 h2 h.symm
  obtain ⟨S', B'⟩ := (bunch_lasts O G S B t2 first t t1 le_rfl).1
  have n1 : ∀ q, s ≤ q → q < t → r.Looks q l' → ¬ ClimbsOff r α c b' Ξ l' t := fun q h1 h2 hl V =>
    V.high D.b0' (congrArg Prod.snd top.2.2) (bunch_low_on O G S B t2 first h1 h2 (.inl hl))
  have n2 : ∀ q, s ≤ q → q < t → r.Looks q l → ¬ ClimbsOff r α c b Ξ l t := fun q h1 h2 hl V =>
    V.high D.b0 (congrArg Prod.snd top.2.1) (bunch_low_on O.symm G S.symm B t2 first' h1 h2 (.inl hl))
  rcases Nat.lt_or_ge t k' with tk | tk
  · have left : (∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ tgt r α c t f ≠ plc r α c t f) ∨
        (r.Looks t l ∧ ClimbsOff r α c b' Ξ l' t ∧ ∀ q, s ≤ q → q < t → ¬ r.Looks q l') ∨ (r.Looks t l' ∧ ClimbsOff r α c b Ξ l t ∧ ∀ q, s ≤ q → q < t → ¬ r.Looks q l) := by
      by_contra hno
      push Not at hno
      obtain ⟨still, h1, h2⟩ := hno
      refine graded_rest_call_ends O n8 hH hN hJ G S' top look still (fun h V => ?_) (fun h V => ?_) hR
      · obtain ⟨q, q1, q2, q3⟩ := h1 h V
        exact n1 q q1 q2 q3 V
      · obtain ⟨q, q1, q2, q3⟩ := h2 h V
        exact n2 q q1 q2 q3 V
    refine .inr ⟨t, Ξ, ⟨t1, tk⟩, ⟨S', B'⟩, ⟨top, look, fun h => ?_, fun u h => h.2.ends O.symm hH.symm hN hJ h.1 hR, fun u h => h.2.ends O hH hN hJ h.1 hR⟩, first, left⟩
    rcases left with ⟨f, -, h'⟩ | ⟨-, V, -⟩ | ⟨-, V, -⟩
    · exact h' (congrFun h f)
    · exact V.2.2 (by rw [h]; exact top.2.2)
    · exact V.2.2 (by rw [h]; exact top.2.1)
  exfalso
  obtain ⟨q, q1, q2, q3, -⟩ := SevenLooseCut.next_look D hk l'
  obtain ⟨q', q1', q2', q3', -⟩ := SevenLooseCut.next_look D hk l
  refine graded_rest_call_ends O n8 hH hN hJ G S' top look (fun f hf => ?_) (fun _ => n1 q q1 (by omega) q3) (fun _ => n2 q' q1' (by omega) q3') hR
  obtain ⟨h3, h4⟩ := bunch_rests O G S B hk t2 first t tk le_rfl f hf
  exact Prod.ext (target_on_column D hf t) (h4.trans h3.symm)

/-- **The join, from a rest**, `n ≥ 8`: over in time; or `LeaderLeft`, or `EightLeft` with three or more colours, and then, for `Graded` colours, no bunch at rest with sunk leaders occurs while `castEpochs` epochs are left. -/
theorem over_or_never_bunched (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      ((Graded r α c → ∀ τ H, r.EpochsBetween (castEpochs J N) τ T → Sides r α c b b' l l' τ → Bunch r α c H τ → (∀ f, IsFol r α c f → tgt r α c τ f = plc r α c τ f) →
          ¬ (BunchLow r α c l τ ∧ BunchLow r α c l' τ)) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  rcases SevenLastManyEightCommon.over_or_never_common D n8 hF hH hN hJ K hE with h | ⟨-, h2⟩
  · exact .inl h
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  exact .inr ⟨fun G τ H hτ S B still low => hO (over_of_bunch D n8 hF hH hN hJ G S B still low hτ), h2⟩

/-- **`EightLeft` when no follower wears a colour of a leader**: at that last step every follower but the one that is called is exactly on its row, for the level that is read.  A necessary condition only. -/
theorem eight_bare (D : Duo r α c e b b' l l') (h : SevenLastManyHuesSmall.EightLeft r α c l l' s T) (bare : ∀ f, IsFol r α c f → w.1.col f ≠ w.1.col l ∧ w.1.col f ≠ w.1.col l') :
    ∃ t g X, (s ≤ t ∧ t ≤ T) ∧ SevenLooseCut.Called r α c t g ∧ ∀ f, f ≠ g → IsFol r α c f → (plc r α c t f).2 = rowOf w.1.col X f := by
  obtain ⟨-, t, h1, h2, -, -, -, g, a, X, hg, V, -⟩ := h
  refine ⟨t, g, X, ⟨h1, h2⟩, hg, fun f fg hf => ?_⟩
  have h0 : gap w.1.col (plc r α c t) X f = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, h3, -⟩ := (V.others f fg (D.inner t hf).foll).2 h0
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact (bare f hf).1 h3.symm
    · exact (bare f hf).2 h3.symm
  unfold gap at h0
  linarith

end runs

end SevenLastManyEightCast

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
