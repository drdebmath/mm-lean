module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInLess

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Crest` does not occur for `n ≥ 10`

Hub task 7824, after 7818 (`SevenLastHomeInLess.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: a smaller residual `InFlat` for `InCrest`, which is not shown to end, nor shown to be impossible.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of `l'` is off its base column, here strictly inside.  `X` is the height that the robot reads which looks at
`t` (`Reads`).  `Crest`: `l'` is at `X - 1/4` or higher, and exactly one follower of its half is above its row under the height of `l'`.  `Flat`: the whole half of `l'` rests at the height of `l'` and has one colour.

## Results

1. **`Crest` cannot occur at a first last step for even `n ≥ 10`** (`no_crest`), if the target of `l'` is strictly inside and the followers of its half are at most `1/4` from their rows under `X`.  Nothing is asked of the colours, of the targets
   of the followers, of the other half, or of `l`.  So with no foreign colour read the four reasons that `InCrest` has with `Crest` are gone for `n ≥ 10`: far old targets, one colour in the half of `l`, `HighAim` for `l`, and `TooHigh`.
2. **So the half of `l'` is `Flat`** for `n ≥ 10` (`flat_of_reads`), or the follower that misreads its colour is in this half (`ForeignIn`).  If no foreign colour is read the target of `l` is not strictly inside too (`aim_not_inside`).
3. **Together** (`over_or_inFlat`, `over_or_homeFlat`), even `n ≥ 8`, at the first last step after a rest: over in time, or `InFlat` in place of `InCrest`.  For `n ≥ 10` and no foreign colour only `Flat` with far old targets is left, with `Lean` or
   without `Sheer` (`InFlat.flat`).

## Why

Let `u < t` be the last look of `l'` (`Past.look`).  It saw a service under its own height `Y`, and nobody of its half is called after `u`.  With `Crest` one follower `j` of the half was at `Y` at `u` with an old target, and the others were on their
rows under `Y` (`SevenLastHomeInside.Flow.nearer`).
* `j` is not the nearest follower `ν` of the half: that one would land `1` or more above its row (`Flow.near_lands`).
* At the last call `x` of `j` the reading was higher than `Y` (`Flow.sunk`), and the others were at this reading or on their rows under it.  So they have sunk since.
* For `n ≥ 10` the half has two more followers, `f` and the farther one `f'`.  Neither is called after `x` (`Flow.out_start`, `Flow.out_stay`), so both were already under way at `x`, from calls at `m` and `m'`.
* If `m' ≤ m`: after the call of `f'` the leader never comes back as far inside as a signal point of `f` (`call_target_le`, `stay_out`).
* If `m < m'`: from the call of `f` on the leader is not under the end of the ray of `f'` (`rise_on`), so it signals to `f'` at most the true rank.  Then `f'` does not go below its row under the reading at `m'`, and this reading is at most `Y`.  But at `m'`
  the nearest follower was on its row under this reading, and at `x > m'` on its row under a higher one, while followers only sink.
* **`n = 8`**: a half has three followers, so there is no `f'`, and the argument says nothing.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds'* are `hH : Low` (at the start no leader is
more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hF : IsFrame` and `hJ` (a lower bound for `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`,
`home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Inside* is that the target of `l'` is strictly inside (`inw`; `inw'` in `aim_not_inside`).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t`
to `T`, *Long* with `crestEpochs`.  *Past* is `P : Past` (`s₀ ≤ t`, all rest at `s₀`; from `s₀` to `t` `Loose` and no leader outside; no last step before `t`).

*Flow* is `F : SevenLastHomeInside.Flow` (one half in numbers from `s₀` to `t`), *Up* is `nd` (`j` is not `Down` from `s₀` to the time named).  *Call(f, m)* is: `P m = C f k`, `v m = X - S f k` with `1 ≤ k ≤ M` (the leader is at a signal point of `f` under `X`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeFlat`** (item 3) | Duo, `8 ≤ n`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeFlat` for one of the two leaders |
| **`over_or_inFlat`** (item 3) | Duo, `8 ≤ n`, `hF`, Bounds', Rooted, Exit, Home, Read, `h : InCrest` | PROVED: over in time, or `InFlat` |
| **`no_crest`** (item 1) | Past, Open, `10 ≤ n`, Bounds', Exit, `home'` (`l'` home), Inside, `near` (the followers of the half of `l'` at most `1/4` from their rows, places only) | PROVED: `Crest` does not hold |
| **`flat_of_reads`** (item 2) | Open, `10 ≤ n`, Bounds', Rooted, Exit, Home, Read, Inside | PROVED: `Flat` or `ForeignIn` |
| **`aim_not_inside`** (item 2) | Open, `10 ≤ n`, Bounds', Rooted, Exit, Home, Read, `own` (not `Foreign`), Inside | PROVED: the target of `l` is not strictly inside |
| `InFlat.flat` (item 3) | `h : InFlat`, `10 ≤ n`, `own` (not `Foreign`) | PROVED, one state |
| `HomeFlat.crest` | `h : HomeFlat` | PROVED: `HomeCrest` holds |
| **`no_ridge`** | Flow; `j`, `f`, `f'` in the half, none of them `ν`, `f ≠ j`, `f' ≠ j`, `ff` (`f` nearer than `f'`); `s₀ ≤ u ≤ t`; `yu`, `pend` (`j` at the height of the leader at `u`, with a lower target); `rows` (all others on their rows under this height) | PROVED: numbers, impossible |
| `rise_on` | Flow; `j`, `f`, `f'` in the half, `j ≠ ν`, `f ≠ ν`, `ff`; `s₀ ≤ m ≤ x ≤ t`; Up to `x`; Call(f, m), `yj`, `yν` (`j` at `X`, `ν` on its row under `X` at `m`), `νlow` (`ν` is `Down` at `m`); `k1'`, `k2'`, `e1'` (`P x = C f' k'`, `1 ≤ k' ≤ M`) | PROVED: numbers |
| `call_no_dive` | Flow; `j`, `f` in the half, neither is `ν`; `s₀ ≤ w₀ < m ≤ t`; `nd` (`j` is not `Down` at `w₀`), `a2` (the leader has no old target in height at `w₀`); Call(f, m), `yj`, `yν` as in `rise_on`; `a5`, `a6`, `b3` (a way straight down from `w₀` to `m`, no follower more than `3/4` lower at `w₀`) | PROVED: numbers, impossible |
| `call_target_le` | Flow; `j`, `f` in the half; `s₀ ≤ m ≤ t`; Up to `m`; Call(f, m), `yj` (`j` at `X`) | PROVED: numbers |
| `stay_out` | Flow; `j` in the half; `s₀ ≤ m`, `x ≤ t`; Up to `x`; `low` (each follower of the half has `A g ≤ B` or is `Down` at `m`); `p`, `p'` (the leader and its target are at most `B` inside at `m`) | PROVED: numbers |
| `ray_inside_le` | Flow; `f`, `g` in the half, `g` not nearer than `f` | PROVED: numbers |
| `InFlat`, `HomeFlat` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  `call_no_dive` is the last case of `Flow.rise_start`, and `rise_on` follows `Flow.rise_stay`; they are proved
again, as here the farther follower may be `Down`, which those lemmas exclude.

**Not covered here.**

* **What follows `InFlat`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InCrest`:
  * *a foreign colour is read* (`Foreign`), and `Kept`.  New is only that for `n ≥ 10` the half of `l'` is then `Flat`, or the follower that reads the foreign colour is in this half; for `n = 8` nothing is new;
  * *no foreign colour, `Crest`, `n = 8`*, with one of: far old targets (`FarAims`); one colour in the half of `l`; `HighAim` for `l`; `TooHigh`.  Nothing is shown for these four;
  * *no foreign colour, `Flat`, far old targets*, any even `n ≥ 8`, and `Lean` holds or `Sheer` fails.  Nothing is new here;
  * *no foreign colour, `Flat`, no far old targets, `n = 8`, one colour in the half of `l`*.  Nothing is new here.
* No run or state with `InFlat` is given.  `no_crest` is a statement on runs: no state with `Crest` is given for `n ≥ 10`, and it is not shown that one occurs for `n = 8`.  So `InFlat` is not shown to be strictly smaller than `InCrest` as a condition on runs.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeFlat` as it is.
* **A leader off its base column at `t`**, but for `l` in `no_crest`; case C; **`n = 6`**; odd teams; case A2.1.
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

namespace SevenLastHomeInCrest

/-! ## 1. One half in numbers: three followers beside the nearest one -/

section numbers

open SevenLastHomeInside (Cal Flow)
open SevenLastHomeInside.Flow (way_le way_ge part_le)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f f' g j q : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t : ℕ}

/-- The signal point for the true rank of `g` is not farther inside than the first one of a follower `f` that is not farther. -/
theorem ray_inside_le (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) (hg : g ∈ H) (h : ¬ κ g < κ f) : A g ≤ C f 1 := by
  have r1 := F.sg.rk1 g hg
  have r2 := F.sg.rkM g hg
  rw [(F.sg.own g hg).1]
  by_cases e : f = g
  · subst e; exact F.top1 hf _ r1 r2
  · have h1 : κ f < κ g := lt_of_le_of_ne (not_lt.1 h) fun h => e (F.fan.key f hf g hg h)
    exact (F.sg.wide hf hg le_rfl (r1.trans r2) r1 r2 (F.sg.far f hf g hg h1 _ _ le_rfl (r1.trans r2) r1 r2)).le

/-- **The leader stays less than `B` inside**, place and target, if each follower whose ray ends farther inside is `Down`; `j` is not `Down`. -/
theorem stay_out (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) {B : ℝ} {m x : ℕ} (h1 : x ≤ t) (nd : ∀ w, s₀ ≤ w → w ≤ x → ¬ SevenLastHomeInside.Down y v v' j w) (m1 : s₀ ≤ m)
    (low : ∀ g ∈ H, A g ≤ B ∨ SevenLastHomeInside.Down y v v' g m) (p : P m ≤ B) (p' : P' m ≤ B) : ∀ w, m ≤ w → w ≤ x → P w ≤ B ∧ P' w ≤ B := by
  intro w h
  induction w, h using Nat.le_induction with
  | base => exact fun _ => ⟨p, p'⟩
  | succ w h ih =>
    intro h2
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases F.lead w (by omega) (by omega) with ⟨⟨a1, -⟩, β, b0, b1, a3, -⟩ | ⟨⟨a1, -⟩, ⟨-, a3⟩, mv⟩
    · exact ⟨by rw [a3]; nlinarith, by rw [a1]; exact i2⟩
    refine ⟨by rw [a1]; exact i1, ?_⟩
    rcases F.look hj a3 (nd w (by omega) (by omega)) mv with ⟨b1, -⟩ | ⟨g, hg, s, s', t0, t1, t0', t1', b1, b2, -, -, dir, -⟩ | ⟨-, b2, -⟩ | ⟨b1, -, -⟩
    · rw [b1]; exact i1
    · have Ag := (F.sg.nums hg).1
      rcases low g hg with l | l
      · rw [b2.1]; exact part_le t1' Ag.le l
      · have h3 := (F.down_on hg m1 h l (by omega)).1
        have h4 := (F.ray_near hg (X := y w j) t0 t1).1
        rw [← b1.2] at h4
        have h5 : s' < s := by
          rcases dir with h5 | h5
          · linarith [h5.2]
          · exact h5.1
        rw [b2.1]; rw [b1.1] at i1; nlinarith
    · exact b2.trans i1
    · rw [b1]; exact i1

/-- At a call of `f`, with `j` at the reading, the target of the leader is not farther inside than the first signal point of `f`. -/
theorem call_target_le (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (hf : f ∈ H) {m k : ℕ} {X : ℝ} (h1 : m ≤ t) (nd : ∀ w, s₀ ≤ w → w ≤ m → ¬ SevenLastHomeInside.Down y v v' j w)
    (m1 : s₀ ≤ m) (k1 : 1 ≤ k) (k2 : k ≤ M) (e1 : P m = C f k) (e2 : v m = X - S f k) (yj : y m j = X) : P' m ≤ C f 1 := by
  have Pm : P m ≤ C f 1 := by rw [e1]; exact F.top1 hf k k1 k2
  rcases F.leg m1 h1 with ⟨⟨a1, -⟩, -⟩ | ⟨w₀, u1, u2, ⟨a1, a2⟩, mv, way⟩
  · rw [a1]; exact Pm
  obtain ⟨γ, g0, g1, a3, a4, -⟩ := way m u2.le le_rfl
  rcases F.look hj a2 (nd w₀ u1 (by omega)) mv with ⟨b1, -⟩ | ⟨g, hg, s, s', t0, t1, t0', t1', b1, b2, -, -, -, -⟩ | ⟨-, b2, -⟩ | ⟨b1, -, -⟩
  · rw [b1, sub_self, mul_zero, add_zero] at a3
    rw [b1, ← a3]; exact Pm
  · by_cases h : κ g < κ f
    · have c7 : P m = (s + γ * (s' - s)) * A g := by rw [a3, b1.1, b2.1]; ring
      have c8 : v m = y w₀ j - (s + γ * (s' - s)) * d g := by rw [a4, b1.2, b2.2]; ring
      have h2 := F.sg.cross hg hf h k1 k2 c7 c8 e1 e2
      have h3 := F.anti hj u1 u2.le h1
      linarith
    · rw [b2.1]; exact part_le t1' (F.sg.nums hg).1.le (ray_inside_le F hf hg h)
  · have a5 : P' m ≤ P m := by rw [a3]; exact way_le g1 b2
    exact a5.trans Pm
  · have a5 : P' m = P m := by rw [a3, b1]; ring
    rw [a5]; exact Pm

/-- **No dive before a call of `f`**: if the last look before the call `m` of `f`, not the nearest follower, was at `w₀`, and the nearest one is on its row at `m`, the leader did not go straight down (as in `Flow.rise_start`). -/
theorem call_no_dive (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (jν : j ≠ ν) (hf : f ∈ H) (fν : f ≠ ν) {w₀ m k : ℕ} {X : ℝ} (h1 : m ≤ t) (m1 : s₀ ≤ m)
    (nd : ¬ SevenLastHomeInside.Down y v v' j w₀) (u1 : s₀ ≤ w₀) (u2 : w₀ < m) (a2 : v' w₀ = v w₀) (k1 : 1 ≤ k) (k2 : k ≤ M) (e1 : P m = C f k) (e2 : v m = X - S f k) (yj : y m j = X) (yν : y m ν = X - ρ ν)
    (a5 : ∀ w, w₀ ≤ w → w ≤ m → P w = P w₀) (a6 : v m ≤ v w₀) (b3 : ∀ g ∈ I, v w₀ - 3 / 4 ≤ y w₀ g) : False := by
  have rν := (F.sg.nums F.mem).2.2.2
  have hX : X ≤ y w₀ j := by rw [← yj]; exact F.anti hj u1 u2.le h1
  have h2 := F.sg.third hf k1 k2
  have h3 := b3 ν (F.sub F.mem)
  obtain ⟨a, l1, l2, hh⟩ := F.half w₀ u1 (by omega)
  have Pa : P w₀ < a := by rw [← a5 m u2.le le_rfl, e1]; exact l1 f hf fν k k1 k2
  have keep := F.same F.mem u1 u2.le h1 fun x' p1 p2 ⟨_, k'', q1, q2, q3, _⟩ => by
    rw [a5 x' p1 p2.le] at q3
    linarith [l2 k'' q1 q2]
  rcases hh with ⟨T, -⟩ | K
  swap
  · linarith [K.1]
  have pν : z w₀ ν < y w₀ ν := by
    refine lt_of_le_of_ne (F.sink w₀ u1 (by omega) ν F.mem) fun h => ?_
    have h4 := F.sink m m1 h1 ν F.mem
    rw [keep, h] at h4
    linarith
  rcases T.pend pν with h | ⟨X'', n1, n2, n3, n4⟩
  · linarith [h.1]
  have n5 : y w₀ j = X'' := (n1 j hj jν).resolve_right fun h => nd ⟨h.2, by rw [a2]; exact h.2⟩
  rcases n4 with h | ⟨-, h⟩
  · have h4 := F.sink m m1 h1 ν F.mem
    rw [keep] at h4
    linarith
  · obtain ⟨g, hg, h4⟩ := (h Pa).2.2.2
    linarith [b3 g hg]

/-- **From a call of `f` to a later call of a farther follower `f'`** the leader is not under the end of the ray of `f'`, under the reading of the row of the nearest follower.  `j` is a follower that is not `Down`; `f'` may be `Down`. -/
theorem rise_on (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (jν : j ≠ ν) (hf : f ∈ H) (fν : f ≠ ν) (hf' : f' ∈ H) (ff : κ f < κ f') {m x k k' : ℕ} {X : ℝ} (h1 : x ≤ t)
    (nd : ∀ w, s₀ ≤ w → w ≤ x → ¬ SevenLastHomeInside.Down y v v' j w) (m1 : s₀ ≤ m) (m2 : m ≤ x) (k1 : 1 ≤ k) (k2 : k ≤ M) (e1 : P m = C f k) (e2 : v m = X - S f k) (yj : y m j = X) (yν : y m ν = X - ρ ν)
    (νlow : SevenLastHomeInside.Down y v v' ν m) (k1' : 1 ≤ k') (k2' : k' ≤ M) (e1' : P x = C f' k') : y x ν + ρ ν - d f' ≤ v x := by
  have vm : X - d f' ≤ v m := by
    have := F.sg.far f hf f' hf' ff k _ k1 k2 (F.sg.rk1 f' hf') (F.sg.rkM f' hf')
    rw [← (F.sg.own f' hf').2] at this
    rw [e2]; linarith
  have start : X - d f' ≤ v' m := by
    rcases F.leg m1 (m2.trans h1) with ⟨⟨-, a1⟩, -⟩ | ⟨w₀, u1, u2, ⟨a1, a2⟩, mv, way⟩
    · rw [a1]; exact vm
    obtain ⟨γ, g0, g1, a3, a4, -⟩ := way m u2.le le_rfl
    have hX : X ≤ y w₀ j := by rw [← yj]; exact F.anti hj u1 u2.le (m2.trans h1)
    rcases F.look hj a2 (nd w₀ u1 (by omega)) mv with ⟨-, b2⟩ | ⟨g, hg, s, s', t0, t1, t0', t1', b1, b2, -, -, -, -⟩ | ⟨b1, -, -⟩ | ⟨b1, b2, b3⟩
    · rw [b2, sub_self, mul_zero, add_zero] at a4
      rw [b2, ← a4]; exact vm
    · by_cases h : κ g < κ f'
      · rw [b2.2]; linarith [F.ray_low hf' hg (.inr h) s' t0' t1']
      · exfalso
        have c7 : P m = (s + γ * (s' - s)) * A g := by rw [a3, b1.1, b2.1]; ring
        have h2 : s + γ * (s' - s) ≤ 1 := by nlinarith
        have h3 := part_le h2 (F.sg.nums hg).1.le (ray_inside_le F hf' hg h)
        have h4 := F.sg.wide hf hf' k1 k2 le_rfl (k1.trans k2) (F.sg.far f hf f' hf' ff k 1 k1 k2 le_rfl (k1.trans k2))
        rw [← c7, e1] at h3
        linarith
    · rw [b1, sub_self, mul_zero, add_zero] at a4
      rw [b1, ← a4]; exact vm
    · exact (call_no_dive F hj jν hf fν (m2.trans h1) m1 (nd w₀ u1 (by omega)) u1 u2 a2 k1 k2 e1 e2 yj yν (fun w h h' => by
        obtain ⟨γ, -, -, a3, -, -⟩ := way w h h'
        rw [a3, b1]; ring) (by rw [a4]; exact way_ge g0 b2) b3).elim
  have key : ∀ w, m ≤ w → w ≤ x → y w ν + ρ ν - d f' ≤ v w ∧ y w ν + ρ ν - d f' ≤ v' w := by
    intro w h
    induction w, h using Nat.le_induction with
    | base => exact fun _ => ⟨by linarith, by linarith⟩
    | succ w h ih =>
      intro h2
      obtain ⟨i1, i2⟩ := ih (by omega)
      have h3 := (F.fall w (by omega) (by omega) ν F.mem).1
      rcases F.lead w (by omega) (by omega) with ⟨⟨-, a2⟩, β, b0, b1, -, a4⟩ | ⟨⟨a1, a2⟩, ⟨-, a3⟩, mv⟩
      · have := SevenLooseHalves.le_mix' b0 b1 i1 i2
        exact ⟨by rw [a4]; linarith, by rw [a2]; linarith⟩
      refine ⟨by rw [a2]; linarith, ?_⟩
      have h4 := (F.down_on F.mem m1 h νlow (by omega)).1
      rcases F.look hj a3 (nd w (by omega) (by omega)) mv with ⟨-, b2⟩ | ⟨g, hg, s, s', t0, t1, t0', t1', b1, b2, all, near, -, -⟩ | ⟨b1, -, -⟩ | ⟨-, -, b3⟩
      · rw [b2]; linarith
      · have h5 := F.ray_near hg (X := y w j) t0 t1
        have h6 := F.ray_near hg (X := y w j) t0' t1'
        rw [← b1.2] at h5
        rw [← b2.2] at h6
        have h7 := (all ν F.mem).resolve_left fun h => by linarith [h5.1]
        by_cases hg' : g = f' ∨ κ g < κ f'
        · rw [b2.2]; linarith [F.ray_low hf' hg hg' s' t0' t1']
        · -- a ride on a farther ray: the leader never comes back as far inside as a signal point of `f'`
          exfalso
          obtain ⟨n1, n2⟩ := not_or.1 hg'
          have fg : κ f' < κ g := lt_of_le_of_ne (not_lt.1 n2) fun h => n1 (F.fan.key f' hf' g hg h).symm
          have B1 := ray_inside_le F hg hg (lt_irrefl _)
          have := stay_out F hj (B := C g 1) h1 nd (m := w + 1) (by omega) (fun q hq => ?_) (by rw [a1, b1.1]; exact part_le t1 (F.sg.nums hg).1.le B1)
            (by rw [b2.1]; exact part_le t1' (F.sg.nums hg).1.le B1) x (by omega) le_rfl
          · have h8 := F.sg.wide hf' hg k1' k2' le_rfl (k1'.trans k2') (F.sg.far f' hf' g hg fg k' 1 k1' k2' le_rfl (k1'.trans k2'))
            linarith [this.1]
          · by_cases hq' : κ q < κ g
            · have h8 := near q hq hq'
              have h9 := (F.fall w (by omega) (by omega) q hq).1
              have rq := (F.sg.nums hq).2.2.2
              exact .inr ⟨by rw [a2]; linarith [h5.2], by linarith [h6.2]⟩
            · exact .inl (ray_inside_le F hg hq hq')
      · rw [b1]; linarith
      · linarith [b3 ν (F.sub F.mem)]
  exact (key x m2 le_rfl).1

/-- **A pending follower `j`, not the nearest one, at the height of the leader at `u`, while all others of the half are on their rows, does not occur if the half has two more followers** `f`, `f'` beside `j` and the nearest one. -/
theorem no_ridge (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (jν : j ≠ ν) (hf : f ∈ H) (fν : f ≠ ν) (fj : f ≠ j) (hf' : f' ∈ H) (fν' : f' ≠ ν) (fj' : f' ≠ j)
    (ff : κ f < κ f') {u : ℕ} (h0 : s₀ ≤ u) (h1 : u ≤ t) (yu : y u j = v u) (pend : z u j < y u j) (rows : ∀ q ∈ H, q ≠ j → y u q = v u - ρ q) : False := by
  obtain ⟨x, x1, x2, ⟨X, k, k1, k2, e1, e2, oth, near, le, -⟩, -⟩ := F.last hj h0 h1 pend
  have nd : ∀ w, s₀ ≤ w → w ≤ u → ¬ SevenLastHomeInside.Down y v v' j w := fun w a b h => by linarith [(F.down_on hj a b h h1).1]
  have low : ∀ g ∈ H, κ g < κ j → SevenLastHomeInside.Down y v v' g x := fun g hg h => (F.at_call hj jν x1 (by omega) k1 k2 e1 e2 near).2.2 g hg (near g hg h)
  have hX := F.sunk hj h1 nd yu x1 x2 k1 k2 e1 e2 le low
  rw [yu] at hX
  have yν := near ν F.mem (F.min j hj jν)
  -- both `f` and `f'` were pending at the call of `j`
  have key : ∀ f ∈ H, f ≠ ν → f ≠ j → ∃ m, s₀ ≤ m ∧ m < x ∧ ∃ X' k', 1 ≤ k' ∧ k' ≤ M ∧ P m = C f k' ∧ v m = X' - S f k' ∧ y m j = X' ∧ (∀ q ∈ H, κ q < κ f → y m q = X' - ρ q ∧ SevenLastHomeInside.Down y v v' q m) ∧
      X' - (k' + 1 / 2) ≤ z u f := fun f hf fν fj => by
    have rf := (F.sg.nums hf).2.2.2
    have yfu := rows f hf fj
    have yfx : v u - ρ f < y x f := by rcases oth f hf fj with h | h <;> linarith
    have nocall : ∀ w, x ≤ w → w < u → ¬ Cal H ρ κ M C S f (y w) (P w) (v w) (z (w + 1) f) := by
      rintro w w1 w2 ⟨X', k', c1, c2, c3, c4, c5, c6, -, -⟩
      have fκ := (F.call_at hj hf fν fj (w := w) (by omega) (by omega) (nd w (by omega) w2.le) c1 c2 c3 c4 c5 c6).2
      have start := F.out_start hj hf fν (by omega) (fun w a b => nd w a (by omega)) x1 k1 k2 e1 e2 yν (near f hf fκ) fj
      have h3 := (F.out_stay hj (w := w) (by omega) (fun w' a b => nd w' a (by omega)) x1 k1 k2 e1 low start w w1 le_rfl).1
      have h4 := F.sg.wide hf hj c1 c2 le_rfl (k1.trans k2) (F.sg.far f hf j hj fκ k' 1 c1 c2 le_rfl (k1.trans k2))
      linarith
    have pf : z x f < y x f := by
      refine lt_of_le_of_ne (F.sink x x1 (by omega) f hf) fun h => ?_
      have := (F.still hf x1 x2.le h h1 fun x' a b => (F.foll x' (by omega) (by omega) f hf).resolve_right (nocall x' a b)).1
      linarith
    obtain ⟨m, m1, m2, ⟨X', k', c1, c2, c3, c4, c5, c6, -, c8⟩, -⟩ := F.last hf x1 (by omega) pf
    refine ⟨m, m1, m2, X', k', c1, c2, c3, c4, (F.call_at hj hf fν fj m1 (by omega) (nd m m1 (by omega)) c1 c2 c3 c4 c5 c6).1,
      fun q hq h => ⟨c6 q hq h, (F.at_call hf fν m1 (by omega) c1 c2 c3 c4 c6).2.2 q hq (c6 q hq h)⟩, ?_⟩
    rw [F.same hf x1 x2.le h1 nocall]; exact c8
  obtain ⟨m, m1, m2, X₁, i, c1, c2, c3, c4, c5, c6, -⟩ := key f hf fν fj
  obtain ⟨m', m1', m2', X₂, i', c1', c2', c3', c4', c5', c6', c8'⟩ := key f' hf' fν' fj'
  rcases Nat.lt_or_ge m m' with h | h
  · -- `f'` is called later, for a rank that is at most its own
    obtain ⟨n1, n2⟩ := c6 ν F.mem (F.min f hf fν)
    have h3 := rise_on F hj jν hf fν hf' ff (x := m') (by omega) (fun w a b => nd w a (by omega)) m1 h.le c1 c2 c3 c4 c5 n1 n2 c1' c2' c3'
    have h4 := (c6' ν F.mem (F.min f' hf' fν')).1
    rw [h4, c4'] at h3
    have h5 : i' ≤ rnk f' := by
      by_contra h
      have := F.sg.turn f' hf' _ i' (F.sg.rk1 f' hf') c2' (not_le.1 h)
      rw [← (F.sg.own f' hf').2] at this
      linarith
    have h6 : (i' : ℝ) ≤ rnk f' := by exact_mod_cast h5
    have h7 := F.sink u h0 h1 f' hf'
    rw [rows f' hf' fj', F.sg.row f' hf'] at h7
    have h8 := F.anti F.mem m1' m2'.le (by omega)
    linarith
  · -- `f'` is called first, and then the leader is too far out for `f`
    have h3 := (stay_out F hj (B := C f' 1) (m := m') (x := m) (by omega) (fun w a b => nd w a (by omega)) m1'
      (fun g hg => by
        by_cases hg' : κ g < κ f'
        · exact .inr (c6' g hg hg').2
        · exact .inl (ray_inside_le F hf' hg hg'))
      (by rw [c3']; exact F.top1 hf' i' c1' c2') (call_target_le F hj hf' (by omega) (fun w a b => nd w a (by omega)) m1' c1' c2' c3' c4' c5') m h le_rfl).1
    have h4 := F.sg.wide hf hf' c1 c2 le_rfl (c1.trans c2) (F.sg.far f hf f' hf' ff i 1 c1 c2 le_rfl (c1.trans c2))
    linarith

end numbers

/-! ## 2. `Crest` at the first last step -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half below far)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeWide (Mixed)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign FarAims HighAim)
open SevenLastHomeRest (Lean OutRest Crest Flat TooHigh)
open SevenLastHomeInRest (ForeignIn Kept InLess Past)
open SevenLastHomeInLess (Sheer InCrest HomeCrest crestEpochs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n} {a : Fin w.1.m} {s s₀ t T N J : ℕ} {H X : ℝ}

/-- **`Crest` does not occur at the first last step after a rest for `n ≥ 10`**, both leaders on their base columns or not, if `l'` is on its own, its target is strictly inside, and the followers of its half are within `1/4` of their rows. -/
theorem no_crest (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0)
    (near : ∀ g ∈ halfOf (plc r α c t) b', |gap w.1.col (plc r α c t) X g| ≤ 1 / 4) : ¬ Crest r α c b' l' X t := by
  rintro ⟨top, j, hj, up, oth⟩
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have R := SevenLastHomeInside.raw_of (N := N) O n6 hB0 hR (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  have tm₀ := P.team D le_rfl P.le
  have tmt := P.team D P.le le_rfl
  have hh : halfOf (plc r α c t) b' = halfOf (plc r α c s₀) b' := by
    ext g; rw [SevenSeenService.same_half tm₀ tmt, mem_half]
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead' s₀).1
  have F := R.flow V.mem V.min hq
  obtain ⟨u, u1, u2, u3, Sv⟩ := P.look D n6 home' inw
  have tmu := P.team D u1 u2.le
  have h4 := SevenLastHomeInRest.half_four tm₀ D.even n10 (D.lead' s₀).1
  rw [hh] at hj oth near
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (plc r α c t l').2 := ⟨_, rfl⟩
  rw [← hY] at top up oth Sv
  have gp : ∀ (Z : ℝ) g, gap w.1.col (plc r α c t) Z g = (plc r α c t g).2 - (Z - below w.1.col g) := fun Z g => rfl
  simp only [gp] at up oth near
  have vu : (plc r α c u l').2 = Y := by rw [u3 u le_rfl u2.le, ← hY]
  have P0 : ∀ x, u ≤ x → x ≤ t → -offs b' (plc r α c x l').1 = 0 := fun x h h' => by rw [u3 x h h', home', offs_base D.b0', neg_zero]
  have low : ∀ g ∈ halfOf (plc r α c s₀) b', 3 / 2 ≤ below w.1.col g := fun g hg => (F.sg.nums hg).2.2.2
  -- at the last look of `l'` each follower of its half was at `Y` or on its row
  have at_u : ∀ g ∈ halfOf (plc r α c s₀) b', (plc r α c u g).2 = Y ∨ (plc r α c u g).2 = Y - below w.1.col g := fun g hg => by
    obtain ⟨m1, m2⟩ := (SevenSeenService.same_half tm₀ tmu).1 hg
    rcases (Sv.foll g m1).2 with ⟨-, h⟩ | ⟨-, -, -, β, p, hp, ho, h, -⟩
    · exact h
    · exfalso
      obtain rfl : β = b' := own_unique hp.1 (D.lead' u).1 (tmu.onCol m1) ho m2
      obtain rfl := SevenSpan.lead_one D.n5 (D.cells u) hp (D.lead' u)
      exact SevenMixed.sig_off hp.1 (tmu.onCol m1) ho m1 (rk_pos (mem_palette w.1.col g)) (rk_le _ _) ((congrArg Prod.fst h).symm.trans (by rw [u3 u le_rfl u2.le]; exact home'))
  -- from then on nobody of the half is called
  have rest : ∀ g ∈ halfOf (plc r α c s₀) b', (tgt r α c u g).2 = (plc r α c u g).2 → (plc r α c t g).2 = (plc r α c u g).2 := fun g hg h =>
    (F.still hg u1 u2.le h le_rfl fun x h2 h3 => (F.foll x (by omega) h3 g hg).resolve_right fun ⟨_, k, q1, q2, q3, _⟩ => by
      have h5 := (F.sg.pos g hg k q1 q2).1
      have h6 := P0 x h2 h3.le
      linarith).1
  have fall : ∀ g ∈ halfOf (plc r α c s₀) b', (plc r α c t g).2 ≤ (plc r α c u g).2 := fun g hg => F.anti hg u1 u2.le le_rfl
  have sink : ∀ g ∈ halfOf (plc r α c s₀) b', (tgt r α c u g).2 ≤ (plc r α c u g).2 := fun g hg => F.sink u u1 u2.le g hg
  have yj : (plc r α c u j).2 = Y := (at_u j hj).resolve_right fun h => by linarith [fall j hj]
  have pend : (tgt r α c u j).2 < (plc r α c u j).2 := lt_of_le_of_ne (sink j hj) fun h => by
    have h2 := rest j hj h
    linarith [(abs_le.1 (near j hj)).2, low j hj]
  have rows : ∀ f ∈ halfOf (plc r α c s₀) b', f ≠ j → (plc r α c u f).2 = Y - below w.1.col f := fun f hf fj => (at_u f hf).resolve_left fun h => by
    rcases lt_trichotomy (far (plc r α c s₀) b' f) (far (plc r α c s₀) b' j) with h2 | h2 | h2
    · have h3 : (plc r α c u f).2 < (plc r α c u l').2 := F.nearer hj u1 u2.le pend hf h2
      linarith
    · exact fj (F.fan.key f hf j hj h2)
    · have pf : (tgt r α c u f).2 < (plc r α c u f).2 := lt_of_le_of_ne (sink f hf) fun h' => by
        have h3 := rest f hf h'
        linarith [oth f hf fj, low f hf]
      have h3 : (plc r α c u j).2 < (plc r α c u l').2 := F.nearer hf u1 u2.le pf hj h2
      linarith
  have rows' : ∀ f ∈ halfOf (plc r α c s₀) b', f ≠ j → (plc r α c u f).2 = (plc r α c u l').2 - below w.1.col f := fun f hf fj => by rw [vu]; exact rows f hf fj
  -- `j` is not the nearest one: it would land `1` or more above its row
  have jν : j ≠ ν := fun h => by
    subst h
    have h2 : (plc r α c u l').2 - below w.1.col j + 1 ≤ (tgt r α c u j).2 := F.near_lands u1 u2.le (P0 u le_rfl u2.le) (yj.trans vu.symm) pend hq.1 hq.2 (rows' q hq.1 hq.2)
    have h3 : (tgt r α c t j).2 = (tgt r α c u j).2 := F.same hj u1 u2.le le_rfl fun x h2 h3 ⟨_, k, q1, q2, q3, _⟩ => by
      have h5 := (F.sg.pos j hj k q1 q2).1
      have h6 := P0 x h2 h3.le
      linarith
    have h4 : (tgt r α c t j).2 ≤ (plc r α c t j).2 := F.sink t P.le le_rfl j hj
    linarith [(abs_le.1 (near j hj)).2]
  have h5 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s₀) b') (a := ν)
  have h6 := Finset.pred_card_le_card_erase (s := (halfOf (plc r α c s₀) b').erase ν) (a := j)
  obtain ⟨f, hf, f', hf', ff⟩ := Finset.one_lt_card.1 (by omega : 1 < (((halfOf (plc r α c s₀) b').erase ν).erase j).card)
  obtain ⟨fj, hf⟩ := Finset.mem_erase.1 hf
  obtain ⟨fν, hf⟩ := Finset.mem_erase.1 hf
  obtain ⟨fj', hf'⟩ := Finset.mem_erase.1 hf'
  obtain ⟨fν', hf'⟩ := Finset.mem_erase.1 hf'
  rcases lt_trichotomy (far (plc r α c s₀) b' f) (far (plc r α c s₀) b' f') with h | h | h
  · exact no_ridge F hj jν hf fν fj hf' fν' fj' h u1 u2.le (yj.trans vu.symm) pend rows'
  · exact ff (F.fan.key f hf f' hf' h)
  · exact no_ridge F hj jν hf' fν' fj' hf fν fj h u1 u2.le (yj.trans vu.symm) pend rows'

/-- **The shape of the half of `l'` for `n ≥ 10`**, at the first last step after a rest, both leaders home, the target of `l'` strictly inside: `Flat`, or the follower that misreads its colour is in this half. -/
theorem flat_of_reads (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (inw : offs b' (tgt r α c t l').1 < 0) :
    (∃ a, Flat r α c b' l' a t) ∨ ForeignIn r α c b' X t := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  rcases SevenLastHomeInRest.shape_of_reads O (by omega) hH hN K st first hE home home' R inw with (h | h) | h
  · refine .inr (by_contra fun hin => ?_)
    obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
    refine no_crest P O n10 hH hN hE home' inw (fun f hf => ?_) h
    have hi := inner_of tm (mem_half.1 hf).1
    rcases SevenLastHomeStrip.near_of_reads D home home' R with h | ⟨i, a, h1, h2, h3, h4, h5⟩
    · exact h f hi
    · exact h5 f (fun h => hin ⟨i, h ▸ hf, a, h1, h2, h3, h4, h5⟩) hi
  · exact .inl h
  · exact .inr h

/-- **The target of `l` is not strictly inside too**, for `n ≥ 10`, if no foreign colour is read. -/
theorem aim_not_inside (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (own : ¬ Foreign r α c X t) (inw' : offs b' (tgt r α c t l').1 < 0) : 0 ≤ offs b (tgt r α c t l).1 := by
  have D := O.duo
  have near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 :=
    (SevenLastHomeStrip.near_of_reads D home home' R).resolve_right fun ⟨i, a, h1, h2, h3, h4, _⟩ => own ⟨i, a, h1, h2, h3, h4⟩
  by_contra inw
  have h := (SevenLastHomeInRest.crest_both O (by omega) hH hN K st first hE home home' (not_le.1 inw) inw' near).1
  rcases flat_of_reads O n10 hH hN K st first hE home home' R inw' with ⟨a, F⟩ | ⟨i, _, a, h1, h2, h3, h4, _⟩
  · exact SevenLastHomeInRest.flat_not_crest D (by omega) home home' F h
  · exact own ⟨i, a, h1, h2, h3, h4⟩

/-! ## 3. The smaller residual -/

/-- **What is left with the target of `l'` strictly inside**: `InCrest`, and one of three.  A foreign colour is read, `Kept`, and `n = 8`, or `Flat`, or this colour is read in the half of `l'`.  Or none is read, `n = 8` and `Crest`, with the four reasons of
`InCrest`.  Or none is read and `Flat`, as in `InCrest`. -/
structure InFlat (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InCrest r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Kept r α c b b' l l' X t ∧ (w.1.n = 8 ∨ (∃ a, Flat r α c b' l' a t) ∨ ForeignIn r α c b' X t)) ∨
    (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ Crest r α c b' l' X t ∧ (FarAims r α c X t ∨ ¬ Mixed (plc r α c t) w.1.col b ∨ HighAim r α c b l X t ∨ TooHigh r α c l l' X t)) ∨
    (¬ Foreign r α c X t ∧ (∃ a, Flat r α c b' l' a t) ∧ 0 ≤ offs b (tgt r α c t l).1 ∧
      ((FarAims r α c X t ∧ (Lean r α c X t ∨ ¬ Sheer r α c b b' l l' X t)) ∨ (¬ FarAims r α c X t ∧ w.1.n = 8 ∧ ¬ Mixed (plc r α c t) w.1.col b)))

/-- **For `n ≥ 10` without a foreign colour** only `Flat` with far old targets is left, and `Lean` or not `Sheer`. -/
theorem InFlat.flat (h : InFlat r α c b b' l l' X t) (n10 : 10 ≤ w.1.n) (own : ¬ Foreign r α c X t) :
    (∃ a, Flat r α c b' l' a t) ∧ 0 ≤ offs b (tgt r α c t l).1 ∧ FarAims r α c X t ∧ (Lean r α c X t ∨ ¬ Sheer r α c b b' l l' X t) := by
  rcases h.why with h | h | ⟨-, F, aim, h | h⟩
  · exact absurd h.1 own
  · have := h.2.1; omega
  · exact ⟨F, aim, h⟩
  · have := h.2.1; omega

/-- `InCrest` at the first last step: over in time or `InFlat`. -/
theorem over_or_inFlat (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : InCrest r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ InFlat r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have shape : w.1.n = 8 ∨ (∃ a, Flat r α c b' l' a t) ∨ ForeignIn r α c b' X t := by
    by_cases n10 : 10 ≤ w.1.n
    · exact .inr (flat_of_reads O n10 hH hN K st first hE home home' R h.old.old.old.inw)
    · have h9 : w.1.n ≠ 9 := fun h9 => D.even (by rw [h9]; decide)
      exact .inl (by omega)
  refine .inr ⟨h, ?_⟩
  rcases h.why with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | h1
  · exact .inl ⟨h1, h2, shape⟩
  · refine .inr (.inl ⟨h1, ?_, h2, h3⟩)
    rcases shape with h4 | ⟨a, F⟩ | ⟨i, _, a, k1, k2, k3, k4, _⟩
    · exact h4
    · exact absurd h2 (SevenLastHomeInRest.flat_not_crest D n8 home home' F)
    · exact absurd ⟨i, a, k1, k2, k3, k4⟩ h1
  · exact .inr (.inr h1)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomeFlat (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InFlat r α c b b' l l' X t)

/-- It is part of `HomeCrest`. -/
theorem HomeFlat.crest (h : HomeFlat r α c b b' l l' t) : HomeCrest r α c b b' l l' t := by
  obtain ⟨X, R, h | h⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr h.old⟩]

/-- **Case B with both leaders home, the residual with `InFlat` for `InCrest`.** -/
theorem over_or_homeFlat (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeFlat r α c b b' l l' t ∨ HomeFlat r α c b' b l' l t := by
  have K' := SevenLastHomeInside.rooted_symm K
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  rcases SevenLastHomeInLess.over_or_homeCrest D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inFlat D n8 hF hH hN K st first E1 home home' R h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inFlat D.symm n8 hF hH.symm hN K' st first E1 home' home R h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInCrest

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
