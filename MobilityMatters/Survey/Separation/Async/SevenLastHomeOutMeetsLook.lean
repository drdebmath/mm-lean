module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutNearMeetsLeft

@[expose] public section

/-!
# Even teams, case B with both leaders home, the target of `l'` outside: no `Corner` for `n ≥ 12`, and one pattern of it for `n = 10`

Hub task 8044, after 8024 (`SevenLastHomeOutNearMeetsLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**, to item (3) of the task only: `Corner` is closed for `n = 12` (and again for `n ≥ 14`), and cut to one pattern of the state at `t` for `n = 10`.  Items (1) and (2),
what follows the look of `l'` at its end and `l'` going down below its line, are **open**, and nothing new is proved about them.

The first last step is at `t`: both leaders are exactly on their base columns, a height is read, and `l'` has its target outside, on its height (`OutLeft`).  At `σ` there is a homecoming on `H`, and `l'` looked at none between `t` and `σ` (`NearMeetsCome`).  `Corner` at `t`: the
follower `ν` of the half of `l'` that is nearest to `b'` is low and reads the colour of `l'`, which it does not have, and all other followers but at most two are exactly on their rows under the height `X` that `ν` reads, with ranks less than the one of `l`.

## Results

1. **`nearMeetsLook_two`**, one half in numbers: from a rest on, as long as the leader is not outside, no two followers beside the nearest one are both exactly on their rows under one height with older targets below.  (8024 excludes three.)  `nearMeetsLook_pending` is this for a run up to the first last step.
2. **`nearMeetsLook_no_corner`**: for `n ≥ 12` `Corner` at the first last step is not followed by a homecoming.  **`nearMeetsLook_corner`**: for `n = 10` it is `NearMeetsLookTen`, a condition on the state at `t`: the half of `l'` is `ν`, one follower on its row with an older target
   below it, and two others; and the whole half of `l` is on its rows under `X`, with ranks less than the one of `l`.
3. **`nearMeetsLook_rest`**: so for `n ≥ 12` all followers of the half of `l'` but one rest at `t`, and for `n = 10` this or `NearMeetsLookTen`.  **`nearMeetsLook_two_on`**: for `n ≥ 12` two followers of this half rest on `H` at `σ`.
4. **The residual** (`nearMeetsLook_over_or_out`, and `nearMeetsLook_over_or_home` for case B with both leaders home): over in time, or `NearMeetsLookOut`: as `NearMeetsLeftOut`, with result 3 added for the old targets of followers.  It is contained in `NearMeetsLeftOut`, and
   `NearMeetsLookHome` in `NearMeetsLeftHome`.  The numbers of epochs are the ones of 8024.

## Why two such followers do not occur

Let `g` be nearer than `f`, both exactly on their rows under `R` at `t`, with targets below.

* **`f` was called for a wrong rank** under some `L ≥ R`, as `g` was on its row under `L` then and does not rise.  So (`nearMeetsLook_first`) `f` is the first follower beside `ν` that is called, at some `x₀`, under the same `L` for the same wrong rank; before `x₀` the follower `g` rests on
  its row under `L`; and from `x₀` on the leader is in the disc of radius `1/3` under the level `L`, or on its rim at the signal point of a true rank or at the point of `x₀`.
* **`ν` got a target below its row under `L`.**  The call of `g` that gave its target is not for a wrong rank, so it was under some `L' < R`, and `ν` was on its row under `L'` then.
* **The first such call of `ν`, at `x`.**  `g` is still on its row under `L`.  So the call of `ν` is under `L` or under the height of `g`.
  * *`x ≥ x₀`*: the leader is at most `1/3` under `L`, so it is under `L`, and at the signal point of the true rank of `ν` (`nearMeetsLook_point`).  Then the target is not below the row.
  * *`x < x₀`, under `L`*: from `x` on the leader is in the disc or on the rim, now with the point of `x` (`nearMeetsLook_base`, `nearMeetsLook_run`).  At `x₀` it is at a signal point of `f`, so for the true rank of `f`; no.
  * *`x < x₀`, under the height of `g`*: the leader is more than `1/3` under `L` and stays so (`nearMeetsLook_low`), but at `x₀` it is not.
* **`Corner`.**  By `nearMeetsLeft_old` every follower of the half of `l'` beside `ν` and the two exceptions is on its row with an older target below.  So there is at most one, and this half has at most four followers.  It has five or more for `n ≥ 12`.

## Status

*Flow* is `F : Flow` (the events of one half from a rest at `s₀` to `t`, in numbers), *Inside* is `nn` (the leader is not outside from `s₀` to `t`).
*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot) and `hN` (a lower bound for `N`); *Bounds* is Low, `hF : IsFrame` and `hJ` (a lower bound for `J`).  *Eight*, *Ten*, *Twelve* are `8 ≤ n`, `10 ≤ n`, `12 ≤ n`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Late* is `hE` with `outEpochs N` epochs between `t` and `T`.  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.
*Come* is `C : NearMeetsCome` with `hT : σ ≤ T`; it contains that `l'` is home at `t`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`nearMeetsLook_over_or_home`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` (`nearMeetsLeftAll` epochs) | PROVED: over in time, or `NearMeetsLookHome` for one of the two leaders |
| **`nearMeetsLook_over_or_out`** | Duo, Eight, Bounds, Rooted, `hE` (`nearMeetsLeftAll` epochs), Home, Read, `h : OutLeft` | PROVED: over in time, or `NearMeetsLookOut` |
| `nearMeetsLook_out_of` | Open, Low, Rooted, Late, Home, Read, `h : NearMeetsLeftOut` | PROVED: `NearMeetsLookOut` |
| `NearMeetsLookOut.nearMeetsLeftOut`; `NearMeetsLookHome.nearMeetsLeftHome` | the residual `h` | PROVED: the one of 8024 |
| `nearMeetsLook_two_on` | Come, Open, Twelve, `home`, `h : NearMeetsLookRest` at `t` | PROVED: two followers of the half of `l'` rest on `H` at `σ` |
| **`nearMeetsLook_rest`** | Come, Open, Ten, Low, Rooted, Late, `home`, Read, `L : OutLeft` | PROVED: `NearMeetsLookRest` or `NearMeetsLookTen` at `t` |
| **`nearMeetsLook_no_corner`** | Come, Open, Twelve, Low, Rooted, Late, `home` | PROVED: not `Corner` at `t` |
| **`nearMeetsLook_corner`** | `h : Corner`, Come, Open, Ten, Low, Rooted, Late, `home` | PROVED: `NearMeetsLookTen` at `t` |
| **`nearMeetsLook_pending`** | Open, Eight, Low, Rooted, Late, `near : NearOne` (`ν`), `hf`, `hg`, `fν`, `gν`, `ne` (two followers of the half of `l'` beside `ν`), `ef`, `eg` (on their rows under one `X` at `t`), `pf`, `pg` (their targets are below) | PROVED: contradiction |
| **`nearMeetsLook_two`** | Flow, `st` (`s₀ ≤ t`), Inside, and `hf`, `hg`, `fν`, `gν`, `ne`, `ef`, `eg`, `pf`, `pg` as before | PROVED: contradiction |
| `nearMeetsLook_first` | Flow, `three` (two followers beside the nearest one and any other one), Inside, `hf`, `fν`, `h1`, `h2`, `hc` (a call of `f` at `x`), `eL` (`ν` is on its row under `L`), `low` (the target is below the row of `f` under `L`) | PROVED, over time |
| `nearMeetsLook_run` | Flow, Inside, `h₀` (a point of the circle under `L₀`), `h0`, `ut` (the times), `row` (some follower is on its row under the level), `drop` (the level does not rise), `base` (`NearMeetsLookSpot` at `x`) | PROVED, over time |
| `nearMeetsLook_base` | Flow, `h0`, `h1` (the times), `h₀` (the leader is on the circle under `L` at `x`), `hg`, `rest` (a follower is on its row under `L` from `s₀` to `x`) | PROVED |
| `nearMeetsLook_low` | Flow, `h0`, `ut` (the times), `hg`, `rest` (as before, from `s₀` to `u`), `lo` (the leader is more than `1/3` under `L` at `x`) | PROVED, over time |
| `nearMeetsLook_point`; `nearMeetsLook_high` | `F : Fan`, and `h` (in the disc or on the rim); for the first one `G : Signs`, `hf`, `k1`, `k2`; for the second one `h₀` | PROVED, numbers |
| `NearMeetsLookSpot`, `NearMeetsLookPlain`, `NearMeetsLookTen`, `NearMeetsLookRest`, `NearMeetsLookFoll`, `NearMeetsLookOut`, `NearMeetsLookHome` | | DEFINED |

All of this is proof; no simulation, no search and no other computation was run.  `nearMeetsLook_run` has the steps of the proof of `nearMeetsLeft_wrong` with any level, `nearMeetsLook_pending` the ones of `nearMeetsLeft_no_corner`, and `nearMeetsLook_two_on` a step of
`nearMeets_holds`.  The accepted files are not changed.

**Not covered.**

* **Item (1), the good view of `l'` at its end** (`NearMeetsLeftLook`), and a homecoming on `H` there: not shown to be over in time, and no admitted run is given.  Nothing new here.
* **Item (2), `l'` below its line, going down**: after that look, or on its way straight down at `τ` (three colours or more, the leaders `Apart`).  Nothing new here.
* **Item (3)**:
  * *`n = 10`*: `NearMeetsLookTen` stays; it is not known whether it occurs before a homecoming.  In case (c) `Corner` is excluded for `n = 10` too (`no_corner`, 7911).
  * *`n = 8`*: nothing new.  `corner_of_low` asks for ten robots, so for `n = 8` the reduction does not give `Corner`; a low misreading of `ν` (`LowReads`) stays as it is in 8024.
* **`Meets` for `n = 10, 12`**: that the half of `l'` holds `H` at `σ` (`HalfHolds`) is proved for `n ≥ 14` only.  For `n = 12` two resting followers on `H` are found here, and three are needed; so `NearMeetsEnd` and the look of `l'` at its end are not known for `n ≤ 12`.
* In all of these the other leader `l` may be inside, or above `H`, and followers of both halves may have old targets.
* The later reductions of `HalfAway`, `StuckOld`, `Reunion` and the false starts are not joined (the import closure is at its limit).  **`Ended`**, **`OldLead`** and **`Falsely`** (the half of `l` with one colour) are taken over as they are.
* **Strictness**: the residuals are contained in the old ones; that they are strictly smaller is not proved.  What was taken out, `Corner` for `n = 12` and for `n = 10` outside `NearMeetsLookTen`, does not occur in an open run.  Whether `NearMeetsLookOut` occurs at a first last step is
  not known.
* `NearMeetsLookTen` and `NearMeetsLookRest` are conditions on the state at `t`; `NearMeetsLookOut` as a whole is not a condition on one state, as `NearMeetsLeftState` also names later states.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `NearMeetsLookHome` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**; odd teams; case A2.1.
* The numbers of epochs are not sharp.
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

namespace SevenLastHomeOutMeetsLook

/-! ## 1. Two followers beside the nearest one are not both on their rows with older targets below -/

section numbers

open SevenLastHomeInside (Signs Move Cal Flow)
open SevenLastManyStates (Disc Rim spot_drop spot_mix spot_ray spot_break same_point)
open SevenLastHomeOutNearMeetsLeft (nearMeetsLeft_spot nearMeetsLeft_wrong nearMeetsLeft_call nearMeetsLeft_fall)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t x u : ℕ} {L R P₀ v₀ L₀ p q p' q' : ℝ} {ℓ : ℕ → ℝ}

/-- **Place `(p, q)` and target `(p', q')` of the leader under the level `L`**: the place is in the disc or on its rim, and so is the target, or it is outside on the same height. -/
def NearMeetsLookSpot (H : Finset (Fin N)) (A d : Fin N → ℝ) (P₀ v₀ L₀ L p q p' q' : ℝ) : Prop :=
  (Disc L p q ∨ Rim H A d P₀ v₀ L₀ L p q) ∧ ((Disc L p' q' ∨ Rim H A d P₀ v₀ L₀ L p' q') ∨ (p' < 0 ∧ q' = q))

/-- Such a place is at most `1/3` under the level. -/
theorem nearMeetsLook_high (F : SevenLooseCut.Fan H A d ρ κ) (h₀ : 0 < P₀ ∧ v₀ < L₀ ∧ P₀ ^ 2 + (L₀ - v₀) ^ 2 = 1 / 9) (h : Disc L p q ∨ Rim H A d P₀ v₀ L₀ L p q) : L - 1 / 3 ≤ q := by
  rcases h with ⟨h, h1, h2, h3, h4⟩ | h
  · nlinarith
  · obtain ⟨h1, h2, h3⟩ := h.nums F h₀
    nlinarith

/-- **A signal point of `f` under the level itself** that is such a place is the one for the true rank, or the starting point `(P₀, v₀)`. -/
theorem nearMeetsLook_point (F : SevenLooseCut.Fan H A d ρ κ) (G : Signs H A d ρ κ rnk M C S) (hf : f ∈ H) {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ M)
    (h : Disc L (C f k) (L - S f k) ∨ Rim H A d P₀ v₀ L₀ L (C f k) (L - S f k)) : k = rnk f ∨ (C f k = P₀ ∧ L = L₀) := by
  obtain ⟨c0, c1, c2⟩ := G.pos f hf k k1 k2
  rcases h with ⟨h, h5, h6, -, h7⟩ | ⟨g, hg, h5, -⟩ | ⟨h5, -, h6⟩
  · exfalso; nlinarith
  · rw [(G.own g hg).1] at h5
    obtain ⟨rfl, rfl⟩ := same_point F G hf hg k1 k2 (G.rk1 g hg) (G.rkM g hg) h5
    exact .inl rfl
  · exact .inr ⟨h5, h6⟩

/-- **The leader stays in the disc or on its rim** from `x` to `u`, while the level `ℓ` does not rise and some follower is on its row under `ℓ` at each time. -/
theorem nearMeetsLook_run (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P w) (h₀ : 0 < P₀ ∧ v₀ < L₀ ∧ P₀ ^ 2 + (L₀ - v₀) ^ 2 = 1 / 9) (h0 : s₀ ≤ x) (ut : u ≤ t)
    (row : ∀ w, x ≤ w → w ≤ u → ∃ q ∈ H, y w q = ℓ w - ρ q) (drop : ∀ w, x ≤ w → w < u → ℓ (w + 1) ≤ ℓ w)
    (base : NearMeetsLookSpot H A d P₀ v₀ L₀ (ℓ x) (P x) (v x) (P' x) (v' x)) : ∀ w, x ≤ w → w ≤ u → NearMeetsLookSpot H A d P₀ v₀ L₀ (ℓ w) (P w) (v w) (P' w) (v' w) := by
  intro w h
  induction w, h using Nat.le_induction with
  | base => exact fun _ => base
  | succ w h ih =>
    intro h1
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hL := drop w h (by omega)
    unfold NearMeetsLookSpot
    rcases F.lead w (by omega) (by omega) with ⟨⟨a1, a2⟩, β, b0, b1, a3, a4⟩ | ⟨⟨a1, a2⟩, -, m⟩
    · have n0 := nn (w + 1) (by omega) (by omega)
      rcases i2 with i2 | ⟨i2, i3⟩
      · rw [a1, a2, a3, a4]
        exact ⟨spot_drop F.fan h₀ hL (spot_mix F.fan h₀ b0 b1 i1 i2), .inl (spot_drop F.fan h₀ hL i2)⟩
      · have e : v (w + 1) = v w := by rw [a4, i3]; ring
        have e1 : P (w + 1) ≤ P w := by rw [a3]; nlinarith [nn w (by omega) (by omega)]
        rw [a1, a2, e]
        exact ⟨spot_drop F.fan h₀ hL (spot_break F.fan h₀ i1 e1 n0), .inr ⟨i2, i3⟩⟩
    rw [a1, a2]
    refine ⟨spot_drop F.fan h₀ hL i1, ?_⟩
    have lw := nearMeetsLook_high F.fan h₀ i1
    obtain ⟨q, hq, eq⟩ := row w h (by omega)
    have rq := (F.sg.nums hq).2.2.2
    rcases m with ⟨m1, m2⟩ | ⟨X', j, hj, s, s', c0, c1, c0', c1', ⟨-, b2⟩, ⟨b3, b4⟩, all, -⟩ | ⟨m1, m2, -⟩ | ⟨-, -, m3⟩
    · rw [m1, m2]; exact .inl (spot_drop F.fan h₀ hL i1)
    · have : X' = ℓ w := by
        have := (F.ray_near hj (X := X') c0 c1).1
        rcases all q hq with h5 | h5 <;> linarith
      subst this
      rw [b3, b4]; exact .inl (spot_drop F.fan h₀ hL (spot_ray F.fan hj c0' c1'))
    · rcases lt_or_ge (P' (w + 1)) 0 with n0 | n0
      · exact .inr ⟨n0, m1⟩
      · rw [m1]; exact .inl (spot_drop F.fan h₀ hL (spot_break F.fan h₀ i1 m2 n0))
    · linarith [m3 q (F.sub hq)]

/-- **The start of `nearMeetsLook_run`**: the leader is at a point of the circle under `L` at `x`, and a follower rests on its row under `L` from `s₀` to `x`. -/
theorem nearMeetsLook_base (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (h0 : s₀ ≤ x) (h1 : x ≤ t) (h₀ : 0 < P x ∧ v x < L ∧ P x ^ 2 + (L - v x) ^ 2 = 1 / 9)
    (hg : g ∈ H) (rest : ∀ w, s₀ ≤ w → w ≤ x → y w g = L - ρ g) : NearMeetsLookSpot H A d (P x) (v x) L L (P x) (v x) (P' x) (v' x) := by
  have self : Disc L (P x) (v x) ∨ Rim H A d (P x) (v x) L L (P x) (v x) := .inr (.inr ⟨rfl, rfl, rfl⟩)
  refine ⟨self, ?_⟩
  have lw := nearMeetsLook_high F.fan h₀ self
  have rg := (F.sg.nums hg).2.2.2
  rcases F.leg h0 h1 with ⟨⟨h, h'⟩, -⟩ | ⟨w₀, w1, w2, -, m, way⟩
  · rw [h, h']; exact .inl self
  obtain ⟨γ, g0, g1, p1, p2, -⟩ := way x w2.le le_rfl
  have eg := rest w₀ w1 w2.le
  rcases m with ⟨h, h'⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, all, -⟩ | ⟨h, h', -⟩ | ⟨h, h', h3⟩
  · have e1 : P' x = P x := by rw [p1, h]; ring
    have e2 : v' x = v x := by rw [p2, h']; ring
    rw [e1, e2]; exact .inl self
  · have hv : v x ≤ X' := by
      have n1 := (F.ray_near hj (X := X') a0 a1).1
      have n3 := (F.ray_near hj (X := X') a0' a1').1
      rw [← b2] at n1; rw [← b4] at n3
      rw [p2]; nlinarith
    have eX : X' = L := by rcases all g hg with h | h <;> linarith
    subst eX
    rw [b3, b4]; exact .inl (spot_ray F.fan hj a0' a1')
  · have e2 : v' x = v x := by rw [p2, h]; ring
    have e1 : P' x ≤ P x := by rw [p1]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h')]
    rcases lt_or_ge (P' x) 0 with nn | nn
    · exact .inr ⟨nn, e2⟩
    · rw [e2]; exact .inl (spot_break F.fan h₀ self e1 nn)
  · exfalso
    have : v x ≤ v w₀ := by rw [p2]; nlinarith [mul_nonneg g0 (sub_nonneg.2 h')]
    linarith [h3 g (F.sub hg)]

/-- **A leader that is more than `1/3` under `L` stays so** while a follower rests on its row under `L`. -/
theorem nearMeetsLook_low (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (h0 : s₀ ≤ x) (ut : u ≤ t) (hg : g ∈ H) (rest : ∀ w, s₀ ≤ w → w ≤ u → y w g = L - ρ g) (lo : v x < L - 1 / 3) :
    ∀ w, x ≤ w → w ≤ u → v w < L - 1 / 3 ∧ v' w < L - 1 / 3 := by
  have rg := (F.sg.nums hg).2.2.2
  -- a new target of a leader that is low is low
  have key : ∀ w, s₀ ≤ w → w ≤ u → ∀ {a b : ℝ}, Move H I A d ρ κ (y w) (P w) (v w) a b → (v w < L - 1 / 3 → b < L - 1 / 3) ∧ (b < L - 1 / 3 ∨ L - 1 / 3 ≤ v w ∧ L - 1 / 3 ≤ b) := by
    intro w w1 w2 a b m
    have eg := rest w w1 w2
    rcases m with ⟨-, h'⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨-, b2⟩, ⟨-, b4⟩, all, -⟩ | ⟨h, -⟩ | ⟨-, h', -⟩
    · rw [h']; exact ⟨id, (lt_or_ge _ _).imp id fun h => ⟨h, h⟩⟩
    · obtain ⟨n1, n2⟩ := F.ray_near hj (X := X') a0 a1
      obtain ⟨n3, n4⟩ := F.ray_near hj (X := X') a0' a1'
      rcases all g hg with h | h
      · exact ⟨fun _ => by linarith, .inl (by linarith)⟩
      · obtain rfl : X' = L := by linarith
        exact ⟨fun h => by linarith, .inr ⟨by linarith, by linarith⟩⟩
    · rw [h]; exact ⟨id, (lt_or_ge _ _).imp id fun h => ⟨h, h⟩⟩
    · exact ⟨fun h => by linarith, (lt_or_ge _ _).imp id fun h => ⟨by linarith, h⟩⟩
  intro w h
  induction w, h using Nat.le_induction with
  | base =>
    intro h1
    refine ⟨lo, ?_⟩
    rcases F.leg h0 (h1.trans ut) with ⟨⟨-, h'⟩, -⟩ | ⟨w₀, w1, w2, -, m, way⟩
    · rw [h']; exact lo
    obtain ⟨γ, g0, g1, -, p2, -⟩ := way x w2.le le_rfl
    refine (key w₀ w1 (by omega) m).2.resolve_right fun ⟨h2, h3⟩ => ?_
    have : L - 1 / 3 ≤ v x := by rw [p2]; nlinarith
    linarith
  | succ w h ih =>
    intro h1
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases F.lead w (by omega) (by omega) with ⟨⟨-, a2⟩, β, b0, b1, -, a4⟩ | ⟨⟨-, a2⟩, -, m⟩
    · refine ⟨?_, by rw [a2]; exact i2⟩
      rw [a4]
      rcases b1.eq_or_lt with rfl | b1
      · linarith
      · nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 i1), mul_nonneg b0 (sub_nonneg.2 i2.le)]
    · exact ⟨by rw [a2]; exact i1, (key w (by omega) (by omega) m).1 i1⟩

/-- **A call of a follower beside the nearest one for a wrong rank**, with a target below its row under `L`: this follower is the first one beside `ν` that is called from `s₀` on, at `x₀`, under the same `L` and for the same rank; and from `x₀` on the leader is in
the disc or on its rim.  (`nearMeetsLeft_wrong` says only that there is at most one such follower.) -/
theorem nearMeetsLook_first (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P w) (hf : f ∈ H) (fν : f ≠ ν)
    (h1 : s₀ ≤ x) (h2 : x < t) (hc : Cal H ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f)) (eL : y x ν = L - ρ ν) (low : z (x + 1) f < L - ρ f) :
    ∃ x₀ k₀, ((s₀ ≤ x₀ ∧ x₀ ≤ x) ∧ (1 ≤ k₀ ∧ k₀ ≤ M) ∧ k₀ ≠ rnk f) ∧ (P x₀ = C f k₀ ∧ v x₀ = L - S f k₀) ∧ y x₀ ν = L - ρ ν ∧ (∀ q ∈ H, κ q < κ f → y x₀ q = L - ρ q) ∧
      (∀ g ∈ H, g ≠ ν → ∀ w, s₀ ≤ w → w ≤ x₀ → y w g = y s₀ g ∧ z w g = y s₀ g) ∧
      ∀ w, x₀ ≤ w → w ≤ t → NearMeetsLookSpot H A d (P x₀) (v x₀) L (y w ν + ρ ν) (P w) (v w) (P' w) (v' w) := by
  have hex : ∃ x, s₀ ≤ x ∧ x < t ∧ ∃ f ∈ H, f ≠ ν ∧ Cal H ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f) := ⟨x, h1, h2, f, hf, fν, hc⟩
  obtain ⟨x0, x1, f₀, hf₀, f0ν, hc₀⟩ := Nat.find_spec hex
  have before : ∀ w, s₀ ≤ w → w < Nat.find hex → ∀ g ∈ H, g ≠ ν → ¬ Cal H ρ κ M C S g (y w) (P w) (v w) (z (w + 1) g) := fun w h1 h2 g hg gν hc =>
    Nat.find_min hex h2 ⟨h1, by omega, g, hg, gν, hc⟩
  generalize Nat.find hex = x₀ at x0 x1 hc₀ before
  obtain ⟨L₀, k₀, k1, k2, e1, e2, oth, near, -, -⟩ := hc₀
  have rest : ∀ g ∈ H, g ≠ ν → ∀ w, s₀ ≤ w → w ≤ x₀ → y w g = y s₀ g ∧ z w g = y s₀ g := fun g hg gν w h1 h2 =>
    F.still hg le_rfl h1 (F.root.2 g hg) (by omega) fun w' h3 h4 => (F.foll w' h3 (by omega) g hg).resolve_right (before w' h3 (by omega) g hg gν)
  have yν := near ν F.mem (F.min f₀ hf₀ f0ν)
  obtain ⟨c0, c1, c2⟩ := F.sg.pos f₀ hf₀ k₀ k1 k2
  have h₀ : 0 < P x₀ ∧ v x₀ < L₀ ∧ P x₀ ^ 2 + (L₀ - v x₀) ^ 2 = 1 / 9 := by rw [e1, e2]; exact ⟨c0, by linarith, by rw [← c2]; ring⟩
  have hL₀ : y x₀ ν + ρ ν = L₀ := by rw [yν]; ring
  have spots := nearMeetsLook_run F nn h₀ x0 le_rfl (ℓ := fun w => y w ν + ρ ν) (fun w _ _ => ⟨ν, F.mem, by ring⟩) (fun w h3 h4 => by have := (F.fall w (by omega) h4 ν F.mem).1; linarith)
    (by simp only [hL₀]; exact ⟨.inr (.inr ⟨rfl, rfl, rfl⟩), nearMeetsLeft_spot F three hf₀ f0ν x0 x1.le (fun g hg gν w h3 h4 => (rest g hg gν w h3 h4).1) k1 k2 e1 e2 oth yν⟩)
  have h3 : x₀ ≤ x := not_lt.1 fun h => before x h1 h f hf fν hc
  obtain ⟨X, k, k1', k2', e1', e2', -, near', -, land⟩ := hc
  obtain rfl : X = L := by linarith [near' ν F.mem (F.min f hf fν)]
  have hs := (spots x h3 h2.le).1
  simp only [show y x ν + ρ ν = X by linarith, e1', e2'] at hs
  have nk : k ≠ rnk f := fun h => by
    rw [F.sg.row f hf, ← h] at low
    linarith
  obtain ⟨h5, h6⟩ := (nearMeetsLook_point F.fan F.sg hf k1' k2' hs).resolve_left nk
  subst h6
  rw [e1] at h5
  obtain ⟨rfl, rfl⟩ := same_point F.fan F.sg hf hf₀ k1' k2' k1 k2 h5
  exact ⟨x₀, k, ⟨⟨x0, h3⟩, ⟨k1, k2⟩, nk⟩, ⟨e1, e2⟩, yν, near, rest, spots⟩

/-- **Not two followers beside the nearest one are exactly on their rows under one height with older targets below**, as long as the leader is not outside.  (`nearMeetsLeft_three` excludes three.) -/
theorem nearMeetsLook_two (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P w) (hf : f ∈ H) (hg : g ∈ H) (fν : f ≠ ν) (gν : g ≠ ν) (ne : f ≠ g)
    (ef : y t f = R - ρ f) (eg : y t g = R - ρ g) (pf : z t f < y t f) (pg : z t g < y t g) : False := by
  wlog κκ : κ g < κ f generalizing f g with sym
  · rcases (not_lt.1 κκ).eq_or_lt with h | h
    · exact ne (F.fan.key f hf g hg h)
    · exact sym hg hf gν fν ne.symm eg ef pg pf h
  have three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j := fun j _ _ => by
    by_cases h : f = j
    · exact ⟨g, hg, gν, fun h' => ne (h.trans h'.symm)⟩
    · exact ⟨f, hf, fν, h⟩
  have rν := (F.sg.nums F.mem).2.2.2
  have rg := (F.sg.nums hg).2.2.2
  -- the last call of `f` is under `L`, not less than `R`, so for a wrong rank
  obtain ⟨a, a0, a1, hca, ea⟩ := nearMeetsLeft_call F hf t st le_rfl pf
  obtain ⟨L, nν, ng⟩ : ∃ L, y a ν = L - ρ ν ∧ y a g = L - ρ g := by
    obtain ⟨X, k, -, -, -, -, -, near, -, -⟩ := id hca
    exact ⟨X, near ν F.mem (F.min f hf fν), near g hg κκ⟩
  have RL : R ≤ L := by linarith [nearMeetsLeft_fall F hg a0 t a1.le le_rfl]
  have la : z (a + 1) f < L - ρ f := by rw [ea]; linarith
  obtain ⟨x₀, k₀, ⟨⟨b0, b1⟩, ⟨k1, k2⟩, nk⟩, ⟨e1, e2⟩, eν, near, rest, spots⟩ := nearMeetsLook_first F three nn hf fν a0 a1 hca nν la
  have rest' : ∀ w, s₀ ≤ w → w ≤ x₀ → y w g = L - ρ g := fun w h1 h2 => by rw [(rest g hg gν w h1 h2).1, ← (rest g hg gν x₀ b0 le_rfl).1, near g hg κκ]
  have zg : z x₀ g = L - ρ g := by rw [(rest g hg gν x₀ b0 le_rfl).2, ← (rest g hg gν x₀ b0 le_rfl).1, near g hg κκ]
  have hk₀ := F.sg.third hf k1 k2
  -- so every call of `g` is for its rank or a smaller one
  obtain ⟨q₀, W⟩ := nearMeetsLeft_wrong F three nn
  have fq : f = q₀ := by
    by_contra h
    linarith [W f hf fν h a a0 a1 hca]
  have true := W g hg gν fun h => ne (fq.trans h.symm)
  obtain ⟨c, c0, c1, hcc, ec⟩ := nearMeetsLeft_call F hg t st le_rfl pg
  have cν : y c ν < L - ρ ν := by linarith [true c c0 c1 hcc]
  -- the first target of `ν` below its row under `L`
  have hex : ∃ w, s₀ ≤ w ∧ z w ν < L - ρ ν := ⟨c, c0, (F.sink c c0 c1.le ν F.mem).trans_lt cν⟩
  obtain ⟨m0, m1⟩ := Nat.find_spec hex
  have mc : Nat.find hex ≤ c := Nat.find_min' hex ⟨c0, (F.sink c c0 c1.le ν F.mem).trans_lt cν⟩
  have min : ∀ w, s₀ ≤ w → w < Nat.find hex → L - ρ ν ≤ z w ν := fun w h1 h2 => not_lt.1 fun h => Nat.find_min hex h2 ⟨h1, h⟩
  generalize Nat.find hex = m at m0 m1 mc min
  have ms : m ≠ s₀ := fun h => by
    rw [h, F.root.2 ν F.mem] at m1
    linarith [nearMeetsLeft_fall F F.mem le_rfl x₀ b0 (by omega)]
  obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
  have x0 : s₀ ≤ x := by omega
  have zx := min x x0 (by omega)
  have yx : L - ρ ν ≤ y x ν := zx.trans (F.sink x x0 (by omega) ν F.mem)
  have hcx := (F.foll x x0 (by omega) ν F.mem).resolve_left fun h => by linarith
  obtain ⟨X, k, l1, l2, d1, d2, oth, -, -, land⟩ := hcx
  have hk := F.sg.third F.mem l1 l2
  obtain ⟨p0, p1, p2⟩ := F.sg.pos ν F.mem k l1 l2
  have nk' : X = L → k ≠ rnk ν := fun h h' => by
    rw [F.sg.row ν F.mem, ← h', ← h] at m1
    linarith
  rcases Nat.lt_or_ge x x₀ with h | h
  · -- before the call of `f`
    have eX : X = L - ρ g ∨ X = L := by rcases oth g hg gν with h1 | h1 <;> rw [rest' x x0 h.le] at h1 <;> [left; right] <;> linarith
    rcases eX with eX | rfl
    · have := (nearMeetsLook_low F x0 (by omega) hg rest' (by rw [d2]; linarith) x₀ h.le le_rfl).1
      linarith
    · have h₀ : 0 < P x ∧ v x < X ∧ P x ^ 2 + (X - v x) ^ 2 = 1 / 9 := by rw [d1, d2]; exact ⟨p0, by linarith, by rw [← p2]; ring⟩
      have := (nearMeetsLook_run F nn h₀ x0 (show x₀ ≤ t by omega) (ℓ := fun _ => X) (fun w h1 h2 => ⟨g, hg, rest' w (by omega) h2⟩) (fun _ _ _ => le_rfl)
        (nearMeetsLook_base F x0 (by omega) h₀ hg fun w h1 h2 => rest' w h1 (by omega)) x₀ h.le le_rfl).1
      simp only [e1, e2] at this
      have := ((nearMeetsLook_point F.fan F.sg hf k1 k2 this).resolve_left nk).1
      rw [d1] at this
      exact fν (same_point F.fan F.sg hf F.mem k1 k2 l1 l2 this).1
  · -- from the call of `f` on
    have eνx : y x ν = L - ρ ν := le_antisymm (eν ▸ nearMeetsLeft_fall F F.mem b0 x h (by omega)) yx
    have stay : ∀ w, x₀ ≤ w → w ≤ x → y w g = L - ρ g ∧ z w g = L - ρ g := by
      intro w h1
      induction w, h1 using Nat.le_induction with
      | base => exact fun _ => ⟨near g hg κκ, zg⟩
      | succ w h1 ih =>
        intro h2
        obtain ⟨i1, i2⟩ := ih (by omega)
        obtain ⟨j1, j2⟩ := F.fall w (by omega) (by omega) g hg
        have e : y (w + 1) g = L - ρ g := by linarith
        refine ⟨e, ?_⟩
        rcases F.foll w (by omega) (by omega) g hg with h3 | h3
        · rw [h3, i2]
        · have := true w (by omega) (by omega) h3
          have := nearMeetsLeft_fall F F.mem (show s₀ ≤ w by omega) x (by omega) (by omega)
          linarith [F.sink (w + 1) (by omega) (by omega) g hg]
    have hs := (spots x h (by omega)).1
    rw [show y x ν + ρ ν = L by linarith] at hs
    obtain ⟨f0, f1, f2⟩ := F.sg.pos f hf k₀ k1 k2
    have hh := nearMeetsLook_high F.fan (by rw [e1, e2]; exact ⟨f0, by linarith, by rw [← f2]; ring⟩) hs
    obtain rfl : X = L := by rcases oth g hg gν with h1 | h1 <;> rw [(stay x h le_rfl).1] at h1 <;> linarith
    rw [d1, d2] at hs
    have := ((nearMeetsLook_point F.fan F.sg F.mem l1 l2 hs).resolve_left (nk' rfl)).1
    rw [e1] at this
    exact fν (same_point F.fan F.sg F.mem hf l1 l2 k1 k2 this).1.symm

end numbers

section time

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo)
open SevenRowGroups (offs_base)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenSeenService (halfOf mem_half far)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutLowReads (Corner corner_of_low)
open SevenLastHomeOutBack (Falsely)
open SevenLastHomeOutCalled
open SevenLastHomeOutMeets
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutNearMeets
open SevenLastHomeOutNearMeetsLeft

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g ν : Fin w.1.n}
  {s t v σ τ T N J : ℕ} {H B X : ℝ}

/-! ## 2. `Corner` at the first last step: ten robots only, and one pattern -/

/-- **On its row under `X` at `t`, with a rank less than the one of `l`.** -/
def NearMeetsLookPlain (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (X : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop :=
  rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) (w.1.col l) ∧ (plc r α c t f).2 = rowOf w.1.col X f

/-- **What is left of `Corner`, a condition on the state at `t`**: ten robots; the half of `l'` is `ν`, one follower `p` on its row with an older target below it, and two others `g`, `h`; and the whole half of `l` is on its rows under the height `X` that `ν` reads, with
ranks less than the one of `l`. -/
structure NearMeetsLookTen (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  ten : w.1.n = 10
  corner : ∃ ν X, Corner r α c b' l l' ν X t ∧ (∃ p g h, (halfOf (plc r α c t) b' = {ν, p, g, h} ∧ (halfOf (plc r α c t) b').card = 4) ∧ NearMeetsLookPlain r α c l X t p ∧ (tgt r α c t p).2 < (plc r α c t p).2) ∧
    ∀ f, Fo r α c f → f ∉ halfOf (plc r α c t) b' → NearMeetsLookPlain r α c l X t f

/-- **From a rest up to the first last step**: of two followers of the half of `l'` beside the nearest one that are exactly on their rows under one height at `t`, one rests. -/
theorem nearMeetsLook_pending (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (near : SevenLastHomeOutMisread.NearOne r α c b' ν t) (hf : f ∈ halfOf (plc r α c t) b') (hg : g ∈ halfOf (plc r α c t) b') (fν : f ≠ ν) (gν : g ≠ ν) (ne : f ≠ g)
    (ef : (plc r α c t f).2 = rowOf w.1.col X f) (eg : (plc r α c t g).2 = rowOf w.1.col X g) (pf : (tgt r α c t f).2 < (plc r α c t f).2) (pg : (tgt r α c t g).2 < (plc r α c t g).2) : False := by
  have D := O.duo
  obtain ⟨hB0, hR⟩ := O.rels hB
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨s₀, h1, h2, h3, h4⟩ := SevenLastOutsideOld.restRooted_upto K st first
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)
  have L := SevenLooseReturn.loose_on (N := N) O hB0 hR (by linarith) hE' h2.loose (fun v h1 h2 h => h4 v h1 h2 (SevenLooseInner.LastRise.last h))
  have W : ∀ u, s₀ ≤ u → u ≤ t → SevenLastHomeInside.Within r α c b b' l l' u := fun u h5 h6 => by
    have h7 : ¬ (0 < offs b (plc r α c u l).1 ∨ 0 < offs b' (plc r α c u l').1) := fun h => by
      obtain ⟨v, hv, h⟩ := SevenLooseReturn.over_of_place_out D O.frame hB hN (L u h5 h6) h (epochs_earlier h6 hE)
      exact O.opn v hv h
    exact ⟨not_lt.1 fun h => h7 (.inl h), not_lt.1 fun h => h7 (.inr h)⟩
  have R := SevenLastHomeInside.raw_of (N := N) O (by omega) hB0 hR (by linarith) hE' h1 h3 L W h4
  have tm₀ := SevenLoosePending.team_le D ((W s₀ le_rfl h1).all D)
  have tm := SevenLoosePending.team_le D ((W t h1 le_rfl).all D)
  have hh : halfOf (plc r α c t) b' = halfOf (plc r α c s₀) b' := by
    ext g; rw [SevenSeenService.same_half tm₀ tm, mem_half]
  have col : ∀ {g} u, g ∈ halfOf (plc r α c s₀) b' → (plc r α c u g).1 = (plc r α c s₀ g).1 := fun {g} u hg => D.column u (SevenLooseHalt.inner_of tm₀ (mem_half.1 hg).1)
  obtain ⟨n1, n2⟩ := near
  rw [hh] at n1 n2 hf hg
  have row : ∀ g, rowOf w.1.col X g = X - SevenSeenService.below w.1.col g := fun g => by unfold rowOf row SevenSeenService.below; ring
  refine nearMeetsLook_two (R.flow n1 (fun g hg gν => ?_) ⟨hf, fν⟩) h1 (fun u h5 h6 => by have := (W u h5 h6).2; show 0 ≤ -offs b' (plc r α c u l').1; linarith) hf hg fν gν ne
    (ef.trans (row f)) (eg.trans (row g)) pf pg
  have := n2 g hg gν
  unfold far at this ⊢
  rwa [col t n1, col t hg] at this

/-- **`Corner` at the first last step before a homecoming**, ten robots or more: `NearMeetsLookTen`. -/
theorem nearMeetsLook_corner (h : Corner r α c b' l l' ν X t) (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) : NearMeetsLookTen r α c b' l l' t := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [C.home, offs_base D.b0'])
  obtain ⟨g₁, g₂, ranks⟩ := h.ranks
  obtain ⟨m, hm⟩ : ∃ m, m = halfOf (plc r α c t) b' := ⟨_, rfl⟩
  have νm : ν ∈ m := hm ▸ h.near.1
  have fact : ∀ f ∈ m \ {ν, g₁, g₂}, f ∈ m ∧ f ≠ ν ∧ NearMeetsLookPlain r α c l X t f ∧ (tgt r α c t f).2 < (plc r α c t f).2 := fun f hf => by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hf
    obtain ⟨hf, fν, f1, f2⟩ := hf
    have hf' := hm ▸ hf
    have inn := SevenLooseHalt.inner_of tm (mem_half.1 hf').1
    have fo : Fo r α c f := D.inner 0 inn
    obtain ⟨r1, r2⟩ := ranks f fo fν f1 f2
    refine ⟨hf, fν, ⟨r1, r2⟩, nearMeetsLeft_old h C O hT n10 hB hN K st first hE home fo (by rw [D.column 0 inn]; exact (mem_half.1 hf').2) fν ?_⟩
    have r1 : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l) := by exact_mod_cast r1
    have := h.level
    rw [r2]; unfold rowOf row; linarith
  have one : (m \ {ν, g₁, g₂}).card ≤ 1 := by
    by_contra hc
    obtain ⟨f₁, m1, f₂, m2, ne⟩ := Finset.one_lt_card.1 (not_le.1 hc)
    obtain ⟨a1, a2, a3, a4⟩ := fact f₁ m1
    obtain ⟨b1, b2, b3, b4⟩ := fact f₂ m2
    exact nearMeetsLook_pending O (by omega) hB hN K st first hE h.near (hm ▸ a1) (hm ▸ b1) a2 b2 ne a3.2 b3.2 a4 b4
  have three : ({ν, g₁, g₂} : Finset (Fin w.1.n)).card ≤ 3 := Finset.card_le_three
  have sum := Finset.card_sdiff_add_card_inter m {ν, g₁, g₂}
  have inter := Finset.card_le_card (Finset.inter_subset_right (s₁ := m) (s₂ := {ν, g₁, g₂}))
  have ev := D.even
  have ten : w.1.n = 10 := by
    by_contra hn
    have n12 : 12 ≤ w.1.n := by
      have : w.1.n ≠ 11 := fun h => ev (by rw [h]; decide)
      omega
    have := nearMeets_half tm ev (k := 5) (by omega) (D.lead' t).1
    rw [← hm] at this
    omega
  have four := nearMeets_half tm ev (k := 4) (by omega) (D.lead' t).1
  rw [← hm] at four
  have full : m ∩ {ν, g₁, g₂} = {ν, g₁, g₂} := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (show (m \ {ν, g₁, g₂}).card = 1 by omega)
  obtain ⟨p1, p2, p3, p4⟩ := fact p (hp ▸ Finset.mem_singleton_self p)
  have sub : ∀ f ∈ ({ν, g₁, g₂} : Finset (Fin w.1.n)), f ∈ m := fun f hf => (Finset.mem_inter.1 (full.symm ▸ hf)).1
  have all : m = {ν, p, g₁, g₂} := by
    ext f
    constructor
    · intro hf
      by_cases h3 : f ∈ ({ν, g₁, g₂} : Finset (Fin w.1.n))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h3 ⊢; tauto
      · have : f ∈ m \ {ν, g₁, g₂} := Finset.mem_sdiff.2 ⟨hf, h3⟩
        rw [hp, Finset.mem_singleton] at this
        simp [this]
    · intro hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [νm, p1, sub _ (by simp), sub _ (by simp)]
  refine ⟨ten, ν, X, h, ⟨p, g₁, g₂, ⟨hm ▸ all, by rw [← hm]; omega⟩, p3, p4⟩, fun f hf no => ?_⟩
  rw [← hm] at no
  exact ranks f hf (fun h => no (h ▸ νm)) (fun h => no (h ▸ sub _ (by simp))) fun h => no (h ▸ sub _ (by simp))

/-- **Twelve robots or more: after `Corner` at the first last step there is no homecoming** before `l'` has looked at one. -/
theorem nearMeetsLook_no_corner (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n12 : 12 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) : ¬ Corner r α c b' l l' ν X t := fun h => by
  have := (nearMeetsLook_corner h C O hT (by omega) hB hN K st first hE home).ten
  omega

/-! ## 3. The half of `l'` at the first last step -/

/-- **All followers of the half of `b'` but one rest at `t`**, a condition on one state. -/
def NearMeetsLookRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (t : ℕ) : Prop :=
  ∃ ν ∈ halfOf (plc r α c t) b', ∀ g ∈ halfOf (plc r α c t) b', g ≠ ν → tgt r α c t g = plc r α c t g

/-- **The half of `l'` at the first last step before a homecoming**, ten robots or more: all but one rest, or `NearMeetsLookTen`. -/
theorem nearMeetsLook_rest (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (L : OutLeft r α c b b' l l' X t) :
    NearMeetsLookRest r α c b' t ∨ NearMeetsLookTen r α c b' l l' t := by
  rcases nearMeets_kept O (by omega) hB hN K st first hE home C.home R L.low with h | h
  · obtain ⟨ν, Y, h⟩ := corner_of_low O C.le hT n10 hB hN K st first hE home C.home C.out L.level C.calm C.back h
    exact .inr (nearMeetsLook_corner h C O hT n10 hB hN K st first hE home)
  · exact .inl h

/-- **Twelve robots or more: two followers of the half of `l'` rest on `H` at the homecoming.** -/
theorem nearMeetsLook_two_on (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n12 : 12 ≤ w.1.n) (home : (plc r α c t l).1 = b) (h : NearMeetsLookRest r α c b' t) :
    ∃ f g, f ≠ g ∧ (f ∈ halfOf (plc r α c t) b' ∧ At r α c H σ f) ∧ g ∈ halfOf (plc r α c t) b' ∧ At r α c H σ g := by
  have D := O.duo
  obtain ⟨ν, hν, rest⟩ := h
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [C.home, offs_base D.b0'])
  have fo : ∀ {g}, g ∈ halfOf (plc r α c t) b' → Fo r α c g ∧ Own b' (plc r α c 0 g).1 := fun {g} hg => by
    have h1 := SevenLooseHalt.inner_of tm (mem_half.1 hg).1
    exact ⟨D.inner 0 h1, by rw [D.column 0 h1]; exact (mem_half.1 hg).2⟩
  have four : 4 ≤ ((halfOf (plc r α c t) b').erase ν).card := by
    have := nearMeets_half tm D.even (k := 5) (by omega) (D.lead' t).1
    rw [Finset.card_erase_of_mem hν]; omega
  have two : (((halfOf (plc r α c t) b').erase ν).filter fun g => ¬ At r α c H σ g).card ≤ 2 := by
    by_contra h
    obtain ⟨A, hA, hA3⟩ := Finset.exists_subset_card_eq (show 3 ≤ _ from not_le.1 h)
    have mem : ∀ j : Fin 3, _ := fun j => Finset.mem_filter.1 (hA (A.orderIsoOfFin hA3 j).2)
    obtain ⟨j, hj⟩ := nearMeets_few C O hT (fun j => (A.orderIsoOfFin hA3 j : Fin w.1.n)) (fun i j h => (A.orderIsoOfFin hA3).injective (Subtype.ext h))
      (fun j => fo (Finset.mem_erase.1 (mem j).1).2) fun j => by rw [rest _ (Finset.mem_erase.1 (mem j).1).2 (Finset.mem_erase.1 (mem j).1).1]
    exact (mem j).2 hj
  have sum := Finset.card_filter_add_card_filter_not (s := (halfOf (plc r α c t) b').erase ν) (fun g => At r α c H σ g)
  obtain ⟨f, m1, g, m2, ne⟩ := Finset.one_lt_card.1 (show 1 < (((halfOf (plc r α c t) b').erase ν).filter fun g => At r α c H σ g).card by omega)
  obtain ⟨m1, h1⟩ := Finset.mem_filter.1 m1
  obtain ⟨m2, h2⟩ := Finset.mem_filter.1 m2
  exact ⟨f, g, ne, ⟨(Finset.mem_erase.1 m1).2, h1⟩, (Finset.mem_erase.1 m2).2, h2⟩

/-! ## 4. The residual of case B -/

/-- **What is left of `OldFoll` at the homecoming at `σ`**: as `NearMeetsLeftFoll`; for ten robots or more all of the half of `l'` but one rest at `t`, or `NearMeetsLookTen`; for twelve or more the first, and two followers of this half rest on `H` at `σ`. -/
structure NearMeetsLookFoll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t σ T : ℕ) : Prop where
  left : NearMeetsLeftFoll r α c b b' l l' H t σ T
  ten : 10 ≤ w.1.n → NearMeetsLookRest r α c b' t ∨ NearMeetsLookTen r α c b' l l' t
  twelve : 12 ≤ w.1.n → NearMeetsLookRest r α c b' t ∧ ∃ f g, f ≠ g ∧ (f ∈ halfOf (plc r α c t) b' ∧ At r α c H σ f) ∧ g ∈ halfOf (plc r α c t) b' ∧ At r α c H σ g

/-- **What is left of `NearMeetsLeftOut`**: with `NearMeetsLookFoll` for the old targets of followers; `OldLead` and `Falsely` as they are. -/
structure NearMeetsLookOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, NearMeetsLookFoll r α c b b' l l' H t σ T ∨ OldLead r α c b b' l l' H σ T) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T ∧ ¬ TwoIn r α c b)

/-- **`NearMeetsLookOut` is contained in `NearMeetsLeftOut`.** -/
theorem NearMeetsLookOut.nearMeetsLeftOut (h : NearMeetsLookOut r α c b b' l l' X t T) : NearMeetsLeftOut r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun h => h.left) id⟩, h4⟩) id⟩

/-- **`NearMeetsLeftOut` in an open run is `NearMeetsLookOut`.** -/
theorem nearMeetsLook_out_of (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : NearMeetsLeftOut r α c b b' l l' X t T) : NearMeetsLookOut r α c b b' l l' X t T := by
  have L : OutLeft r α c b b' l l' X t := h.old.old.old
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3⟩, h4, h5.imp (fun ⟨⟨H, h5⟩, calm, h6⟩ => ⟨⟨H, h5.imp (fun F => ?_) id⟩, calm, h6⟩) id⟩
  have C : NearMeetsCome r α c b' l' H t σ := ⟨by omega, home', L.out, calm, F.old.1.home⟩
  refine ⟨F, fun n10 => nearMeetsLook_rest C O h3 n10 hB hN K st first hE home R L, fun n12 => ?_⟩
  have h := (nearMeetsLook_rest C O h3 (by omega) hB hN K st first hE home R L).resolve_right fun h => by have := h.ten; omega
  exact ⟨h, nearMeetsLook_two_on C O h3 n12 home h⟩

/-- **`OutLeft` at the first last step: over in time or `NearMeetsLookOut`**, any even `n ≥ 8`, any colours. -/
theorem nearMeetsLook_over_or_out (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsLookOut r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have hE₀ : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold nearMeetsLeftAll SevenLastHomeOutNone.noneEpochs; omega)
  exact (nearMeetsLeft_over_or_out D n8 hF hB hN hJ K st first hE home home' R h).imp id fun h => nearMeetsLook_out_of O hB hN K st first hE₀ home home' R h

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `NearMeetsLookOut`, or `InLess` as it is. -/
def NearMeetsLookHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (NearMeetsLookOut r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`NearMeetsLookHome` is contained in `NearMeetsLeftHome`.** -/
theorem NearMeetsLookHome.nearMeetsLeftHome (h : NearMeetsLookHome r α c b b' l l' t T) : NearMeetsLeftHome r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp NearMeetsLookOut.nearMeetsLeftOut id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `NearMeetsLookHome` for one of the leaders. -/
theorem nearMeetsLook_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsLookHome r α c b b' l l' t T ∨ NearMeetsLookHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have hE₀ : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold nearMeetsLeftAll SevenLastHomeOutNone.noneEpochs; omega)
  rcases nearMeetsLeft_over_or_home D n8 hF hB hN hJ K st first St home home' off hE with h | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, h.imp (nearMeetsLook_out_of O hB hN K st first hE₀ home home' R) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (nearMeetsLook_out_of O.symm hB.symm hN (SevenLastHomeInside.rooted_symm K) st first hE₀ home' home R) id⟩)

end time

end SevenLastHomeOutMeetsLook

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
