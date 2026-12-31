module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutLowReads

@[expose] public section

/-!
# Even teams, case B with both leaders home, the target of `l'` outside: case (c) of `OldFoll` does not occur for ten robots or more

Hub task 7911, after 7895 (`SevenLastHomeOutLowReads.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: for `n ≥ 10` `Corner` cannot occur before a homecoming of case (c), so case (c) does not occur at all, for any number of colours.  For
`n = 8` case (c) stays, with one more condition on the colours if the nearest follower misreads.

The first last step is at `t`: both leaders are exactly on their base columns, and `l'` has its target outside, on its height `h'`.  At `σ` there is a homecoming, and `l'` looked at none between `t` and `σ`.  **Case (c)** (`CaseC`): at `σ` no follower has
its target on the height `H` of this homecoming.  `ν` is the follower of the half of `l'` that is nearest to `b'`.

## Results

1. **`no_corner`**: for `n ≥ 10` `Corner` at `t` is not followed by case (c).  **`no_case_ten`**: with `corner_of_case` of the file before, for `n ≥ 10` case (c) does not occur.
2. **`no_low`**, the form without `n ≥ 10`: `n ≥ 8`, `ν` misreads at `t` and is low, and beside any two robots there are two plain followers; then case (c) does not follow.  **`crowd_of_low`**: so for `n ≥ 8` a low misreading of `ν` in case (c) needs **`Crowd`**: besides
   `ν` there are two different followers, one of the colour of `l` and one of the colour of `l'`.  (Without them eight robots have enough plain followers, `many_eight`.)  This is a condition on the colours and on `ν` only.
3. **The residual** (`over_or_outCorner`, and `over_or_homeCorner` for case B with both leaders home): over in time, or `OutCorner`: as `OutLow`, but case (c) asks for `n = 8`, and for `Crowd` or `OldNear` (`EightLeft`).  `OutCorner` is contained in `OutLow`
   (`OutCorner.outLow`), and `HomeCorner` in `HomeLow`.

## Why

Let `R = h' - 1`, `ρ` the rank of `l`, and `X₁ = h' - 1/2 + ρ`, so that `R` is the row of the colour of `l` under `X₁`.

* **`ν` has the colour of `l`** (`hue_of`): some other robot has this colour, and by `Corner` it is not `l'` and no follower but `ν`.
* **`ν` never comes above `h' - 3/4`** (`Stage.took_le`, `Stage.below`).  A call from below to there reads `X₁` (`Crew.lift`), later calls read no more (`Crew.mono`), and a target is at most `1/4` above the row that is read.
* **At some `x` all followers are at `h' - 3/4` or higher** (`SevenLastHomeOutNone.risen`).  So `ν` is exactly at `h' - 3/4`, and `l'` is outside, from `x` to `σ`.  Then no follower gets a new target.  If `ν` rests at `x`, it rests on `H` at `σ`, and this is not case (c).
  So it has an older target, of a last signal at some `v < x` that it obeyed at `h' - 3/4` (`Stage.called`).
* **At `v` the leader `l` is exactly at `(b, R)`** (`Stage.leader_at`).  `ν` reads its own colour under `X₁` and is `1/4` above its row.  Down it goes only if no leader of a smaller colour is off its row and `l` is on the row `R`.  The target of `ν` is at `R` or higher; so `R < H`.
* **From `v` on `l` is at `R` or lower** (`Stage.look`, `Kept`).  But at the homecoming no leader is below `H`.  For this every look of `l` from `t` on is examined.  In a bad view its target is not higher.  In a service both leaders at home are at `Ξ = h'`, above `R`.
  In a final view under `Ξ` from the base column (`final_look`) `l` goes to a row that is not above `R`, or stays, or goes up to `Ξ`; the last needs all followers on their rows under `Ξ = h'`.
* **This does not occur** (`Stage.mixed`, `flat`).  Then `ν` is more than `3/4` below `h'` and still has to come to `h' - 3/4`, by a call that reads `X₁ > h'`.  Let `m` be the first reading after this state; it is not lower.  Two plain followers are higher at `m`, and were called
  before this state, at `k < k'`.  The first one is on its row at `k'` and not higher than later, so the reading at `k'` is at most `h'`, and by `Crew.mono` so is the one at `m`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with a bound by `T` on the time in question.
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot) and `hN` (a lower bound for `N`); *Bounds* is Low, `hF : IsFrame` and `hJ` (a lower bound for `J`).  *Eight* is `n8 : 8 ≤ n`, *Ten* is `n10 : 10 ≤ n`, *Six* is `n6 : 6 ≤ n`.  *Rooted* is
`K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Level* is `level` (the target of `l'` is on its height at `t`).
*Case* is `C : CaseC` with `hT : σ ≤ T`; it contains that `l'` is home at `t`.  *Misread* is `near : NearOne` for `ν`, `low` or `low₀` (`ν` is at most `1/3` above its row under `h'`), `ne₀`, `C₀ : Took` (`ν` reads a foreign colour at `t` and gets this target).
*Stage* is `S : Stage` from `t` to `σ`; it is defined below, and `no_low` derives it.  `hE` gives the number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeCorner`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeCorner` for one of the two leaders; `noneEpochs` |
| **`over_or_outCorner`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutCorner`; `noneEpochs` |
| `outCorner_of` | Open, Eight, Low, Rooted, `hE`, Home, Read, `h : OutLow` | PROVED: `OutCorner`; `outEpochs N` |
| `OutCorner.outLow`; `HomeCorner.homeLow` | `h : OutCorner`; `h : HomeCorner` | PROVED: `OutLow`; `HomeLow` |
| `eightLeft_of` | Case, Open, Eight, Low, Rooted, `hE`, `home`, Read, `low` (`l'` is at `X - 3/4` or lower), Level, `M : NoneLeft` | PROVED: `EightLeft`; `outEpochs N` |
| **`no_case_ten`** | Case, Open, Ten, Low, Rooted, `hE`, `home`, Read, `low` (`l'` is at `X - 3/4` or lower), Level | PROVED: contradiction; `outEpochs N` |
| **`no_corner`** | Case, Open, Ten, Low, Rooted, `hE`, `home`, Level | PROVED: not `Corner` at `t`; `outEpochs N` |
| **`crowd_of_low`** | Case, Open, Eight, Low, Rooted, `hE`, `home`, Level, Misread | PROVED: `Crowd`; `outEpochs N` |
| **`no_low`** | Case, Open, Eight, Low, Rooted, `hE`, `home`, Level, Misread, `H₁`, `H₂` (`Cap` for `c₁` and `c₂`), `many` (two plain followers beside any two robots) | PROVED: contradiction; `outEpochs N` |
| `many_eight` | Duo, Eight, `two` (two of `ν`, `c₁`, `c₂` are one robot) | PROVED: `many` of `no_low` |
| `hue_of` | `h : Corner`, Duo, `tm : Team` at `t` | PROVED, one state |
| `start_kept` | Open, Low, Rooted, `hE`, `home` | PROVED, over time; `N + 3` |
| `Kept.move` | `h : Kept` at `τ`, `hb` (`b ≠ 0`), `b0`, `b1`, `e1`, `e2` (`l` moves from `τ` to `τ + 1`) | PROVED, one step |
| **`Stage.look`** | Stage, Open, `hT`, Six, `tv`, `vσ`, `xσ` (the times), `up` (`ν` is at `h' - 3/4` or higher at `x`), `place` (`l'` is not inside at `v`), `out` (it is outside at `v`, if `x ≤ v`), `hl` (`l` looks at `v`) | PROVED, one look |
| **`Stage.mixed`** | Stage, Duo, `tτ`, `τx`, `xσ` (the times), `up` | PROVED: at `τ` not all followers are on their rows under `h'` |
| **`flat`** | `W : Crew`, Duo, `tτ`, `flat` (all plain followers are on their rows under `Z` at `τ`), `τj`, `jσ`, `hq`, `C` (a call at `j` of `ν` or of a plain follower) | PROVED: it reads at most `Z` |
| **`Stage.leader_at`** | Stage, Duo, `tv`, `vσ`, `C` (a call of `ν` at `v`), `at'` (it is at `h' - 3/4` then) | PROVED |
| `Stage.called`; `Stage.below` | Stage, Duo, a time from `t` to `σ` | PROVED, over time |
| `Stage.took_le`; `Stage.lift` | Stage, Duo, `tv`, `vσ`, `C` (a call of `ν` at `v`); for the second one `lo`, `hi` (it goes from below `h' - 3/4` to `h' - 3/4` or higher) | PROVED |
| `Stage.start_low` | Stage | PROVED |
| **`final_look`** | `tm : Team`, `hc`, Six, `ho` (`n` even), `hl`, `hl'`, `third` (the two leaders), `home`, `home'`, `hT` (a look of `l`), `hH`, `hW` (no homecoming, no complete break), `hin` (no leader is outside), `ha`, `hI` (a final view under `Ξ`), `hν`, `hue`, `order`, `low` (`ν` has the colour of `l`, a smaller rank than `l'`, and is at `h' - 3/4` or lower), `worn` (a follower has the colour of `l'`), `mixed` | PROVED, one look |
| `reach_home` | `tm`, `hl`, `home`, `h : Reach`, `hp` (`p` is no follower) | PROVED, one state |
| `serve_down` | `tm`, `ho`, `hp`, `hT` (a look of the leader `p`), `hI` (a service under `Ξ`) | PROVED, one look |
| `Stage`, `Kept`, `Crowd`, `EightLeft`, `OutCorner`, `HomeCorner` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  `serve_down` uses the steps of `SevenLastHomeInPerchThree.lead_look`, which is not imported here; `many_eight` follows `SevenLastHomeOutLowReads.many_of`.  Those accepted files are not changed.

**Not covered here.**

* **Case (c) with a low misreading of `ν` for `n = 8` and `Crowd`**: neither excluded nor is a run with it given.  There are then three plain followers only, and `Crew.mono` needs two beside any two robots.
* **Case (c) with `OldNear`**, `n = 8` only: nothing new; neither excluded nor is a run with it given.
* **The height of the leader that is back** (item 3 of the task): for `n ≥ 10` nothing is left of it in case (c), because this case does not occur; for `n = 8` in case (c), and in cases (a) and (b) for all `n`, nothing is proved.
* **`Meets`**, cases (a) and (b) with a follower that rests on `H`: taken over as it is; it is its own task.
* **`Ended`**: `Arrived`, and a false start (`SomeFalse`) of either leader; taken over as they are, each is its own task.
* **`OldLead`** (an old target of `l`, all followers at rest) and **`Falsely`** are taken over as they are.
* `Corner` is excluded before a homecoming of case (c) only.  Whether a run reaches `Corner` at a first last step is not known, and nothing is said about what follows it otherwise.
* `OutCorner` is contained in `OutLow`; that it is strictly smaller is not proved: the part that was taken out is empty.  Whether `OutCorner` occurs at a first last step is not known.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeCorner` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns).
* **`n = 6`**, odd teams, case A2.1.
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

namespace SevenLastHomeOutCorner

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo Turn Snd)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenLastSixBelow (way_ge way_lt way_gt)
open SevenLastTwoOld (way_le)
open SevenSeenInside (seenBy mem_seenBy)
open SevenSeenOver (Full)
open SevenSeenService (halfOf mem_half)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutNone (Calm still_or_out aim_out)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutMisread (Took Sided room_own views_one kept_or_took CaseC NearOne)
open SevenLastHomeOutLowReads (Crew Plain Cap Corner cap_ex took_near took_hue near_most drop_or_took many_of look_why_all corner_of_case)

/-! ## 1. One look of a leader from its base column in a good view -/

section views

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {ρ β b b' Ξ : ℝ} {l l' ν p : Fin n} {a d : Fin m} {z : ℝ × ℝ}

/-- **In a service under `Ξ` a leader gets no target above `Ξ`.** -/
theorem serve_down (tm : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (hT : Turn col x p ρ z) (hI : InService n (palette col) (seenBy col x p d) Ξ) : z.2 ≤ Ξ := by
  have low : ∀ f, rowOf col Ξ f ≤ Ξ := fun f => by
    have : (0 : ℝ) ≤ rk (palette col) (col f) := Nat.cast_nonneg _
    unfold rowOf row; linarith
  have ray : ∀ (f : Fin n) (s' : ℝ), Foll n (x f).1 → Own β (x f).1 → 0 ≤ s' → z = onWay β Ξ (signalFor col x β Ξ f) s' → z.2 ≤ Ξ := fun f s' hf hw s0 e2 => by
    have g2 : (signalFor col x β Ξ f).2 < Ξ :=
      (SevenRowGroups.sig_point (Ξ := Ξ) tm.n5 ho hp.1 (tm.onCol hf) hw hf (rk_pos (mem_palette col f)) (rk_le (palette col) (col f))).2.1
    rw [e2]
    show Ξ + s' * (_ - Ξ) ≤ Ξ
    nlinarith
  obtain ⟨h1, h2⟩ := SevenSeenService.serve_of tm hp hI
  have h3 := SevenLastHeld.order_look tm (⟨.inl ⟨h1, h2⟩, SevenSeenService.serve_notLow tm h1⟩ : Service.InOrder col x x Ξ) hT rfl
  rcases h3.1 with ⟨S', -⟩ | F
  · obtain ⟨f, hf, hw, s, s', -, -, s0', -, -, e2, -⟩ := S'.lead β p hp
    rw [Function.update_self] at e2
    exact ray f s' hf hw s0' e2
  · rcases F.lead β p hp with ⟨-, h3, h4⟩ | ⟨h3, h4⟩ | ⟨-, -, -, h4, h5, -⟩ | ⟨-, ⟨f, hf, hw, s, s', s0, -, -, -, e2⟩ | ⟨-, -, -, -, h5⟩⟩
    · rw [Function.update_self] at h4; rw [h4, h3]; exact low p
    · rw [Function.update_self] at h4; rw [h4, h3]
    · rw [Function.update_self] at h4; exact h4.trans h5
    · rw [Function.update_self] at e2; exact ray f s' hf hw s0 e2
    · rw [Function.update_self] at h5; exact h5

/-- **On its base column a leader of `Reach` is at `(b, Ξ)`.** -/
theorem reach_home (tm : Team x col e) (hl : Leads x b l) (home : (x l).1 = b) (h : Reach n (palette col) (seenBy col x p a) b Ξ (x l)) (hp : ∀ f, Foll n (x f).1 → f ≠ p) : (x l).2 = Ξ := by
  rcases h with h | ⟨q, hq, hf, hw, ⟨s, -, -, h1, h2⟩, -⟩
  · exact congrArg Prod.snd h
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
  have hj : j ≠ p := hp j hf
  have h3 : (sigOf n (palette col) b Ξ (x j, if j = p then a else col j)).1 ≠ b := by
    rw [ite_eq_right hj]
    exact SevenMixed.sig_off hl.1 (tm.onCol hf) hw hf (rk_pos (mem_palette col j)) (rk_le _ _)
  have h4 : s = 0 := by
    rw [home, sub_self] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right (sub_ne_zero.2 h3)
  rw [h4, zero_mul] at h2
  linarith

/-- **One look of `l` from its base column in a final view**, `l'` on its base column at the height `h'`.  A follower `ν` of the colour of `l` is at `h' - 3/4` or lower, a follower has the colour of `l'`, the rank of `l` is less than the one of `l'`, and
not all followers are exactly on their rows under `h'`.  Then `l` stays on its base column, and its target is not above its place, or not above `h' - 1`. -/
theorem final_look (tm : Team x col e) (hc : Settle.Cells x e) (n6 : 6 ≤ n) (ho : ¬ Odd n) (hl : Leads x b l) (hl' : Leads x b' l') (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l'))
    (home : (x l).1 = b) (home' : (x l').1 = b') (hT : Turn col x l ρ z) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ h, WaitX x h) (hin : ∀ β p, Leads x β p → ¬ Outside β (x p).1)
    (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x l a) Ξ) (hν : Foll n (x ν).1) (hue : col ν = col l) (order : rk (palette col) (col l) < rk (palette col) (col l'))
    (low : (x ν).2 ≤ (x l').2 - 3 / 4) (worn : ∃ f, Foll n (x f).1 ∧ col f = col l') (mixed : ¬ ∀ f, Foll n (x f).1 → (x f).2 = rowOf col (x l').2 f) :
    z.1 = b ∧ z.2 ≤ max (x l).2 ((x l').2 - 1) := by
  have fne : ∀ f, Foll n (x f).1 → f ≠ l := fun f hf h => tm.not_foll hl (h ▸ hf)
  have lne : l' ≠ l := fun h => by rw [h] at order; exact lt_irrefl _ order
  have order : (rk (palette col) (col l) : ℝ) + 1 ≤ rk (palette col) (col l') := by exact_mod_cast order
  have k1 : ∀ f, (1 : ℝ) ≤ rk (palette col) (col f) := fun f => by exact_mod_cast rk_pos (mem_palette col f)
  have offs : ∀ f, off (palette col) Ξ (x f, col f) = gap col x Ξ f := fun f => rfl
  have right : ∀ f, Right (palette col) Ξ (x f, col f) → (x f).2 = rowOf col Ξ f := fun f h => h
  -- what the place of `l'` says
  have key : Ξ = (x l').2 ∨ ((∃ j, Foll n (x j).1 ∧ gap col x Ξ j ≠ 0) ∧ (x ν).2 = rowOf col Ξ ν ∧ ∀ f, Foll n (x f).1 → gap col x Ξ f ≠ 0 → col f = col l') := by
    rcases hI.2 b' hl'.1 _ (mem_seenBy lne) hl'.2 with ⟨-, -, h⟩ | h | ⟨-, -, -, q, hq, hf, hqc, -, h4⟩ | ⟨hall, h | ⟨h, -⟩⟩
    · exfalso
      have h := right _ h
      have h1 := (abs_le.1 (hI.1 _ (mem_seenBy (fne ν hν)) hν).1).1
      rw [offs] at h1
      unfold gap rowOf row at h1
      unfold rowOf row at h
      rw [hue] at h1
      linarith
    · exact .inl (congrArg Prod.snd h).symm
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      have hj := fne j hf
      have hf : Foll n (x j).1 := hf
      simp only [ite_eq_right hj] at hqc h4
      have g0 : gap col x Ξ j ≠ 0 := fun h => by rw [offs, h, abs_zero] at h4; norm_num at h4
      have one := ((hI.1 _ (mem_seenBy hj) hf).2 g0).1
      have all : ∀ f, Foll n (x f).1 → gap col x Ξ f ≠ 0 → col f = col l' := fun f hf' h => (one _ (mem_seenBy (fne f hf')) hf' h).trans hqc
      refine .inr ⟨⟨j, hf, g0⟩, ?_, all⟩
      by_contra h
      have := all ν hν (sub_ne_zero.2 h)
      rw [← hue, this] at order
      linarith
    · exact .inl (reach_home tm hl' home' h fne).symm
    · obtain ⟨f, hf, hc'⟩ := worn
      exact absurd hc' (h _ (mem_seenBy (fne f hf)) hf)
  have hex := SevenLooseInner.row_ex tm hc n6 ho hl hI
  obtain ⟨zt, γ, g0, g1, ez, -, h⟩ := SevenSeenOver.lead_go tm ho hl hT hH hW hin ha hI hex
  have fin : zt.1 = b → zt.2 ≤ max (x l).2 ((x l').2 - 1) → z.1 = b ∧ z.2 ≤ max (x l).2 ((x l').2 - 1) := fun h1 h2 => by
    rw [ez]
    refine ⟨?_, way_le (le_max_left _ _) h2 g0 g1⟩
    show (x l).1 + γ * (zt.1 - (x l).1) = b
    rw [h1, home]; ring
  rcases h with ⟨h | ⟨β, p, hp, hβ, h⟩, -⟩ | ⟨-, h1, ⟨f, hf, hF, h2⟩ | ⟨no, ⟨h2, -⟩ | ⟨h2, h3⟩⟩⟩
  · exact absurd home h
  · obtain ⟨rfl, rfl⟩ := (third β p hp).resolve_left fun h => hβ h.1
    obtain ⟨f, hf, hc'⟩ := worn
    exact absurd hc' (h f hf)
  · refine fin h1 (le_max_of_le_right ?_)
    rw [h2]
    rcases key with h | ⟨-, h, all⟩
    · rw [h]; have := k1 f; unfold rowOf row; linarith
    · have g0 : gap col x Ξ f ≠ 0 := by
        rcases hF with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
      have hcf := all f hf g0
      unfold rowOf row at h ⊢
      rw [hcf]
      rw [hue] at h
      linarith
  · exact fin h1 (by rw [h2]; exact le_max_left _ _)
  · refine fin h1 (le_max_of_le_left ?_)
    rw [h2]
    have mem : (x l, a) ∈ seenBy col x l a := Finset.mem_image.2 ⟨l, Finset.mem_univ _, by rw [ite_eq_left rfl]⟩
    rcases hI.2 b hl.1 _ mem hl.2 with ⟨-, -, h⟩ | h | ⟨-, -, -, q, hq, hf, hqc, ⟨-, -, h5⟩, h4⟩ | ⟨hall, h | ⟨-, -⟩⟩
    · exact absurd h (h3 _ (rk_pos ha) (rk_le _ _))
    · exact (congrArg Prod.snd h).ge
    · exfalso
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      have hj := fne j hf
      have hf : Foll n (x j).1 := hf
      simp only [ite_eq_right hj] at h4 h5
      rw [offs] at h4 h5
      refine no ⟨j, hf, ?_⟩
      rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · rw [abs_of_neg h5] at h4
        exact .inl ⟨h6, by linarith⟩
      · rw [abs_of_pos h5] at h4
        exact .inr ⟨h6, h4⟩
    · exact (reach_home tm hl home h fne).ge
    · exfalso
      have hall : ∀ f, Foll n (x f).1 → (x f).2 = rowOf col Ξ f := fun f hf => right f (hall _ (mem_seenBy (fne f hf)) hf)
      rcases key with h | ⟨⟨j, hj, h⟩, -⟩
      · exact mixed fun f hf => by rw [← h]; exact hall f hf
      · exact h (sub_eq_zero.2 (hall j hj))

end views

/-! ## 2. The nearest follower, from `t` to `σ` -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i j k p q f g ν c₁ c₂ : Fin w.1.n}
  {s t u v x σ T N J τ : ℕ} {H B X X' Z : ℝ} {a a' : Fin w.1.m}

/-- **What the argument needs from `t` on before `σ`**: the `Crew`; `ν` is the nearest follower of the half of `l'`, it is low and called at `t`, and it is the only follower of the colour of `l`; the rank of `l` is less than the one of `l'`; `l'` keeps its
height while it is home; and every look of `ν` keeps its height or is a last signal. -/
structure Stage (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' ν c₁ c₂ : Fin w.1.n) (t σ : ℕ) : Prop where
  crew : Crew r α c b b' l l' ν c₁ c₂ t σ
  near : NearOne r α c b' ν t
  own : Own b' (plc r α c 0 ν).1
  low : (plc r α c t ν).2 ≤ rowOf w.1.col (plc r α c t l').2 ν + 1 / 3
  reads : ∃ a X, Took r α c ν t a X
  hue : w.1.col ν = w.1.col l
  sole : ∀ f, Fo r α c f → f ≠ ν → w.1.col f ≠ w.1.col l
  order : rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col l')
  stay : ∀ v, t ≤ v → v < σ → (plc r α c v l').1 = b' → (plc r α c v l').2 = (plc r α c t l').2
  kept : ∀ v, t ≤ v → v < σ → r.Looks v ν → (tgt r α c (v + 1) ν).2 = (plc r α c v ν).2 ∨ ∃ a X, Took r α c ν v a X

/-- **A call of `ν` over `h' - 3/4` reads the colour of `l`**, under the height with the row of this colour at `h' - 1`. -/
theorem Stage.lift (S : Stage r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') (tv : t ≤ v) (vσ : v < σ) (C : Took r α c ν v a X)
    (lo : (plc r α c v ν).2 < (plc r α c t l').2 - 3 / 4) (hi : (plc r α c t l').2 - 3 / 4 ≤ (tgt r α c (v + 1) ν).2) :
    X = (plc r α c t l').2 - 1 / 2 + rk (palette w.1.col) (w.1.col l) ∧ a = w.1.col l := by
  obtain ⟨a₀, X₀, C₀⟩ := S.reads
  obtain ⟨-, -, -, eX, -⟩ := S.crew.lift D S.near S.own S.low C₀ tv vσ C (S.stay v tv vσ (C.home b' l' (D.lead' v))) lo hi
  refine ⟨eX, (took_hue C D).resolve_right fun h => ?_⟩
  obtain ⟨-, -, h2⟩ := took_near C D S.crew.foll
  have order : (rk (palette w.1.col) (w.1.col l) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l') := by exact_mod_cast S.order
  rw [h] at h2
  unfold row at h2
  linarith

theorem Stage.start_low (S : Stage r α c b b' l l' ν c₁ c₂ t σ) : (plc r α c t ν).2 < (plc r α c t l').2 - 3 / 4 := by
  have k1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col ν) := by exact_mod_cast rk_pos (mem_palette w.1.col ν)
  have := S.low
  unfold rowOf row at this
  linarith

/-- **No call takes `ν` above `h' - 3/4`**, and from `h' - 3/4` on `ν` reads no height above the one of the lift. -/
theorem Stage.took_le (S : Stage r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') (tv : t ≤ v) (vσ : v < σ) (C : Took r α c ν v a X) :
    (tgt r α c (v + 1) ν).2 ≤ (plc r α c t l').2 - 3 / 4 ∧
      ((plc r α c t l').2 - 3 / 4 ≤ (plc r α c v ν).2 → X ≤ (plc r α c t l').2 - 1 / 2 + rk (palette w.1.col) (w.1.col l)) := by
  have order : (rk (palette w.1.col) (w.1.col l) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l') := by exact_mod_cast S.order
  obtain ⟨-, -, h2⟩ := took_near C D S.crew.foll
  have aim : X ≤ (plc r α c t l').2 - 1 / 2 + rk (palette w.1.col) (w.1.col l) → (tgt r α c (v + 1) ν).2 ≤ (plc r α c t l').2 - 3 / 4 := fun hX => by
    rcases took_hue C D with rfl | rfl <;> unfold row at h2 <;> linarith
  by_cases lo : (plc r α c v ν).2 < (plc r α c t l').2 - 3 / 4
  · refine ⟨?_, fun h => absurd lo (not_lt.2 h)⟩
    by_contra h
    exact h (aim (S.lift D tv vσ C lo (not_le.1 h).le).1.le)
  · obtain ⟨k, a₁, X₁, k1, k2, K, k3, k4, -⟩ := S.crew.cross D S.crew.foll le_rfl tv vσ.le S.start_low (not_lt.1 lo)
    have h3 := (S.lift D k1 (by omega) K k3 k4).1
    have h4 := S.crew.mono D v vσ k k1 k2.le ν ν a₁ a X₁ X (.inl rfl) (.inl rfl) K C
    exact ⟨aim (by linarith), fun _ => by linarith⟩

/-- **`ν` never comes above `h' - 3/4`.** -/
theorem Stage.below (S : Stage r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') : ∀ τ, t ≤ τ → τ ≤ σ →
    (plc r α c τ ν).2 ≤ (plc r α c t l').2 - 3 / 4 ∧ (tgt r α c τ ν).2 ≤ (plc r α c t l').2 - 3 / 4 := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => ⟨S.start_low.le, (S.crew.sink ν S.crew.foll).trans S.start_low.le⟩
  | succ τ hτ ih =>
    intro hx
    obtain ⟨p1, p2⟩ := ih (by omega)
    rcases D.one τ ν with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · exact ⟨by rw [e1]; exact way_le p1 p2 b0 b1, by rw [e2]; exact p2⟩
    · refine ⟨by rw [e1]; exact p1, ?_⟩
      rcases S.kept τ hτ (by omega) hl with h | ⟨a, X, C⟩
      · rw [h]; exact p1
      · exact (S.took_le D hτ (by omega) C).1

/-- **If `ν` is at `h' - 3/4` at `x` and has another target, then this is the one of a last signal at some `v < x`, taken at `h' - 3/4`.** -/
theorem Stage.called (S : Stage r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') : ∀ τ, t ≤ τ → τ ≤ σ →
    (plc r α c τ ν).2 < (plc r α c t l').2 - 3 / 4 ∨ ((plc r α c τ ν).2 = (plc r α c t l').2 - 3 / 4 ∧ (tgt r α c τ ν).2 = (plc r α c t l').2 - 3 / 4) ∨
      ((tgt r α c τ ν).2 < (plc r α c t l').2 - 3 / 4 ∧ ∃ v a X, t ≤ v ∧ v < τ ∧ Took r α c ν v a X ∧ (plc r α c v ν).2 = (plc r α c t l').2 - 3 / 4 ∧ (tgt r α c τ ν).2 = (tgt r α c (v + 1) ν).2) := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => .inl S.start_low
  | succ τ hτ ih =>
    intro hx
    obtain ⟨-, p2⟩ := S.below D τ hτ (by omega)
    rcases D.one τ ν with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have p : (plc r α c (τ + 1) ν).2 = (plc r α c τ ν).2 + β * ((tgt r α c τ ν).2 - (plc r α c τ ν).2) := by rw [e1]; rfl
      rw [e2]
      rcases ih (by omega) with h | ⟨h1, h2⟩ | ⟨h1, v, a, X, v1, v2, h⟩
      · rcases p2.lt_or_eq with h2 | h2
        · exact .inl (by rw [p]; exact way_lt h h2 b0 b1)
        · rcases (way_le h.le h2.le b0 b1).lt_or_eq with h3 | h3
          · exact .inl (by rw [p]; exact h3)
          · exact .inr (.inl ⟨by rw [p]; exact h3, h2⟩)
      · exact .inr (.inl ⟨by rw [p, h1, h2]; ring, h2⟩)
      · exact .inr (.inr ⟨h1, v, a, X, v1, by omega, h⟩)
    · obtain ⟨p1, -⟩ := S.below D τ hτ (by omega)
      rw [e1]
      rcases p1.lt_or_eq with h | h
      · exact .inl h
      rcases S.kept τ hτ (by omega) hl with h2 | ⟨a, X, C⟩
      · exact .inr (.inl ⟨h, h2.trans h⟩)
      · rcases (S.took_le D hτ (by omega) C).1.lt_or_eq with h2 | h2
        · exact .inr (.inr ⟨h2, τ, a, X, hτ, by omega, C, h, rfl⟩)
        · exact .inr (.inl ⟨h, h2⟩)

/-- **A call of `ν` at `h' - 3/4`: `l` is exactly at `h' - 1`**, and the target is not below `h' - 1`. -/
theorem Stage.leader_at (S : Stage r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') (tv : t ≤ v) (vσ : v < σ) (C : Took r α c ν v a X)
    (at' : (plc r α c v ν).2 = (plc r α c t l').2 - 3 / 4) : (plc r α c v l).2 = (plc r α c t l').2 - 1 ∧ (plc r α c t l').2 - 1 ≤ (tgt r α c (v + 1) ν).2 := by
  have hν := S.crew.foll
  have order : (rk (palette w.1.col) (w.1.col l) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l') := by exact_mod_cast S.order
  have le := (S.took_le D tv vσ C).2 at'.ge
  have Sd : Sided r α c b b' l l' ν (w.1.col l') (w.1.col l) := .inl ⟨S.own, rfl, rfl⟩
  have near := (took_near C D hν).1.2
  have ha : a = w.1.col l := (took_hue C D).resolve_right fun h => by
    rw [h, at'] at near; unfold row at near; linarith
  subst ha
  have eR : row X (rk (palette w.1.col) (w.1.col l)) = (plc r α c t l').2 - 1 := by
    rw [at'] at near; unfold row at near ⊢; linarith
  have tm : Team (plc r α c v) w.1.col e := by
    refine SevenLastMono.team_in D ?_ ?_
    · rw [C.home b l (D.lead v), offs_base D.b0]
    · rw [C.home b' l' (D.lead' v), offs_base D.b0']
  obtain ⟨a₂, X₂, V, β, s, b0, b1, hz, hs⟩ := (look_why_all tm D.even (D.inner v hν).foll (D.look C.look).2.2 C.home).resolve_left fun h => C.new (by rw [h])
  obtain ⟨g, -, -, ⟨hg, gν, -⟩, -⟩ := S.crew.many ν ν
  obtain rfl := views_one D hν hg.1 gν V C.views
  obtain rfl : X₂ = X := by
    have h1 := S.crew.on D V (.inl rfl) hg gν
    have h2 := S.crew.on D C.views (.inl rfl) hg gν
    unfold rowOf row at h1 h2; linarith
  rw [eR] at hz hs
  rcases hs with ⟨rfl, ⟨β', f, hf, hc, hO, -⟩, -⟩ | ⟨⟨⟨rfl, -⟩, -⟩, -⟩ | ⟨rfl, hs⟩
  · have := (Sd.towards (d := -(1 / 4)) D hν hf hc (.inl ⟨by norm_num, hO⟩)).1 (by norm_num)
    rw [this] at order; linarith
  · exact absurd (by rw [hz, at']; ring) C.new
  · refine ⟨?_, by rw [hz]; exact way_ge (by linarith) (by linarith) b0 b1⟩
    rcases hs with ⟨β', q, hq, h2, -⟩ | hs
    · rcases D.third hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact absurd h2 (lt_irrefl _)
      · have : (rk (palette w.1.col) (w.1.col q) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l) := by exact_mod_cast rk_lt (mem_palette w.1.col l) h2
        linarith
    · exact hs b l (D.lead v) rfl fun k hk hkf hc => absurd hc (S.sole k (D.inner 0 (SevenLooseHalt.inner_of tm hkf)) hk)

/-! ## 3. A state with all followers on their rows -/

/-- **`Crew.mono` from a state on**: if all plain followers are exactly on their rows under `Z` at `τ`, then `ν` and the plain followers read no height above `Z` from `τ` on. -/
theorem flat (W : Crew r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') (tτ : t ≤ τ) (flat : ∀ g, Plain r α c ν c₁ c₂ g → (plc r α c τ g).2 = rowOf w.1.col Z g)
    {j : ℕ} (τj : τ ≤ j) (jσ : j < σ) (hq : q = ν ∨ Plain r α c ν c₁ c₂ q) (C : Took r α c q j a X) : X ≤ Z := by
  by_contra hX
  push Not at hX
  -- the first reading from `τ` on
  have ex : ∃ m, τ ≤ m ∧ ∃ p a X, (p = ν ∨ Plain r α c ν c₁ c₂ p) ∧ Took r α c p m a X := ⟨j, τj, q, a, X, hq, C⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.find ex := ⟨_, rfl⟩
  obtain ⟨τm, p₀, a₀, X₀, hp₀, C₀⟩ := hm ▸ Nat.find_spec ex
  have mj : m ≤ j := hm ▸ Nat.find_min' ex ⟨τj, q, a, X, hq, C⟩
  have first : ∀ v, τ ≤ v → v < m → ∀ p a X, (p = ν ∨ Plain r α c ν c₁ c₂ p) → ¬ Took r α c p v a X := fun v h1 h2 p a X hp K => Nat.find_min ex (hm ▸ h2) ⟨h1, p, a, X, hp, K⟩
  have h0 : X ≤ X₀ := W.mono D j jσ m (by omega) mj p₀ q a₀ a X₀ X hp₀ hq C₀ C
  have key : ∀ g, Plain r α c ν c₁ c₂ g → g ≠ p₀ → ∃ k a X, t ≤ k ∧ k < τ ∧ Took r α c g k a X ∧ (∀ x, k ≤ x → x ≤ τ → (plc r α c x g).2 ≤ (plc r α c τ g).2) := fun g hg g1 => by
    have h1 := W.on D C₀.views hp₀ hg g1
    obtain ⟨k, a, X, k1, k2, K, k3, -⟩ := W.risen D hg.1 tτ τm (by omega) (fun v v1 v2 a X => first v v1 v2 g a X (.inr hg)) (by rw [h1, flat g hg]; unfold rowOf row; linarith)
    exact ⟨k, a, X, k1, k2, K, k3⟩
  have two : ∀ g g', Plain r α c ν c₁ c₂ g → Plain r α c ν c₁ c₂ g' → g ≠ g' → ∀ {k k' a X}, k < k' → t ≤ k' → k' < τ → Took r α c g' k' a X →
      (∀ x, k ≤ x → x ≤ τ → (plc r α c x g).2 ≤ (plc r α c τ g).2) → False := by
    intro g g' hg hg' ne k k' a X kk tk kτ K h1
    have e3 := W.on D K.views (.inr hg') hg ne
    have h4 := h1 k' kk.le kτ.le
    have h5 := W.mono D m (by omega) k' tk (by omega) g' p₀ a a₀ X X₀ (.inr hg') hp₀ K C₀
    rw [flat g hg, e3] at h4
    unfold rowOf row at h4
    linarith
  obtain ⟨g, g', ne, ⟨hg, g1, -⟩, hg', g1', -⟩ := W.many p₀ p₀
  obtain ⟨k, a, X, k1, k2, K, k3⟩ := key g hg g1
  obtain ⟨k', a', X', k1', k2', K', k3'⟩ := key g' hg' g1'
  rcases Nat.lt_trichotomy k k' with h | h | h
  · exact two g g' hg hg' ne h k1' k2' K' k3
  · subst h; exact ne (SevenNoSink.looks_same K.look K'.look)
  · exact two g' g hg' hg ne.symm h k1 k2 K k3'

/-- **Before `ν` comes to `h' - 3/4` the followers are never all on their rows under `h'`.** -/
theorem Stage.mixed (S : Stage r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') (tτ : t ≤ τ) (τx : τ ≤ x) (xσ : x ≤ σ) (up : (plc r α c t l').2 - 3 / 4 ≤ (plc r α c x ν).2) :
    ¬ ∀ f, Fo r α c f → (plc r α c τ f).2 = rowOf w.1.col (plc r α c t l').2 f := by
  intro h
  have hν := h ν S.crew.foll
  have k1 : ∀ i, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := fun i => by exact_mod_cast rk_pos (mem_palette w.1.col i)
  have k2 := k1 ν
  have k3 := k1 l
  unfold rowOf row at hν
  obtain ⟨k, a, X, tk, kx, K, lo, hi, or⟩ := S.crew.cross D S.crew.foll tτ τx xσ (by rw [hν]; linarith) up
  obtain ⟨eX, rfl⟩ := S.lift D tk (by omega) K lo hi
  have h1 := (took_near K D S.crew.foll).1.1
  have τk : τ ≤ k := or.resolve_right fun h => by
    rw [hν] at h; unfold row at h1; linarith
  have := flat S.crew D tτ (fun g hg => h g hg.1) τk (by omega) (.inl rfl) K
  linarith

/-! ## 4. The leader `l` -/

/-- **One look of `l`** while `ν` is at `h' - 3/4` or lower: from strictly inside it gets no target that is outside and higher; from its base column strictly inwards only from above `h' - 1`; else the target is not above its place, or not above `h' - 1`. -/
theorem Stage.look (S : Stage r α c b b' l l' ν c₁ c₂ t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n6 : 6 ≤ w.1.n) (tv : t ≤ v) (vσ : v < σ) (xσ : x ≤ σ)
    (up : (plc r α c t l').2 - 3 / 4 ≤ (plc r α c x ν).2) (place : 0 ≤ offs b' (plc r α c v l').1) (out : x ≤ v → 0 < offs b' (plc r α c v l').1) (hl : r.Looks v l) :
    (offs b (plc r α c v l).1 < 0 ∧ (offs b (tgt r α c (v + 1) l).1 ≤ 0 ∨ (tgt r α c (v + 1) l).2 ≤ (plc r α c v l).2)) ∨
      (offs b (plc r α c v l).1 = 0 ∧ (plc r α c t l').2 - 1 < (plc r α c v l).2 ∧ offs b (tgt r α c (v + 1) l).1 < 0) ∨
      (0 ≤ offs b (plc r α c v l).1 ∧ 0 ≤ offs b (tgt r α c (v + 1) l).1 ∧ (tgt r α c (v + 1) l).2 ≤ max (plc r α c v l).2 ((plc r α c t l').2 - 1)) := by
  have D := O.duo
  have hv : v ≤ T := by omega
  obtain ⟨-, -, hTu⟩ := D.look hl
  by_cases hH : ∃ H, HomeX (plc r α c v) H
  · obtain ⟨Q, σ', β, y, k1, k2, k3, k4, k5, k6, -⟩ := id hTu
    rcases SevenSeen.good_look D.n5 (D.cells v) (D.lead v) ⟨Q, σ', β, y, k1, k2, k3, k4, k5, k6⟩ (.inr (.inl hH)) with ⟨H, h, γ, g0, g1, ez⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨⟨h1, -⟩, h2⟩ := h.2.1 b l (D.lead v)
      refine .inr (.inr ⟨h1, ?_, le_max_of_le_left ?_⟩)
      · rw [ez]
        show 0 ≤ offs b (_ + γ * (b - _))
        rw [offs_mix D.b0]
        exact way_ge h1 (offs_base D.b0).ge g0 g1
      · rw [ez]
        exact way_le le_rfl (show H ≤ _ by linarith) g0 g1
    · exact absurd h (O.no_wait hv)
    · exfalso
      obtain ⟨H, hH⟩ := hH
      rcases SevenLastHomeOutFoll.out_of_home D hH with z | z
      · exact h b l (D.lead v) (SevenStretch.outside_of_offs D.b0 z)
      · exact h b' l' (D.lead' v) (SevenStretch.outside_of_offs D.b0' z)
  by_cases hS : Snd w.1.col (plc r α c v) l
  swap
  · obtain ⟨h1, h2⟩ := D.symm.bad_mono hl ⟨hH, hS⟩
    rcases lt_or_ge (offs b (plc r α c v l).1) 0 with h | h
    · exact .inl ⟨h, .inr h2⟩
    · exact .inr (.inr ⟨h, (le_min (by norm_num) h).trans h1, le_max_of_le_left h2⟩)
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have g := SevenLastHomeOutArrived.good_in O.symm hv hl hH hS
  rcases z.lt_or_eq with z | z
  · exact .inl ⟨z, .inl g⟩
  have vx : v < x := not_le.1 fun h => absurd (out h) (not_lt.2 z')
  have home : (plc r α c v l).1 = b := offs_inj D.b0 (z.trans (offs_base D.b0).symm)
  have home' : (plc r α c v l').1 = b' := offs_inj D.b0' ((le_antisymm z' place).trans (offs_base D.b0').symm)
  have height := S.stay v tv vσ home'
  have tm := SevenLastMono.team_in D z.le z'
  obtain ⟨d, hd, hN, Ξ, hI | hF⟩ := id hS
  · have h1 := (SevenLastHomeOutRest.serve_top tm (D.lead v) hI (D.lead' v) home').1
    have h2 := (SevenLastHomeOutRest.serve_top tm (D.lead v) hI (D.lead v) home).1
    have h3 := serve_down tm D.even (D.lead v) hTu hI
    rcases g.lt_or_eq with g | g
    · exact .inr (.inl ⟨z, by linarith, g⟩)
    · exact .inr (.inr ⟨z.ge, g.ge, le_max_of_le_left (by linarith)⟩)
  · have fo : ∀ {f}, Foll w.1.n (plc r α c v f).1 → Fo r α c f := fun hf => D.inner 0 (SevenLooseHalt.inner_of tm hf)
    obtain ⟨h1, h2⟩ := final_look tm (D.cells v) n6 D.even (D.lead v) (D.lead' v) (fun β p hp => D.third hp) home home' hTu hH (O.no_wait hv)
      (fun β p hp => (hN β hp.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)) hp.2).2) hd hF (D.inner v S.crew.foll).foll S.hue S.order
      (by rw [height]; exact (S.below D v tv vσ.le).1) (by
        obtain ⟨j, hj, hc⟩ := tm.twice l'
        rcases tm.foll_or j with h | ⟨β, h⟩
        · exact ⟨j, h, hc⟩
        · rcases D.third h with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · have := S.order
            rw [hc] at this; exact absurd this (lt_irrefl _)
          · exact absurd rfl hj)
      fun h => S.mixed D tv vx.le xσ up fun f hf => by rw [← height]; exact h f (D.inner v hf).foll
    refine .inr (.inr ⟨z.ge, by rw [h1, offs_base D.b0], by rw [← height]; exact h2⟩)

/-- **What holds for `l` from `t` on**: strictly inside, and its target is not outside or not higher; or on its base column above `h' - 1` with its target strictly inside; or not inside, place and target, and its target is not higher or not above `h' - 1`. -/
def Kept (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (R : ℝ) (τ : ℕ) : Prop :=
  (offs b (plc r α c τ l).1 < 0 ∧ (offs b (tgt r α c τ l).1 ≤ 0 ∨ (tgt r α c τ l).2 ≤ (plc r α c τ l).2)) ∨
    (offs b (plc r α c τ l).1 = 0 ∧ R < (plc r α c τ l).2 ∧ offs b (tgt r α c τ l).1 < 0) ∨
    (0 ≤ offs b (plc r α c τ l).1 ∧ 0 ≤ offs b (tgt r α c τ l).1 ∧ (tgt r α c τ l).2 ≤ max (plc r α c τ l).2 R)

/-- `Kept` lasts while `l` moves. -/
theorem Kept.move {R β : ℝ} (h : Kept r α c b l R τ) (hb : b ≠ 0) (b0 : 0 ≤ β) (b1 : β ≤ 1) (e1 : plc r α c (τ + 1) l = partWay (plc r α c τ l) (tgt r α c τ l) β) (e2 : tgt r α c (τ + 1) l = tgt r α c τ l) :
    Kept r α c b l R (τ + 1) := by
  have o : offs b (plc r α c (τ + 1) l).1 = offs b (plc r α c τ l).1 + β * (offs b (tgt r α c τ l).1 - offs b (plc r α c τ l).1) := by rw [e1]; exact offs_mix hb _ _ _
  have p : (plc r α c (τ + 1) l).2 = (plc r α c τ l).2 + β * ((tgt r α c τ l).2 - (plc r α c τ l).2) := by rw [e1]; rfl
  unfold Kept
  rw [e2]
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases (way_le h1.le h2 b0 b1).lt_or_eq with h | h
    · exact .inl ⟨by rw [o]; exact h, .inl h2⟩
    · -- it arrives on the base column
      have hβ : β = 1 := by
        by_contra hβ
        have : β < 1 := lt_of_le_of_ne b1 hβ
        nlinarith [mul_nonpos_of_nonneg_of_nonpos b0 h2, mul_neg_of_pos_of_neg (sub_pos.2 this) h1]
      subst hβ
      exact .inr (.inr ⟨by rw [o, h], by linarith, le_max_of_le_left (by rw [p]; linarith)⟩)
  · have h4 : (tgt r α c τ l).2 ≤ (plc r α c (τ + 1) l).2 := by rw [p]; exact way_ge h2 le_rfl b0 b1
    rcases lt_or_ge (offs b (plc r α c (τ + 1) l).1) 0 with h | h
    · exact .inl ⟨h, .inr h4⟩
    · refine .inr (.inr ⟨h, ?_, le_max_of_le_left h4⟩)
      by_contra h5
      rw [o] at h
      exact absurd (way_lt h1 (not_le.1 h5) b0 b1) (not_lt.2 h)
  · rcases b0.eq_or_lt with rfl | b0
    · exact .inr (.inl ⟨by rw [o, h1]; ring, by rw [p]; linarith, h3⟩)
    · exact .inl ⟨by rw [o, h1]; nlinarith, .inl h3.le⟩
  · refine .inr (.inr ⟨by rw [o]; exact way_ge h1 h2 b0 b1, h2, ?_⟩)
    rcases le_max_iff.1 h3 with h | h
    · exact le_max_of_le_left (by rw [p]; exact way_ge h le_rfl b0 b1)
    · exact le_max_of_le_right h

/-- **The leader `l` at the first last step `t`**, on its base column: its target is strictly inside, or it is not inside and not higher. -/
theorem start_kept (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (N + 2 + 1) t T) (home : (plc r α c t l).1 = b) :
    offs b (tgt r α c t l).1 < 0 ∨ (0 ≤ offs b (tgt r α c t l).1 ∧ (tgt r α c t l).2 ≤ (plc r α c t l).2) := by
  have D := O.duo
  have z : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  obtain ⟨hB', hR⟩ := O.rels hB
  obtain ⟨s₀, h1, h2, h3, h4⟩ := SevenLastOutsideOld.restRooted_upto K st first
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have L := SevenLooseReturn.loose_on (N := N) O hB' hR (by linarith) hE h2.loose (fun v h1 h2 h => h4 v h1 h2 (SevenLooseInner.LastRise.last h))
  rcases SevenLastOutsideOld.leg_or_rest D.symm (congrFun h3 l) t h1 with h | ⟨u, su, ut, hl, e1, way⟩
  · rw [h]; exact .inr ⟨z.ge, le_rfl⟩
  have tT : t ≤ T := by have := epochs_le hE; omega
  have hH := (L u su ut.le).no_home D
  obtain ⟨γ, g0, g1, ep⟩ := way t ut.le le_rfl
  have p : (plc r α c t l).2 = (plc r α c u l).2 + γ * ((tgt r α c (u + 1) l).2 - (plc r α c u l).2) := by rw [ep]; rfl
  have o : offs b (plc r α c u l).1 + γ * (offs b (tgt r α c (u + 1) l).1 - offs b (plc r α c u l).1) = 0 := by rw [← offs_mix D.b0, ← z, ep]; rfl
  rw [e1]
  rcases lt_or_ge (offs b (tgt r α c (u + 1) l).1) 0 with h | h
  · exact .inl h
  refine .inr ⟨h, ?_⟩
  by_cases hS : Snd w.1.col (plc r α c u) l
  swap
  · rw [p]; exact way_ge (D.symm.bad_mono hl ⟨hH, hS⟩).2 le_rfl g0 g1
  have h5 := le_antisymm (SevenLastHomeOutArrived.good_in O.symm (by omega) hl hH hS) h
  rcases (SevenLastHomeOld.in_of_snd D hS).1.lt_or_eq with h6 | h6
  · have : γ = 1 := by
      rw [h5] at o
      have : (1 - γ) * offs b (plc r α c u l).1 = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_right h6.ne]
    rw [p, this]; linarith
  · have h7 : tgt r α c (u + 1) l = plc r α c u l := by
      by_contra h7
      exact h4 u su ut (.inr ⟨b, l, D.lead u, offs_inj D.b0 (h6.trans (offs_base D.b0).symm), hl, hS, h7, offs_inj D.b0 (h5.trans (offs_base D.b0).symm)⟩)
    rw [p, h7]; linarith

/-! ## 5. `Corner` does not occur in case (c) -/

/-- **The nearest follower has the colour of `l`.** -/
theorem hue_of (h : Corner r α c b' l l' ν X t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) : w.1.col ν = w.1.col l := by
  obtain ⟨j, hj, hc⟩ := tm.twice l
  rcases tm.foll_or j with h1 | ⟨β, h1⟩
  · by_cases hν : j = ν
    · rw [← hν]; exact hc
    · exact absurd hc (h.sole j (D.inner 0 (SevenLooseHalt.inner_of tm h1)) hν)
  · rcases D.third h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd rfl hj
    · have := h.order
      rw [hc] at this; exact absurd this (lt_irrefl _)

/-- **Eight robots have two plain followers beside any two robots, if `ν`, `c₁`, `c₂` are not three different robots.** -/
theorem many_eight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (two : c₁ = ν ∨ c₂ = ν ∨ c₁ = c₂) (i j : Fin w.1.n) :
    ∃ g g', g ≠ g' ∧ (Plain r α c ν c₁ c₂ g ∧ g ≠ i ∧ g ≠ j) ∧ Plain r α c ν c₁ c₂ g' ∧ g' ≠ i ∧ g' ≠ j := by
  obtain ⟨d, h₁, h₂⟩ : ∃ d, (c₁ = ν ∨ c₁ = d) ∧ (c₂ = ν ∨ c₂ = d) := by
    rcases two with h | h | h
    exacts [⟨c₂, .inl h, .inr rfl⟩, ⟨c₁, .inr rfl, .inl h⟩, ⟨c₁, .inr rfl, .inr h.symm⟩]
  have h1 : 1 < (Finset.univ \ {l, l', ν, d, i, j} : Finset (Fin w.1.n)).card := by
    have h2 := Finset.le_card_sdiff ({l, l', ν, d, i, j} : Finset (Fin w.1.n)) Finset.univ
    have h3 : ({l, l', ν, d, i, j} : Finset (Fin w.1.n)).card ≤ 6 := Finset.card_le_six
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨g, hg, g', hg', ne⟩ := Finset.one_lt_card.1 h1
  have key : ∀ {g}, g ∈ (Finset.univ \ {l, l', ν, d, i, j} : Finset (Fin w.1.n)) → Plain r α c ν c₁ c₂ g ∧ g ≠ i ∧ g ≠ j := fun {g} hg => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
    refine ⟨⟨?_, g3, fun h => h₁.elim (fun h' => g3 (h.trans h')) fun h' => g4 (h.trans h'), fun h => h₂.elim (fun h' => g3 (h.trans h')) fun h' => g4 (h.trans h')⟩, g5, g6⟩
    rcases Settle.inner_or D.n5 (D.cells 0) g with h | ⟨β, h⟩
    · exact h
    · rcases D.third h with ⟨-, h⟩ | ⟨-, h⟩
      exacts [absurd h g1, absurd h g2]
  exact ⟨g, g', ne, key hg, key hg'⟩

/-- **A low misreading of the nearest follower at the first last step is not followed by case (c)**, if beside any two robots there are two plain followers (`many`). -/
theorem no_low (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (level : (tgt r α c t l').2 = (plc r α c t l').2)
    (near : NearOne r α c b' ν t) (low₀ : (plc r α c t ν).2 ≤ rowOf w.1.col (plc r α c t l').2 ν + 1 / 3) (ne₀ : a ≠ w.1.col ν) (C₀ : Took r α c ν t a X)
    (H₁ : Cap r α c b l ν c₁) (H₂ : Cap r α c b' l' ν c₂)
    (many : ∀ i j, ∃ g g', g ≠ g' ∧ (Plain r α c ν c₁ c₂ g ∧ g ≠ i ∧ g ≠ j) ∧ Plain r α c ν c₁ c₂ g' ∧ g' ≠ i ∧ g' ≠ j) : False := by
  have D := O.duo
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [C.home, offs_base D.b0'])
  have hi := SevenLooseHalt.inner_of tm (mem_half.1 near.1).1
  have hν : Fo r α c ν := D.inner 0 hi
  have own : Own b' (plc r α c 0 ν).1 := by rw [D.column 0 hi]; exact (mem_half.1 near.1).2
  have place := fun v h1 h2 => C.place D (v := v) h1 h2
  have W : Crew r α c b b' l l' ν c₁ c₂ t σ := ⟨H₁, H₂, hν,
    fun g hg => (SevenLastHomeJoin.at_step O (by omega) hB hN K st first hE').1 g (D.inner t hg),
    fun g hg v h1 h2 hl => drop_or_took O (by omega) (place v h1 h2.le) hg hl, many⟩
  have stay : ∀ v, t ≤ v → v < σ → (plc r α c v l').1 = b' → (plc r α c v l').2 = (plc r α c t l').2 := fun v h1 h2 h3 => by
    rcases still_or_out D C.home C.out C.calm v h1 h2.le with h | h
    · rw [h]
    · rw [h3, offs_base D.b0'] at h
      exact absurd h (lt_irrefl _)
  obtain ⟨x, tx, xσ, up, or⟩ := SevenLastHomeOutNone.risen O hT C.le home C.home C.out level C.back hν own (D.look C₀.look).1
  have h := W.corner D near own low₀ ne₀ C₀ stay tx xσ up
  have S : Stage r α c b b' l l' ν c₁ c₂ t σ := ⟨W, near, own, low₀, ⟨_, _, C₀⟩, hue_of h D tm, h.sole, h.order, stay,
    fun v h1 h2 hl => kept_or_took O (by omega) (place v h1 h2.le) hν (.inl own) hl⟩
  -- the time `x`
  have up := up ν hν
  have low := S.below D x tx xσ
  have out₀ : 0 < offs b' (plc r α c x l').1 := or.resolve_right fun h => by linarith [h ν hν, low.1]
  have out : ∀ v, x ≤ v → v ≤ σ → 0 < offs b' (plc r α c v l').1 := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => out₀
    | succ v hv ih =>
      intro h
      rcases D.one v l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]
        show 0 < offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']
        exact way_gt (ih (by omega)) (aim_out D C.out C.calm v (by omega) (by omega)) b0 b1
      · rw [e1]; exact ih (by omega)
  have atx : (plc r α c x ν).2 = (plc r α c t l').2 - 3 / 4 := le_antisymm low.1 up
  have hσ := C.back.1 ν (D.inner σ hν)
  -- `ν` rests, or it is on its way down from `x` on
  have rest : ((tgt r α c x ν).2 = (plc r α c x ν).2 ∨ ((plc r α c t l').2 - 1 < (plc r α c x ν).2 ∧ (plc r α c t l').2 - 1 ≤ (tgt r α c x ν).2)) → (plc r α c t l').2 - 1 < H := by
    intro h0
    have : ∀ τ, x ≤ τ → τ ≤ σ → (tgt r α c τ ν).2 = (plc r α c τ ν).2 ∨ ((plc r α c t l').2 - 1 < (plc r α c τ ν).2 ∧ (plc r α c t l').2 - 1 ≤ (tgt r α c τ ν).2) := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => h0
      | succ τ hτ ih =>
        intro hx
        rcases D.one τ ν with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · have p : (plc r α c (τ + 1) ν).2 = (plc r α c τ ν).2 + β * ((tgt r α c τ ν).2 - (plc r α c τ ν).2) := by rw [e1]; rfl
          rw [e2, p]
          rcases ih (by omega) with h | ⟨h1, h2⟩
          · exact .inl (by rw [h]; ring)
          · rcases b1.eq_or_lt with rfl | b1
            · exact .inl (by ring)
            · exact .inr ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_pos (sub_pos.2 b1) (sub_pos.2 h1)], h2⟩
        · have := SevenLastHomeOutFoll.Out.still (.inr (out τ hτ (by omega))) O (by omega) hν hl
          exact .inl (by rw [this, e1])
    rcases this σ xσ le_rfl with h | h
    · exact absurd (h.trans hσ) (C.none ν hν)
    · rw [← hσ]; exact h.1
  rcases S.called D x tx xσ with h1 | ⟨-, h1⟩ | ⟨-, v, a, X', tv, vx, V, atv, e1⟩
  · linarith
  · -- `ν` rests at `x`, so up to `σ`
    have : ∀ τ, x ≤ τ → τ ≤ σ → (tgt r α c τ ν).2 = (plc r α c τ ν).2 := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => h1.trans atx.symm
      | succ τ hτ ih =>
        intro hx
        rcases D.one τ ν with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e2, e1]
          show _ = _ + β * (_ - _)
          rw [ih (by omega)]; ring
        · rw [SevenLastHomeOutFoll.Out.still (.inr (out τ hτ (by omega))) O (by omega) hν hl, e1]
    exact C.none ν hν ((this σ xσ le_rfl).trans hσ)
  obtain ⟨atl, aim⟩ := S.leader_at D tv (by omega) V atv
  have hH := rest (.inr ⟨by linarith, by rw [e1]; exact aim⟩)
  -- `l` from `t` to `v`
  have kept : ∀ τ, t ≤ τ → τ ≤ σ → Kept r α c b l ((plc r α c t l').2 - 1) τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro _
      have z : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
      rcases start_kept O hB hN K st first hE' home with h1 | ⟨h1, h2⟩
      · refine .inr (.inl ⟨z, ?_, h1⟩)
        have top := ((SevenLastHomeJoin.at_step O.symm (by omega) hB.symm hN (SevenLastHomeInside.rooted_symm K) st first hE').2 home h1).2
        obtain ⟨g₁, g₂, ranks⟩ := h.ranks
        obtain ⟨f, -, -, ⟨⟨hf, f1, -, -⟩, f2, f3⟩, -⟩ := many g₁ g₂
        obtain ⟨h3, h4⟩ := ranks f hf f1 f2 f3
        have h5 := top f (D.inner t hf)
        have h3 : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l) := by exact_mod_cast h3
        have h6 := h.level
        unfold rowOf row at h4
        linarith
      · exact .inr (.inr ⟨z.ge, h1, le_max_of_le_left h2⟩)
    | succ τ hτ ih =>
      intro hx
      rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · exact (ih (by omega)).move D.b0 b0 b1 e1 e2
      · have := S.look O hT (by omega) hτ (by omega) xσ up (place τ hτ (by omega)) (fun h => out τ h (by omega)) hl
        unfold Kept
        rw [e1]; exact this
  -- `l` from `v` to `σ`
  have down : ∀ τ, v ≤ τ → τ ≤ σ → (0 ≤ offs b (plc r α c τ l).1 ∧ 0 ≤ offs b (tgt r α c τ l).1) ∧ (plc r α c τ l).2 ≤ (plc r α c t l').2 - 1 ∧ (tgt r α c τ l).2 ≤ (plc r α c t l').2 - 1 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro _
      have z : offs b (plc r α c v l).1 = 0 := by rw [V.home b l (D.lead v), offs_base D.b0]
      rcases kept v tv (by omega) with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨h1, h2, h3⟩
      · linarith
      · linarith
      · rw [atl, max_self] at h3
        exact ⟨⟨h1, h2⟩, atl.le, h3⟩
    | succ τ hτ ih =>
      intro hx
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih (by omega)
      rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e2]
        refine ⟨⟨?_, h2⟩, by rw [e1]; exact way_le h3 h4 b0 b1, h4⟩
        rw [e1]
        show 0 ≤ offs b (_ + β * (_ - _))
        rw [offs_mix D.b0]
        exact way_ge h1 h2 b0 b1
      · rw [e1]
        rcases S.look O hT (by omega) (by omega) (by omega) xσ up (place τ (by omega) (by omega)) (fun h => out τ h (by omega)) hl with ⟨h5, -⟩ | ⟨-, h5, -⟩ | ⟨-, h5, h6⟩
        · linarith
        · linarith
        · exact ⟨⟨h1, h5⟩, h3, h6.trans (max_le h3 le_rfl)⟩
  obtain ⟨⟨h1, -⟩, h2⟩ := C.back.2.1 b l (D.lead σ)
  linarith [(down σ (by omega) le_rfl).2.1]

/-- **`Corner` at the first last step is not followed by case (c)**: ten robots or more. -/
theorem no_corner (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (level : (tgt r α c t l').2 = (plc r α c t l').2) : ¬ Corner r α c b' l l' ν X t := fun h => by
  have D := O.duo
  obtain ⟨c₁, H₁⟩ := cap_ex D (.inl rfl) l ν
  obtain ⟨c₂, H₂⟩ := cap_ex D (.inr rfl) l' ν
  exact no_low C O hT (by omega) hB hN K st first hE home level h.near h.low h.foreign h.reads H₁ H₂ fun i j => many_of D n10 ν c₁ c₂ i j

/-- **Ten robots or more: case (c) of `OldFoll` does not occur**, any number of colours, whatever is read. -/
theorem no_case_ten (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (low : (plc r α c t l').2 ≤ X - 3 / 4)
    (level : (tgt r α c t l').2 = (plc r α c t l').2) : False := by
  obtain ⟨ν, X, h⟩ := corner_of_case C O hT n10 hB hN K st first hE home R low level
  exact no_corner C O hT n10 hB hN K st first hE home level h

/-- **A condition on the colours and on the nearest follower `ν` of the half of `l'`**: besides `ν` there are two followers, one of the colour of `l` and one of the colour of `l'`. -/
def Crowd (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' ν : Fin w.1.n) : Prop :=
  ∃ f f', f ≠ f' ∧ (Fo r α c f ∧ f ≠ ν ∧ w.1.col f = w.1.col l) ∧ Fo r α c f' ∧ f' ≠ ν ∧ w.1.col f' = w.1.col l'

/-- **Eight robots or more, `LowReads` in case (c)**: `Crowd` for the follower `ν` that misreads. -/
theorem crowd_of_low (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (level : (tgt r α c t l').2 = (plc r α c t l').2)
    (near : NearOne r α c b' ν t) (low : (plc r α c t ν).2 ≤ rowOf w.1.col (plc r α c t l').2 ν + 1 / 3) (ne₀ : a ≠ w.1.col ν) (C₀ : Took r α c ν t a X) : Crowd r α c l l' ν := by
  have D := O.duo
  obtain ⟨c₁, H₁⟩ := cap_ex D (.inl rfl) l ν
  obtain ⟨c₂, H₂⟩ := cap_ex D (.inr rfl) l' ν
  by_cases two : c₁ = ν ∨ c₂ = ν ∨ c₁ = c₂
  · exact (no_low C O hT n8 hB hN K st first hE home level near low ne₀ C₀ H₁ H₂ (many_eight D n8 two)).elim
  · obtain ⟨h1, h2, h3⟩ : c₁ ≠ ν ∧ c₂ ≠ ν ∧ c₁ ≠ c₂ := by push Not at two; exact two
    exact ⟨c₁, c₂, h3, H₁.1.resolve_left h1, H₂.1.resolve_left h2⟩

/-! ## 6. The residual -/

open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutFoll (FollLeft)
open SevenLastHomeOutNone (noneEpochs)
open SevenLastHomeOutMisread (NoneLeft OldNear)
open SevenLastHomeOutLowReads (LowLeft OutLow HomeLow over_or_outLow over_or_homeLow)

/-- **What is left of case (c)**: eight robots, and `NoneLeft`; and at `t` the nearest follower of the half of `l'` misreads and is low, as in `LowReads`, with `Crowd`, or it has an old target (`OldNear`). -/
structure EightLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t σ : ℕ) : Prop where
  old : NoneLeft r α c b b' l l' t σ
  eight : w.1.n = 8
  near : (∃ ν a X, NearOne r α c b' ν t ∧ (plc r α c t ν).2 ≤ rowOf w.1.col (plc r α c t l').2 ν + 1 / 3 ∧ a ≠ w.1.col ν ∧ Took r α c ν t a X ∧ Crowd r α c l l' ν) ∨ OldNear r α c b' t

/-- **`NoneLeft` in case (c) is `EightLeft`.** -/
theorem eightLeft_of (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (low : (plc r α c t l').2 ≤ X - 3 / 4)
    (level : (tgt r α c t l').2 = (plc r α c t l').2) (M : NoneLeft r α c b b' l l' t σ) : EightLeft r α c b b' l l' t σ := by
  refine ⟨M, ?_, M.near.imp (fun ⟨ν, a, X, n1, n2, n3, n4⟩ => ⟨ν, a, X, n1, n2, n3, n4, crowd_of_low C O hT n8 hB hN K st first hE home level n1 n2 n3 n4⟩) id⟩
  by_contra n
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 O.duo.even
  exact no_case_ten C O hT (by omega) hB hN K st first hE home R low level

/-- **What is left of `OutLow`**: as `OutLow`, but with `EightLeft` if no follower has its target on `H` at the homecoming at `σ`. -/
structure OutCorner (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, (FollLeft r α c b b' l l' H σ T ∧ ((∀ f, Fo r α c f → (tgt r α c σ f).2 ≠ H) → EightLeft r α c b b' l l' t σ)) ∨ SevenLastHomeOutCalled.OldLead r α c b b' l l' H σ T) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      SevenLastHomeOutBack.Falsely r α c b b' l l' σ T)

/-- **`OutCorner` is contained in `OutLow`.** -/
theorem OutCorner.outLow (h : OutCorner r α c b b' l l' X t T) : OutLow r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  refine ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun ⟨F, h5⟩ => ⟨F, fun none => ⟨(h5 none).old, fun n10 => ?_⟩⟩) id⟩, h4⟩) id⟩
  have := (h5 none).eight
  omega

/-- `OutLow` in an open run is `OutCorner`. -/
theorem outCorner_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLow r α c b b' l l' X t T) : OutCorner r α c b b' l l' X t T := by
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3⟩, h4, h5.imp (fun ⟨⟨H, h5⟩, calm, h6⟩ => ⟨⟨H, h5.imp (fun ⟨F, M⟩ => ⟨F, fun none => ?_⟩) id⟩, calm, h6⟩) id⟩
  have L : OutLeft r α c b b' l l' X t := h.old.old.old
  exact eightLeft_of ⟨by omega, home', L.out, calm, F.old.1.home, none⟩ O h3 n8 hB hN K st first hE home R L.low L.level (M none).old

/-- **`OutLeft` at the first last step: over in time or `OutCorner`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outCorner (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (noneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutCorner r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (over_or_outLow D n8 hF hB hN hJ K st first hE home home' R h).imp id
    (outCorner_of O n8 hB hN K st first (epochs_fewer hE (by unfold noneEpochs; omega)) home home' R)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutCorner`, or `InLess` as it is. -/
def HomeCorner (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutCorner r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeCorner` is contained in `HomeLow`.** -/
theorem HomeCorner.homeLow (h : HomeCorner r α c b b' l l' t T) : HomeLow r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutCorner.outLow id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeCorner` for one of the leaders. -/
theorem over_or_homeCorner (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (noneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCorner r α c b b' l l' t T ∨ HomeCorner r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have hE' : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold noneEpochs; omega)
  rcases over_or_homeLow D n8 hF hB hN hJ K st first St home home' off hE with h | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, h.imp (outCorner_of O n8 hB hN K st first hE' home home' R) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (outCorner_of O.symm n8 hB.symm hN (SevenLastHomeInside.rooted_symm K) st first hE' home' home R) id⟩)

end time
end SevenLastHomeOutCorner
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
