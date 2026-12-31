module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCrowd

@[expose] public section

/-!
# Eight robots, case B with both leaders home, the target of `l'` outside: case (c) with `OldNear` needs old targets in both halves

Hub task 7944, after 7927 (`SevenLastHomeOutCrowd.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: none of the three items of the task is reached; the residual `OldNear` gets conditions on the state and the look at `t` alone, about the half
of the *other* leader `l`.

The first last step is at `t`: both leaders are exactly on their base columns, a height `X` is read, and `l'` has its target outside, on its height `h' ≤ X - 3/4`.  At `σ` there is a homecoming, `l'` looked at none between `t` and `σ`, and no follower has its target on
the height `H` of this homecoming: **case (c)** (`CaseC`).  *`OldNear`*: `n = 8`, the nearest follower of the half of `l'` has an old target below its place at `t`, and the other two of this half rest.

## Results

1. **`oldNear_four`**, for every even `n ≥ 6`: if in case (c) two followers of the half of `l'` rest at `t`, then no follower of the half of `l` rests at `t`, except the one that is nearest to `b`.  `l` may be strictly inside, at any height, at `t` (target) and later.
2. **`oldNear_far`**: so with `OldNear` every follower of the half of `l` but the nearest one has an old target below its place at `t`.
3. **`outOldNear_of`**: then the nearest follower `μ` of the half of `l` and `l` itself are in the second case of `HalfKept` at `t` (`KeptAt`), and `l` is at `X - 7/12` or higher, or `μ` misreads at `t` itself.
4. **The residual** (`over_or_outNear`, and `over_or_homeNear` for case B with both leaders home): over in time, or `OutNear`: as `OutCrowd`, but case (c) asks for the conditions of 2 and 3 as well (`OutOldNear`).  `OutNear` is contained in `OutCrowd`
   (`OutNear.outCrowd`), and `HomeNear` in `HomeCrowd`.

## Why

* **One call of the service with `l'` at home** (`oldNear_state`).  A signal of `l` for `m` can be obeyed only if the service is under the height of `l'` (a leader exactly on its base column is not on a ray to a signal point); each other follower is on this height or on its row
  under it, and those of the half of `l` that are nearer to `b` than `m` are on their rows.
* **The first such call, at `x`** (`oldNear_call`).  Let `g`, `g'` (half of `l'`) and `m` (half of `l`) rest at `t`.  At `σ` all three have been called.  Three that rest are not all called by last signals (`SevenLastHomeOutMisread.not_three`), so `m` obeys the service once; until then
  `l'` has not moved.  Let `f` be nearer to `b` than `m`; it is on its row under `h'` at `x`.
* **One of `g`, `g'` is on `h'` at `x`** (`oldNear_both` and the proof of `oldNear_four`).  One that was not called before is beside its row under `X`, too high for its row under `h'`.  If both were called before by last signals, the first one read its own colour, and the numbers do not fit its row under `h'`.
* **The two halves stay apart** (`oldNear_core`).  From `x` on `g` stays beside one height `W`, and `f` stays about `rk f` or more under `W`: a last signal cannot call `g`, because it would read a colour of rank `0` or less; a last signal to `f` leads to the row of a colour that is `rk f` or more after the
  one of `g`.  The offsets of `1/4` cannot add up, because a follower that is above its row calls the leader of the other half, where the follower of the other half is closer (`oldNear_cross`).  At `σ` both are on `H`: contradiction.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot) and `hN` (a lower bound for `N`); *Bounds* is Low, `hF : IsFrame` and `hJ` (a lower bound for `J`).  *Eight* is `n8 : 8 ≤ n`, *Six* is `n6 : 6 ≤ n`.  *Rooted* is
`K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Deep* is `low` (`l'` is at `X - 3/4` or lower at `t`).
*Case* is `C : CaseC` with `hT : σ ≤ T`; it contains that `l'` is home at `t`.  *Pair* is `hg`, `og`, `hf`, `of` (`g` is a follower of the half of `l'`, `f` one of the half of `l`).  *Sink* is `sink` (at `t` the target of `f` is not above it).
*Nearer* is `hm`, `om`, `near` (`m` is a follower of the half of `l`, and `f` is nearer to `b`).  `hE` gives the number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeNear`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeNear` for one of the two leaders; `noneEpochs` |
| **`over_or_outNear`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutNear`; `noneEpochs` |
| `outNear_of` | Open, Eight, Low, Rooted, `hE`, Home, Read, `h : OutCrowd` | PROVED: `OutNear`; `outEpochs N` |
| `OutNear.outCrowd`; `HomeNear.homeCrowd` | `h : OutNear`; `h : HomeNear` | PROVED: `OutCrowd`; `HomeCrowd` |
| `outOldNear_of` | Case, Open, Eight, Low, Rooted, `hE`, `home`, Read, Deep, `M : OutCrowdOld` | PROVED: `OutOldNear`; `outEpochs N` |
| **`oldNear_far`** | Case, Open, Eight, Low, Rooted, `hE`, `home`, Read, Deep, `M : OldNear`, `hm`, `hf`, `near` (`m`, `f` in the half of `l`, `f` nearer to `b`) | PROVED: `m` has an old target below its place; `outEpochs N` |
| **`oldNear_four`** | Case, Open, Six, `home`, Read, Deep, Pair, `hg'`, `og'`, `gg` (`g'` is another follower of the half of `l'`), Nearer, `rest`, `rest'`, `restm` (`g`, `g'`, `m` rest at `t`, heights), Sink | PROVED: contradiction |
| `oldNear_both` | Case, Open, `home`, Read, Deep, `xσ` (`x < σ`), `Q : OldNearCall` at `x`, Pair, Nearer, Sink, `gg`, `mg'` (`g'` is not `g` and not `m`), `keep`, `still` (`m` keeps its height to `x`, and no look before `x` gives it a new one), `tu`, `uu` (the order `t ≤ u < u'`), `G`, `G' : Since` (last signals to `g` at `u`, to `g'` at `u'`), `aim` (the target of `g` at `x` is on the way of the one at `u`) | PROVED: contradiction |
| `oldNear_end` | Case, Open, `tx`, `xσ` (`t ≤ x < σ`), Pair, Sink, `at_g` (`g` is on `h'` at `x`), `at_f` (`f` is on its row under `h'` at `x`), `g1`, `g2` (`g` and its target are beside `W` at `x`), `no` (no last signal to `f` since `t` with the colour of `g`, if `g`, `l`, `l'` have one colour) | PROVED: contradiction |
| **`oldNear_core`** | Case, Open, `tx`, `xσ` (`t ≤ x ≤ σ`), Pair, `g1`, `g2` (as before), `f1`, `f2` (`f` and its target are at most at `W - rk f + oldNear_cap` at `x`) | PROVED: contradiction |
| `oldNear_call` | Case, Open, Six, `tx`, `xσ` (`t ≤ x < σ`), `hm`, `om` (`m` is in the half of `l`), `hl`, `new`, `no` (it looks at `x` and gets a new height, not by a last signal) | PROVED: `OldNearCall` |
| `oldNear_beside` | Duo, Home, Read, `hg` (a follower), `still` (if it looks at `t`, it keeps its height) | PROVED |
| `oldNear_sunk` | Case, Open, `hf`, `of` (`f` is in the half of `l`), Sink | PROVED, over time |
| `oldNear_cross`; `oldNear_less` | Duo, `V : Views` of `i`, Pair; for the first one `same` (both are read with one colour), for the second one `R`, `R' : Room` | PROVED, one look |
| **`oldNear_state`** | `tm : Team`, `hc : Cells`, `ho` (`n` even), `n6`, `hl`, `hl'`, `ne` (the leaders and their bases), `home'`, `hW`, `hH` (no waiting state, no homecoming), `hi`, `oi` (`i` is a follower of the half of `b`), `hT : Turn` (one look of `i`), `hz` (its height changes), `away` (not all leaders are home) | PROVED, one look |
| `oldNear_cap_le`; `oldNear_hue_self`; `oldNear_hue_ne` | `h : Room`; none; `h : j ≠ i` | PROVED |
| `oldNear_hue`, `oldNear_cap`, `OldNearCall`, `OutOldNear`, `OutNear`, `HomeNear` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  The accepted files are not changed.

**Not covered here.**

* **Case (c) with `OldNear` and old targets in both halves** (`OutOldNear`), `n = 8` only: neither excluded nor is a run with it given (item 1 of the task).  Then the nearest follower of the half of `l'` and all but the nearest one of the half of `l` have old targets.
  The target of `l` may be strictly inside at `t`, or not.  So the reduction without case (c) (item 2) and "over in time" (item 3) are not reached for `n = 8`; for `n ≥ 10` see `SevenLastHomeOutCorner.no_case_ten`.
* `kept` in `OutOldNear` leaves the alternative that `μ` misreads at `t`; it is not excluded.
* **The height of the leader that is back**: for `n = 8` in case (c), and in cases (a) and (b) for all `n`, nothing is proved.
* **`Meets`**, cases (a) and (b) with a follower that rests on `H`: taken over as it is; it is its own task.
* **`Ended`**: `Arrived`, and a false start (`SomeFalse`) of either leader; taken over as they are, each is its own task.
* **`OldLead`** (an old target of `l`, all followers at rest) and **`Falsely`** are taken over as they are.
* `OutNear` is contained in `OutCrowd`; that it is strictly smaller is not proved: the states that were taken out do not occur in open runs (`outNear_of`).  Whether `OutNear` occurs at a first last step is not known.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeNear` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns).
* **`n = 6`** in the reductions (only `oldNear_four` and the lemmas before it hold for it), odd teams, case A2.1.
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

namespace SevenLastHomeOutOldNear

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo Turn)
open SevenRowGroups (offs_base)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views rk_close)
open SevenLastOutsideOld (RestRooted)
open SevenSeenService (halfOf mem_half far below)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutNone (still_or_out)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutMisread
open SevenLastHomeOutLowReads (drop_or_took took_hue)
open SevenLastHomeOutCalled (apart)
open SevenLooseHalves (Nearest KeptAt)
open SevenLastHomeOutCrowd (OutCrowdOld OutCrowd HomeCrowd over_or_outCrowd over_or_homeCrowd)

/-! ## 1. One call of the service with the other leader at home -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' ρ : ℝ} {l l' i : Fin n} {z : ℝ × ℝ}

/-- **What the places are when a follower `i` of the half of `b` obeys a signal of the service**, the other leader `l'` being on its base column: the service is under the height of `l'`; every other follower is on this height or on its row under it; and the
followers that are nearer to `b` than `i` are on their rows. -/
theorem oldNear_state (tm : Team x col e) (hc : Settle.Cells x e) (ho : ¬ Odd n) (n6 : 6 ≤ n) (hl : Leads x b l) (hl' : Leads x b' l') (ne : b ≠ b') (home' : (x l').1 = b')
    (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hi : Foll n (x i).1) (oi : Own b (x i).1) (hT : Turn col x i ρ z) (hz : z.2 ≠ (x i).2) (away : ¬ ∀ β p, Leads x β p → (x p).1 = β) :
    (∀ g, Foll n (x g).1 → g ≠ i → (x g).2 = (x l').2 ∨ (x g).2 = rowOf col (x l').2 g) ∧
      ∀ f, Foll n (x f).1 → Own b (x f).1 → |(x f).1 - b| < |(x i).1 - b| → (x f).2 = rowOf col (x l').2 f := by
  have n5 := tm.n5
  obtain ⟨β, p, hp, hoβ, Ξ, k, k1, k2, hs, rest, h1, h2, h3⟩ := ((SevenSeenService.foll_look tm hW hH hi hT).resolve_left fun h => hz (by rw [h])).resolve_left away
  obtain rfl : β = b := own_unique hp.1 hl.1 (tm.onCol hi) hoβ oi
  have hb0 := SevenRowGroups.ne_zero n5 ho hp.1
  have fol : ∀ {j}, Foll n (x j).1 → SevenRowGroups.Fol e j := fun hj => (SevenRowGroups.fol_iff n5 hc).2 (SevenLooseHalt.inner_of tm hj)
  have at' : ∀ {j}, Foll n (x j).1 → (x j).1 = SevenRowGroups.colOf e j := fun hj => SevenRowGroups.at_col n5 hc (fol hj)
  have hs' : x p = sig n (palette col).card β Ξ (SevenRowGroups.colOf e i) k := by rw [← at' hi]; exact hs
  have oi' : Own β (SevenRowGroups.colOf e i) := by rw [← at' hi]; exact oi
  have foll : ∀ {j}, SevenRowGroups.Fol e j → Foll n (x j).1 := fun hj => ((SevenRowGroups.fol_iff n5 hc).1 hj).foll
  have H : SevenPoor.Called e col x β i Ξ k := ⟨hp.1, ⟨fol hi, oi'⟩, k1, k2, ⟨p, hp, hs'⟩, fun g gi hg => rest g (foll hg.1) (by rw [at' (foll hg.1)]; exact hg.2) gi⟩
  obtain ⟨S, hV, hS, hP⟩ : ∃ S, SevenRowGroups.Shows col x i (x i).2 S ∧ Sound n (palette col) S ∧ ∀ q ∈ S, q.2 ∈ palette col := by
    obtain ⟨Q, σ, γ, s, -, hQ, hs, b0, b1, rfl, -⟩ := hT
    by_cases hG : Gate n (palette col) Q (x i).1
    · exact SevenPoor.gate_shows hQ hG
    · rcases SevenCalls.closed_rule hG hQ hs (SevenLooseHalt.inner_of tm hi) with rfl | ⟨h, hW', -⟩
      · exact absurd (by rw [SevenSpan.way_self (x i) γ]) hz
      · exact absurd ⟨h, hW'⟩ hW
  obtain ⟨Y, hX⟩ := id hS.2
  obtain rfl := SevenPoor.one_height n6 ho hc H hV hP hX
  have off := SevenLooseOver.called_neg n5 ho H hs'
  have hI : InService n (palette col) S (Ξ - (x i).2) := by
    refine hX.resolve_right fun hF => ?_
    have right := SevenRowsNear.sig_right hb0 hV hF hp off
    have reach := SevenLooseOver.view_reach hb0 hp off hV (.inr hF)
    obtain ⟨-, -, -, a4⟩ := SevenRowGroups.sig_point (Ξ := Ξ) n5 ho hp.1 (SevenRowGroups.on_col i) oi' (SevenRowGroups.foll_far (fol hi) hp.1) k1 k2
    rw [← hs'] at a4
    obtain ⟨q, hq, hf, hoq, hzq⟩ := (SevenLooseOver.reach_disc hb0 reach).2 (by linear_combination a4)
    obtain ⟨j, hj, -⟩ := hV.back q hq
    have r := right q hq hf
    rw [hj] at hf hoq
    have hzq' : x p = sig n (palette col).card β Ξ (SevenRowGroups.colOf e j) (rk (palette col) q.2) := by
      unfold sigOf at hzq
      rw [hj, SevenRowGroups.sig_shift] at hzq
      rw [← at' hf]
      have h5 := congrArg Prod.fst hzq
      have h6 := congrArg Prod.snd hzq
      simp only at h5 h6
      exact Prod.ext h5 (by linarith)
    obtain ⟨-, rfl, rfl⟩ := SevenPoor.sig_eq hp.1 H.mem ⟨fol hf, by rw [← at' hf]; exact hoq⟩ ⟨k1, k2⟩ ⟨rk_pos (hP q hq), rk_le _ _⟩ (hs'.symm.trans hzq')
    have r : q.1.2 = Ξ - (x i).2 - ((rk (palette col) q.2 : ℝ) + 1 / 2) := r
    rw [hj] at r
    simp only at r
    unfold row at h2
    exact hz (le_antisymm h3 (by linarith))
  have mem : ∀ {j}, Foll n (x j).1 → j ≠ i → (((x j).1, (x j).2 - (x i).2), col j) ∈ S := fun hj ji => SevenRowsNear.shown n5 hc hV (fol hj) ji
  have top : (x l').2 = Ξ := by
    obtain ⟨c, hcS, -⟩ := hV.all l'
    rcases hI.2.2 b' hl'.1 _ hcS hl'.2 with h | ⟨q, hq, hf, hoq, ⟨s, -, -, e1, e2⟩, -⟩
    · have := congrArg Prod.snd h
      simp only at this
      linarith
    · obtain ⟨j, hj, -⟩ := hV.back q hq
      rw [hj] at hf hoq
      have ne' : (sigOf n (palette col) b' (Ξ - (x i).2) q).1 ≠ b' := by
        unfold sigOf
        rw [hj]
        exact SevenMixed.sig_off hl'.1 (tm.onCol hf) hoq hf (rk_pos (hP q hq)) (rk_le _ _)
      simp only [home', sub_self] at e1 e2
      have hs0 := (mul_eq_zero.1 e1.symm).resolve_right (sub_ne_zero.2 ne')
      rw [hs0, zero_mul] at e2
      linarith
  rw [top]
  refine ⟨fun g hg gi => ?_, fun f hf hfo hlt => ?_⟩
  · by_cases og : Own β (x g).1
    · exact rest g hg og gi
    rcases hI.2.1 _ (mem hg gi) hg with h | ⟨b₁, hb₁, o₁, -, q, hq, hw, hsig⟩
    · exact SevenRowsNear.good_iff.1 h
    exfalso
    have o₁ : Own b₁ (x g).1 := o₁
    obtain rfl : b₁ = b' := by
      have h1 := (base_even ho).1 hb₁
      have h2 := (base_even ho).1 hl.1
      have h3 := (base_even ho).1 hl'.1
      have h4 : b₁ ≠ β := fun h => og (h ▸ o₁)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> first | exact h1.trans h3.symm | exact absurd (h1.trans h2.symm) h4 | exact absurd (h2.trans h3.symm) ne
    obtain ⟨j, hj, -⟩ := hV.back q hq
    rw [hj] at hw hsig
    obtain rfl := Settle.lead_one n5 hc ⟨hb₁, hw⟩ hl'
    have := congrArg Prod.fst hsig
    simp only [home'] at this
    exact SevenMixed.sig_off hb₁ (tm.onCol hg) o₁ hg (rk_pos (mem_palette col g)) (rk_le _ _) this.symm
  · have fi : f ≠ i := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    exact SevenRowsNear.call_nearer n5 ho hc hV hS (.inl hI) hp (fol hi) oi' k1 k2 hs' (fol hf) fi (by rw [← at' hf]; exact hfo) (by rw [← at' hf, ← at' hi]; exact hlt)

end static

/-! ## 2. One reading: no two followers of opposite halves call across with the same colour -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i j k f g g' m : Fin w.1.n}
  {s t u v x σ T N J τ : ℕ} {H B X X' W : ℝ} {a a' : Fin w.1.m}

/-- The colour under which `j` is read by `i`, which takes `a` for its own. -/
def oldNear_hue (col : Fin w.1.n → Fin w.1.m) (i : Fin w.1.n) (a : Fin w.1.m) (j : Fin w.1.n) : Fin w.1.m := if j = i then a else col j

theorem oldNear_hue_self : oldNear_hue w.1.col i a i = a := by unfold oldNear_hue; simp

theorem oldNear_hue_ne (h : j ≠ i) : oldNear_hue w.1.col i a j = w.1.col j := by unfold oldNear_hue; simp [h]

/-- **A follower `g` of the half of `b'` is not above its row** in the reading of `i` **if a follower `f` of the half of `b` is read with the same colour**: above it would call across, where `f` is closer. -/
theorem oldNear_cross (D : Duo r α c e b b' l l') (V : Views w.1.col (plc r α c v) i a X) (hg : Fo r α c g) (og : Own b' (plc r α c 0 g).1) (hf : Fo r α c f) (of : Own b (plc r α c 0 f).1)
    (same : oldNear_hue w.1.col i a g = oldNear_hue w.1.col i a f) : (plc r α c v g).2 - row X (rk (palette w.1.col) (oldNear_hue w.1.col i a g)) ≤ 0 := by
  by_contra pos
  have pos := not_le.1 pos
  have on : ∀ {j}, Fo r α c j → OnCol w.1.n (plc r α c 0 j).1 := fun {j} hj => ⟨e j, (e j).isLt, Settle.inner_at D.n5 (D.cells 0) hj⟩
  have gf : g ≠ f := fun h => D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 (on hf) of (h ▸ og))
  -- the base that `g` calls, and `f` is not closer to it
  obtain ⟨β, p, hp, hn, hcl⟩ : ∃ β p, Leads (plc r α c v) β p ∧ ¬ Own β (plc r α c v g).1 ∧ |(plc r α c v g).1 - β| ≤ |(plc r α c v f).1 - β| := by
    by_cases gi : g = i
    · subst gi
      rw [oldNear_hue_self] at same pos
      rw [oldNear_hue_ne gf.symm] at same
      obtain ⟨β, p, hp, -, ht, hcl⟩ := V.own.2 pos.ne'
      exact ⟨β, p, hp, (ht.resolve_left fun h => absurd h.1 (not_lt.2 pos.le)).2, hcl f gf.symm (D.inner v hf).foll same.symm⟩
    · rw [oldNear_hue_ne gi] at same pos
      obtain ⟨β, p, hp, -, ht, hcl, hcl'⟩ := (V.others g gi (D.inner v hg).foll).2 pos.ne'
      refine ⟨β, p, hp, (ht.resolve_left fun h => absurd h.1 (not_lt.2 pos.le)).2, ?_⟩
      by_cases fi : f = i
      · subst fi
        rw [oldNear_hue_self] at same
        exact hcl' same.symm
      · rw [oldNear_hue_ne fi] at same
        exact hcl f fi (D.inner v hf).foll same.symm
  rw [D.column v hg] at hn hcl
  rw [D.column v hf] at hcl
  rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · have ne := apart D hg hf gf (.inl rfl)
    obtain ⟨g1, g2⟩ := SevenLastHomeOutCalled.between D hg
    obtain ⟨f1, f2⟩ := SevenLastHomeOutCalled.between D hf
    refine ne (le_antisymm hcl ?_)
    unfold Own at og of
    rcases SevenLastHomeOutCalled.ends_of D with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at og
      rw [h1] at of ⊢
      have q1 : (plc r α c 0 g).1 ≤ 0 := by nlinarith
      have q2 : 0 ≤ (plc r α c 0 f).1 := by nlinarith
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [h2] at og
      rw [h1] at of ⊢
      have q1 : 0 ≤ (plc r α c 0 g).1 := by nlinarith
      have q2 : (plc r α c 0 f).1 ≤ 0 := by nlinarith
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · exact hn og

/-- The difference that counts: `g` in the half of `b'`, `f` in the half of `b`, in one reading. -/
theorem oldNear_less (D : Duo r α c e b b' l l') (V : Views w.1.col (plc r α c v) i a X) (hg : Fo r α c g) (og : Own b' (plc r α c 0 g).1) (hf : Fo r α c f) (of : Own b (plc r α c 0 f).1)
    (R : Room (w.1.col l') (w.1.col l) (oldNear_hue w.1.col i a g) ((plc r α c v g).2 - row X (rk (palette w.1.col) (oldNear_hue w.1.col i a g))))
    (R' : Room (w.1.col l) (w.1.col l') (oldNear_hue w.1.col i a f) ((plc r α c v f).2 - row X (rk (palette w.1.col) (oldNear_hue w.1.col i a f)))) :
    ((plc r α c v g).2 - row X (rk (palette w.1.col) (oldNear_hue w.1.col i a g))) - ((plc r α c v f).2 - row X (rk (palette w.1.col) (oldNear_hue w.1.col i a f))) ≤ 1 / 4 := by
  obtain ⟨⟨h1, h2⟩, -, h4⟩ := R
  obtain ⟨⟨k1, k2⟩, k3, -⟩ := R'
  by_contra h
  have h := not_le.1 h
  have := oldNear_cross D V hg og hf of ((h4 (by linarith)).trans (k3 (by linarith)).symm)
  linarith

/-! ## 3. A follower between the calls -/

/-- **The target of a follower is not above it, or both are beside the row of a last signal** that it obeyed since `t`. -/
theorem oldNear_sunk (O : Opn r α c e b b' l l' T) (C : CaseC r α c b' l' H t σ) (hT : σ ≤ T) (hf : Fo r α c f) (of : Own b (plc r α c 0 f).1) (sink : (tgt r α c t f).2 ≤ (plc r α c t f).2) :
    ∀ τ, t ≤ τ → τ ≤ σ → (tgt r α c τ f).2 ≤ (plc r α c τ f).2 ∨ ∃ k a X, t ≤ k ∧ k < τ ∧ Took r α c f k a X ∧
      Room (w.1.col l) (w.1.col l') a ((plc r α c τ f).2 - row X (rk (palette w.1.col) a)) ∧ Room (w.1.col l) (w.1.col l') a ((tgt r α c τ f).2 - row X (rk (palette w.1.col) a)) := by
  have D := O.duo
  have S : Sided r α c b b' l l' f (w.1.col l) (w.1.col l') := .inr ⟨of, rfl, rfl⟩
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => .inl sink
  | succ τ hτ ih =>
    intro hx
    rcases D.one τ f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have p : (plc r α c (τ + 1) f).2 = (plc r α c τ f).2 + β * ((tgt r α c τ f).2 - (plc r α c τ f).2) := by rw [e1]; rfl
      rcases ih (by omega) with h | ⟨k, a, X, k1, k2, k3, k4, k5⟩
      · exact .inl (by rw [e2, p]; exact SevenLastSixBelow.way_ge h le_rfl b0 b1)
      · refine .inr ⟨k, a, X, k1, by omega, k3, ?_, by rw [e2]; exact k5⟩
        have := k4.way k5 b0 b1
        convert this using 1
        rw [p]; ring
    · rcases drop_or_took O (by omega) (C.place D hτ (by omega)) hf hl with h | ⟨a, X, M⟩
      · exact .inl (by rw [e1]; exact h)
      · exact .inr ⟨τ, a, X, hτ, by omega, M, by rw [e1]; exact room_own D M.views hf S, M.goal D hf S⟩

/-! ## 4. The bound that keeps the two halves apart -/

/-- How far the follower of the half of `l` may be above `W - rk`. -/
def oldNear_cap (g l l' : Fin w.1.m) : ℝ := if g = l then (if l = l' then -(1 / 4) else 1 / 2) else 1 / 4

/-- The three cases of the bound, for an offset `d` of `g`. -/
theorem oldNear_cap_le {g l l' : Fin w.1.m} {d : ℝ} (h : Room l' l g d) : oldNear_cap g l l' - d ≤ 1 / 2 ∧ -(1 / 2) ≤ oldNear_cap g l l' - d ∧ (l ≠ l' ∨ g ≠ l → 1 / 4 ≤ oldNear_cap g l l' - d) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  unfold oldNear_cap
  split_ifs with e1 e2
  · exact ⟨by linarith, by linarith, fun h => (h.elim (fun h => h e2) fun h => h e1).elim⟩
  · have : 0 ≤ d := not_lt.1 fun h => e2 (e1.symm.trans (h3 h))
    exact ⟨by linarith, by linarith, fun _ => by linarith⟩
  · have : d ≤ 0 := not_lt.1 fun h => e1 (h4 h)
    exact ⟨by linarith, by linarith, fun _ => by linarith⟩

/-- **The core.**  In case (c), from `x` on: `g` in the half of `l'` is beside the height `W` with its target, and `f` in the half of `l` is `rk f` under `W`, up to `oldNear_cap`, with its target.  This stays so until the homecoming, where both are at one height. -/
theorem oldNear_core (O : Opn r α c e b b' l l' T) (C : CaseC r α c b' l' H t σ) (hT : σ ≤ T) (tx : t ≤ x) (xσ : x ≤ σ) (hg : Fo r α c g) (og : Own b' (plc r α c 0 g).1)
    (hf : Fo r α c f) (of : Own b (plc r α c 0 f).1) (g1 : Room (w.1.col l') (w.1.col l) (w.1.col g) ((plc r α c x g).2 - W)) (g2 : Room (w.1.col l') (w.1.col l) (w.1.col g) ((tgt r α c x g).2 - W))
    (f1 : (plc r α c x f).2 ≤ W - rk (palette w.1.col) (w.1.col f) + oldNear_cap (w.1.col g) (w.1.col l) (w.1.col l'))
    (f2 : (tgt r α c x f).2 ≤ W - rk (palette w.1.col) (w.1.col f) + oldNear_cap (w.1.col g) (w.1.col l) (w.1.col l')) : False := by
  have D := O.duo
  have on : OnCol w.1.n (plc r α c 0 f).1 := ⟨e f, (e f).isLt, Settle.inner_at D.n5 (D.cells 0) hf⟩
  have gf : g ≠ f := fun h => D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 on of (h ▸ og))
  have S : Sided r α c b b' l l' g (w.1.col l') (w.1.col l) := .inl ⟨og, rfl, rfl⟩
  have S' : Sided r α c b b' l l' f (w.1.col l) (w.1.col l') := .inr ⟨of, rfl, rfl⟩
  have one : ∀ {a : Fin w.1.m}, a ∈ palette w.1.col → (1 : ℝ) ≤ rk (palette w.1.col) a := fun h => by exact_mod_cast rk_pos h
  have r1 := one (mem_palette w.1.col f)
  have inv : ∀ τ, x ≤ τ → τ ≤ σ → (Room (w.1.col l') (w.1.col l) (w.1.col g) ((plc r α c τ g).2 - W) ∧ Room (w.1.col l') (w.1.col l) (w.1.col g) ((tgt r α c τ g).2 - W)) ∧
      (plc r α c τ f).2 ≤ W - rk (palette w.1.col) (w.1.col f) + oldNear_cap (w.1.col g) (w.1.col l) (w.1.col l') ∧
        (tgt r α c τ f).2 ≤ W - rk (palette w.1.col) (w.1.col f) + oldNear_cap (w.1.col g) (w.1.col l) (w.1.col l') := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨g1, g2⟩, f1, f2⟩
    | succ τ hτ ih =>
      intro hx
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih (by omega)
      obtain ⟨c1, -, -⟩ := oldNear_cap_le i1
      constructor
      · rcases D.one τ g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · refine ⟨?_, by rw [e2]; exact i2⟩
          have p : (plc r α c (τ + 1) g).2 = (plc r α c τ g).2 + β * ((tgt r α c τ g).2 - (plc r α c τ g).2) := by rw [e1]; rfl
          have := i1.way i2 b0 b1
          convert this using 1
          rw [p]; ring
        · refine ⟨by rw [e1]; exact i1, ?_⟩
          rcases kept_or_took O (by omega) (C.place D (tx.trans hτ) (by omega)) hg (.inl og) hl with h | ⟨a, X, M⟩
          · rw [h]; exact i1
          exfalso
          have h1 := room_own D M.views hg S
          have h2 := room_other D M.views hf gf.symm S'
          have h3 := oldNear_less D M.views hg og hf of (by rw [oldNear_hue_self]; exact h1) (by rw [oldNear_hue_ne gf.symm]; exact h2)
          rw [oldNear_hue_self, oldNear_hue_ne gf.symm] at h3
          have h4 := one M.views.mem
          unfold row at h3
          linarith
      · rcases D.one τ f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · have p : (plc r α c (τ + 1) f).2 = (plc r α c τ f).2 + β * ((tgt r α c τ f).2 - (plc r α c τ f).2) := by rw [e1]; rfl
          exact ⟨by rw [p]; exact SevenLastTwoOld.way_le i3 i4 b0 b1, by rw [e2]; exact i4⟩
        · refine ⟨by rw [e1]; exact i3, ?_⟩
          rcases drop_or_took O (by omega) (C.place D (tx.trans hτ) (by omega)) hf hl with h | ⟨a, X, M⟩
          · exact h.trans i3
          have h1 := room_other D M.views hg gf S
          have h2 := room_own D M.views hf S'
          have h3 := oldNear_less D M.views hg og hf of (by rw [oldNear_hue_ne gf]; exact h1) (by rw [oldNear_hue_self]; exact h2)
          rw [oldNear_hue_self, oldNear_hue_ne gf] at h3
          have h4 := M.goal D hf S'
          -- whole numbers
          have h5 : (rk (palette w.1.col) (w.1.col g) : ℝ) + rk (palette w.1.col) (w.1.col f) ≤ rk (palette w.1.col) a := by
            have : (rk (palette w.1.col) (w.1.col g) : ℝ) + rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) a + 1 := by
              unfold row at h3
              linarith
            have : rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) a + 1 := by exact_mod_cast this
            exact_mod_cast Nat.lt_succ_iff.1 this
          have ag : a ≠ w.1.col g := fun h => by rw [h] at h5; linarith
          have h6 := took_hue M D
          obtain ⟨⟨m1, m2⟩, m3, m4⟩ := i1
          obtain ⟨⟨n1, n2⟩, n3, n4⟩ := h1
          obtain ⟨⟨o1, o2⟩, o3, o4⟩ := h4
          have key : ((plc r α c τ g).2 - W) - ((plc r α c τ g).2 - row X (rk (palette w.1.col) (w.1.col g))) + ((tgt r α c (τ + 1) f).2 - row X (rk (palette w.1.col) a)) ≤
              oldNear_cap (w.1.col g) (w.1.col l) (w.1.col l') := by
            unfold oldNear_cap
            split_ifs with q1 q2
            · exact absurd (h6.elim id fun h => h.trans q2.symm) fun h => ag (h.trans q1.symm)
            · have : 0 ≤ (plc r α c τ g).2 - row X (rk (palette w.1.col) (w.1.col g)) := not_lt.1 fun h => q2 (q1.symm.trans (n3 h))
              linarith
            · have h7 : (plc r α c τ g).2 - W ≤ 0 := not_lt.1 fun h => q1 (m4 h)
              by_cases h8 : (plc r α c τ g).2 - row X (rk (palette w.1.col) (w.1.col g)) < 0
              · have h9 : (tgt r α c (τ + 1) f).2 - row X (rk (palette w.1.col) a) ≤ 0 := not_lt.1 fun h => ag ((o4 h).trans (n3 h8).symm)
                linarith
              · linarith
          unfold row at key
          linarith
  obtain ⟨⟨i1, -⟩, i3, -⟩ := inv σ xσ le_rfl
  obtain ⟨c1, -, -⟩ := oldNear_cap_le i1
  have h1 := C.back.1 g (D.inner σ hg)
  have h2 := C.back.1 f (D.inner σ hf)
  linarith

/-! ## 5. The first signal of the service, and four followers -/

/-- A follower that does not get a new height by a look at `t` is beside its row under the height `X` that is read at `t`. -/
theorem oldNear_beside (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (hg : Fo r α c g)
    (still : r.Looks t g → (tgt r α c (t + 1) g).2 = (plc r α c t g).2) : |gap w.1.col (plc r α c t) X g| ≤ 1 / 4 := by
  rcases SevenLastHomeStrip.near_of_reads D home home' R with h | ⟨i, a, ⟨-, hl, hc⟩, -, -, -, h⟩
  · exact h g (D.inner t hg)
  · refine h g (fun gi => ?_) (D.inner t hg)
    subst gi
    exact hc (Prod.ext (tgt_col D hg _ _) (still hl))

/-- What is known at the first signal of the service to `m`, at `x`. -/
structure OldNearCall (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l' m : Fin w.1.n) (t x : ℕ) : Prop where
  look : r.Looks x m
  others : ∀ g, Fo r α c g → g ≠ m → (plc r α c x g).2 = (plc r α c t l').2 ∨ (plc r α c x g).2 = rowOf w.1.col (plc r α c t l').2 g
  nearer : ∀ f, Fo r α c f → Own b (plc r α c 0 f).1 → |(plc r α c 0 f).1 - b| < |(plc r α c 0 m).1 - b| → (plc r α c x f).2 = rowOf w.1.col (plc r α c t l').2 f

/-- **A follower `m` of the half of `l` that gets a new height, not by a last signal, obeys the service**, and this one is under the height that `l'` has had since `t`. -/
theorem oldNear_call (O : Opn r α c e b b' l l' T) (C : CaseC r α c b' l' H t σ) (hT : σ ≤ T) (n6 : 6 ≤ w.1.n) (tx : t ≤ x) (xσ : x < σ) (hm : Fo r α c m) (om : Own b (plc r α c 0 m).1)
    (hl : r.Looks x m) (new : (tgt r α c (x + 1) m).2 ≠ (plc r α c x m).2) (no : ¬ ∃ a X, Took r α c m x a X) : OldNearCall r α c b l' m t x := by
  have D := O.duo
  obtain ⟨-, -, hT'⟩ := D.look hl
  have hi' := D.inner x hm
  have h0 := C.place D tx xσ.le
  rcases lt_or_ge 0 (offs b (plc r α c x l).1) with z | z
  · exact absurd (by rw [SevenLastInsideOld.out_still O (by omega) hi' hT' (D.lead x) z]) new
  rcases lt_or_ge 0 (offs b' (plc r α c x l').1) with z' | z'
  · exact absurd (by rw [SevenLastInsideOld.out_still O (by omega) hi' hT' (D.lead' x) z']) new
  have tm := SevenLastMono.team_in D z z'
  have hb' : (plc r α c x l').1 = b' := SevenReturns.offs_inj D.b0' ((le_antisymm z' h0).trans (offs_base D.b0').symm)
  have same : plc r α c x l' = plc r α c t l' := (still_or_out D C.home C.out C.calm x tx xσ.le).resolve_right (not_lt.2 z')
  have hH : ¬ ∃ H, HomeX (plc r α c x) H := by
    rintro ⟨H, hH⟩
    obtain ⟨β, p, hp, hne⟩ := hH.2.2
    have h1 := (hH.2.1 β p hp).1.1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (SevenReturns.offs_inj D.b0 ((le_antisymm z h1).trans (offs_base D.b0).symm))
    · exact hne hb'
  obtain ⟨h1, h2⟩ := oldNear_state tm (D.cells x) D.even n6 (D.lead x) (D.lead' x) D.ne hb' (O.no_wait (by omega)) hH hi'.foll (by rw [D.column x hm]; exact om) hT' new
    fun home => no (took_of D hm home hl new)
  rw [same] at h1 h2
  exact ⟨hl, fun g hg gm => h1 g (D.inner x hg).foll gm, fun f hf of hlt => h2 f (D.inner x hf).foll (by rw [D.column x hf]; exact of) (by rw [D.column x hf, D.column x hm]; exact hlt)⟩

/-- From the first signal of the service on: `g` beside `W`, with its target; `f` on its row under the height of `l'`; and no last signal has pushed `f` up if all colours in question are the same. -/
theorem oldNear_end (O : Opn r α c e b b' l l' T) (C : CaseC r α c b' l' H t σ) (hT : σ ≤ T) (tx : t ≤ x) (xσ : x < σ) (hg : Fo r α c g) (og : Own b' (plc r α c 0 g).1)
    (hf : Fo r α c f) (of : Own b (plc r α c 0 f).1) (sink : (tgt r α c t f).2 ≤ (plc r α c t f).2) (at_g : (plc r α c x g).2 = (plc r α c t l').2)
    (at_f : (plc r α c x f).2 = rowOf w.1.col (plc r α c t l').2 f)
    (g1 : Room (w.1.col l') (w.1.col l) (w.1.col g) ((plc r α c x g).2 - W)) (g2 : Room (w.1.col l') (w.1.col l) (w.1.col g) ((tgt r α c x g).2 - W))
    (no : ∀ k X, t ≤ k → k < x → Took r α c f k (w.1.col g) X → |(plc r α c x f).2 - row X (rk (palette w.1.col) (w.1.col g))| ≤ 1 / 4 → w.1.col g = w.1.col l → w.1.col l = w.1.col l' → False) : False := by
  have D := O.duo
  obtain ⟨-, c2, c3⟩ := oldNear_cap_le g1
  unfold rowOf row at at_f
  refine oldNear_core O C hT tx xσ.le hg og hf of g1 g2 (by linarith) ?_
  rcases oldNear_sunk O C hT hf of sink x tx xσ.le with h | ⟨k, a, X, k1, k2, k3, k4, k5⟩
  · linarith
  by_cases ll : w.1.col l = w.1.col l'
  · by_cases gl : w.1.col g = w.1.col l
    · have ag : a = w.1.col g := (took_hue k3 D).elim (fun h => h.trans gl.symm) fun h => h.trans (ll.symm.trans gl.symm)
      subst ag
      exact (no k X k1 k2 k3 (abs_le.2 k4.1) gl ll).elim
    · have := c3 (.inr gl)
      obtain ⟨⟨m1, m2⟩, -⟩ := k4
      obtain ⟨⟨n1, n2⟩, -⟩ := k5
      have g0 : (plc r α c x g).2 - W ≤ 0 := not_lt.1 fun h => gl (g1.2.2 h)
      have : oldNear_cap (w.1.col g) (w.1.col l) (w.1.col l') = 1 / 4 := by unfold oldNear_cap; rw [ite_eq_right gl]
      linarith
  · have := c3 (.inl ll)
    have h := (abs_le.1 (k4.near k5 ll)).1
    linarith

/-- **`g` was called before, `g'` after it, both before the service calls `m`.** -/
theorem oldNear_both (O : Opn r α c e b b' l l' T) (C : CaseC r α c b' l' H t σ) (hT : σ ≤ T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (low : (plc r α c t l').2 ≤ X - 3 / 4)
    (xσ : x < σ) (Q : OldNearCall r α c b l' m t x) (hg : Fo r α c g) (og : Own b' (plc r α c 0 g).1) (hm : Fo r α c m) (om : Own b (plc r α c 0 m).1)
    (hf : Fo r α c f) (of : Own b (plc r α c 0 f).1) (near : |(plc r α c 0 f).1 - b| < |(plc r α c 0 m).1 - b|) (sink : (tgt r α c t f).2 ≤ (plc r α c t f).2)
    (gg : g ≠ g') (mg' : m ≠ g') (keep : ∀ y, t ≤ y → y ≤ x → (plc r α c y m).2 = (plc r α c t m).2) (still : ∀ y, t ≤ y → y < x → r.Looks y m → (tgt r α c (y + 1) m).2 = (plc r α c y m).2)
    {u u' : ℕ} {a a' : Fin w.1.m} {Y Y' : ℝ} (tu : t ≤ u) (uu : u < u') (G : Since r α c g u x a Y) (aim : ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c x g).2 = (plc r α c u g).2 + β * ((tgt r α c (u + 1) g).2 - (plc r α c u g).2))
    (G' : Since r α c g' u' x a' Y') : False := by
  have D := O.duo
  have on : OnCol w.1.n (plc r α c 0 m).1 := ⟨e m, (e m).isLt, Settle.inner_at D.n5 (D.cells 0) hm⟩
  have gm : g ≠ m := fun h => D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 on om (h ▸ og))
  have S : Sided r α c b b' l l' g (w.1.col l') (w.1.col l) := .inl ⟨og, rfl, rfl⟩
  have S' : Sided r α c b b' l l' m (w.1.col l) (w.1.col l') := .inr ⟨om, rfl, rfl⟩
  have ux := G.lt
  have ux' := G'.lt
  have h1 := room_other D G.took.views hm gm.symm S'
  have h2 := room_other D G'.took.views hm mg' S'
  rw [keep u tu ux.le] at h1
  rw [keep u' (by omega) ux'.le] at h2
  obtain rfl := same_hue G.took.views.mem (mem_palette w.1.col g) (S'.pair S) h1 h2 (G.room D hg S uu.le ux'.le) (room_other D G'.took.views hg gg S)
  have h3 := G.room D hg S ux.le le_rfl
  have h4 : Room (w.1.col l') (w.1.col l) (w.1.col g) ((tgt r α c x g).2 - row Y (rk (palette w.1.col) (w.1.col g))) := by
    obtain ⟨β, b0, b1, h⟩ := aim
    have := (room_own D G.took.views hg S).way (G.took.goal D hg S) b0 b1
    convert this using 1
    rw [h]; ring
  have h5 := abs_le.1 (oldNear_beside D home C.home R hm fun h => still t le_rfl (by omega) h)
  unfold gap rowOf at h5
  have at_g : (plc r α c x g).2 = (plc r α c t l').2 := by
    refine (Q.others g hg gm).resolve_right fun h => ?_
    unfold rowOf at h
    have p1 := h3.1.1
    have p2 := h1.1.2
    have p3 : (plc r α c t l').2 = (plc r α c x g).2 + (rk (palette w.1.col) (w.1.col g) + 1 / 2) := by rw [h]; unfold row; ring
    have neg : (plc r α c x g).2 - row Y (rk (palette w.1.col) (w.1.col g)) < 0 := by unfold row at *; linarith
    have pos : 0 < (plc r α c t m).2 - row Y (rk (palette w.1.col) (w.1.col m)) := by unfold row at *; linarith
    have := oldNear_cross D.symm G.took.views hm om hg og (by rw [oldNear_hue_self, oldNear_hue_ne gm.symm]; exact (h1.2.2 pos).trans (h3.2.1 neg).symm)
    rw [oldNear_hue_ne gm.symm, keep u tu ux.le] at this
    linarith
  have at_f := Q.nearer f hf of near
  have mf : m ≠ f := fun h => by rw [h] at near; exact lt_irrefl _ near
  refine oldNear_end O C hT (tu.trans ux.le) xσ hg og hf of sink at_g at_f h3 h4 fun k Z k1 k2 k3 k4 _ _ => ?_
  have h6 := (room_other D k3.views hm mf S').1
  rw [keep k k1 k2.le] at h6
  obtain ⟨k4, k5⟩ := abs_le.1 k4
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  have p1 := h3.1
  have p2 := h1.1
  unfold rowOf at at_f
  unfold row at *
  linarith [h6.1, h6.2, p1.1, p1.2, p2.1, p2.2]

/-- **Four followers.**  In case (c), with both leaders home at `t`, `l'` at `X - 3/4` or lower for the height `X` that is read at `t`, and no target above its follower at `t`:
if two followers `g`, `g'` of the half of `l'` rest at `t`, then **no follower `m` of the half of `l` rests at `t`, except the one that is nearest to `b`**.  Any even `n ≥ 6`, any colours, any schedule; `l` may be strictly inside with any height. -/
theorem oldNear_four (O : Opn r α c e b b' l l' T) (C : CaseC r α c b' l' H t σ) (hT : σ ≤ T) (n6 : 6 ≤ w.1.n) (home : (plc r α c t l).1 = b) (R : Reads r α c t X)
    (low : (plc r α c t l').2 ≤ X - 3 / 4) (hg : Fo r α c g) (og : Own b' (plc r α c 0 g).1) (hg' : Fo r α c g') (og' : Own b' (plc r α c 0 g').1) (gg : g ≠ g')
    (rest : (tgt r α c t g).2 = (plc r α c t g).2) (rest' : (tgt r α c t g').2 = (plc r α c t g').2) (hm : Fo r α c m) (om : Own b (plc r α c 0 m).1) (restm : (tgt r α c t m).2 = (plc r α c t m).2)
    (hf : Fo r α c f) (of : Own b (plc r α c 0 f).1) (near : |(plc r α c 0 f).1 - b| < |(plc r α c 0 m).1 - b|) (sink : (tgt r α c t f).2 ≤ (plc r α c t f).2) : False := by
  have D := O.duo
  have on : OnCol w.1.n (plc r α c 0 m).1 := ⟨e m, (e m).isLt, Settle.inner_at D.n5 (D.cells 0) hm⟩
  have gm : ∀ {g}, Own b' (plc r α c 0 g).1 → g ≠ m := fun og h => D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 on om (h ▸ og))
  have only : ∀ {g}, Fo r α c g → Own b' (plc r α c 0 g).1 → Only r α c g t σ := fun hg og v h1 h2 hl => kept_or_took O (by omega) (C.place D h1 h2.le) hg (.inl og) hl
  -- three followers that rest cannot all be called by last signals
  have three : ∀ {x}, x ≤ σ → Only r α c m t x → (∀ j ∈ ({g, g', m} : Set (Fin w.1.n)), ∃ v, t ≤ v ∧ v < x ∧ r.Looks v j ∧ (tgt r α c (v + 1) j).2 ≠ (plc r α c v j).2) → False := fun {x} hx om' called => by
    refine not_three D ![g, g', m] ?_ ?_ ?_ ?_ ?_ (t := t) (σ := x)
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h gg | exact absurd h gg.symm | exact absurd h (gm og) | exact absurd h (gm og).symm | exact absurd h (gm og') | exact absurd h (gm og').symm
    · intro j; fin_cases j; exacts [hg, hg', hm]
    · intro j; fin_cases j; exacts [rest, rest', restm]
    · intro j
      fin_cases j
      exacts [fun v h1 h2 => only hg og v h1 (by omega), fun v h1 h2 => only hg' og' v h1 (by omega), om']
    · intro j; fin_cases j; exacts [called _ (by simp), called _ (by simp), called _ (by simp)]
  -- the first signal of the service to `m`
  have ex : ∃ v, t ≤ v ∧ v < σ ∧ r.Looks v m ∧ (tgt r α c (v + 1) m).2 ≠ (plc r α c v m).2 ∧ ¬ ∃ a X, Took r α c m v a X := by
    by_contra h
    have om' : Only r α c m t σ := fun v h1 h2 hl => by
      by_contra h3
      exact h ⟨v, h1, h2, hl, fun h4 => h3 (.inl h4), fun h4 => h3 (.inr h4)⟩
    refine three le_rfl om' fun j hj => ?_
    rcases hj with rfl | rfl | rfl
    exacts [C.called D hg rest (only hg og), C.called D hg' rest' (only hg' og'), C.called D hm restm om']
  obtain ⟨x, ⟨tx, xσ, hl, new, no⟩, min⟩ : ∃ x, (t ≤ x ∧ x < σ ∧ r.Looks x m ∧ (tgt r α c (x + 1) m).2 ≠ (plc r α c x m).2 ∧ ¬ ∃ a X, Took r α c m x a X) ∧
      ∀ v < x, ¬ (t ≤ v ∧ v < σ ∧ r.Looks v m ∧ (tgt r α c (v + 1) m).2 ≠ (plc r α c v m).2 ∧ ¬ ∃ a X, Took r α c m v a X) := ⟨Nat.find ex, Nat.find_spec ex, fun v hv => Nat.find_min ex hv⟩
  have om' : Only r α c m t x := fun v h1 h2 hl => by
    by_contra h3
    exact min v h2 ⟨h1, by omega, hl, fun h4 => h3 (.inl h4), fun h4 => h3 (.inr h4)⟩
  have Q := oldNear_call O C hT n6 tx xσ hm om hl new no
  have at_f := Q.nearer f hf of near
  -- a follower of the half of `l'` that was not called before `x`
  have alone : ∀ {g}, Fo r α c g → Own b' (plc r α c 0 g).1 → (∀ y, t ≤ y → y ≤ x → (plc r α c y g).2 = (plc r α c t g).2) → (tgt r α c x g).2 = (plc r α c t g).2 →
      (∀ y, t ≤ y → y < x → r.Looks y g → (tgt r α c (y + 1) g).2 = (plc r α c y g).2) → False := fun {g} hg og h1 h2 h3 => by
    have b1 := abs_le.1 (oldNear_beside D home C.home R hg fun h => by
      rcases Nat.lt_or_ge t x with tx' | tx'
      · exact h3 t le_rfl tx' h
      · obtain rfl : t = x := le_antisymm tx tx'
        exact absurd (SevenNoSink.looks_same h hl) (gm og))
    have at_g : (plc r α c x g).2 = (plc r α c t l').2 := by
      refine (Q.others g hg (gm og)).resolve_right fun h => ?_
      rw [h1 x tx le_rfl] at h
      unfold gap rowOf row at b1
      unfold rowOf row at h
      linarith [b1.1]
    have zero : Room (w.1.col l') (w.1.col l) (w.1.col g) 0 := ⟨by norm_num, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    have fg : f ≠ g := fun h => by
      have on : OnCol w.1.n (plc r α c 0 f).1 := ⟨e f, (e f).isLt, Settle.inner_at D.n5 (D.cells 0) hf⟩
      exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 on of (h ▸ og))
    refine oldNear_end (W := (plc r α c t l').2) O C hT tx xσ hg og hf of sink at_g at_f (by rw [at_g, sub_self]; exact zero) (by rw [h2, ← h1 x tx le_rfl, at_g, sub_self]; exact zero)
      fun k Z k1 k2 k3 k4 _ _ => ?_
    have h6 := (room_other D k3.views hg fg.symm (.inl ⟨og, rfl, rfl⟩)).1
    rw [h1 k k1 k2.le, ← h1 x tx le_rfl, at_g] at h6
    obtain ⟨k4, k5⟩ := abs_le.1 k4
    have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
    unfold rowOf at at_f
    unfold row at *
    linarith [h6.1, h6.2]
  have sub : ∀ {g}, Only r α c g t σ → Only r α c g t x := fun h v h1 h2 => h v h1 (by omega)
  rcases rest_or_since D rest (sub (only hg og)) x tx le_rfl with ⟨h1, h2, h3⟩ | ⟨u, a, Y, tu, G, aim⟩
  · exact alone hg og h1 h2 h3
  rcases rest_or_since D rest' (sub (only hg' og')) x tx le_rfl with ⟨h1, h2, h3⟩ | ⟨u', a', Y', tu', G', aim'⟩
  · exact alone hg' og' h1 h2 h3
  rcases rest_or_since D restm om' x tx le_rfl with ⟨h1, -, h3⟩ | ⟨u'', a'', Y'', tu'', G'', -⟩
  swap
  · refine three xσ.le om' fun j hj => ?_
    rcases hj with rfl | rfl | rfl
    exacts [⟨u, tu, G.lt, G.took.look, G.took.new⟩, ⟨u', tu', G'.lt, G'.took.look, G'.took.new⟩, ⟨u'', tu'', G''.lt, G''.took.look, G''.took.new⟩]
  rcases Nat.lt_trichotomy u u' with h | h | h
  · exact oldNear_both O C hT home R low xσ Q hg og hm om hf of near sink gg (gm og').symm h1 h3 tu h G aim G'
  · subst h
    exact gg (SevenNoSink.looks_same G.took.look G'.took.look)
  · exact oldNear_both O C hT home R low xσ Q hg' og' hm om hf of near sink gg.symm (gm og).symm h1 h3 tu' h G' aim' G

/-! ## 6. The residual -/

open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutFoll (FollLeft)
open SevenLastHomeOutNone (noneEpochs)

/-- **What is left of case (c)**, for the first last step `t`, the height `X` that is read there, and the homecoming at `σ`.  `old` is `OutCrowdOld`; the other fields are conditions on the state and the look at `t` alone, about the half of the other leader `l`:
* `far`: every follower of this half that is not the nearest one to `b` has an old target below its place;
* `kept`: the second case of `HalfKept`: the nearest one, `μ`, is at most `1/3` above its row under `l` and under the target of `l`, and `l` and its target are not far inside (`KeptAt`);
* also in `kept`: `l` is at `X - 7/12` or higher, or `μ` misreads at `t` itself. -/
structure OutOldNear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t σ : ℕ) : Prop where
  old : OutCrowdOld r α c b b' l l' t σ
  far : ∀ m ∈ halfOf (plc r α c t) b, ∀ f ∈ halfOf (plc r α c t) b, far (plc r α c t) b f < far (plc r α c t) b m → (tgt r α c t m).2 < (plc r α c t m).2
  kept : ∃ μ a, Nearest (plc r α c t) w.1.col b μ a ∧ KeptAt r α c b l μ a t ∧ (X - 7 / 12 ≤ (plc r α c t l).2 ∨ ∃ a' X', a' ≠ w.1.col μ ∧ Took r α c μ t a' X')

/-- **`OldNear` in case (c)**: every follower of the half of `l` but the nearest one has an old target. -/
theorem oldNear_far (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (low : (plc r α c t l').2 ≤ X - 3 / 4) (M : OldNear r α c b' t)
    (hm : m ∈ halfOf (plc r α c t) b) (hf : f ∈ halfOf (plc r α c t) b) (near : far (plc r α c t) b f < far (plc r α c t) b m) : (tgt r α c t m).2 < (plc r α c t m).2 := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [C.home, offs_base D.b0'])
  have fo : ∀ {β g}, g ∈ halfOf (plc r α c t) β → Fo r α c g ∧ Own β (plc r α c 0 g).1 := fun {β g} hg => by
    have h1 := SevenLooseHalt.inner_of tm (mem_half.1 hg).1
    exact ⟨D.inner 0 h1, by rw [D.column 0 h1]; exact (mem_half.1 hg).2⟩
  have sink := (SevenLastHomeJoin.at_step O (by omega) hB hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))).1
  refine lt_of_le_of_ne (sink m (D.inner t (fo hm).1)) fun restm => ?_
  obtain ⟨-, ν, ⟨hν, -⟩, -, rest⟩ := M
  obtain ⟨g, g', hg, hg', gg⟩ := Finset.one_lt_card_iff.1 (show 1 < ((halfOf (plc r α c t) b').erase ν).card by
    have := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
    rw [Finset.card_erase_of_mem hν]; omega)
  obtain ⟨g1, g2⟩ := Finset.mem_erase.1 hg
  obtain ⟨g3, g4⟩ := Finset.mem_erase.1 hg'
  refine oldNear_four O C hT (by omega) home R low (fo g2).1 (fo g2).2 (fo g4).1 (fo g4).2 gg (by rw [rest g g2 g1]) (by rw [rest g' g4 g3]) (fo hm).1 (fo hm).2 restm (fo hf).1 (fo hf).2 ?_ (sink f (D.inner t (fo hf).1))
  unfold far at near
  rwa [D.column t (fo hf).1, D.column t (fo hm).1] at near

/-- **`OutCrowdOld` in case (c) is `OutOldNear`.** -/
theorem outOldNear_of (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (low : (plc r α c t l').2 ≤ X - 3 / 4) (M : OutCrowdOld r α c b b' l l' t σ) :
    OutOldNear r α c b b' l l' X t σ := by
  have D := O.duo
  have old : ∀ m ∈ halfOf (plc r α c t) b, ∀ f ∈ halfOf (plc r α c t) b, far (plc r α c t) b f < far (plc r α c t) b m → (tgt r α c t m).2 < (plc r α c t m).2 := fun m hm f hf near =>
    oldNear_far C O hT n8 hB hN K st first hE home R low M.near hm hf near
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [C.home, offs_base D.b0'])
  obtain ⟨μ, a, V, h⟩ := SevenLastHomeOutNone.halfKept_at O.symm (by omega) hB.symm hN (SevenLastHomeInside.rooted_symm K) st first hE
  refine ⟨M, old, μ, a, V, ?_⟩
  have h := h.resolve_left fun ⟨_, h⟩ => by
    obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < ((halfOf (plc r α c t) b).erase μ).card by
      have := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
      rw [Finset.card_erase_of_mem V.mem]; omega)
    obtain ⟨g1, g2⟩ := Finset.mem_erase.1 hg
    have := old g g2 μ V.mem (V.min g g2 g1)
    rw [h g g2 g1] at this
    exact lt_irrefl _ this
  refine ⟨h, ?_⟩
  have h1 : (plc r α c t μ).2 + below w.1.col μ ≤ (plc r α c t l).2 + 1 / 3 := h.1
  have hμ := SevenLooseHalt.inner_of tm (mem_half.1 V.mem).1
  have up : (|gap w.1.col (plc r α c t) X μ| ≤ 1 / 4) → X - 7 / 12 ≤ (plc r α c t l).2 := fun h2 => by
    have := (abs_le.1 h2).1
    unfold gap rowOf row at this
    unfold below at h1
    linarith
  rcases SevenLastHomeStrip.near_of_reads D home C.home R with h3 | ⟨i, a', hc, hV, ha, -, h3⟩
  · exact .inl (up (h3 μ hμ))
  by_cases hi : μ = i
  · subst hi
    obtain ⟨a'', X', ha', Q, -⟩ := misread_took D ⟨hc, SevenLastHomeStrip.homes D home C.home, a', X, ha, hV⟩
    exact .inr ⟨a'', X', ha', Q⟩
  · exact .inl (up (h3 μ hi hμ))

/-- **What is left of `OutCrowd`**: as `OutCrowd`, but with `OutOldNear` if no follower has its target on `H` at the homecoming at `σ`. -/
structure OutNear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, (FollLeft r α c b b' l l' H σ T ∧ ((∀ f, Fo r α c f → (tgt r α c σ f).2 ≠ H) → OutOldNear r α c b b' l l' X t σ)) ∨ SevenLastHomeOutCalled.OldLead r α c b b' l l' H σ T) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      SevenLastHomeOutBack.Falsely r α c b b' l l' σ T)

/-- **`OutNear` is contained in `OutCrowd`.** -/
theorem OutNear.outCrowd (h : OutNear r α c b b' l l' X t T) : OutCrowd r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun ⟨F, h5⟩ => ⟨F, fun none => (h5 none).old⟩) id⟩, h4⟩) id⟩

/-- `OutCrowd` in an open run is `OutNear`. -/
theorem outNear_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutCrowd r α c b b' l l' X t T) : OutNear r α c b b' l l' X t T := by
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3⟩, h4, h5.imp (fun ⟨⟨H, h5⟩, calm, h6⟩ => ⟨⟨H, h5.imp (fun ⟨F, M⟩ => ⟨F, fun none => ?_⟩) id⟩, calm, h6⟩) id⟩
  have L : OutLeft r α c b b' l l' X t := h.old.old.old
  exact outOldNear_of ⟨by omega, home', L.out, calm, F.old.1.home, none⟩ O h3 n8 hB hN K st first hE home R L.low (M none)

/-- **`OutLeft` at the first last step: over in time or `OutNear`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outNear (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (noneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutNear r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (over_or_outCrowd D n8 hF hB hN hJ K st first hE home home' R h).imp id
    (outNear_of O n8 hB hN K st first (epochs_fewer hE (by unfold noneEpochs; omega)) home home' R)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutNear`, or `InLess` as it is. -/
def HomeNear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutNear r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeNear` is contained in `HomeCrowd`.** -/
theorem HomeNear.homeCrowd (h : HomeNear r α c b b' l l' t T) : HomeCrowd r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutNear.outCrowd id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeNear` for one of the leaders. -/
theorem over_or_homeNear (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (noneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeNear r α c b b' l l' t T ∨ HomeNear r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have hE' : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold noneEpochs; omega)
  rcases over_or_homeCrowd D n8 hF hB hN hJ K st first St home home' off hE with h | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, h.imp (outNear_of O n8 hB hN K st first hE' home home' R) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (outNear_of O.symm n8 hB.symm hN (SevenLastHomeInside.rooted_symm K) st first hE' home' home R) id⟩)

end time

end SevenLastHomeOutOldNear
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
