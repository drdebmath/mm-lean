module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInFitLoose

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: the residual `FitLooseLeft`

Hub task 8025, after 8007 (`SevenLastHomeInFitLoose.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: of the three cases of `FitLooseLeft`, case (a) is shown to be impossible, and so is a part of case (b); case (c) is narrowed.  A follower with an old target is not brought to an end.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns.  In case (1) a follower `i` of the half of `l'` (*the misreader*) is called at `t` for a colour that is not its own, under the level `X`; it is `3/4` or more above its own row for `X`.
`l'` is at `(b', X)` and its target is exactly the signal point of `i` under `X`.  `l` is the other leader.  `FitLooseLeft` says: two follower colours, and (a) `l` is on its base column on the way to the height `X` or through it, or (b) `l` is at `(b, X)` with another target, strictly inside or on the base column, or (c) a follower beside `i` does not rest on its row for `X`.

## Results

1. **A leader at home with its target on the base column too has reached it** (`fitLooseLeft_still`), if two followers of its half are more than `3/4` lower; and its target is never above it.  Every even `n ≥ 6`, any number of colours, every scheduler; no misreader is needed.
   So **case (a) cannot occur** (item 3 of the task, in full), **nor can case (b) with the target on the base column at another height** (a part of item 2).
2. **In case (c) `l` is at `(b, X)`** (item 1): the other places are impossible by result 1, or over in time by `SevenLastHomeInFitLoose.fitLoose_high_ends`.
3. **In case (c), if `l` rests, there is a follower `k` beside `i` under way**, from its row for `X` or above it to this row or under it.  **If `k` is in the half of `l'`, then it is exactly on its row, and nearer to `b'` than `i`** (`fitLooseLeft_near`): a farther one with an old target cannot occur.
4. **What is left is `FitLooseLeftRest`** (`fitLooseLeft_rest`), a condition on the state at `t`.
5. **The residual** (`over_or_fitLooseLeftNoose`, `over_or_inFitLooseLeft`, `over_or_homeFitLooseLeft`): `FitLooseLeftNoose` in place of `FitLooseNoose`.  `FitLooseLeftRest.left`, `FitLooseLeftNoose.noose` and `HomeFitLooseLeft.loose` give the containment in the old ones.

What is taken out here is taken out because it cannot occur; only `l` above `X` with its target is over in time, by the older theorem.

## Why

* **A target on the base column** (`fitLooseLeft_dive`).  The last look of the leader that changed its target gave a way along a ray to the base column, a level break, or a dive.  The first ends at the target, the second keeps the height.  A dive is only made if no follower is more than `3/4` lower.
  From this look on the leader stays on its base column, so nobody of its half is called; all of the half beside the nearest one were at rest, so they are still that high.  But two followers of the half are on their rows for `X` or lower.
* **A nearer follower** (`fitLooseLeft_pend`).  `l'` has been at `(b', X)` since its last look, which saw a service under `X`; then `i` was at the height `X`, since it is above its row now.  A follower with an old target got it before, and by `SevenLastHomeInside.Flow.nearer` nobody nearer was then at the height of `l'`.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`, *Six* is `n6 : 6 ≤ n`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); `hJ` is one for `J`; *Frame* is `hF : IsFrame`.
*Past* is `P : Past` (the rest at `s₀`, no leader outside and no last step from there on before `t`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).
*Short* is `hE` with `outEpochs N` epochs from `t` to `T`; *Lost* is `hE₂` with `lostEpochs J N` of them; *Long* is `hE` with `crestEpochs` of them.  *Inside* is `inw` (the target of `l'` strictly inside) and `aim` (that of `l` not outside).
*Half* is `F : Flow` (one half in numbers from a rest at `s₀` to `t`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`fitLooseLeft_still`** | Past, Open, Six, Bounds, Short, `home'`, `aim` (here: the target of `l'` on the base column); for the second part also `p ≠ q`, both followers of the half of `l'`, more than `3/4` lower than `l'` | PROVED: the target is not above `l'`; second part: `l'` is at its target |
| **`fitLooseLeft_near`** | Past, Open, Six, Bounds, Short, `home'`, `inw`, `mi`, `raise` (`i` in the half of `l'`, above its row for the height of `l'`), `ik`, `mk` (`k ≠ i` in this half), `pend` (the target of `k` is lower than `k`) | PROVED: `k` is nearer to `b'` than `i` |
| **`fitLooseLeft_rest`** | Past, Open, Eight, Bounds, Short, Home, Inside, `top` (`l'` at `X`), `V : Views` of `i` at the level `X` for a colour `a`, `hi` (`i` in the half of `l'`), `high` (`i` is `3/4` or more above its row for `X`), `flat` (the others of this half on their rows), `Q : Ready`, `C : CanFit`, `nh` (not both `l` and its target above `X`), `h : FitLooseLeft` | PROVED: `FitLooseLeftRest` |
| **`over_or_fitLooseLeftNoose`** | Duo, Eight, Frame, Bounds, `hJ`, Rooted, Short, Lost, Home, Inside, `h : FitLooseNoose` | PROVED: over in time, or `FitLooseLeftNoose` |
| **`over_or_inFitLooseLeft`** | Duo, Eight, Frame, Bounds, `hJ`, Rooted, Long, Home, `h : InFitLoose` | PROVED: over in time, or `InFitLooseLeft` |
| **`over_or_homeFitLooseLeft`** | Duo, Eight, Frame, Bounds, `hJ`, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeFitLooseLeft` for one of the two leaders |
| `FitLooseLeftRest.left`; `FitLooseLeftNoose.noose`; `HomeFitLooseLeft.loose` | `h : FitLooseLeftRest`, Duo; `h : FitLooseLeftNoose`, Duo; `h : HomeFitLooseLeft` | PROVED: `FitLooseLeft`; `FitLooseNoose`; `HomeFitLoose` |
| `fitLooseLeft_dive` | Half, `st : s₀ ≤ t`, `p0`, `p1` (place and target of the leader on the base column at `t`) | PROVED, numbers: at its target, or the target is not above it and all followers of the half beside the nearest one are at most `3/4` lower |
| `fitLooseLeft_pend` | Half, `u0`, `ut` (`s₀ ≤ u ≤ t`), `base` (the leader on the base column from `u` to `t`), `hi`, `hj` (`i`, `j` of the half), `top` (`i` not under the leader at `u`), `pend` (`j` has a lower target at `t`) | PROVED, numbers: `j` is not farther than `i` |
| `FitLooseLeftRest`, `FitLooseLeftNoose`, `InFitLooseLeft`, `HomeFitLooseLeft` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **What follows `InFitLooseLeft`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InFitLoose`:
  * *case (1), `Ready`, `CanFit` and `FitLooseLeftRest`*: a misread colour, `Crest`, the misreader is `j` itself, two follower colours, `l` at `(b, X)`, **and** one of these:
    (b) the target of `l` is strictly inside; nothing is said then about the followers beside `j`;
    (c) `l` rests and some follower `k` beside `j` is under way, from its row for `X` or above it to this row or under it.  In the half of `l'` it is exactly on its row and nearer than `j`; in the half of `l` it may be on its row or above it.
  * *case (2), `Ready` for `l`*: as in `SevenLastHomeInFit.lean`, with `Shallow` or a later state `Fallen`, and two follower colours.  Nothing new here.
  * *no misread colour, `Perch`* with at least three colours and `PerchLeft`.  Nothing new here.
  None of them is shown to end, nor to be impossible, and no run with one of them is given.
* **After the right call of the misreader in case (c)** nothing is proved.  By hand only: while the target of `k` is under its row and `k` has not moved, the places can be those of a service, and `k` drops out of it later; this needs an argument for a service that loses one follower.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeFitLooseLeft` as it is, for every even `n ≥ 8`.
* **A leader off its base column at `t`**; case C; **`n = 6`** (only `fitLooseLeft_still` and `fitLooseLeft_near` hold there); odd teams; case A2.1.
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

namespace SevenLastHomeInFitLooseLeft

/-! ## 1. One half in numbers -/

section numbers

open SevenLastHomeInside (Flow Cal)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν i j : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t u : ℕ}

/-- **A leader on its base column with its target there too** has reached its target, or it is on the way down (a *dive*), and then every follower of its half beside the nearest one is at most `3/4` lower than the leader. -/
theorem fitLooseLeft_dive (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (p0 : P t = 0) (p1 : P' t = 0) :
    v' t = v t ∨ (v' t ≤ v t ∧ ∀ f ∈ H, f ≠ ν → v t - 3 / 4 ≤ y t f) := by
  rcases F.leg st le_rfl with ⟨⟨-, h⟩, -⟩ | ⟨w₀, w1, w2, -, mv, way⟩
  · exact .inl h
  obtain ⟨γ, c0, c1, e1, e2, -⟩ := way t w2.le le_rfl
  rcases mv with ⟨-, h⟩ | ⟨X, g, hg, σ, σ', s0, -, s0', -, ⟨a1, -⟩, ⟨a3, -⟩, -, -, dir⟩ | ⟨h, -⟩ | ⟨h1, h2, h3⟩
  · left; rw [e2, h]; ring
  · -- a ride to the base column ends there
    left
    obtain ⟨A0, -, -, -⟩ := F.sg.nums hg
    have hσ' : σ' = 0 := (mul_eq_zero.1 (a3.symm.trans p1)).resolve_right A0.ne'
    have hσ : 0 < σ := by
      rcases dir with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
    rw [p0, p1, a1] at e1
    have h4 : (1 - γ) * (σ * A g) = 0 := by linarith
    have h5 : 1 - γ = 0 := (mul_eq_zero.1 h4).resolve_right (mul_pos hσ A0).ne'
    rw [e2, show γ = 1 by linarith]; ring
  · left; rw [e2, h]; ring
  · -- a dive: from its look on the leader stays on the base column, and nobody of the half is called
    have base : ∀ w, w₀ ≤ w → w ≤ t → P w = 0 := fun w h4 h5 => by
      obtain ⟨β, -, -, h6, -⟩ := way w h4 h5
      rw [h6, ← h1, p1]; ring
    have sinks : v' t ≤ v t ∧ v t ≤ v w₀ := by
      constructor <;> rw [e2]
      · nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 h2)]
      · nlinarith [mul_nonneg c0 (sub_nonneg.2 h2)]
    refine .inr ⟨sinks.1, fun f hf fν => ?_⟩
    obtain ⟨a, -, -, ⟨-, rest⟩ | kept⟩ := F.half w₀ w1 w2.le
    · have h4 := (F.still hf w1 w2.le (rest f hf fν) le_rfl fun x x1 x2 => by
        refine (F.foll x (w1.trans x1) x2 f hf).resolve_right ?_
        rintro ⟨-, k, k1, k2, e, -⟩
        rw [base x x1 x2.le] at e
        exact absurd e (F.sg.pos f hf k k1 k2).1.ne).1
      rw [h4]
      linarith [h3 f (F.sub hf), sinks.2]
    · have h4 := kept.1
      have h5 := (F.sg.nums F.mem).2.2.2
      linarith [h3 ν (F.sub F.mem)]

/-- **A pending follower is not farther than one that was at the height of the leader** at a time `u` since which the leader is on its base column. -/
theorem fitLooseLeft_pend (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (u0 : s₀ ≤ u) (ut : u ≤ t) (base : ∀ w, u ≤ w → w ≤ t → P w = 0) (hi : i ∈ H) (hj : j ∈ H)
    (top : v u ≤ y u i) (pend : z t j < y t j) : κ j ≤ κ i := by
  by_contra h
  push Not at h
  obtain ⟨x, -, x2, ⟨-, k, k1, k2, e, -⟩, same⟩ := F.last hj (u0.trans ut) le_rfl pend
  have xu : x < u := not_le.1 fun h1 => by
    rw [base x h1 x2.le] at e
    exact absurd e (F.sg.pos j hj k k1 k2).1.ne
  have h2 := F.nearer hj u0 ut (by rw [same u xu ut]; exact pend.trans_le (F.anti hj u0 ut le_rfl)) hi h
  linarith

end numbers

/-! ## 2. The first last step -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenReturns (offs_inj)
open SevenRowGroups (offs_base)
open SevenLastHomeWide (Mem)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest Crest)
open SevenLastHomeInRest (Past)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInPerchThree (Shallow Fallen PerchLeft row_deep)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInLure (two_low)
open SevenLastHomeInSnare (CanFit)
open SevenLastHomeInFitLoose (FitLooseHues FitLooseLeft FitLooseNoose InFitLoose HomeFitLoose fitLoose_high_ends fitLoose_less over_or_homeFitLoose)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i k p q : Fin w.1.n} {a : Fin w.1.m} {s s₀ t T N J : ℕ} {H X : ℝ}

/-- **A leader on its base column whose target is there too**, at a time `t` with no last step since the rest at `s₀`: its target is not above it, and if two followers of its half are more than `3/4` lower than it, it is at its target. -/
theorem fitLooseLeft_still (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (aim : offs b' (tgt r α c t l').1 = 0) :
    (tgt r α c t l').2 ≤ (plc r α c t l').2 ∧ (p ≠ q → Mem (plc r α c t) b' p → Mem (plc r α c t) b' q → (plc r α c t p).2 < (plc r α c t l').2 - 3 / 4 → (plc r α c t q).2 < (plc r α c t l').2 - 3 / 4 →
      tgt r α c t l' = plc r α c t l') := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have R := SevenLastHomeInside.raw_of (N := N) O n6 (O.rels hH).1 (O.rels hH).2 (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  have tm₀ := P.team D le_rfl P.le
  have tm := P.team D P.le le_rfl
  have hh : ∀ {g}, Mem (plc r α c t) b' g → g ∈ halfOf (plc r α c s₀) b' := fun hg => (SevenSeenService.same_half tm₀ tm).2 ⟨hg.1.foll, hg.2⟩
  obtain ⟨ν, a, V, q', hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead' s₀).1
  have o : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  rcases fitLooseLeft_dive (R.flow V.mem V.min hq) P.le (by rw [o, neg_zero]) (by rw [aim, neg_zero]) with h | ⟨h, far⟩
  · have h : (tgt r α c t l').2 = (plc r α c t l').2 := h
    exact ⟨h.le, fun _ _ _ _ _ => Prod.ext (offs_inj D.b0' (aim.trans o.symm)) h⟩
  · refine ⟨h, fun pq mp mq lp lq => ?_⟩
    exfalso
    by_cases hp : p = ν
    · have h1 : (plc r α c t l').2 - 3 / 4 ≤ (plc r α c t q).2 := far q (hh mq) fun h => pq (hp.trans h.symm)
      linarith
    · have h1 : (plc r α c t l').2 - 3 / 4 ≤ (plc r α c t p).2 := far p (hh mp) hp
      linarith

/-- **Only a nearer follower than `i` can be under way in the half of `l'`**, if `l'` is on its base column at `t` with its target strictly inside, and `i` is above its row for the height of `l'`: at the last look of `l'` the follower `i` was at the height of `l'`. -/
theorem fitLooseLeft_near (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (mi : Mem (plc r α c t) b' i)
    (raise : rowOf w.1.col (plc r α c t l').2 i < (plc r α c t i).2) (ik : i ≠ k) (mk : Mem (plc r α c t) b' k) (pend : (tgt r α c t k).2 < (plc r α c t k).2) :
    |(plc r α c t k).1 - b'| < |(plc r α c t i).1 - b'| := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have R := SevenLastHomeInside.raw_of (N := N) O n6 (O.rels hH).1 (O.rels hH).2 (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  have tm₀ := P.team D le_rfl P.le
  have tm := P.team D P.le le_rfl
  have hh : ∀ {g}, Mem (plc r α c t) b' g → g ∈ halfOf (plc r α c s₀) b' := fun hg => (SevenSeenService.same_half tm₀ tm).2 ⟨hg.1.foll, hg.2⟩
  obtain ⟨ν, a, V, q', hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead' s₀).1
  have F := R.flow V.mem V.min hq
  obtain ⟨u, u1, u2, u3, S⟩ := P.look D n6 home' inw
  have eu := u3 u le_rfl u2.le
  -- at the last look of `l'` the follower `i` was at the height of `l'`
  have iu := D.inner u mi.1
  have top : (plc r α c u i).2 = (plc r α c t l').2 := by
    have sank : (plc r α c t i).2 ≤ (plc r α c u i).2 := F.anti (hh mi) u1 u2.le le_rfl
    rcases (S.foll i iu.foll).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, o, ho, oo, h, -⟩
    · exact h
    · have h : (plc r α c u i).2 = rowOf w.1.col (plc r α c t l').2 i := h
      linarith
    · exfalso
      have own : Own b' (plc r α c u i).1 := by rw [D.column u mi.1]; exact mi.2
      have ci := (P.team D u1 u2.le).onCol iu.foll
      obtain rfl : β = b' := own_unique ho.1 (D.lead' u).1 ci oo own
      obtain rfl := (P.team D u1 u2.le).lead_one ho (D.lead' u)
      have h1 : offs β (signalFor w.1.col (plc r α c u) β (plc r α c t o).2 i).1 < 0 :=
        (SevenRowGroups.sig_point D.n5 D.even ho.1 ci own iu.foll (rk_pos (mem_palette w.1.col i)) (rk_le (palette w.1.col) (w.1.col i))).1
      have h : plc r α c u o = signalFor w.1.col (plc r α c u) β (plc r α c t o).2 i := h
      rw [← h, eu, home', offs_base D.b0'] at h1
      exact lt_irrefl _ h1
  have h1 := fitLooseLeft_pend F u1 u2.le (fun v v1 v2 => by rw [u3 v v1 v2, home', offs_base D.b0', neg_zero]) (hh mi) (hh mk) (by rw [eu, top]) pend
  have h2 : |(plc r α c s₀ k).1 - b'| ≤ |(plc r α c s₀ i).1 - b'| := h1
  have h3 : |(plc r α c s₀ k).1 - b'| ≠ |(plc r α c s₀ i).1 - b'| := fun h => ik (F.fan.key i (hh mi) k (hh mk) h.symm)
  rw [D.column s₀ mk.1, D.column s₀ mi.1] at h2 h3
  exact lt_of_le_of_ne h2 h3

/-- **What is left of `FitLooseLeft`**, a condition on the state at `t`: two followers have different colours, `l` is at `(b, X)`, and
(b) its target is strictly inside; or
(c) it rests, and some follower `k` beside `i` is under way: it is on its row for `X` or above it, its target is on this row or under it, and lower than `k`.  If `k` is in the half of `l'`, then it is exactly on its row, and nearer to `b'` than `i`. -/
def FitLooseLeftRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l i : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  FitLooseHues r α c t ∧ plc r α c t l = (b, X) ∧
    (offs b (tgt r α c t l).1 < 0 ∨
      (tgt r α c t l = plc r α c t l ∧ ∃ k, i ≠ k ∧ Inner w.1.n (plc r α c t k).1 ∧ (tgt r α c t k).2 < (plc r α c t k).2 ∧
        (tgt r α c t k).2 ≤ rowOf w.1.col X k ∧ rowOf w.1.col X k ≤ (plc r α c t k).2 ∧
        (Own b' (plc r α c t k).1 → (plc r α c t k).2 = rowOf w.1.col X k ∧ |(plc r α c t k).1 - b'| < |(plc r α c t i).1 - b'|)))

/-- It is a part of `FitLooseLeft`. -/
theorem FitLooseLeftRest.left (h : FitLooseLeftRest r α c b b' l i X t) (D : Duo r α c e b b' l l') : FitLooseLeft r α c b l i X t := by
  obtain ⟨hue, h1, h2 | ⟨-, k, ik, hk, h2, -⟩⟩ := h
  · refine ⟨hue, .inr (.inl ⟨h1, fun h => ?_, h2.le⟩)⟩
    rw [h, h1, offs_base D.b0] at h2
    exact lt_irrefl _ h2
  · exact ⟨hue, .inr (.inr ⟨k, ik, hk, .inl fun h => by rw [h] at h2; exact lt_irrefl _ h2⟩)⟩

/-- **`FitLooseLeft` at the first last step is `FitLooseLeftRest`**, if `l` is not above `X` with its target: case (a) cannot occur, nor can a target on the base column at another height in case (b). -/
theorem fitLooseLeft_rest (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (aim : offs b (tgt r α c t l).1 ≤ 0)
    (top : (plc r α c t l').2 = X) (V : Views w.1.col (plc r α c t) i a X) (hi : i ∈ halfOf (plc r α c t) b') (high : 3 / 4 ≤ gap w.1.col (plc r α c t) X i)
    (flat : ∀ f ∈ halfOf (plc r α c t) b', f ≠ i → gap w.1.col (plc r α c t) X f = 0) (Q : SevenLastHomeInLure.Ready r α c b' b l' l i X t) (C : CanFit r α c b l X t)
    (nh : ¬ (X < (plc r α c t l).2 ∧ X < (tgt r α c t l).2)) (h : FitLooseLeft r α c b l i X t) : FitLooseLeftRest r α c b b' l i X t := by
  have D := O.duo
  have tm := P.team D P.le le_rfl
  have mi : Mem (plc r α c t) b' i := ⟨inner_of tm (mem_half.1 hi).1, (mem_half.1 hi).2⟩
  rcases aim.lt_or_eq with h0 | h0
  · exact ⟨h.1, Prod.ext home ((P.level D (by omega) home home' h0 inw).trans top), .inl h0⟩
  -- the target of `l` is on the base column: it rests, at `(b, X)`
  obtain ⟨p, q, pq, ⟨mp, mq⟩, lp, lq⟩ := two_low tm D n8 V hi
  obtain ⟨low, still⟩ := fitLooseLeft_still (p := p) (q := q) P.symm O.symm (by omega) hH.symm hN hE home h0
  have hX : X ≤ (plc r α c t l).2 := by
    rcases C with ⟨h1, -⟩ | ⟨-, h1 | h1⟩
    · linarith
    · exact h1
    · exact h1.trans low
  have rest := still pq mp mq (by linarith [row_deep (w := w) X p]) (by linarith [row_deep (w := w) X q])
  have at_ : plc r α c t l = (b, X) := Prod.ext home (le_antisymm (not_lt.1 fun h1 => nh ⟨h1, by rw [rest]; exact h1⟩) hX)
  refine ⟨h.1, at_, .inr ⟨rest, ?_⟩⟩
  have hX' : (plc r α c t l).2 = X := congrArg Prod.snd at_
  rcases h.2 with ⟨-, ⟨h1, -⟩ | ⟨-, h1⟩⟩ | ⟨-, h1, -⟩ | ⟨k, ik, hk, h1⟩
  · linarith
  · linarith
  · exact absurd rest h1
  obtain ⟨q1, q2⟩ := Q.2 k ik hk
  have sink := (P.loose t P.le le_rfl).sink k hk
  -- `k` is under way
  have pend : (tgt r α c t k).2 < (plc r α c t k).2 := by
    rcases h1 with h1 | h1
    · exact lt_of_le_of_ne sink fun h2 => h1 (Prod.ext (SevenLastInsideOld.tgt_fst D hk) h2)
    · have h2 := lt_of_le_of_ne q1 (Ne.symm h1)
      rcases q2 h2 with h3 | ⟨-, h3⟩
      · linarith
      · exact absurd h0 h3.ne
  refine ⟨k, ik, hk, pend, ?_, q1, fun own => ?_⟩
  · rcases q1.eq_or_lt with h2 | h2
    · rw [h2]; exact sink
    · exact (q2 h2).resolve_right fun h3 => absurd h0 h3.2.ne
  · have h2 := flat k (mem_half.2 ⟨hk.foll, own⟩) ik.symm
    unfold gap at h2 high
    exact ⟨by linarith, fitLooseLeft_near P O (by omega) hH hN hE home' inw mi (by rw [top]; linarith) ik ⟨hk, own⟩ pend⟩

/-- **What is left of `FitLooseNoose`**: `FitLooseLeftRest` in place of `FitLooseLeft` in case (1); case (2) is untouched. -/
def FitLooseLeftNoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  FitLooseHues r α c t ∧
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f = 0) ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ (plc r α c t l').2 = X ∧
    ((i = j ∧ SevenLastHomeInLure.Ready r α c b' b l' l i X t ∧ CanFit r α c b l X t ∧ FitLooseLeftRest r α c b b' l i X t) ∨
      (i ∈ halfOf (plc r α c t) b ∧ SevenLastHomeInLure.Ready r α c b b' l l' i X t ∧ offs b (tgt r α c t l).1 < 0 ∧ (plc r α c t l).2 = (plc r α c t l').2 ∧
        (Shallow r α c b' j (plc r α c t l').2 t ∨
          ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g (plc r α c t l').2 v)))

/-- It is a part of `FitLooseNoose`. -/
theorem FitLooseLeftNoose.noose (h : FitLooseLeftNoose r α c b b' l l' X t) (D : Duo r α c e b b' l l') : FitLooseNoose r α c b b' l l' X t := by
  obtain ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  exact ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.left D⟩) id⟩

/-- **`FitLooseNoose` leads in time to the end of the start, or it is `FitLooseLeftNoose`.** -/
theorem over_or_fitLooseLeftNoose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE₂ : r.EpochsBetween (lostEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (aim : offs b (tgt r α c t l).1 ≤ 0) (h : FitLooseNoose r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ FitLooseLeftNoose r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  obtain ⟨h0, i, a, j, h1, V, ne, hj, up, oth, h7, h8, h⟩ := h
  refine .inr ⟨h0, i, a, j, h1, V, ne, hj, up, oth, h7, h8, h.imp (fun ⟨ij, Q, C, F⟩ => ⟨ij, Q, C, ?_⟩) id⟩
  have hi : i ∈ halfOf (plc r α c t) b' := by rw [ij]; exact hj
  exact fitLooseLeft_rest P O n8 hH hN hE home home' inw aim h8 V hi h7 (fun f hf hfi => by rw [← h8]; exact oth f hf (by rw [← ij]; exact hfi)) Q C
    (fun h => fitLoose_high_ends O n8 hH hN hJ K st first hE hE₂ home home' h1.2.1 V hi h7 Q.1 h (.inl aim)) F

/-! ## 3. The joined statements -/

/-- `InFitLoose` with `FitLooseLeftNoose` in place of `FitLooseNoose`. -/
structure InFitLooseLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InFitLoose r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Crest r α c b' l' X t ∧ FitLooseLeftNoose r α c b b' l l' X t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- **`InFitLoose` leads in time to the end of the start, or it is `InFitLooseLeft`.** -/
theorem over_or_inFitLooseLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : InFitLoose r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ InFitLooseLeft r α c b b' l l' X t := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E3 : r.EpochsBetween (lostEpochs J N) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs lostEpochs; omega)
  have L := (fitLoose_less h.old).old.old
  rcases h.why with ⟨hf, hC, hS⟩ | h'
  · exact (over_or_fitLooseLeftNoose D n8 hF hH hN hJ K st first E1 E3 home home' L.inw L.aim hS).imp id fun h1 => ⟨h, .inl ⟨hf, hC, h1⟩⟩
  · exact .inr ⟨h, .inr h'⟩

/-- `HomeFitLoose` with its second part cut down to `InFitLooseLeft`; `OutRest` is untouched. -/
def HomeFitLooseLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InFitLooseLeft r α c b b' l l' X t)

/-- It is a part of `HomeFitLoose`. -/
theorem HomeFitLooseLeft.loose (h : HomeFitLooseLeft r α c b b' l l' t) : HomeFitLoose r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.old⟩

/-- **Case B with both leaders on their base columns, at least eight robots: over in time, or `HomeFitLooseLeft` for one order of the two leaders.** -/
theorem over_or_homeFitLooseLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeFitLooseLeft r α c b b' l l' t ∨ HomeFitLooseLeft r α c b' b l' l t := by
  rcases over_or_homeFitLoose D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inFitLooseLeft D n8 hF hH hN hJ K st first hE home home' h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inFitLooseLeft D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE home' home h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInFitLooseLeft

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
