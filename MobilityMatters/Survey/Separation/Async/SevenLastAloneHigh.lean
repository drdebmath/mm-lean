module

public import MobilityMatters.Survey.Separation.Async.SevenLastFarAlone
public import MobilityMatters.Survey.Separation.Async.SevenLastCrossTrue

@[expose] public section

/-!
# Even teams, `n ≥ 8`: a last step of a leader with one follower pending, less of case A2.1

Hub task 7722, after 7712 (`SevenLastFarAlone.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory
in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  All theorems over time ask `n ≥ 8`; `n = 6` stays as
in `SevenLastFarAlone.lean`.

Case A2.1 of `SevenLastFarAlone.over_or_left_far`: at the first last step `t` a leader looks with a final view under `X`, all leaders are on their base columns with their targets, one follower `f` is
pending with its target at least `3/4` below its row, and the others rest and have one colour `a`, not that of `f`.  Let `R` be the row of `a` under `X`.  **Here the half in which the colour of `f` comes
before `a` is closed in full.  The other half stays open, so A2.1 does not disappear**; of it only a part is closed.

## Results

1. **The colour of `f` comes before `a`: over in time** (`over_of_aloneFirst`).
2. **The colour of `f` comes after `a`: over in time, or three facts hold** (`over_or_aloneAfter`): the target of `f` is at or under the row of `f` under `R`; the leader of the half of `f` is, place and
   target, more than `3/4` above `R`; no leader is under `R`.
3. **The reduction with less of A2.1** (`over_or_left_high`), the new version of `over_or_left_far`.

## Why

* **The leader of the half of `f`** (`half_rows`) is read off `HalfKept` at `t` alone.  The other followers of the half rest, so `f` is the nearest one, and its pending call was under a level that they still
  fit.  One of them is exactly on `R` (`SevenLastCrossTrue.half_exact`, which needs `n ≥ 8`).  So the leader is more than `3/4` above `R`, or this level is `R` and `f` is at most at `R`.
* **Result 1.**  The row of `f` is at least `1` above `R`, so `f` is above `R` and the leader of its half is high, with its target (`kept_rows`).  Some leader has the colour of `f`, since every colour is
  there twice.  From there the argument is that of `SevenLastCrossTrue.over_of_true_high`: the high leader never comes to `R`, no service begins, `f` lands far off, and the high leader is blind.
* **Result 2.**  If `f` does not meet its row under `R`, or a leader is under `R` with its target, no service can begin, and `SevenLastPending.over_of_far` ends the start.  Else `half_rows` leaves only a high
  leader.

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders.  *Frame* is `hF : IsFrame`.  *Low* is `hH`: in the frame each leader is at most `H` above each
follower.  *Sizes* are `hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + 8κ + 10 ≤ J(δ/α)`, with `κ` the number of colours.  *Epochs* is `hE`: that many epochs follow, up to `T`; the conclusion is
`Over` at some time `u ≤ T`, which may be before `t`.  *Home* is `hb`: each leader is on its base column and so is its target.  *Others* is `rest` (each follower other than `f` has its place as its target),
`one` (it has the colour `a`) and `tame` (its height is `Tame` beside `f` under `X`).  *Near* is `nf`: `f` is at most `1/4` off its row under `X`.  *Far* is `far`: the target of `f` is at least `3/4` below
this row.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_aloneFirst`** (A2.1, the colour of `f` first) | `D`, `8 ≤ n`, Frame, Low, Sizes, `K : LooseOrder` at `t`, Home, `hf` (`f` a follower), Others, Near, `hP : Present`, Far, `lt` (the rank of `f` is under that of `a`), Epochs (`J + N + 5`) | PROVED here, over time |
| **`over_or_aloneAfter`** (A2.1, any order) | the same without `lt`, with `hfa` (`f` has not the colour `a`): over, or `f` has the higher rank and the three facts of result 2 | PROVED here, over time; what is left is OPEN |
| **`over_or_left_high`** | `D`, `8 ≤ n`, Frame, Low, Sizes, `K : LooseOrder` at `s`, Epochs (`leftEpochs6 + 4 aloneEpochs + J + N + 5`): over, or a first last step in A1, A2.1 (with result 2), B, C or D | PROVED here, over time; the five cases are OPEN |
| `over_of_rowsHigh` | `D`, `8 ≤ n`, Frame, Low, Sizes, Home, `hf`, Others, `sink` (the target of `f` is not above its place), Near, `pres : Present`, Far, `lt`, `hR` (`R` is the row of `a` under `X`), `high` (`l'`, place and target, is over `R + 3/4`), `hues` (`l'` has not the colour `a`, or `l` has not and is, place and target, under `R + 1`), Epochs (`J + N + 5`) | PROVED here, over time; the proof is that of `SevenLastCrossTrue.over_of_true_high`, with `Tame` in place of a follower that looks |
| `kept_rows` | `D`, `8 ≤ n`, `tm : Team`, `K : HalfKept` for `l'` at `t`, `one`, `tame`, Near, `hR` | PROVED here, one state |
| `half_rows` | the same, with `home` (`l'` is on its base column), `hf` (`f` is in the half of `l'`), `pend` (its target is under its place) | PROVED here, one state |

**Not covered here.**  At the first last step `t`, `Loose` holds, some robot has an old target, and one of these is true.

* **A2.1, the colour of `f` after `a`.**  As above, with the three facts of result 2, and all followers beside `f` at heights that `Fit` allows.  The way of `f` then meets the height at which it fits a service
  with the level `R`.  By hand, no Lean statement: such a service can begin if both leaders come to `R` while `f` is stopped exactly there with a lower target; it ends, or is broken when `f` goes on.
  What is missing is an invariant for a service in which one follower leaves its row later.  Neither a proof that the start is over nor a run that is never over is given.
* **A1.**  A leader strictly inside its base column with its target on it, all followers exactly on their rows, at most one of them with an old target: not touched.
* **B.**  Some leader has an old target off its base column, inside or outside: not touched.
* **C** (two or more followers with old targets) and **D** (the step of a called follower while one other follower is pending, with `Remains`) as in `SevenLastSixAway.lean`: not touched.
* **`n = 6`** in A2.1: `half_exact` and `SevenLastCrossTrue.Veer` need `n ≥ 8`; `SevenLastFarAlone.over_or_left_far` is what is known.

Also not covered: that a run comes to `LooseOrder` from every entry to the start; what follows such a last step in the five cases, so a bound for the whole start; `n = 4`; odd teams; the correctness of
the whole program and the headline row for Theorem 2.  No admitted run that is never over is given, and none is excluded in the open cases.

No simulation and no search was run for this file; all statements marked PROVED are proofs.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastAloneHigh

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_near)
open SevenSeenOver (lev_gap)
open SevenSeenService (halfOf mem_half below)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le HalfKept)
open SevenLooseInner (LastStep LooseOrder)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseReturn (Loose)
open SevenLastFalls (gap_eq)
open SevenHaltSix (Fit rim_base)
open SevenLastPending (Present Tame depth crowd_eight tame_fit)
open SevenLastCrossTrue (Veers Veer inland_ex half_exact)
open SevenLastAlone (aloneEpochs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β H X R : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f p : Fin w.1.n}
  {s t T N J : ℕ} {a : Fin w.1.m}

/-! ## One state: what `HalfKept` says while one follower is pending -/

/-- **A leader is more than `3/4` above the row `R` of the others, place and target, or it is not, and its target is not above its place** (`HalfKept`).  The followers beside `f` have the colour `a` and
are `Tame` under `X`; `f` is near its row. -/
theorem kept_rows (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) (K : HalfKept r α c b' l' t)
    (one : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → w.1.col i = a) (tame : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → Tame {f} w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i))
    (nf : |gap w.1.col (plc r α c t) X f| ≤ 1 / 4) (hR : R = row X (rk (palette w.1.col) a)) :
    (R + 3 / 4 < (plc r α c t l').2 ∧ R + 3 / 4 < (tgt r α c t l').2) ∨ ((plc r α c t l').2 ≤ R + 3 / 4 ∧ (tgt r α c t l').2 ≤ (plc r α c t l').2) := by
  obtain ⟨ν, y, hN, hK⟩ := K
  obtain ⟨u, hu, uν, uf, u0⟩ := half_exact tm D.even n8 one tame (D.lead' t).1 hN.mem hN.min
  rw [← hR] at u0
  have ra : (1 : ℝ) ≤ rk (palette w.1.col) a := by rw [← one u uf (mem_half.1 hu).1]; exact_mod_cast rk_pos (mem_palette w.1.col u)
  have r1 : R + 5 / 4 ≤ (plc r α c t ν).2 + below w.1.col ν := by
    have h : |gap w.1.col (plc r α c t) X ν| ≤ 1 / 4 := by
      by_cases h : ν = f
      · rw [h]; exact nf
      · exact (tame ν h (mem_half.1 hN.mem).1).1
    have h := (abs_le.1 h).1
    rw [gap_eq] at h
    rw [hR]; unfold below row; linarith
  rcases hK with ⟨F, -⟩ | ⟨h2, h3, -⟩
  swap
  · exact .inl ⟨by linarith, by linarith⟩
  rcases F.leg with ⟨h2, h3, -⟩ | ⟨h2, -⟩
  · exact .inl ⟨by linarith, by linarith⟩
  rcases le_or_gt (plc r α c t l').2 (R + 3 / 4) with h1 | h1
  · exact .inr ⟨h1, h2⟩
  have h5 : (plc r α c t u).2 + 3 / 4 < (tgt r α c t l').2 := F.others u hu uν (by show (plc r α c t u).2 + 3 / 4 < _; rw [u0]; exact h1)
  exact .inl ⟨h1, by rwa [u0] at h5⟩

/-- **The leader of the half of the pending follower `f`** (`HalfKept`): it is more than `3/4` above the row `R` of the others; or `f` is at most at `R`, and then the target of `f` is above its own row under
`R`, or the leader is under `R`. -/
theorem half_rows (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) (K : HalfKept r α c b' l' t) (home : (plc r α c t l').1 = b')
    (one : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → w.1.col i = a) (tame : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → Tame {f} w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i))
    (nf : |gap w.1.col (plc r α c t) X f| ≤ 1 / 4) (hR : R = row X (rk (palette w.1.col) a)) (hf : f ∈ halfOf (plc r α c t) b') (pend : (tgt r α c t f).2 < (plc r α c t f).2) :
    R + 3 / 4 < (plc r α c t l').2 ∨ ((plc r α c t f).2 ≤ R ∧ (rowOf w.1.col R f + 1 ≤ (tgt r α c t f).2 ∨ (plc r α c t l').2 < R)) := by
  obtain ⟨ν, y, hN, hK⟩ := K
  obtain ⟨u, hu, uν, uf, u0⟩ := half_exact tm D.even n8 one tame (D.lead' t).1 hN.mem hN.min
  rw [← hR] at u0
  have ra : (1 : ℝ) ≤ rk (palette w.1.col) a := by rw [← one u uf (mem_half.1 hu).1]; exact_mod_cast rk_pos (mem_palette w.1.col u)
  have r1 : R + 5 / 4 ≤ (plc r α c t ν).2 + below w.1.col ν := by
    have h : |gap w.1.col (plc r α c t) X ν| ≤ 1 / 4 := by
      by_cases h : ν = f
      · rw [h]; exact nf
      · exact (tame ν h (mem_half.1 hN.mem).1).1
    have h := (abs_le.1 h).1
    rw [gap_eq] at h
    rw [hR]; unfold below row; linarith
  rcases hK with ⟨F, still⟩ | ⟨h2, h3, -⟩
  swap
  · exact .inl (by linarith)
  -- the other followers of the half rest, so `f` is the nearest one
  obtain rfl : f = ν := by
    by_contra h
    rw [still f hf h] at pend; exact lt_irrefl _ pend
  -- the leader is less inside than every signal point
  have y0 : 0 < y := by
    obtain ⟨u1, u2⟩ := mem_half.1 hu
    have h1 := hN.oth u hu uν 1 0 le_rfl ((rk_pos (mem_palette w.1.col u)).trans (rk_le _ _))
    have h2 := (SevenRowGroups.sig_point (Ξ := 0) (k := 1) D.n5 D.even (D.lead' t).1 (tm.onCol u1) u2 u1 le_rfl ((rk_pos (mem_palette w.1.col u)).trans (rk_le _ _))).1
    linarith
  have P0 : -offs b' (plc r α c t l').1 = 0 := by rw [home, offs_base D.b0', neg_zero]
  rcases F.pend pend with ⟨h2, -⟩ | ⟨X₁, h1, h2, h3, h4⟩
  · exact .inl (by linarith)
  have h2 : (plc r α c t f).2 ≤ X₁ := h2
  rcases h1 u hu uν with h5 | ⟨-, h5⟩
  swap
  · have h5 : (plc r α c t u).2 + 3 / 4 < (plc r α c t l').2 := h5
    exact .inl (by rwa [u0] at h5)
  have h5 : (plc r α c t u).2 = X₁ := h5
  obtain rfl : R = X₁ := u0.symm.trans h5
  refine .inr ⟨h2, h4.imp (fun h => ?_) fun ⟨_, h⟩ => ?_⟩
  · have h : R - below w.1.col f + 1 ≤ (tgt r α c t f).2 := h
    unfold rowOf row; unfold below at h; exact h
  · have h6 := (h (by rw [P0]; exact y0)).2.1
    rwa [P0, zero_mul, add_zero] at h6

/-! ## The colour of the pending follower comes first -/

/-- **One leader high for ever: the start is over in time.**  `SevenLastCrossTrue.over_of_true_high` without a follower that looks: of the places only `Tame` is asked for the followers beside `f`, and that
`f` is near its row. -/
theorem over_of_rowsHigh (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (sink : (tgt r α c t f).2 ≤ (plc r α c t f).2)
    (one : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) (tame : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Tame {f} w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i))
    (nf : |gap w.1.col (plc r α c t) X f| ≤ 1 / 4) (pres : Present r α c l l')
    (far : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) (lt : rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) a) (hR : R = row X (rk (palette w.1.col) a))
    (high : R + 3 / 4 < (plc r α c t l').2 ∧ R + 3 / 4 < (tgt r α c t l').2)
    (hues : w.1.col l' ≠ a ∨ (w.1.col l ≠ a ∧ (plc r α c t l).2 < R + 1 ∧ (tgt r α c t l).2 < R + 1))
    (hE : r.EpochsBetween (J + N + 5) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have hT := epochs_le hE
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨hB, hrel⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have rkle : ∀ i, (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := fun i => by exact_mod_cast rk_le _ _
  have rkf : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  have f1 := abs_le.1 nf
  have fdep := depth O (D.inner 0 hf) t hT
  have f2 : gap w.1.col (plc r α c t) X f = (plc r α c t f).2 - rowOf w.1.col X f := rfl
  have f3 := f1.2
  rw [gap_eq] at f3
  obtain ⟨k, kf, hk, inl⟩ := inland_ex tm D.even (fun i h1 h2 => one i h1 (inner_of tm h2)) (by simpa using crowd_eight (t := t) D n8 f f)
  obtain ⟨d, hd⟩ : ∃ d, d = (tgt r α c t f).2 - rowOf w.1.col X f := ⟨_, rfl⟩
  have A : Veers r α c b b' e l l' f k a X R ((palette w.1.col).card + 1) d (plc r α c t) T :=
    ⟨O, n8, tm, D.inner 0 hf, D.inner 0 (inner_of tm hk), kf, fun i h1 h2 => one i h1 (D.inner t h2), inl, lt, pres, hR, by rw [hd]; linarith [f1.1]⟩
  have base : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1 := fun h2 => by
    rw [(hb _ _ (D.lead t)).1, offs_base D.b0] at h2; norm_num at h2
  have S : Veer r α c b b' l l' f a X R ((palette w.1.col).card + 1) d (plc r α c t) t := by
    refine ⟨fun i hi hi' => ?_, .inl hd.symm, ⟨by linarith, by linarith⟩, by linarith [f1.1], rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2,
      rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2, .inl high, base, hues⟩
    have h1 := tame i hi hi'
    rw [rest i hi hi']; exact ⟨h1, h1⟩
  rw [show J + N + 5 = (J + (N + 2 + 1) + 1) + 1 by ring] at hE
  obtain ⟨u, E, hE'⟩ := hE
  -- `f` has landed at its next *Look*
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E f
  have hu := epochs_le hE'
  have Sv := Veer.keeps A S v1 (by omega)
  have land : gap w.1.col (plc r α c v) X f = d := by rw [hd]; unfold gap; rw [v3]
  have far' : 3 / 4 ≤ |d| := by rw [hd]; exact (by linarith : (3 : ℝ) / 4 ≤ -((tgt r α c t f).2 - rowOf w.1.col X f)).trans (neg_le_abs _)
  have hki := inner_of tm hk
  have Sk := fun τ (h1 : v ≤ τ) (h2 : τ ≤ T) => Veer.keeps A Sv h1 h2
  have near : ∀ τ, v ≤ τ → τ ≤ T → |(plc r α c τ k).2 - rowOf w.1.col X k| ≤ 1 / 4 ∧ |(tgt r α c τ k).2 - rowOf w.1.col X k| ≤ 1 / 4 := fun τ h1 h2 => by
    have h := (Sk τ h1 h2).tame k kf (D.inner τ hki)
    exact ⟨h.1.1, h.2.1⟩
  refine SevenLastMono.blind_end O hB hrel (N := N) (by linarith) (D.inner 0 hki) (F := X - 2 * (palette w.1.col).card - 2) (y := rowOf w.1.col X k) J v Sv.rim'
    (fun τ h1 h2 => ⟨Veer.no_home A (Sk τ h1 h2) h2, Veer.blind A Sv far' land h1 h2⟩) (fun τ h1 h2 i hi => ?_) near ?_ (epochs_earlier v2.le hE')
  · have S' := Sk τ h1 h2
    have h3 := rkle i
    by_cases hif : i = f
    · subst hif
      have h4 := S'.floor
      rw [gap_eq] at h4; linarith
    · have h4 := (abs_le.1 (S'.tame i hif hi).1.1).1
      rw [gap_eq] at h4; linarith
  · have h1 := ((hrel v (by omega)).2 k (D.inner v hki)).2.1
    have h2 := (abs_le.1 (near v le_rfl (by omega)).1).2
    have h3 : rowOf w.1.col X k = X - (rk (palette w.1.col) (w.1.col k) + 1 / 2) := rfl
    have h4 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col k) := by exact_mod_cast rk_pos (mem_palette w.1.col k)
    linarith

/-- **Case A2.1 with the colour of `f` before that of the others, in full**, even `n ≥ 8`: the start is over in time.  All leaders are on their base columns with their targets, `f` is near its row under `X`
with a target at least `3/4` below it, the others rest, have the colour `a` and are `Tame`. -/
theorem over_of_aloneFirst (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' t)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i)
    (one : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) (tame : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Tame {f} w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i))
    (nf : |gap w.1.col (plc r α c t) X f| ≤ 1 / 4) (hP : Present r α c l l')
    (far : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) (lt : rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) a)
    (hE : r.EpochsBetween (J + N + 5) t T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨R, hR⟩ : ∃ R, R = row X (rk (palette w.1.col) a) := ⟨_, rfl⟩
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have sink := K.loose.sink f hf
  have oneF : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → w.1.col i = a := fun i h1 h2 => one i h1 (inner_of tm h2)
  have tameF : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → Tame {f} w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i) := fun i h1 h2 => tame i h1 (inner_of tm h2)
  have k1 := kept_rows D.symm n8 tm K.half oneF tameF nf hR
  have k2 := kept_rows D n8 tm K.half' oneF tameF nf hR
  have right := over_of_rowsHigh (T := T) D n8 hF hH hN hJ hb hf rest sink one tame nf hP far lt hR
  have left := over_of_rowsHigh (T := T) D.symm n8 hF hH.symm hN hJ hb hf rest sink one tame nf (SevenLastCross.present_symm hP) far lt hR
  have hfa : w.1.col f ≠ a := fun h => by rw [h] at lt; exact lt_irrefl _ lt
  -- some leader has the colour of `f`
  have col : w.1.col l ≠ a ∨ w.1.col l' ≠ a := by
    obtain ⟨j, hj, hc⟩ := tm.twice f
    rcases tm.foll_or j with h | ⟨β, h⟩
    · exact absurd (hc.symm.trans (oneF j hj h)) hfa
    · rcases D.third h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .inl (by rw [hc]; exact hfa)
      · exact .inr (by rw [hc]; exact hfa)
  -- `f` is above `R`, so the leader of its half is high
  have f0 : R < (plc r α c t f).2 := by
    have h1 := (abs_le.1 nf).1
    have h2 : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast lt
    rw [gap_eq] at h1
    rw [hR]; unfold row; linarith
  have pend : (tgt r α c t f).2 < (plc r α c t f).2 := by
    have h1 := (abs_le.1 nf).1
    have h2 : gap w.1.col (plc r α c t) X f = (plc r α c t f).2 - rowOf w.1.col X f := rfl
    linarith
  have some : R + 3 / 4 < (plc r α c t l).2 ∨ R + 3 / 4 < (plc r α c t l').2 := by
    rcases SevenLastCaseOne.half_own D (plc r α c t f).1 with h | h
    · exact .inl ((half_rows D.symm n8 tm K.half (hb _ _ (D.lead t)).1 oneF tameF nf hR (mem_half.2 ⟨hf.foll, h⟩) pend).resolve_right fun h => by linarith [h.1])
    · exact .inr ((half_rows D n8 tm K.half' (hb _ _ (D.lead' t)).1 oneF tameF nf hR (mem_half.2 ⟨hf.foll, h⟩) pend).resolve_right fun h => by linarith [h.1])
  rcases k1 with h1 | ⟨h1, h1'⟩ <;> rcases k2 with h2 | ⟨h2, h2'⟩
  · rcases col with h | h
    · exact left h1 (.inl h) hE
    · exact right h2 (.inl h) hE
  · rcases col with h | h
    · exact left h1 (.inl h) hE
    · exact left h1 (.inr ⟨h, by linarith, by linarith⟩) hE
  · rcases col with h | h
    · exact right h2 (.inr ⟨h, by linarith, by linarith⟩) hE
    · exact right h2 (.inl h) hE
  · rcases some with h | h <;> linarith

/-! ## The colour of the pending follower comes after that of the others -/

/-- **Case A2.1, even `n ≥ 8`: over in time, or the colour of `f` comes after that of the others**, and then the target of `f` is at or under its row under `R`, the row of the others under `X`; the leader of
the half of `f` is, place and target, more than `3/4` above `R`; and no leader is under `R`. -/
theorem over_or_aloneAfter (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' t)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (hfa : w.1.col f ≠ a)
    (one : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) (tame : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Tame {f} w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i))
    (nf : |gap w.1.col (plc r α c t) X f| ≤ 1 / 4) (hP : Present r α c l l')
    (far : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) (hE : r.EpochsBetween (J + N + 5) t T) :
    (∃ u ≤ T, Over r α c u) ∨ (rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col f) ∧ (tgt r α c t f).2 ≤ rowOf w.1.col (row X (rk (palette w.1.col) a)) f ∧
      (∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t f).1 ∧ row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t p).2 ∧
        row X (rk (palette w.1.col) a) + 3 / 4 < (tgt r α c t p).2) ∧
      ∀ β p, Leads (plc r α c t) β p → row X (rk (palette w.1.col) a) ≤ (plc r α c t p).2) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  right
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have sink := K.loose.sink f hf
  have oneF : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → w.1.col i = a := fun i h1 h2 => one i h1 (inner_of tm h2)
  have tameF : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → Tame {f} w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i) := fun i h1 h2 => tame i h1 (inner_of tm h2)
  obtain ⟨j, hj, -, -, hj'⟩ := SevenHaltSix.foll_ne tm (by omega) D.even f f f
  have ha : a ∈ palette w.1.col := by rw [← oneF j hj hj']; exact mem_palette w.1.col j
  have lt : rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col f) := by
    rcases lt_trichotomy (rk (palette w.1.col) (w.1.col f)) (rk (palette w.1.col) a) with h | h | h
    · exact absurd (over_of_aloneFirst D n8 hF hH hN hJ K hb hf rest one tame nf hP far h hE) hO
    · exact absurd (rk_inj (mem_palette w.1.col f) ha h) hfa
    · exact h
  have lt' : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast lt
  have rf : (rk (palette w.1.col) (w.1.col f) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have ra : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos ha
  have f1 := abs_le.1 nf
  have f2 : gap w.1.col (plc r α c t) X f = (plc r α c t f).2 - rowOf w.1.col X f := rfl
  have f3 : rowOf w.1.col X f = X - (rk (palette w.1.col) (w.1.col f) + 1 / 2) := rfl
  have fdep := depth O (D.inner 0 hf) t (epochs_le hE)
  have pend : (tgt r α c t f).2 < (plc r α c t f).2 := by linarith [f1.1]
  -- the state is not `Barred`
  have bar : ¬ SevenLastPending.Barred r α c l l' {f} X (plc r α c t) t := fun bar => by
    refine hO (SevenLastPending.over_of_far (M := {f}) (D₀ := (palette w.1.col).card + 1) (Ξ := X) D (by omega) hF hH hN (by linarith) hb (fun i hi => by rw [Finset.mem_singleton.1 hi]; exact hf)
      (by simpa using crowd_eight (t := t) D n8 f f) (fun i hi hi' => ?_) bar (Finset.mem_singleton_self f) ?_ (fun i hi => ?_) (fun i hi => ?_) hE)
    · have h := tame i (by simpa using hi) hi'
      rw [rest i (by simpa using hi) hi']; exact ⟨h, h⟩
    · exact (by linarith : (3 : ℝ) / 4 ≤ -((tgt r α c t f).2 - rowOf w.1.col X f)).trans (neg_le_abs _)
    · rw [Finset.mem_singleton.1 hi]
      exact abs_le.2 ⟨by linarith [f1.1], by linarith⟩
    · rw [Finset.mem_singleton.1 hi]
      constructor <;> linarith [f1.2]
  have rows : ∀ i, i ∉ ({f} : Finset (Fin w.1.n)) → Inner w.1.n (plc r α c t i).1 → rowOf w.1.col X i = row X (rk (palette w.1.col) a) := fun i hi hi' => by
    unfold rowOf; rw [one i (by simpa using hi) hi']
  obtain ⟨R, hR⟩ : ∃ R, R = row X (rk (palette w.1.col) a) := ⟨_, rfl⟩
  have eR : R = X - (rk (palette w.1.col) a + 1 / 2) := hR
  have eB : rowOf w.1.col R f = R - (rk (palette w.1.col) (w.1.col f) + 1 / 2) := rfl
  rw [← hR] at rows ⊢
  have k1 := kept_rows D.symm n8 tm K.half oneF tameF nf hR
  have k2 := kept_rows D n8 tm K.half' oneF tameF nf hR
  -- no leader is under `R`
  have up : ∀ β p, Leads (plc r α c t) β p → R ≤ (plc r α c t p).2 := fun β p hp => by
    by_contra h
    have h := not_le.1 h
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have h1 := (k1.resolve_left fun h' => by linarith [h'.1]).2
      exact bar (.inr (.inl ⟨hP, .inl ⟨fun i hi hi' => by rw [rows i hi hi']; exact h, fun i hi hi' => by rw [rows i hi hi']; linarith⟩⟩))
    · have h1 := (k2.resolve_left fun h' => by linarith [h'.1]).2
      exact bar (.inr (.inl ⟨hP, .inr ⟨fun i hi hi' => by rw [rows i hi hi']; exact h, fun i hi hi' => by rw [rows i hi hi']; linarith⟩⟩))
  -- the way of `f` meets its row under `R`
  have cross : (tgt r α c t f).2 ≤ rowOf w.1.col R f := by
    rcases SevenLastPending.cross_of (A := R) (B := rowOf w.1.col R f) (fun h => bar (.inr (.inr ⟨f, by simp, fun k hk hk' => by rw [rows k hk hk']; exact h⟩))) sink with ⟨h, -⟩ | ⟨-, h⟩
    · linarith [f1.2]
    · exact h
  refine ⟨lt, cross, ?_, up⟩
  rcases SevenLastCaseOne.half_own D (plc r α c t f).1 with h | h
  · have h1 := (half_rows D.symm n8 tm K.half (hb _ _ (D.lead t)).1 oneF tameF nf hR (mem_half.2 ⟨hf.foll, h⟩) pend).resolve_right fun ⟨_, h'⟩ => by
      rcases h' with h' | h'
      · linarith
      · linarith [up _ _ (D.lead t)]
    exact ⟨b, l, D.lead t, h, k1.resolve_right fun h' => by linarith [h'.1]⟩
  · have h1 := (half_rows D n8 tm K.half' (hb _ _ (D.lead' t)).1 oneF tameF nf hR (mem_half.2 ⟨hf.foll, h⟩) pend).resolve_right fun ⟨_, h'⟩ => by
      rcases h' with h' | h'
      · linarith
      · linarith [up _ _ (D.lead' t)]
    exact ⟨b', l', D.lead' t, h, k2.resolve_right fun h' => by linarith [h'.1]⟩

/-! ## The reduction -/

/-- **`SevenLastFarAlone.over_or_left_far` with less of A2.1**, every even `n ≥ 8`.  From `LooseOrder`, in time the start is over, or there is a first last step `t` with moves pending, and one of these is
true.
* (A1) as before.
* (A2.1) as before, **and the colour `a` of the other followers comes before that of `f`**; with `R` the row of `a` under `X`, the target of `f` is at or under the row of `f` under `R`, the leader of the half
  of `f` is, place and target, more than `3/4` above `R`, and no leader is under `R`.
* (B), (C), (D) as before. -/
theorem over_or_left_high (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : LooseOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastSixAway.leftEpochs6 w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + aloneEpochs J N (SevenStartEnds.size δ w.1) +
      aloneEpochs J N (SevenStartEnds.size δ w.1) +
      (aloneEpochs J N (SevenStartEnds.size δ w.1) + aloneEpochs J N (SevenStartEnds.size δ w.1)) + (J + N + 5)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ Loose r α c b b' l l' t ∧
      ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → LooseOrder r α c b b' l l' t) ∧ tgt r α c t ≠ plc r α c t ∧
      ((∃ β q X, Leads (plc r α c t) β q ∧ offs β (plc r α c t q).1 < 0 ∧ (tgt r α c t q).1 = β ∧
          (∀ i, Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = 0) ∧
          ∀ i j, Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → tgt r α c t i ≠ plc r α c t i → tgt r α c t j ≠ plc r α c t j → i = j) ∨
        (∃ β p f X a, Leads (plc r α c t) β p ∧ r.Looks t p ∧ (∀ β q, Leads (plc r α c t) β q → (plc r α c t q).1 = β ∧ (tgt r α c t q).1 = β) ∧
          Inner w.1.n (plc r α c t f).1 ∧ tgt r α c t f ≠ plc r α c t f ∧ (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) ∧
          (∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) ∧ Present r α c l l' ∧
          (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → w.1.col i = a ∧ Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i)) ∧
          rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col f) ∧ (tgt r α c t f).2 ≤ rowOf w.1.col (row X (rk (palette w.1.col) a)) f ∧
          (∃ β q, Leads (plc r α c t) β q ∧ Own β (plc r α c t f).1 ∧ row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t q).2 ∧
            row X (rk (palette w.1.col) a) + 3 / 4 < (tgt r α c t q).2) ∧
          ∀ β q, Leads (plc r α c t) β q → row X (rk (palette w.1.col) a) ≤ (plc r α c t q).2) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        (∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j) ∨
        ∃ g f a X, SevenLooseCut.Called r α c t g ∧ Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧ SevenLastFalls.Views w.1.col (plc r α c t) g a X ∧
          SevenLastSixAway.Remains r α c l l' f g a X t) := by
  obtain ⟨T', E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  rcases SevenLastFarAlone.over_or_left_far D (by omega) hF hH hN hJ K E₁ with ⟨u, hu, h⟩ | ⟨t, t1, t2, hL, first, S, LO, h0, h⟩
  · exact .inl ⟨u, hu.trans hT, h⟩
  rcases h with h | ⟨β, p, f, X, hp, hl, hb, hf, hft, rest, ⟨c', hc', hX⟩, hP, far, one, fit⟩ | h
  · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, .inl h⟩
  · have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
    obtain ⟨j, hj, -, -, hj'⟩ := SevenHaltSix.foll_ne tm (by omega) D.even f f f
    have hji := inner_of tm hj'
    have nf : |gap w.1.col (plc r α c t) X f| ≤ 1 / 4 := by rw [← lev_gap]; exact final_near hX hf (ne_of tm hf.foll hp)
    have K' := LO fun β p h => by rw [(hb β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
    have one' : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → w.1.col i = w.1.col j := fun i h1 h2 => (one i h1 h2).2 j hj hji
    rcases over_or_aloneAfter D n8 hF hH hN hJ K' hb hf rest (Ne.symm (one j hj hji).1) one' (fun i h1 h2 => tame_fit (fit i h1 h2)) nf hP far (epochs_earlier t2 E₂) with h | h
    · exact .inl h
    · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0,
        .inr (.inl ⟨β, p, f, X, w.1.col j, hp, hl, hb, hf, hft, rest, ⟨c', hc', hX⟩, hP, fun i h1 h2 => ⟨one' i h1 h2, fit i h1 h2⟩, h⟩)⟩
  · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, .inr (.inr h)⟩

end SevenLastAloneHigh

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
