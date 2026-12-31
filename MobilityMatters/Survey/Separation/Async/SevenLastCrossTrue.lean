module

public import MobilityMatters.Survey.Separation.Async.SevenLastCrossLow

@[expose] public section

/-!
# Even teams, a last step with one follower pending: the true colour

Hub task 7710, after 7704 (`SevenLastCrossLow.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in
the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  Even teams with `n ≥ 8`; `n = 6` is not treated.

In case D of `SevenLastPending.over_or_left` a follower `g` is called at the first last step `t` after `s`, all leaders are on their base columns with their targets, and all followers beside one, `f`, rest.
`g` reads the level `X` and takes the colour `a` for its own; all followers beside `f` and `g` have the colour `a`, and `R` is the row of `a` under `X`.  `SevenLastCrossLow.lean` left (D1), the true
reading (`a` is the colour of `g`), and (D2), one foreign state.

## Results

1. **True reading, closed if `f` has no old target at `s`, or looks between `s` and `t`** (`over_of_true_cross`): the start is over in time.  This is the whole of (D1) as `SevenLastCross.true_narrow` states it.
2. **From `LooseOrder` with no old target of a follower, case D is closed in full** (`over_or_left_true_of_still`): the start is over in time, or the last step is one of the cases A, B and C.
3. **From every `LooseOrder`** (`over_or_left_true`, the new version of `SevenLastCrossLow.over_or_left_low`): in case D `f` now always has a target that it had at `s` already, and did not look since.
   **So without `still` the true reading does not disappear**: it is left for such an old target.  If `f` has the lower rank, no leader is then more than `3/4` above `R`.  (D2) is left as it was.

## Why

Two colours are present, `f` has rank 1 and the others have rank 2 (`true_narrow`), so the row of the colour of `f` under any level is one higher than that of `a`.

* **A leader is high** (`half_high`).  At the last *Look* of `f` before `t` the leader of its half was under the level that `f` read; so at `t` it is under `R` or more than `3/4` above it
  (`SevenLastCrossLow.lead_not_flat`, which does not use what `g` reads).  Under `R` it would be under all the others, which `Crosses` excludes (`SevenLastCross.under_all`).
* **A high leader stays away from `R`** (`Veer`, `Veer.next`).  Call it `l'`.  Some leader has the colour of `f`, since each colour is there twice (`Team.twice`).  If it is `l'`, a final view sends it to the
  level, leaves it, or sends it to the row of its own colour, which is `R + 1` or higher (`Plain.stays_high`).  If it is only the other one, and that one is not high, it is not on its row, and no final view of
  `l'` can call it before that leader (`Plain.misplaced`).  Any other view moves `l'` level outwards.
* **`f` lands far off its row** (at least `3/4`), and stays there since nobody calls it.  From then on there is no final view (`Plain.no_final`); a service or a homecoming needs both leaders at `R`
  (`SevenLastCrossLow.shun_quiet`).  So `l'` never has a good view again (`Veer.blind`), and `SevenLastMono.blind_end` ends the start.

## Status

`D : Duo` is an admitted run of an even team with its two leaders; `O : Opn` is `D` with a frame and no `Over` up to `T`.  *Bounds* are `hF : IsFrame`, `hH : Low`, `hN`, `hJ` (lower bounds for `N`, `J`).
*Home* is `hb`: all leaders are on their base columns at `t`, with their targets there.  *Order* is `JK` (`Indoors` and `LooseOrder` at all times from `s` to `t`) and `first` (no last step from `s` to `t`, `t`
not counted).  *True* is `V : Views` (what `g` reads) and `hag` (`a` is the colour of `g`).  *From* is `from_s`: `f` has no old target at `s`, or looks between `s` and `t`.  Every time bound is a number
of epochs `hE`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_left_true_of_still`** | `D`, `8 ≤ n`, Bounds, `K : LooseOrder` at `s`, `still` (no follower has an old target at `s`), `hE` (`leftEpochs` epochs up to `T`): over, or A, B or C | PROVED here, over time |
| **`over_or_left_true`** | the same without `still`: over, or A, B, C, or case D with an old target of `f` at `s` and no *Look* of `f` since, and then a true reading or (D2) | PROVED here, over time |
| **`over_of_true_cross`** | `D`, `8 ≤ n`, Bounds, `s ≤ t`, Order, Home, `hc` (`g` is called at `t`), `hf`, `hfg` (`f` is another follower), `rest` (all followers beside `f` rest), True, `C : Crosses`, From, `hE` | PROVED here, over time |
| **`over_of_true_one`** | `D`, `8 ≤ n`, Bounds, `K : LooseOrder` at `t`, Home, `hf`, `hfg`, `rest`, True, `C : Crosses`, `lt` (the rank of `f` is under that of `a`), `Z` (some leader is more than `3/4` above `R`), `hE` | PROVED here, over time |
| **`over_of_true_high`** | `D`, `8 ≤ n`, Bounds, Home, `hf`, `hfg`, `rest`, `sink` (the target of `f` is not above its place), True, `one` (the followers beside `f` and `g` have the colour `a`), `pres : Present`, `far` (the target of `f` is at least `3/4` under its row), `lt`, `hR` (`R` is the row of `a` under `X`), `high` (`l'`, place and target, is over `R + 3/4`), `hues` (`l'` has not the colour `a`, or `l` has not and is, place and target, under `R + 1`), `hE` | PROVED here, over time |
| `half_high` | `O`, `8 ≤ n`, `t ≤ T`, Order, `hc`, `home` (leaders on their base columns at `t`), True, `C`, `hf` (`f` in the half of `l'`), `pend` (its target is under its place), `look` (it looks between `s` and `t`) | PROVED here, over time |
| `kept_true` | `D`, `8 ≤ n`, `tm : Team`, `K : HalfKept` for `l'` at `t`, True, `one`, `hR` | PROVED here, one state |
| `Veer.next`, `Veer.shun_step`, `Veer.good_look` | `A : Veers` (what does not change), `S : Veer` at `t`, `ht : t ≤ T`; for `good_look` also `hp`, `hS`, `hT` (a leader with a good view, and its move) | PROVED here, one event |
| `Veer.keeps`, `Veer.blind` | `A`, `S`, `tu`, `hu` (`t ≤ u ≤ T`); for `blind` also `far` (`d` is at least `3/4` off) and `land` (`f` is at `d` from its row at `t`) | PROVED here, over time |
| `Veer.at_k`, `Veer.plain`, `Veer.no_home`, `Veer.good`, `Veer.blind_side` | `A`, `S`; for `plain` both leaders on their base columns; for `no_home` `ht`; for `good` `hp`, `hS`; for `blind_side` `h` (`l` has not the colour `a` and is under `R + 1`) | PROVED here, one state |
| `rim_step` | `D`, the state `Rim` of `l'` at `t`, no homecoming, and a good view of `l'` leaves it on its base column | PROVED here, one event |
| `Plain.k_zero`, `Plain.k_row`, `Plain.level`, `Plain.final_of_snd`, `Plain.no_final`, `Plain.rows`, `Plain.hue`, `Plain.misplaced`, `Plain.stays_high` | `S : Plain` (one view with all leaders on their base columns); the others are in the statements | PROVED here, one view |
| `closest_own`, `inland_free`, `inland_ex`, `half_exact`, `tame_true` | one view of an even team; the hypotheses are in the statements | PROVED here, one view |
| Cases A, B, C of `SevenLastPending.over_or_left` | | OPEN, not treated here |
| Case D, true reading, `f` with an old target at `s` and no *Look* since | | OPEN; does not occur from `still` |
| Case D2 (foreign reading, the same `f`, leader of its half at `R`) | | OPEN; does not occur from `still` |

`Plain`, `Veers` and `Veer` are used only inside the proofs; no main result is stated with them.  All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **A, B, C** as in `SevenLastPending.lean`: a last step of the second kind only; a leader with an old target off its base column; two or more followers with old targets.
* **Case D from a `LooseOrder` at which `f` has an old target, with no *Look* of `f` before `t`**, for both readings.  True: only `Crosses` and `true_ranks` are known, and that no leader is more than `3/4` above
  `R` if `f` has the lower rank; nothing is added if `f` has the higher rank.  Foreign: (D2) of `SevenLastCrossLow.lean`, unchanged.  Whether a run from a start comes to such a state is not decided.
* `n = 6`: with six robots there are only two followers beside `f` and `g`, and the proofs use three.
* Odd teams; a start with a leader outside; the correctness of the whole program and the headline row.

No run that is never over is excluded in the open cases, and none is given.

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

namespace SevenLastCrossTrue

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo Turn Snd)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy lev final_near)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le HalfKept)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLooseHalt (inner_of ne_of)
open SevenLastFalls (Views Lost gap_eq)
open SevenHaltSix (Rim at_home rim_base final_look final_of_good reads_of_final)
open SevenLastPending (Crosses Present Tame tame_look wild_look depth crowd_eight)
open SevenSeenService (halfOf mem_half)
open SevenLastMono (stay_or_home blind_end service_good service_home)
open SevenLastCross (half_other tgt_quiet sinks under_all gate_home)
open SevenLastCrossLow (Shun shun_next edge_next level_or_waits mix_gt mix_under high_or_sink reach_views lead_not_flat)

/-! ## One view -/

section view

variable {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β ρ X X' : ℝ} {p q f g i j k : Fin n} {a c : Fin m} {z : ℝ × ℝ}

/-- For each base some follower of the colour `a` beside `f` is closer to it than `k`. -/
def Inland (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a : Fin m) (f k : Fin n) : Prop :=
  ∀ β, Base n β → ∃ j, j ≠ f ∧ Foll n (x j).1 ∧ col j = a ∧ |(x j).1 - β| < |(x k).1 - β|

/-- **The places while all leaders are on their base columns**: all followers beside `f` have the colour `a` and are near their row under `X`; `f` has an earlier colour and is under `X`; the
follower `k` is closest to no base. -/
structure Plain (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (a : Fin m) (f k : Fin n) (X : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  n8 : 8 ≤ n
  home : ∀ b l, Leads x b l → (x l).1 = b
  one : ∀ i, i ≠ f → Foll n (x i).1 → col i = a
  tame : ∀ i, i ≠ f → Foll n (x i).1 → Tame {f} col x i (gap col x X i)
  hf : Foll n (x f).1
  low : (x f).2 < X - 1 / 4
  kf : k ≠ f
  hk : Foll n (x k).1
  inl : Inland x col a f k
  lt : rk (palette col) (col f) < rk (palette col) a
  pres : ∀ β p, Leads x β p → ∃ f, Foll n (x f).1 ∧ col f = col p

/-- The closest one to a base among the followers of the colour `a` beside `f` stands in the half of this base. -/
theorem closest_own (h : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (one : ∀ i, i ≠ f → Foll n (x i).1 → col i = a) (hb : Base n β) (hj : Foll n (x j).1)
    (hcl : ∀ k, k ≠ f → Foll n (x k).1 → col k = a → |(x j).1 - β| ≤ |(x k).1 - β|) : Own β (x j).1 := by
  by_contra hno
  obtain ⟨k, hk, kf, -⟩ := half_other h ho n8 hb f f
  obtain ⟨k1, k2⟩ := mem_half.1 hk
  exact absurd (hcl k kf k1 (one k kf k1)) (not_le.2 (SevenOwnRank.own_closer h ho hb k1 hj k2 hno))

theorem inland_free (one : ∀ i, i ≠ f → Foll n (x i).1 → col i = a) (kf : k ≠ f) (hk : Foll n (x k).1) (H : Inland x col a f k) : ¬ SevenLastPending.First {f} col x k := by
  rintro ⟨β, p, hp, -, h⟩
  obtain ⟨j, jf, hj, jc, hlt⟩ := H β hp.1
  exact absurd (h j (by simpa using jf) hj (jc.trans (one k kf hk).symm)) (not_le.2 hlt)

namespace Plain

variable (S : Plain x col e a f k X)
include S

theorem k_zero : gap col x X k = 0 := (S.tame k S.kf S.hk).free (inland_free S.one S.kf S.hk S.inl)

theorem k_row : (x k).2 = row X (rk (palette col) a) := by
  have h := S.k_zero
  rw [gap_eq, S.one k S.kf S.hk] at h
  unfold row; linarith

/-- A final view has the level `X`. -/
theorem level (hp : Leads x β p) (hI : InFinal n (palette col) (seenBy col x p c) X') : X' = X := by
  by_contra hne
  have h1 : gap col x X' k ≠ 0 := by rw [SevenHaltSix.gap_shift (Ξ := X), S.k_zero, zero_sub]; exact neg_ne_zero.2 (sub_ne_zero.2 hne)
  obtain ⟨β', hβ, hcl, -⟩ := (reads_of_final S.tm hp hI).1 k S.hk h1
  obtain ⟨j, jf, hj, jc, hlt⟩ := S.inl β' hβ
  exact absurd (hcl j hj (jc.trans (S.one k S.kf S.hk).symm)) (not_le.2 hlt)

/-- **A good view is final** while some leader is not on the row of the others. -/
theorem final_of_snd (hq : Leads x b q) (off : (x q).2 ≠ row X (rk (palette col) a)) (hp : Leads x β p) (hS : Snd col x p) :
    ∃ c ∈ palette col, InFinal n (palette col) (seenBy col x p c) X := by
  have key : ∃ c ∈ palette col, ∃ X', InFinal n (palette col) (seenBy col x p c) X' := by
    obtain ⟨c, hc, -, Y, hY | hY⟩ := id hS
    swap
    · exact ⟨c, hc, Y, hY⟩
    have good : ∀ i, Foll n (x i).1 → (x i).2 = Y ∨ gap col x Y i = 0 := fun i hi => service_good S.tm hp hY hi fun b q hq _ => S.home b q hq
    have e1 : (x q).2 = Y := congrArg Prod.snd (service_home S.tm hp hY hq (S.home b q hq))
    have k0 : gap col x Y k = 0 := (good k S.hk).resolve_left fun h => off (e1.trans (h.symm.trans S.k_row))
    obtain rfl : Y = X := by
      have := S.k_zero
      rw [gap_eq] at this k0; linarith
    refine final_of_good S.tm S.home (Ξ := Y) (fun i hi => ?_) hp hS
    rcases good i hi with h | h
    · exfalso
      by_cases hif : i = f
      · subst hif; linarith [S.low]
      · have h1 := (abs_le.1 (S.tame i hif hi).1).2
        have h2 : (1 : ℝ) ≤ rk (palette col) (col i) := by exact_mod_cast rk_pos (mem_palette col i)
        rw [gap_eq] at h1; linarith
    · rw [h, abs_zero]; norm_num
  obtain ⟨c, hc, X', hI⟩ := key
  obtain rfl := S.level hp hI
  exact ⟨c, hc, hI⟩

/-- No final view while `f` is far off its row. -/
theorem no_final (far : 3 / 4 ≤ |gap col x X f|) (hp : Leads x β p) : ¬ InFinal n (palette col) (seenBy col x p c) X := fun hI => by
  have h := final_near hI (inner_of S.tm S.hf) (ne_of S.tm S.hf hp)
  rw [lev_gap] at h; linarith

theorem rows : row X (rk (palette col) a) + 1 ≤ row X (rk (palette col) (col f)) := by
  have : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast S.lt
  unfold row; linarith

/-- A leader has the colour `a` or that of `f`. -/
theorem hue (hp : Leads x β p) : col p = a ∨ col p = col f := by
  obtain ⟨j, hj, hc⟩ := S.pres β p hp
  by_cases h : j = f
  · exact .inr (by rw [← hc, h])
  · exact .inl (by rw [← hc]; exact S.one j h hj)

/-- **The other leader has no final view while a leader of the colour of `f` is under the row of this colour.** -/
theorem misplaced (hq : Leads x b q) (hqp : q ≠ p) (hc : col q = col f) (under : (x q).2 < row X (rk (palette col) (col f))) (hp : Leads x β p) :
    ¬ InFinal n (palette col) (seenBy col x p c) X := by
  intro hI
  have h := SevenSeenOver.home_place S.tm (fun j hj => ne_of S.tm hj hp) hI hq (S.home b q hq)
  rw [ite_eq_right hqp, hc] at h
  have h1 : row X (rk (palette col) (col f)) ≤ X := by
    have : (0 : ℝ) ≤ rk (palette col) (col f) := Nat.cast_nonneg _
    unfold row; linarith
  rcases h with ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
  · linarith
  · linarith
  · linarith
  · exact h f S.hf (by rw [ite_eq_right (ne_of S.tm S.hf hp)])

/-- **A final view does not bring a leader of the colour of `f` down to the row of the others**: only `f` can call it. -/
theorem stays_high (hp : Leads x b p) (hc : col p ≠ a) (high : row X (rk (palette col) a) + 3 / 4 < (x p).2) (hT : Turn col x p ρ z) (hW : ¬ ∃ H, WaitX x H)
    (hcp : c ∈ palette col) (hI : InFinal n (palette col) (seenBy col x p c) X) : row X (rk (palette col) a) + 3 / 4 < z.2 := by
  have h := S.tm
  have hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1 := fun β q hq => by
    rw [S.home β q hq]
    unfold Outside
    split_ifs with hb
    · rw [hb, abs_zero]; norm_num
    · rw [sub_self, mul_zero]; exact lt_irrefl _
  have hH : ¬ ∃ H, HomeX x H := by
    rintro ⟨H, -, -, β, q, hq, hne⟩
    exact hne (S.home β q hq)
  have ra : (1 : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast rk_pos (mem_palette col f)
  have rows := S.rows
  have top : row X (rk (palette col) (col f)) ≤ X := by unfold row; linarith
  obtain ⟨zt, s, b0, b1, hz, -, hcase⟩ := SevenSeenOver.lead_go h S.even hp hT hH hW hin hcp hI ⟨k, S.hk, S.k_zero⟩
  suffices h1 : row X (rk (palette col) a) + 3 / 4 < zt.2 by
    rw [hz]; exact mix_gt high h1 b0 b1
  rcases hcase with ⟨h1 | ⟨b', l', hl', -, hab⟩, rfl⟩ | ⟨-, -, ⟨j, hj, hF, h2⟩ | ⟨-, ⟨h2, -⟩ | ⟨h2, -⟩⟩⟩
  · exact absurd (S.home b p hp) h1
  · obtain ⟨j, hj, hc'⟩ := S.pres b' l' hl'
    exact absurd hc' (hab j hj)
  · by_cases jf : j = f
    · rw [h2, jf]; show _ < row X (rk (palette col) (col f)); linarith
    exfalso
    have jc := S.one j jf hj
    have j0 : gap col x X j ≠ 0 := by rcases hF with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
    rcases hF with ⟨o1, -⟩ | ⟨o1, h3⟩
    · obtain ⟨β', q, hq, hqc, hcl⟩ := (S.tame j jf hj).2 j0
      have o2 := closest_own h S.even S.n8 S.one hq.1 hj fun k kf hk kc => hcl k (by simpa using kf) hk (kc.trans jc.symm)
      obtain rfl := own_unique hp.1 hq.1 (h.onCol hj) o1 o2
      obtain rfl := h.lead_one hp hq
      exact hc (hqc.trans jc)
    · obtain ⟨β', hβ, hcl, ht⟩ := (reads_of_final h hp hI).1 j hj j0
      have o2 := closest_own h S.even S.n8 S.one hβ hj fun k _ hk kc => hcl k hk (kc.trans jc.symm)
      rcases ht with ⟨h4, -⟩ | ⟨-, h4⟩
      · rw [h3] at h4; norm_num at h4
      · exact h4 o2
  · rw [h2]; exact high
  · rw [h2]; linarith

end Plain

/-- What a true reading of `g` says about each follower beside `f`, `g` too. -/
theorem tame_true (V : Views col x g a X) (hag : a = col g) (one : ∀ i, i ≠ f → i ≠ g → Foll n (x i).1 → col i = a) (hif : i ≠ f) (hi : Foll n (x i).1) :
    Tame {f} col x i (gap col x X i) := by
  by_cases hig : i = g
  · subst hig
    have e1 : (x i).2 - row X (rk (palette col) a) = gap col x X i := by rw [hag]; rfl
    have h := V.own
    rw [e1] at h
    refine ⟨h.1, fun h0 => ?_⟩
    obtain ⟨β, p, hp, hc, -, H⟩ := h.2 h0
    refine ⟨β, p, hp, hc.trans hag, fun k _ hk hkc => ?_⟩
    by_cases hki : k = i
    · rw [hki]
    · exact H k hki hk (hkc.trans hag.symm)
  · obtain ⟨h1, h2⟩ := V.others i hig hi
    refine ⟨h1, fun h0 => ?_⟩
    obtain ⟨β, p, hp, hc, -, H, H'⟩ := h2 h0
    refine ⟨β, p, hp, hc, fun k _ hk hkc => ?_⟩
    by_cases hkg : k = g
    · rw [hkg]; exact H' (one i hif hig hi).symm
    · exact H k hkg hk hkc

/-- **In each half some follower beside `f` and `ν` is exactly on the row**, if `ν` is the nearest one of the half. -/
theorem half_exact (h : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (one : ∀ i, i ≠ f → Foll n (x i).1 → col i = a)
    (tame : ∀ i, i ≠ f → Foll n (x i).1 → Tame {f} col x i (gap col x X i)) (hb : Base n b) {ν : Fin n} (hν : ν ∈ halfOf x b)
    (near : ∀ j ∈ halfOf x b, j ≠ ν → |(x ν).1 - b| < |(x j).1 - b|) :
    ∃ u ∈ halfOf x b, u ≠ ν ∧ u ≠ f ∧ (x u).2 = row X (rk (palette col) a) := by
  obtain ⟨j, u, hj, hu, jf, uf, uν, hlt⟩ : ∃ j u, j ∈ halfOf x b ∧ u ∈ halfOf x b ∧ j ≠ f ∧ u ≠ f ∧ u ≠ ν ∧ |(x j).1 - b| < |(x u).1 - b| := by
    by_cases hf : ν = f
    · obtain ⟨i, hi, hif, -⟩ := half_other h ho n8 hb f f
      obtain ⟨i', hi', hif', hii⟩ := half_other h ho n8 hb f i
      rcases lt_trichotomy |(x i).1 - b| |(x i').1 - b| with hc | hc | hc
      · exact ⟨i, i', hi, hi', hif, hif', hf ▸ hif', hc⟩
      · exact absurd (SevenHaltSix.only_one h ho hb (mem_half.1 hi').1 (mem_half.1 hi).1 hc.ge hc.le) hii
      · exact ⟨i', i, hi', hi, hif', hif, hf ▸ hif, hc⟩
    · obtain ⟨u, hu, uf, uν⟩ := half_other h ho n8 hb f ν
      exact ⟨ν, u, hν, hu, hf, uf, uν, near u hu uν⟩
  obtain ⟨u1, u2⟩ := mem_half.1 hu
  obtain ⟨j1, -⟩ := mem_half.1 hj
  refine ⟨u, hu, uν, uf, ?_⟩
  have u0 : gap col x X u = 0 := (tame u uf u1).free <| by
    rintro ⟨β, p, hp, -, hcl⟩
    have o := closest_own h ho n8 one hp.1 u1 fun k kf hk kc => hcl k (by simpa using kf) hk (kc.trans (one u uf u1).symm)
    obtain rfl := own_unique hp.1 hb (h.onCol u1) o u2
    exact absurd (hcl j (by simpa using jf) j1 ((one j jf j1).trans (one u uf u1).symm)) (not_le.2 hlt)
  rw [gap_eq, one u uf u1] at u0
  unfold row; linarith

/-- Some follower is closest to no base, `f` left out of account. -/
theorem inland_ex (h : Team x col e) (ho : ¬ Odd n) (one : ∀ i, i ≠ f → Foll n (x i).1 → col i = a) (C : SevenLastPending.Crowd {f} x) :
    ∃ k, k ≠ f ∧ Foll n (x k).1 ∧ Inland x col a f k := by
  obtain ⟨k, kM, hk, H⟩ := SevenLastCross.free_both C h ho
  refine ⟨k, by simpa using kM, hk, fun β hβ => ?_⟩
  obtain ⟨j, jM, hj, hlt⟩ := H β hβ
  have jf : j ≠ f := by simpa using jM
  exact ⟨j, jf, hj, one j jf hj, hlt⟩

end view

/-! ## The state that lasts -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X R D₀ d : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g k : Fin w.1.n} {a : Fin w.1.m}
  {s t T J N : ℕ} {x₀ : Fin w.1.n → ℝ × ℝ}

/-- What does not change. -/
structure Veers (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' f k : Fin w.1.n) (a : Fin w.1.m) (X R D₀ d : ℝ)
    (x₀ : Fin w.1.n → ℝ × ℝ) (T : ℕ) : Prop where
  O : Opn r α c e b b' l l' T
  n8 : 8 ≤ w.1.n
  tm₀ : Team x₀ w.1.col e
  hf : Inner w.1.n (plc r α c 0 f).1
  hk : Inner w.1.n (plc r α c 0 k).1
  kf : k ≠ f
  one : ∀ i, i ≠ f → Inner w.1.n (plc r α c 0 i).1 → w.1.col i = a
  inl : Inland x₀ w.1.col a f k
  lt : rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) a
  pres : Present r α c l l'
  hR : R = row X (rk (palette w.1.col) a)
  hd : -D₀ ≤ d

/-- **What lasts**: the followers beside `f` are near their row under `X`, and `f` keeps what it read; the leader `l'` is away from the row `R` (`Shun`); and `l'` has the colour of `f`, or the other
leader has it and is, place and target, under `R + 1`. -/
structure Veer (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) (a : Fin w.1.m) (X R D₀ d : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (t : ℕ) : Prop where
  tame : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Tame {f} w.1.col x₀ i (gap w.1.col (plc r α c t) X i) ∧ Tame {f} w.1.col x₀ i ((tgt r α c t i).2 - rowOf w.1.col X i)
  lost : Lost w.1.col f d ((tgt r α c t f).2 - rowOf w.1.col X f)
  low : (plc r α c t f).2 < X - 1 / 4 ∧ (tgt r α c t f).2 < X - 1 / 4
  floor : -D₀ - 1 / 2 ≤ gap w.1.col (plc r α c t) X f
  rim : Rim r α c b l t
  rim' : Rim r α c b' l' t
  shun : Shun r α c b b' l l' R t
  edge : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1
  hues : w.1.col l' ≠ a ∨ (w.1.col l ≠ a ∧ (plc r α c t l).2 < R + 1 ∧ (tgt r α c t l).2 < R + 1)

/-- A leader keeps its rim if a good view leaves it on its base column. -/
theorem rim_step (D : Duo r α c e b b' l l') (R₁ : Rim r α c b' l' t) (hH : ¬ ∃ H, HomeX (plc r α c t) H)
    (good : r.Looks t l' → Snd w.1.col (plc r α c t) l' → (tgt r α c (t + 1) l').1 = b') : Rim r α c b' l' (t + 1) := by
  by_cases hS : Snd w.1.col (plc r α c t) l'
  swap
  · exact SevenLastMono.rim_quiet D R₁ ⟨hH, hS⟩
  obtain ⟨R1, R2, R3⟩ := R₁
  have z : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' l' hS) R1
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, hT⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    unfold Rim
    rw [e2, e3, z]
    refine ⟨by nlinarith, R2, fun h3 => ?_⟩
    by_contra h4
    have h5 : offs b' (tgt r α c t l').1 = 0 := le_antisymm (not_lt.1 h4) R2
    rw [h5] at h3; simp at h3
  · unfold Rim
    rw [e2, good hl hS, z, offs_base D.b0']
    exact ⟨le_rfl, le_rfl, id⟩

namespace Veer

variable (A : Veers r α c b b' e l l' f k a X R D₀ d x₀ T) (S : Veer r α c b b' l l' f a X R D₀ d x₀ t)
include A S

/-- The follower `k` is exactly on the row. -/
theorem at_k : (plc r α c t k).2 = R := by
  have D := A.O.duo
  have hk := (D.inner t A.hk)
  have k0 := (S.tame k A.kf hk).1.free fun ⟨β, p, hp, h1, h⟩ => by
    obtain ⟨j, jf, hj, jc, hlt⟩ := A.inl β hp.1
    exact absurd (h j (by simpa using jf) hj (jc.trans (A.one k A.kf A.hk).symm)) (not_le.2 hlt)
  rw [gap_eq, A.one k A.kf A.hk] at k0
  rw [A.hR]; unfold row; linarith

theorem plain (h1 : offs b (plc r α c t l).1 = 0) (h2 : offs b' (plc r α c t l').1 = 0) : Plain (plc r α c t) w.1.col e a f k X := by
  have D := A.O.duo
  have K := at_home (Ξ := X) (K := fun _ _ => True) D (fun _ _ => ⟨trivial, trivial⟩) h1 h2
  have back : ∀ {j}, Foll w.1.n (plc r α c t j).1 → Foll w.1.n (x₀ j).1 := fun hj => (A.tm₀.same_foll K.team).1 hj
  have kF := (D.inner t A.hk).foll
  refine ⟨K.team, D.even, A.n8, K.home, fun i hi hi' => A.one i hi (D.inner 0 (inner_of K.team hi')), fun i hi hi' => ?_, (D.inner t A.hf).foll, S.low.1, A.kf, kF, fun β hβ => ?_, A.lt,
    fun β p hp => ?_⟩
  · exact (S.tame i hi (inner_of K.team hi')).1.same A.tm₀ K.team (back hi')
  · obtain ⟨j, jf, hj, jc, hlt⟩ := A.inl β hβ
    refine ⟨j, jf, (A.tm₀.same_foll K.team).2 hj, jc, ?_⟩
    rw [A.tm₀.same_abs K.team hj, A.tm₀.same_abs K.team (back kF)]; exact hlt
  · obtain ⟨j, hj, hc⟩ := A.pres p ((D.third hp).imp And.right And.right)
    exact ⟨j, (D.inner t hj).foll, hc⟩

theorem no_home (ht : t ≤ T) : ¬ ∃ H, HomeX (plc r α c t) H := by
  have D := A.O.duo
  rintro ⟨H, h1, h2, -⟩
  obtain rfl : H = R := (h1 k (D.inner t A.hk)).symm.trans (at_k A S)
  obtain ⟨⟨a1, a2⟩, a3⟩ := h2 b' l' (D.lead' t)
  obtain ⟨⟨c1, c2⟩, c3⟩ := h2 b l (D.lead t)
  rcases S.shun with ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨⟨h3, -⟩, h4, -⟩ | ⟨h3, -⟩
  · linarith
  · linarith
  · refine A.O.no_wait ht ⟨H + 1 / 10, fun β p hp => ?_, fun i hi => by rw [h1 i hi]; linarith⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by linarith, by rw [c3]; linarith⟩
    · exact ⟨by linarith, by rw [a3]; linarith⟩
  · linarith

/-- A good view of a leader: both leaders are on their base columns, `l'` is high or under `R`, and the view is final with the level `X`. -/
theorem good {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    Plain (plc r α c t) w.1.col e a f k X ∧ offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 ∧
      ((R + 3 / 4 < (plc r α c t l').2 ∧ R + 3 / 4 < (tgt r α c t l').2) ∨ ((plc r α c t l').2 < R ∧ (tgt r α c t l').2 < R)) ∧
      ∃ h ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p h) X := by
  have D := A.O.duo
  have z1 : offs b (plc r α c t l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 p hS) S.rim.1
  have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' p hS) S.rim'.1
  have P := plain A S z1 z2
  have Z : (R + 3 / 4 < (plc r α c t l').2 ∧ R + 3 / 4 < (tgt r α c t l').2) ∨ ((plc r α c t l').2 < R ∧ (tgt r α c t l').2 < R) := by
    rcases S.shun with h | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ | h
    · exact .inl h
    · rw [z2] at h; norm_num at h
    · rw [z2] at h; norm_num at h
    · exact .inr h
  refine ⟨P, z1, z2, Z, P.final_of_snd (D.lead' t) ?_ hp hS⟩
  rw [← A.hR]
  rcases Z with ⟨h, -⟩ | ⟨h, -⟩
  · exact fun h' => by linarith
  · exact h.ne

/-- If the other leader has the colour of `f` and is under `R + 1`, `l'` has no good view. -/
theorem blind_side (h : w.1.col l ≠ a ∧ (plc r α c t l).2 < R + 1) : ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
  have D := A.O.duo
  obtain ⟨P, -, -, -, y, -, hI⟩ := good A S (D.lead' t) hS
  have h1 := P.rows
  rw [← A.hR] at h1
  exact P.misplaced (D.lead t) (fun h' => D.ne (by
    have h2 := P.home _ _ (D.lead t)
    rw [h', P.home _ _ (D.lead' t)] at h2; exact h2.symm)) ((P.hue (D.lead t)).resolve_left h.1) (h.2.trans_le h1) (D.lead' t) hI

/-- A good look of a leader leaves it on its base column and does not lift it. -/
theorem good_look {β : ℝ} {p : Fin w.1.n} (ht : t ≤ T) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) (hT : Turn w.1.col (plc r α c t) p (δ / α) (tgt r α c (t + 1) p)) :
    (tgt r α c (t + 1) p).1 = β ∧ (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2 := by
  obtain ⟨P, -, -, -, y, hy, hI⟩ := good A S hp hS
  have h := final_look P.tm P.even hp P.home hT (A.O.no_wait ht) hy hI ⟨k, P.hk, P.k_zero⟩
  exact ⟨h.1, h.2 P.pres⟩

/-- **One event keeps `Shun`**, good views too. -/
theorem shun_step (ht : t ≤ T) : Shun r α c b b' l l' R (t + 1) := by
  have D := A.O.duo
  have hH := no_home A S ht
  by_cases Q : SevenLastMono.Quiet r α c l l' t
  · exact shun_next A.O ht Q (D.inner t A.hk) (at_k A S).le S.edge S.shun
  obtain ⟨p, β, hp, hS⟩ : ∃ p β, Leads (plc r α c t) β p ∧ Snd w.1.col (plc r α c t) p := by
    by_contra hno
    push Not at hno
    exact Q ⟨hH, hno l b (D.lead t), hno l' b' (D.lead' t)⟩
  obtain ⟨P, z1, z2, Z, -⟩ := good A S hp hS
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, hT⟩
  · have e4 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    rcases Z with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨by rw [e4]; exact mix_gt h1 h2 b0 b1, by rw [e2]; exact h2⟩
    · exact .inr (.inr (.inr ⟨by rw [e4]; exact mix_under h1 h2 b0 b1, by rw [e2]; exact h2⟩))
  by_cases hS' : Snd w.1.col (plc r α c t) l'
  · rcases Z with ⟨h1, -⟩ | ⟨h1, -⟩
    · refine .inl ⟨by rw [e2]; exact h1, ?_⟩
      rcases S.hues with h | h
      · obtain ⟨-, -, -, -, y, hy, hI⟩ := good A S (D.lead' t) hS'
        rw [A.hR] at h1 ⊢
        exact P.stays_high (D.lead' t) h h1 hT (A.O.no_wait ht) hy hI
      · exact absurd hS' (blind_side A S ⟨h.1, h.2.1⟩)
    · exact .inr (.inr (.inr ⟨by rw [e2]; exact h1, (good_look A S ht (D.lead' t) hS' hT).2.trans_lt h1⟩))
  · rcases Z with ⟨h1, -⟩ | ⟨h1, -⟩
    · refine .inl ⟨by rw [e2]; exact h1, ?_⟩
      rcases level_or_waits D.n5 (D.lead' t) D.b0' hT (by rw [z2]; norm_num) hH (A.O.no_wait ht) hS' (D.inner t A.hk) (by rw [at_k A S]; exact h1) with h4 | ⟨h4, -⟩
      · rw [h4]; exact h1
      · rw [z2] at h4; norm_num at h4
    · exact .inr (.inr (.inr ⟨by rw [e2]; exact h1, (D.bad_mono hl ⟨hH, hS'⟩).2.trans_lt h1⟩))

/-- **One event keeps the state.** -/
theorem next (ht : t ≤ T) : Veer r α c b b' l l' f a X R D₀ d x₀ (t + 1) := by
  have D := A.O.duo
  have hH := no_home A S ht
  have C : ∀ u, SevenLastPending.Crowd {f} (plc r α c u) := fun u => by simpa using crowd_eight (t := u) D A.n8 f f
  have stay : ∀ {i}, Inner w.1.n (plc r α c t i).1 → Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) →
      tgt r α c (t + 1) i = plc r α c t i ∨ offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := stay_or_home A.O ht S.rim S.rim'
  have shift : ∀ {β i}, plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β → gap w.1.col (plc r α c (t + 1)) X i =
      gap w.1.col (plc r α c t) X i + β * ((tgt r α c t i).2 - rowOf w.1.col X i - gap w.1.col (plc r α c t) X i) := fun e1 => by
    unfold gap; rw [e1]; show _ + _ * (_ - _) - _ = _; ring
  have tameOf : ∀ (P : Plain (plc r α c t) w.1.col e a f k X) j, j ∉ ({f} : Finset _) → Foll w.1.n (plc r α c t j).1 → Tame {f} w.1.col (plc r α c t) j (gap w.1.col (plc r α c t) X j) :=
    fun P j h1 h2 => P.tame j (by simpa using h1) h2
  have lostf : Lost w.1.col f d ((tgt r α c (t + 1) f).2 - rowOf w.1.col X f) ∧ ((plc r α c (t + 1) f).2 < X - 1 / 4 ∧ (tgt r α c (t + 1) f).2 < X - 1 / 4) ∧
      -D₀ - 1 / 2 ≤ gap w.1.col (plc r α c (t + 1)) X f := by
    have low := S.low
    have fl := S.floor
    rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e2, hT⟩
    · have h1 := S.lost.close
      have h2 := A.hd
      rw [e2, shift e1]
      refine ⟨S.lost, ⟨?_, low.2⟩, ?_⟩
      · rw [e1]; exact mix_under low.1 low.2 b0 b1
      · have h3 : -D₀ - 1 / 2 ≤ (tgt r α c t f).2 - rowOf w.1.col X f := by linarith
        nlinarith [mul_nonneg b0 (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 fl)]
    · rw [e2]
      have hf := D.inner t A.hf
      rcases stay hf hT with h | ⟨z1, z2⟩
      · rw [h]
        exact ⟨by rw [← e0]; exact S.lost, ⟨low.1, low.1⟩, fl⟩
      · have P := plain A S z1 z2
        have := wild_look P.tm D.even (C t) hf.foll (by simp) hT P.home (tameOf P) (d := d) (by have := S.lost; rw [e0] at this; exact this) low.1
        exact ⟨this.1, ⟨low.1, this.2⟩, fl⟩
  refine ⟨fun i hif hi' => ?_, lostf.1, lostf.2.1, lostf.2.2, rim_step D.symm S.rim hH fun hl hS => (good_look A S ht (D.lead t) hS (D.look hl).2.2).1,
    rim_step D S.rim' hH fun hl hS => (good_look A S ht (D.lead' t) hS (D.look hl).2.2).1, shun_step A S ht, ?_, ?_⟩
  · have hi := D.inner t hi'
    obtain ⟨k1, k2⟩ := S.tame i hif hi
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · rw [e2, shift e1]
      exact ⟨k1.mix k2 b0 b1, k2⟩
    · rw [e2]
      refine ⟨k1, ?_⟩
      rcases stay hi hT with h | ⟨z1, z2⟩
      · rw [h]; exact k1
      · have P := plain A S z1 z2
        exact (tame_look P.tm D.even (C t) hi.foll (by simpa using hif) hT P.home (tameOf P)).same P.tm A.tm₀ hi.foll
  · by_cases hS : Snd w.1.col (plc r α c t) l
    · obtain ⟨-, z1, -⟩ := good A S (D.lead t) hS
      rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, -⟩
      · rw [e2, e1]
        show 2 / 5 ≤ offs b (_ + β * (_ - _)) → _
        rw [offs_mix D.b0, z1]
        intro h
        have := S.rim.2.1
        nlinarith
      · rw [e2, z1]; intro h; norm_num at h
    · exact edge_next D.symm S.edge ⟨hH, hS⟩
  · refine S.hues.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, ?_⟩
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, hT⟩
    · rw [e2, e1]; exact ⟨mix_under h2 h3 b0 b1, h3⟩
    · rw [e2]
      refine ⟨h2, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l
      · exact (good_look A S ht (D.lead t) hS hT).2.trans_lt h2
      · exact (D.symm.bad_mono hl ⟨hH, hS⟩).2.trans_lt h2

theorem keeps {u : ℕ} (tu : t ≤ u) (hu : u ≤ T) : Veer r α c b b' l l' f a X R D₀ d x₀ u := by
  induction u, tu using Nat.le_induction with
  | base => exact S
  | succ u tu ih => exact next A (ih (by omega)) (by omega)

/-- **Once `f` has landed far off its row, the leader `l'` has no good view any more.** -/
theorem blind {u : ℕ} (far : 3 / 4 ≤ |d|) (land : gap w.1.col (plc r α c t) X f = d) (tu : t ≤ u) (hu : u ≤ T) : ¬ Snd w.1.col (plc r α c u) l' := by
  have D := A.O.duo
  have key : Lost w.1.col f d (gap w.1.col (plc r α c u) X f) := by
    induction u, tu using Nat.le_induction with
    | base => exact .inl land
    | succ u tu ih =>
      rcases D.one u f with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
      · have e3 : gap w.1.col (plc r α c (u + 1)) X f = gap w.1.col (plc r α c u) X f + β * ((tgt r α c u f).2 - rowOf w.1.col X f - gap w.1.col (plc r α c u) X f) := by
          unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
        rw [e3]; exact (ih (by omega)).mix (keeps A S tu (by omega)).lost b0 b1
      · rw [e2]; exact ih (by omega)
  intro hS
  obtain ⟨P, -, -, -, y, -, hI⟩ := good A (keeps A S tu hu) (D.lead' u) hS
  exact P.no_final (key.far far) (D.lead' u) hI

end Veer

/-! ## The true reading at the first last step -/

/-- **A true reading, one leader high for ever: the start is over in time.**  All leaders are on their base columns with their targets there; the followers beside `f` have the colour `a` and rest; `g` reads the
level `X` with its true colour `a`; `f` has an earlier colour, and its target is at least `3/4` under its row.  The leader `l'` is, place and target, more than `3/4` above the row `R` of `a`; and `l'` has
the colour of `f`, or the other leader has it and is, place and target, under `R + 1`. -/
theorem over_of_true_high (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1) (hfg : f ≠ g)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (sink : (tgt r α c t f).2 ≤ (plc r α c t f).2)
    (V : Views w.1.col (plc r α c t) g a X) (hag : a = w.1.col g) (one : ∀ i, i ≠ f → i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) (pres : Present r α c l l')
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
  have one' : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → w.1.col i = a := fun i h1 h2 => by
    by_cases h : i = g
    · rw [h, hag]
    · exact one i h1 h h2
  have oneF : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → w.1.col i = a := fun i h1 h2 => one' i h1 (inner_of tm h2)
  have f1 := abs_le.1 (V.others f hfg hf.foll).1
  have fdep := depth O (D.inner 0 hf) t hT
  have f2 : gap w.1.col (plc r α c t) X f = (plc r α c t f).2 - rowOf w.1.col X f := rfl
  have f3 := f1.2
  rw [gap_eq] at f3
  obtain ⟨k, kf, hk, inl⟩ := inland_ex tm D.even oneF (by simpa using crowd_eight (t := t) D n8 f f)
  obtain ⟨d, hd⟩ : ∃ d, d = (tgt r α c t f).2 - rowOf w.1.col X f := ⟨_, rfl⟩
  have A : Veers r α c b b' e l l' f k a X R ((palette w.1.col).card + 1) d (plc r α c t) T :=
    ⟨O, n8, tm, D.inner 0 hf, D.inner 0 (inner_of tm hk), kf, fun i h1 h2 => one' i h1 (D.inner t h2), inl, lt, pres, hR, by rw [hd]; linarith [f1.1]⟩
  have base : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1 := fun h2 => by
    rw [(hb _ _ (D.lead t)).1, offs_base D.b0] at h2; norm_num at h2
  have S : Veer r α c b b' l l' f a X R ((palette w.1.col).card + 1) d (plc r α c t) t := by
    refine ⟨fun i hi hi' => ?_, .inl hd.symm, ⟨by linarith, by linarith⟩, by linarith [f1.1], rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2,
      rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2, .inl high, base, hues⟩
    have h1 := tame_true V hag (fun i h1 h2 h3 => one i h1 h2 (inner_of tm h3)) hi hi'.foll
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
  refine blind_end O hB hrel (N := N) (by linarith) (D.inner 0 hki) (F := X - 2 * (palette w.1.col).card - 2) (y := rowOf w.1.col X k) J v Sv.rim'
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

/-- **`HalfKept` with a true reading: a leader more than `3/4` above the row has its target there too, and one that is not has not.** -/
theorem kept_true (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) (K : HalfKept r α c b' l' t) (V : Views w.1.col (plc r α c t) g a X)
    (hag : a = w.1.col g) (one : ∀ i, i ≠ f → i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) (hR : R = row X (rk (palette w.1.col) a)) :
    (R + 3 / 4 < (plc r α c t l').2 ∧ R + 3 / 4 < (tgt r α c t l').2) ∨ ((plc r α c t l').2 ≤ R + 3 / 4 ∧ (tgt r α c t l').2 ≤ (plc r α c t l').2) := by
  rcases high_or_sink K V hR with h | h
  · exact .inl h
  rcases le_or_gt (plc r α c t l').2 (R + 3 / 4) with h1 | h1
  · exact .inr ⟨h1, h⟩
  refine .inl ⟨h1, ?_⟩
  obtain ⟨ν, y, hN, hK⟩ := K
  have r1 := reach_views V (mem_half.1 hN.mem).1
  rw [← hR] at r1
  rcases hK with ⟨F, -⟩ | ⟨-, h3, -⟩
  swap
  · linarith
  have oneF : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → w.1.col i = a := fun i h1 h2 => by
    by_cases h : i = g
    · rw [h, hag]
    · exact one i h1 h (inner_of tm h2)
  obtain ⟨u, hu, uν, -, u0⟩ := half_exact tm D.even n8 oneF (fun i h1 h2 => tame_true V hag (fun i h1 h2 h3 => one i h1 h2 (inner_of tm h3)) h1 h2) (D.lead' t).1 hN.mem hN.min
  rw [← hR] at u0
  have h5 := F.others u hu uν (by show (plc r α c t u).2 + 3 / 4 < _; rw [u0]; exact h1)
  have h5 : (plc r α c t u).2 + 3 / 4 < (tgt r α c t l').2 := h5
  rwa [u0] at h5

/-- **A true reading with one leader more than `3/4` above the row `R` of the others: the start is over in time.** -/
theorem over_of_true_one (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' t)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1) (hfg : f ≠ g)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (V : Views w.1.col (plc r α c t) g a X) (hag : a = w.1.col g)
    (C : Crosses r α c l l' f g a X t) (lt : rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) a)
    (Z : ∃ β p, Leads (plc r α c t) β p ∧ row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t p).2) (hE : r.EpochsBetween (J + N + 5) t T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨R, hR⟩ : ∃ R, R = row X (rk (palette w.1.col) a) := ⟨_, rfl⟩
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨hfa, hP, far⟩ := C.2.2.1 hag
  have sink := K.loose.sink f hf
  have k1 := kept_true D.symm n8 tm K.half V hag C.1 hR
  have k2 := kept_true D n8 tm K.half' V hag C.1 hR
  have right := over_of_true_high (T := T) D n8 hF hH hN hJ hb hf hfg rest sink V hag C.1 hP far lt hR
  have left := over_of_true_high (T := T) D.symm n8 hF hH.symm hN hJ hb hf hfg rest sink V hag C.1 (SevenLastCross.present_symm hP) far lt hR
  rw [← hR] at Z
  -- some leader has the colour of `f`
  have col : w.1.col l ≠ a ∨ w.1.col l' ≠ a := by
    obtain ⟨j, hj, hc⟩ := tm.twice f
    rcases tm.foll_or j with h | ⟨β, h⟩
    · exfalso
      by_cases hjg : j = g
      · exact hfa (by rw [← hc, hjg, hag])
      · exact hfa (hc.symm.trans (C.1 j hj hjg (inner_of tm h)))
    · rcases D.third h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .inl (by rw [hc]; exact hfa)
      · exact .inr (by rw [hc]; exact hfa)
  have some : R + 3 / 4 < (plc r α c t l).2 ∨ R + 3 / 4 < (plc r α c t l').2 := by
    obtain ⟨β, p, hp, h⟩ := Z
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [.inl h, .inr h]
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

/-- **The leader of the half of `f` is high** at a last step with a true reading, if `f` looked after `LooseOrder`. -/
theorem half_high (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (tT : t ≤ T) (JK : ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v)
    (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hc : SevenLooseCut.Called r α c t g) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (V : Views w.1.col (plc r α c t) g a X) (hag : a = w.1.col g) (C : Crosses r α c l l' f g a X t) (hf : f ∈ halfOf (plc r α c t) b')
    (pend : (tgt r α c t f).2 < (plc r α c t f).2) (look : ∃ v, s ≤ v ∧ v < t ∧ r.Looks v f) : row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t l').2 := by
  have D := O.duo
  obtain ⟨R, hR⟩ : ∃ R, R = row X (rk (palette w.1.col) a) := ⟨_, rfl⟩
  obtain ⟨s₀, ⟨h1, h2, hl⟩, quiet⟩ : ∃ s₀, (s ≤ s₀ ∧ s₀ < t ∧ r.Looks s₀ f) ∧ ∀ u, s₀ < u → u < t → ¬ r.Looks u f := by
    obtain ⟨v, v1, v2, v3⟩ := look
    have h3 := Nat.findGreatest_spec (P := fun u => s ≤ u ∧ u < t ∧ r.Looks u f) v2.le ⟨v1, v2, v3⟩
    exact ⟨_, h3, fun u h4 h5 h6 => Nat.findGreatest_is_greatest h4 h5.le ⟨h3.1.trans h4.le, h5, h6⟩⟩
  have tm : Team (plc r α c t) w.1.col e := team_le D ((JK t (h1.trans h2.le) le_rfl).1.all D)
  have K := (JK t (h1.trans h2.le) le_rfl).2.half'
  have oneI : ∀ i, i ≠ f → i ≠ g → Foll w.1.n (plc r α c t i).1 → w.1.col i = a := fun i h1 h2 h3 => C.1 i h1 h2 (inner_of tm h3)
  have oneF : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → w.1.col i = a := fun i h1 h2 => by
    by_cases h : i = g
    · rw [h, hag]
    · exact oneI i h1 h h2
  have hb' := (D.lead' t).1
  rw [← hR]
  by_contra hno
  -- the leader is under every follower `k` of the half that is on the row
  have under : ∀ k ∈ halfOf (plc r α c t) b', k ≠ f → (plc r α c t k).2 = R → (plc r α c t l').2 < R := fun k hk kf k0 =>
    (lead_not_flat O h2 tT (fun u h3 h4 => (JK u (h1.trans h3) h4).1) (fun u h3 h4 => (JK u (h1.trans h3) h4).2.loose.sink) (fun u h3 h4 => (JK u (h1.trans h3) h4).2.half')
      (first s₀ h1 h2) hl quiet V hf pend hR hk kf k0).resolve_right hno
  obtain ⟨S, Y, hV, hp, hX⟩ := gate_home tm hc.1.foll (D.look hc.2.1).2.2 home hc.2.2
  have sunk : (plc r α c t l').2 < R ∧ (tgt r α c t l').2 ≤ (plc r α c t l').2 := by
    obtain ⟨ν, y, hN, -⟩ := id K
    obtain ⟨u, hu, -, uf, u0⟩ := half_exact tm D.even n8 oneF (fun i h1 h2 => tame_true V hag oneI h1 h2) hb' hN.mem hN.min
    have h3 := under u hu uf (by rw [hR]; exact u0)
    exact ⟨h3, (high_or_sink K V hR).resolve_left fun h => by linarith [h.1]⟩
  have low : ∀ i, i ≠ f → i ≠ g → Foll w.1.n (plc r α c t i).1 → (plc r α c t l').2 < (plc r α c t i).2 := by
    -- one follower beside `f` and `g` is exactly on the row
    obtain ⟨k, kM, hk, H⟩ := (crowd_eight (t := t) D n8 f g).free tm D.even
    have nM : k ≠ f ∧ k ≠ g := by simpa [not_or] using kM
    have k0 : gap w.1.col (plc r α c t) X k = 0 := by
      by_contra h0
      obtain ⟨β, p, h3, h4, h5⟩ := (tame_true V hag oneI nM.1 hk).2 h0
      exact H ⟨β, p, h3, h4, fun j hj h6 h7 => h5 j (fun h => hj (by simp at h; simp [h])) h6 h7⟩
    have k1 : (plc r α c t k).2 = R := by
      rw [gap_eq, oneF k nM.1 hk] at k0
      rw [hR]; unfold row; linarith
    exact under_all tm D.even n8 home (crowd_eight D n8 f g) V hV hp hX oneI (D.lead' t) hk nM.1 nM.2 (by rw [k1]; exact sunk.1)
  exact C.2.1 (C.2.2.1 hag).2.1 ⟨l', .inr rfl, fun i i1 i2 i3 => ⟨low i i1 i2 i3.foll, sunk.2.trans_lt (low i i1 i2 i3.foll)⟩⟩

/-- **Case D with a true reading ends the start in time**, even `n ≥ 8`, if `f` had no old target at `s`, or looks between `s` and `t`. -/
theorem over_of_true_cross (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (st : s ≤ t)
    (JK : ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hc : SevenLooseCut.Called r α c t g) (hf : Inner w.1.n (plc r α c t f).1) (hfg : f ≠ g)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (V : Views w.1.col (plc r α c t) g a X) (hag : a = w.1.col g)
    (C : Crosses r α c l l' f g a X t) (from_s : tgt r α c s f = plc r α c s f ∨ ∃ v, s ≤ v ∧ v < t ∧ r.Looks v f)
    (hE : r.EpochsBetween (J + N + 5) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  have tT := epochs_le hE
  have home := fun β p h => (hb β p h).1
  obtain ⟨-, h2, h3, -, -⟩ := SevenLastCross.true_narrow O n8 tT st JK first hc home hf hfg V C hag from_s
  have far := (C.2.2.1 hag).2.2
  have f1 := (abs_le.1 (V.others f hfg hf.foll).1).1
  have f2 : gap w.1.col (plc r α c t) X f = (plc r α c t f).2 - rowOf w.1.col X f := rfl
  have pend : (tgt r α c t f).2 < (plc r α c t f).2 := by linarith
  have look : ∃ v, s ≤ v ∧ v < t ∧ r.Looks v f := by
    by_contra hno
    have h := from_s.resolve_right hno
    have h4 := tgt_quiet D st fun v h1 h2 h3 => hno ⟨v, h1, h2, h3⟩
    have h5 := sinks D st (fun v h1 h2 => (JK v h1 h2).2.loose.sink) hf
    rw [← h, ← h4] at h5
    linarith
  refine hO (over_of_true_one D n8 hF hH hN hJ (JK t st le_rfl).2 hb hf hfg rest V hag C (by omega) ?_ hE)
  rcases SevenLastCaseOne.half_own D (plc r α c t f).1 with h | h
  · exact ⟨b, l, D.lead t, half_high O.symm n8 tT (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first hc home V hag (SevenLastCross.crosses_symm C)
      (mem_half.2 ⟨hf.foll, h⟩) pend look⟩
  · exact ⟨b', l', D.lead' t, half_high O n8 tT JK first hc home V hag C (mem_half.2 ⟨hf.foll, h⟩) pend look⟩

/-- **From every `LooseOrder`: the start is over in time, or A, B or C, or case D with a target of `f` that is older than `s`** (even `n ≥ 8`).  The new version of
`SevenLastCrossLow.over_or_left_low`.  In case D `f` had its old target at `s` and did not look since; and then the reading is true (and if the rank of `f` is under that of `a`, no leader is more
than `3/4` above the row of `a`), or it is the foreign state (D2) of `over_or_left_low`. -/
theorem over_or_left_true (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ SevenLooseReturn.Loose r α c b b' l l' t ∧
      ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) ∧
      ((¬ ∃ g, SevenLooseCut.Called r α c t g ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        (∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j) ∨
        ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ ∃ g f a X, SevenLooseCut.Called r α c t g ∧ Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧
          (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) ∧ Views w.1.col (plc r α c t) g a X ∧ Crosses r α c l l' f g a X t ∧
          tgt r α c t f ≠ plc r α c t f ∧ tgt r α c s f ≠ plc r α c s f ∧ (∀ v, s ≤ v → v < t → ¬ r.Looks v f) ∧
          ((a = w.1.col g ∧ w.1.col f ≠ a ∧ (rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) a →
              ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).2 ≤ row X (rk (palette w.1.col) a) + 3 / 4)) ∨ (a ≠ w.1.col g ∧ w.1.col f = a ∧
            rowOf w.1.col (row X (rk (palette w.1.col) a)) f + 1 ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 < (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ row X (rk (palette w.1.col) a) ∧
            ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t f).1 ∧ (plc r α c t p).2 = row X (rk (palette w.1.col) a) ∧
              (tgt r α c t p).2 ≤ row X (rk (palette w.1.col) a))))) := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hH0 := hH.1
  -- the same first last step, with the number of epochs that follow it
  have more := fun k => SevenLastPending.over_or_first (J := J) (T := T) (k := k) D (by omega) hF hH hN (by linarith) K
  have left := SevenLastPending.over_or_left D n8 hF hH hN hJ K (T := T)
  obtain ⟨A, hA⟩ : ∃ A, A = SevenLastCrossLow.oneMore w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) := ⟨_, rfl⟩
  have eA := SevenLastCrossLow.leftEpochs_eq w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)
  rw [← hA] at eA
  have hA' : J + N + 4 + (3 + SevenLastMono.sunkEpochs J N (SevenStartEnds.size δ w.1)) + SevenLastStart.startEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) ≤ A :=
    hA ▸ SevenLastCrossLow.more_le _ _ _ _ _ _ _
  -- the numbers of epochs are large, and Lean must not compute them
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left eA
  replace more := more A (eA ▸ hE)
  replace left := left hE
  rcases left with h | ⟨t, st, tT, hL, first, S, LO, h⟩
  · exact .inl h
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨t', st', hL', first', -, E⟩ := more.resolve_left hO
  obtain rfl : t' = t := by
    rcases Nat.lt_trichotomy t' t with h1 | h1 | h1
    · exact absurd hL' (first t' st' h1)
    · exact h1
    · exact absurd hL (first' t st h1)
  refine .inr ⟨t', st, tT, hL, first, S, LO, h.imp id (Or.imp id (Or.imp id ?_))⟩
  rintro ⟨hb, g, f, a, X, hc, hf, hfg, rest, V, C, hp⟩
  have JK := LO fun β p h => by rw [(hb β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
  have E5 : r.EpochsBetween (J + N + 5) t' T := epochs_fewer E (by omega)
  by_cases ha : a = w.1.col g
  · have from_s : ¬ (tgt r α c s f = plc r α c s f ∨ ∃ v, s ≤ v ∧ v < t' ∧ r.Looks v f) := fun h =>
      hO (over_of_true_cross D n8 hF hH hN hJ st JK first hb hc hf hfg rest V ha C h E5)
    refine ⟨hb, g, f, a, X, hc, hf, hfg, rest, V, C, hp.resolve_right fun h => h.2.1 ha, fun h => from_s (.inl h), fun v h1 h2 h3 => from_s (.inr ⟨v, h1, h2, h3⟩),
      .inl ⟨ha, (C.2.2.1 ha).1, fun lt β p h => ?_⟩⟩
    by_contra h1
    exact hO (over_of_true_one D n8 hF hH hN hJ (JK t' st le_rfl).2 hb hf hfg rest V ha C lt ⟨β, p, h, not_le.1 h1⟩ E5)
  · obtain ⟨h1, h2, h3⟩ := (SevenLastCrossLow.over_of_foreign_cross D n8 hF hH hN hJ st JK first hb hc hf hfg rest V ha C (epochs_fewer E hA')).resolve_left hO
    exact ⟨hb, g, f, a, X, hc, hf, hfg, rest, V, C, fun h => by have := h3.2.2.1; rw [h] at this; exact lt_irrefl _ this, h1, h2, .inr ⟨ha, h3⟩⟩

/-- **From `LooseOrder` with no old target of a follower: case D is closed in full** (even `n ≥ 8`).  The start is over in time, or the first last step is one of the cases A, B and C of
`SevenLastPending.over_or_left`: of the second kind only, or with a leader whose target is off its base column, or with two followers that have old targets. -/
theorem over_or_left_true_of_still (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' s)
    (still : ∀ i, Inner w.1.n (plc r α c s i).1 → tgt r α c s i = plc r α c s i)
    (hE : r.EpochsBetween (SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ SevenLooseReturn.Loose r α c b b' l l' t ∧
      ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) ∧
      ((¬ ∃ g, SevenLooseCut.Called r α c t g ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        (∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j)) := by
  have left := over_or_left_true D n8 hF hH hN hJ K (T := T)
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  rcases left hE with h | ⟨t, st, tT, hL, first, S, LO, h⟩
  · exact .inl h
  refine .inr ⟨t, st, tT, hL, first, S, LO, h.imp id (Or.imp id fun h => h.resolve_right ?_)⟩
  rintro ⟨-, g, f, a, X, -, hf, -, -, -, -, -, hs, -⟩
  exact hs (still f (D.inner s hf))

end runs

end SevenLastCrossTrue

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
