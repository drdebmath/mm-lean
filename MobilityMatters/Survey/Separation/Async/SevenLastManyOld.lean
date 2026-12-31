module

public import MobilityMatters.Survey.Separation.Async.SevenLastCrossLow
public import MobilityMatters.Survey.Separation.Async.SevenLastTwoOld

@[expose] public section

/-!
# Even teams, a last step with several followers under way: the foreign colour, and how many old targets are left

Hub task 7709, after 7701 (`SevenLastTwoOld.lean`) and 7704 (`SevenLastCrossLow.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation],
pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a
partial result: case C gets smaller, but it does not disappear.**  Even teams with `n ≥ 8`, unless a line of the table says `n ≥ 6`.

In case C two or more followers have old targets at the first last step `t`, all leaders are on their base columns with their targets, and a follower `g` is called; it reads the level `X` and takes
the colour `a` for its own.  `R` is the row of `a` under `X`, and `offRows` is the set `M` of the followers whose target is more than `1/4` off its row under `X`.  `SevenLastTwoOld.RemainsMany` leaves two
kinds: (C1) there are no `k` and `j` outside `M` such that `k` rests and is not `First` beside `M`, `j ≠ k`; (C2) all followers outside `M` have one colour, and `a` is foreign (not the colour of
`g`) or some target is `3/4` or more below its row.

## Results

1. **C2 with a foreign colour** (`over_of_foreign_many`), any number of old targets, `n ≥ 8`: the start is over in time, or all followers beside `g` have the colour `a` and *every* follower with an old
   target is in the state (D2) that `SevenLastCrossLow.over_or_left_low` leaves of case D.  There are then at most two of them, one in each half.  So for a foreign colour a set `M` leaves nothing more than
   one follower `f` does.  If no follower has an old target at `s`, this kind does not occur.
2. **A foreign colour with one leader high or low ends the start** (`over_of_foreign_keel`), every even `n ≥ 6`, any number of old targets and any colours, as soon as `k` and `j` exist.  The leader is,
   place and target, more than `3/4` above `R`, or under `R`.  If `k` has not the colour `a`, no leader has to be high or low.
3. **C1 with exactly two old targets needs `n = 6`** (`six_of_two`).  For `n ≥ 8` C1 needs three or more old targets (`third_old`) and a half that is `KeptAt`, with its leader high (`kept_of_few`).
4. **From `LooseOrder`** (`over_or_left_many`), `n ≥ 8`: `over_or_left_low` with case C reduced to C1 as in result 3, C2 with the true colour, and C2 as in result 1.  Cases A, B, D are as there.

## Why

* **`k` takes the place of the three resting followers** that `SevenLastCrossLow` uses beside `f` and `g`.  As long as no view is good, `k` stays exactly on its row, so every follower that moves reads
  `X` (`SevenLastTwoOld.Keel.level`).  So `g` stays within `1/4` of `R` (`look_again`) and `3/4` off its own row, which excludes a final view.
* **A service needs `g` at the height of `k`, or on its own row under that height, and the leaders at this height** (`no_good_beside`).  If `k` has another colour than `a`, `g` is at neither.  If `k` has the
  colour `a`, its height is `R`, and a leader high or low stays away (`SevenLastCrossLow.Shun`).  So both leaders are blind, and `SevenLastMono.blind_end` ends the start.
* **A half that is `KeptAt` has a high leader** (`fit_or_high`).  So in what is left both halves are `FitAt`, and there only the nearest follower may have an old target.
* **Then half by half** (`flat_of_fit`, `old_of_flat`), as in `SevenLastCrossLow.high_low_or_flat` and `foreign_half`; the pending follower of the other half is one more exception.
* **A pending follower of another colour than `a`** would be, place and target, between the two heights of a service, so `SevenLastPending.over_of_foreignCall` applies.

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders.  *Bounds* are `hF : IsFrame`, `hH : Low`, `hN`, `hJ` (lower bounds for `N`, `J`).  *Home* is `hb`: all leaders
are on their base columns at `t`, with their targets there, which may be old.  *Order* is `st` (`s ≤ t`), `JK` (`Indoors` and `LooseOrder` from `s` to `t`) and `first` (no last step from `s` to `t`, `t` not
counted).  *Foreign* is `V : Views` (what `g` reads) and `ha` (`a` is not the colour of `g`).  *Few* is C1 as above.  Every time bound is a number of epochs `hE`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_left_many`** | `D`, `8 ≤ n`, Bounds, `K : LooseOrder` at `s`, `hE` (`SevenLastPending.leftEpochs`): over, or A, B, D as in `over_or_left_low`, or C as in result 4 | PROVED here, over time; what it leaves is OPEN |
| **`over_of_foreign_many`** | `D`, `8 ≤ n`, Bounds, Order, Home, `hc` (`g` is called at `t`), Foreign, `kj` (not C1), `two` (no two colours outside `offRows`), `hE`: over, or (D2) for every pending follower | PROVED here, over time |
| **`over_of_foreign_keel`** | `D`, `6 ≤ n`, Bounds, Home, `hS : AllSink` at `t`, `hg`, `hl` (`g` is a follower and looks at `t`), Foreign, `kM`, `hk`, `kt`, `free` (`k` rests outside `offRows`, not `First`), `jM`, `hj`, `ne` (`j` is another one outside), `Z` (`k` has not the colour `a`, or `l'` is high or low), `hE` | PROVED here, over time |
| **`six_of_two`** | `D`, `6 ≤ n`, `tm : Team`, `V`, Few, `rest` (all followers beside `f`, `f'` rest): `n = 6` | PROVED here, one state |
| `third_old` | `D`, `8 ≤ n`, `tm`, `V`, Few: beside any `f`, `f'` a third follower has an old target | PROVED here, one state |
| `kept_of_few` | `D`, `8 ≤ n`, `tm`, `K : LooseOrder` at `t`, `V`, Few | PROVED here, one state |
| `fit_or_high` | `K : HalfKept` of `l'` at `t`, `V` | PROVED here, one state |
| `flat_of_fit` | `D`, `8 ≤ n`, `J : Indoors`, `h1` (`l'` on its base column), Foreign, `hf'` (`f'` is not in the half of `l'`), `one` (those beside `f`, `f'`, `g` have the colour `a`), `hfg`, `hN` (`f` is the nearest one), `F : FitAt`, `pend` (its target is under its place), `hR`, `nh` (`l'` is neither high nor low) | PROVED here, one state |
| `old_of_flat` | `O : Opn` (`D` with a frame, not over up to `T`), Order, `t ≤ T`, `V`, `hf` (`f` in the half of `l'`), `pend`, `h0` (`l'` at `R`), `hk`, `kf`, `k0` (another follower of the half is at `R`) | PROVED here, over time |
| `carried_next`, `carried_quiet` | `A : Hull`, `hg`, `ma` (`a` is a colour of the team), `t ≤ T`, `S : Carried`; the views at `t` are `Quiet`; for the second one, in place of that, `ha` and (`k` has not the colour `a`, or `Shun`) | PROVED here, one event; one state |
| `carried_home` | `A : Hull`, `S : Carried`, `h1`, `h2` (both leaders on their base columns) | PROVED here, one state |
| `no_good_beside`, `look_again` | `A : Keel`, Team, the leaders on their base columns, `g` within `1/4` of the row of `a`; for the first one `a` is foreign and `Z` as above, for the second one `n` is even and `g` looks | PROVED here, one view |
| `off_own` | `a` is a colour of the team and not that of `g`, `g` within `1/4` of the row of `a` | PROVED here, one view |
| `half_not_above`, `half_on_row` | Team, even, `8 ≤ n`, `hb : Base`, `V`, `f` in the half and `f'` not, `one` as above | PROVED here, one view |
| `Carried` | used only inside the proofs | DEFINED |
| C1; C2 with the true colour; (D2); cases A, B, D1 | | OPEN: the list below |

**Not covered here.**

* **C1.**  For `n ≥ 8` three or more followers have old targets, at most two followers outside `offRows` rest (`SevenLastTwoOld.rest_le_two`), and in some half the nearest follower is low (`KeptAt`) under a high leader.
  For `n = 6` two old targets are enough, and nothing more is shown.  What was tried by hand, without success: (i) a leader that stays high does not fix the level that the followers read, and
  without a follower like `k` this level may drift; (ii) `HalfKept` does not bound the targets in a half that is `KeptAt`; (iii) going back to the last *Look* of a pending follower, as `lead_not_flat` does, gives
  only that its target is not under the row of the rank that its leader showed, which may be a wrong rank.
* **C2 with the true colour.**  `g` reads its own colour, all followers outside `offRows` have this colour, and some target is `3/4` or more below its row.  This is the open kind (D1) of case D with several
  followers.
* **(D2), for one or two pending followers.**  Its target is older than `s`, it did not look since, and the leader of its half is exactly at `R`.  Whether a run from a start comes to it is not decided.
* **Cases A, B and D** of `over_or_left_low`: a last step of the second kind only; a leader with an old target off its base column; one pending follower.
* `n = 6` in results 1 and 4: each half has only one follower beside the nearest one.  `SevenLastTwoOld.over_or_left_two` is what is known there, with result 2.
* What follows such a last step, so a bound for the whole start; that a run comes to `LooseOrder` from every entry to the start; `n = 4`; odd teams; the correctness of the whole program and the headline row.

No run that is never over is excluded in the open cases, and none is given.  No simulation and no search was run for this file; all statements are proofs.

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

namespace SevenLastManyOld

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo Turn Snd)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le AllSink HalfKept)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLooseHalt (inner_of ne_of)
open SevenLastFalls (Views gap_eq look_read rk_close)
open SevenHaltSix (Rim at_home rim_base)
open SevenLastPending (Crosses Present Tame TwoHues Barred SameBand tame_views depth)
open SevenSeenService (halfOf mem_half below)
open SevenLooseHalves (Nearest FitAt KeptAt Lie)
open SevenLastMono (stay_or_home rim_quiet blind_end service_good service_home foreign_far sunkEpochs)
open SevenLastCross (half_other tgt_quiet sinks)
open SevenLastSixBelow (way_lt way_ge)
open SevenLastTwoOld (Keel Hull offRows mem_off RemainsMany way_le rest_le_two crowd_three)
open SevenLastCrossLow (Shun shun_next edge_next reach_views high_or_sink lead_not_flat over_of_one_row)

/-! ## One view -/

section grid

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {M : Finset (Fin n)} {b' β ρ Ξ X : ℝ} {f f' g k j p : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- A follower near the row of a colour that it does not have is at least `3/4` off its own row. -/
theorem off_own (ma : a ∈ palette col) (ha : a ≠ col g) (g0 : |(x g).2 - row Ξ (rk (palette col) a)| ≤ 1 / 4) : 3 / 4 ≤ |gap col x Ξ g| := by
  obtain ⟨o1, o2⟩ := abs_le.1 g0
  unfold row at o1 o2
  rw [gap_eq]
  rcases Nat.lt_trichotomy (rk (palette col) (col g)) (rk (palette col) a) with hlt | h | hlt
  · have : (rk (palette col) (col g) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast hlt
    exact le_abs.2 (.inr (by linarith))
  · exact absurd (rk_eq_of_mem ma (mem_palette col g) h.symm) ha
  · have : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col g) := by exact_mod_cast hlt
    exact le_abs.2 (.inl (by linarith))

/-- **A follower that stands near the row of `a` takes `a` for its own colour again**, and its new target is near this row. -/
theorem look_again (A : Keel M col x Ξ k j) (h : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (hg : Foll n (x g).1) (hT : Turn col x g ρ z)
    (ma : a ∈ palette col) (g0 : |(x g).2 - row Ξ (rk (palette col) a)| ≤ 1 / 4) : |z.2 - row Ξ (rk (palette col) a)| ≤ 1 / 4 := by
  rcases look_read h ho hg hT home with h1 | ⟨a', X, V, β, s, b0, b1, hz, hs, -⟩
  · rw [h1]; exact g0
  have o := V.own.1
  rw [A.level V hg] at o hz
  obtain ⟨o1, o2⟩ := abs_le.1 o
  obtain ⟨g1, g2⟩ := abs_le.1 g0
  have e1 : a' = a := rk_close V.mem ma (by unfold row at o1 o2 g1 g2; exact abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [e1] at hz
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have e2 : z.2 - row Ξ (rk (palette col) a) = (x g).2 - row Ξ (rk (palette col) a) + β * (s - ((x g).2 - row Ξ (rk (palette col) a))) := by rw [hz]; ring
  rw [e2]
  exact abs_le.2 ⟨way_ge g1 s1 b0 b1, way_le g2 s2 b0 b1⟩

/-- **No leader has a good view** while `k` holds the level, `g` is near the row of a colour that it does not have, and `k` has another colour than this one or some leader is not at the height
of `k`. -/
theorem no_good_beside (A : Keel M col x Ξ k j) (h : Team x col e) (home : ∀ b l, Leads x b l → (x l).1 = b) (hg : Foll n (x g).1) (ma : a ∈ palette col) (ha : a ≠ col g)
    (g0 : |(x g).2 - row Ξ (rk (palette col) a)| ≤ 1 / 4) (Z : col k ≠ a ∨ ∃ β q, Leads x β q ∧ (x q).2 ≠ (x k).2) (hp : Leads x β p) : ¬ Snd col x p := by
  rintro ⟨a', -, -, X, hX | hX⟩
  swap
  · exact A.no_final h hg (off_own ma ha g0) hp hX
  have good : ∀ i, Foll n (x i).1 → (x i).2 = X ∨ gap col x X i = 0 := fun i hi => service_good h hp hX hi fun b q hq _ => home b q hq
  have ra : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos ma
  obtain ⟨g1, g2⟩ := abs_le.1 g0
  unfold row at g1 g2
  have k0 := A.zero
  rw [gap_eq] at k0
  have kX : (x k).2 = X := (good k A.fk).resolve_right fun h1 => by
    rw [gap_eq] at h1
    obtain rfl : X = Ξ := by linarith
    rcases good g hg with h2 | h2
    · linarith
    · have := off_own ma ha g0
      rw [h2, abs_zero] at this; norm_num at this
  rcases Z with Z | ⟨β', q, hq, hne⟩
  swap
  · exact hne ((congrArg Prod.snd (service_home h hp hX hq (home β' q hq))).trans kX.symm)
  rcases good g hg with h2 | h2
  · exact Z (rk_close (mem_palette col k) ma (abs_lt.2 ⟨by linarith, by linarith⟩))
  · rw [gap_eq] at h2
    rcases Nat.lt_or_ge (rk (palette col) (col k) + rk (palette col) (col g)) (rk (palette col) a) with h3 | h3
    · have : (rk (palette col) (col k) : ℝ) + rk (palette col) (col g) + 1 ≤ rk (palette col) a := by exact_mod_cast h3
      linarith
    · have : (rk (palette col) a : ℝ) ≤ rk (palette col) (col k) + rk (palette col) (col g) := by exact_mod_cast h3
      linarith

/-- **No other follower of the half of `f` is above the row of `a`** (`SevenLastCrossLow.beside_not_above`, with a second exception `f'` in the other half). -/
theorem half_not_above (h : Team x col e) (ho : ¬ Odd n) (hn : 8 ≤ n) (hb : Base n b') (V : Views col x g a X) (hf : f ∈ halfOf x b') (hf' : f' ∉ halfOf x b')
    (one : ∀ i, i ≠ f → i ≠ f' → i ≠ g → Foll n (x i).1 → col i = a) (hk : k ∈ halfOf x b') (kf : k ≠ f) (kg : k ≠ g) : (x k).2 ≤ row X (rk (palette col) a) := by
  by_contra hc
  obtain ⟨k1, k2⟩ := mem_half.1 hk
  have ck := one k kf (fun h => hf' (h ▸ hk)) kg k1
  have h1 : 0 < gap col x X k := by rw [gap_eq, ck]; unfold row at hc; linarith
  obtain ⟨β, p', hp', -, ht, hcl, -⟩ := (V.others k kg k1).2 h1.ne'
  rcases ht with ⟨h2, -⟩ | ⟨-, h2⟩
  · linarith
  obtain ⟨j, hj, jf, jg⟩ := half_other h ho hn hp'.1 f' g
  obtain ⟨j1, j2⟩ := mem_half.1 hj
  have hjf : j ≠ f := fun h3 => by
    rw [h3] at j1 j2
    obtain rfl := own_unique hp'.1 hb (h.onCol j1) j2 (mem_half.1 hf).2
    exact h2 k2
  exact absurd (hcl j jg j1 ((one j hjf jf jg j1).trans ck.symm)) (not_le.2 (SevenOwnRank.own_closer h ho hp'.1 j1 k1 j2 h2))

/-- **Some other follower of the half of `f` is exactly on the row of `a`, or `g` is in this half** (`SevenLastCrossLow.half_steady`, with a second exception `f'` in the other half). -/
theorem half_on_row (h : Team x col e) (ho : ¬ Odd n) (hn : 8 ≤ n) (hb : Base n b') (V : Views col x g a X) (hf : f ∈ halfOf x b') (hf' : f' ∉ halfOf x b')
    (one : ∀ i, i ≠ f → i ≠ f' → i ≠ g → Foll n (x i).1 → col i = a) :
    (∃ k ∈ halfOf x b', k ≠ f ∧ k ≠ g ∧ (x k).2 = row X (rk (palette col) a)) ∨ g ∈ halfOf x b' := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, hg⟩ := hno
  have ck : ∀ k ∈ halfOf x b', k ≠ f → col k = a := fun k hk kf => one k kf (fun h => hf' (h ▸ hk)) (fun h => hg (h ▸ hk)) (mem_half.1 hk).1
  have call : ∀ k ∈ halfOf x b', k ≠ f → ∀ i ∈ halfOf x b', i ≠ f → |(x k).1 - b'| ≤ |(x i).1 - b'| := by
    intro k hk kf i hi hif
    have kg : k ≠ g := fun h => hg (h ▸ hk)
    have ig : i ≠ g := fun h => hg (h ▸ hi)
    obtain ⟨k1, k2⟩ := mem_half.1 hk
    have h2 := lt_of_le_of_ne (half_not_above h ho hn hb V hf hf' one hk kf kg) (h1 k hk kf kg)
    have h3 : gap col x X k < 0 := by rw [gap_eq, ck k hk kf]; unfold row at h2; linarith
    obtain ⟨β, p, hp, -, ht, hcl, -⟩ := (V.others k kg k1).2 h3.ne
    rcases ht with ⟨-, h4⟩ | ⟨h4, -⟩
    · obtain rfl := own_unique hp.1 hb (h.onCol k1) h4 k2
      exact hcl i ig (mem_half.1 hi).1 ((ck i hi hif).trans (ck k hk kf).symm)
    · linarith
  obtain ⟨k, hk, kf, -⟩ := half_other h ho hn hb f g
  obtain ⟨i, hi, hif, hik⟩ := half_other h ho hn hb f k
  exact hik (SevenHaltSix.only_one h ho hb (mem_half.1 hi).1 (mem_half.1 hk).1 (call i hi hif k hk kf) (call k hk kf i hi hif))

end grid

/-! ## A foreign reading, any number of old targets -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X R Ξ B D₀ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f f' g i k j : Fin w.1.n} {a : Fin w.1.m}
  {s t T J N : ℕ} {M : Finset (Fin w.1.n)} {d : ℝ} {x₀ : Fin w.1.n → ℝ × ℝ}

/-- **What lasts while the views are `Quiet`**: as `SevenLastTwoOld.Afloat`, but in place of its last item `g`, place and target, is near the row of the colour `a`. -/
structure Carried (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g k : Fin w.1.n) (a : Fin w.1.m) (M : Finset (Fin w.1.n)) (Ξ D₀ : ℝ) (t : ℕ) : Prop where
  k0 : gap w.1.col (plc r α c t) Ξ k = 0
  k1 : (tgt r α c t k).2 - rowOf w.1.col Ξ k = 0
  near : ∀ i, i ∉ M → Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) Ξ i| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4
  low : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 < Ξ - 1 / 4 ∧ (tgt r α c t i).2 < Ξ - 1 / 4
  dp : ∀ i, Inner w.1.n (plc r α c t i).1 → -D₀ ≤ gap w.1.col (plc r α c t) Ξ i ∧ -D₀ ≤ (tgt r α c t i).2 - rowOf w.1.col Ξ i
  g0 : |(plc r α c t g).2 - row Ξ (rk (palette w.1.col) a)| ≤ 1 / 4 ∧ |(tgt r α c t g).2 - row Ξ (rk (palette w.1.col) a)| ≤ 1 / 4
  rim : Rim r α c b l t
  rim' : Rim r α c b' l' t

theorem carried_home (A : Hull r α c e b b' l l' k j M x₀ B D₀ N T) (S : Carried r α c b b' l l' g k a M Ξ D₀ t) (h1 : offs b (plc r α c t l).1 = 0)
    (h2 : offs b' (plc r α c t l').1 = 0) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ Keel M w.1.col (plc r α c t) Ξ k j := by
  have D := A.opn.duo
  have K := at_home (Ξ := Ξ) (K := fun _ _ => True) D (fun _ _ => ⟨trivial, trivial⟩) h1 h2
  have hk := (D.inner t A.ik).foll
  exact ⟨K.team, K.home, A.kM, hk, fun h => A.free (h.same K.team A.team hk), S.k0, A.jM, (D.inner t A.ij).foll, A.ne,
    fun i hi hF => (S.near i hi (inner_of K.team hF)).1⟩

/-- **One event keeps `Carried`** while the views are `Quiet`. -/
theorem carried_next (A : Hull r α c e b b' l l' k j M x₀ B D₀ N T) (hg : Inner w.1.n (plc r α c 0 g).1) (ma : a ∈ palette w.1.col) (ht : t ≤ T)
    (S : Carried r α c b b' l l' g k a M Ξ D₀ t) (Q : SevenLastMono.Quiet r α c l l' t) : Carried r α c b b' l l' g k a M Ξ D₀ (t + 1) := by
  have D := A.opn.duo
  -- one event of a follower
  have ev : ∀ i, Inner w.1.n (plc r α c t i).1 → (∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ tgt r α c (t + 1) i = tgt r α c t i ∧
      (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2)) ∨ (plc r α c (t + 1) i = plc r α c t i ∧
      (tgt r α c (t + 1) i = plc r α c t i ∨ (Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧
        Keel M w.1.col (plc r α c t) Ξ k j) ∧ Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i))) := fun i hi => by
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · exact .inl ⟨β, b0, b1, e2, by rw [e1]; rfl⟩
    · exact .inr ⟨congrFun e2 i, (stay_or_home A.opn ht S.rim S.rim' hi hT).imp id fun h => ⟨carried_home A S h.1 h.2, hT⟩⟩
  -- a band around a height that contains place and target
  have band : ∀ {y u v β : ℝ}, |u - y| ≤ 1 / 4 → |v - y| ≤ 1 / 4 → 0 ≤ β → β ≤ 1 → |u + β * (v - u) - y| ≤ 1 / 4 := fun {y u v β} h1 h2 b0 b1 => by
    obtain ⟨p1, p2⟩ := abs_le.1 h1
    obtain ⟨p3, p4⟩ := abs_le.1 h2
    have e1 : u + β * (v - u) - y = u - y + β * (v - y - (u - y)) := by ring
    rw [e1]
    exact abs_le.2 ⟨way_ge p1 p3 b0 b1, way_le p2 p4 b0 b1⟩
  have kk : gap w.1.col (plc r α c (t + 1)) Ξ k = 0 ∧ (tgt r α c (t + 1) k).2 - rowOf w.1.col Ξ k = 0 := by
    have h0 : (plc r α c t k).2 - rowOf w.1.col Ξ k = 0 := S.k0
    show (plc r α c (t + 1) k).2 - _ = 0 ∧ _
    rcases ev k (D.inner t A.ik) with ⟨β, b0, b1, e1, e2⟩ | ⟨e2, h | ⟨⟨tm, home, K⟩, hT⟩⟩
    · have h1 := S.k1
      have h2 : (tgt r α c t k).2 - (plc r α c t k).2 = 0 := by linarith
      rw [e1, e2, h2, mul_zero, add_zero]; exact ⟨h0, h1⟩
    · rw [h, e2]; exact ⟨h0, h0⟩
    · rw [e2]; exact ⟨h0, (K.look_near tm D.even home (D.inner t A.ik).foll A.kM hT).2 rfl⟩
  refine ⟨kk.1, kk.2, fun i hiM hi' => ?_, fun i hi' => ?_, fun i hi' => ?_, ?_, rim_quiet D.symm S.rim ⟨Q.1, Q.2.1⟩, rim_quiet D S.rim' ⟨Q.1, Q.2.2⟩⟩
  · have hi := D.inner t hi'
    obtain ⟨h1, h2⟩ := S.near i hiM hi
    have h1 : |(plc r α c t i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4 := h1
    show |(plc r α c (t + 1) i).2 - _| ≤ _ ∧ _
    rcases ev i hi with ⟨β, b0, b1, e1, e2⟩ | ⟨e2, h | ⟨⟨tm, home, K⟩, hT⟩⟩
    · rw [e1, e2]; exact ⟨band h1 h2 b0 b1, h2⟩
    · rw [h, e2]; exact ⟨h1, h1⟩
    · rw [e2]; exact ⟨h1, (K.look_near tm D.even home hi.foll hiM hT).1⟩
  · have hi := D.inner t hi'
    obtain ⟨h1, h2⟩ := S.low i hi
    rcases ev i hi with ⟨β, b0, b1, e1, e2⟩ | ⟨e2, h | ⟨⟨tm, home, K⟩, hT⟩⟩
    · rw [e1, e2]; exact ⟨way_lt h1 h2 b0 b1, h2⟩
    · rw [h, e2]; exact ⟨h1, h1⟩
    · rw [e2]; exact ⟨h1, (K.look_any tm D.even home hi.foll hT h1 (S.dp i hi).1 A.deep).2.2.2.1⟩
  · have hi := D.inner t hi'
    obtain ⟨h1, h2⟩ := S.dp i hi
    have h1' : -D₀ ≤ (plc r α c t i).2 - rowOf w.1.col Ξ i := h1
    show -D₀ ≤ (plc r α c (t + 1) i).2 - _ ∧ _
    rcases ev i hi with ⟨β, b0, b1, e1, e2⟩ | ⟨e2, h | ⟨⟨tm, home, K⟩, hT⟩⟩
    · rw [e1, e2]
      refine ⟨?_, h2⟩
      have := way_ge (c := rowOf w.1.col Ξ i - D₀) (x := (plc r α c t i).2) (y := (tgt r α c t i).2) (by linarith) (by linarith) b0 b1
      linarith
    · rw [h, e2]; exact ⟨h1', h1'⟩
    · rw [e2]; exact ⟨h1', (K.look_any tm D.even home hi.foll hT (S.low i hi).1 h1 A.deep).2.2.2.2⟩
  · have hi := D.inner t hg
    obtain ⟨h1, h2⟩ := S.g0
    rcases ev g hi with ⟨β, b0, b1, e1, e2⟩ | ⟨e2, h | ⟨⟨tm, home, K⟩, hT⟩⟩
    · rw [e1, e2]; exact ⟨band h1 h2 b0 b1, h2⟩
    · rw [h, e2]; exact ⟨h1, h1⟩
    · rw [e2]; exact ⟨h1, look_again K tm D.even home hi.foll hT ma h1⟩

/-- **While `Carried` holds the views are `Quiet`**, if `k` has not the colour `a`, or one leader is in `Shun` for the height of `k`. -/
theorem carried_quiet (A : Hull r α c e b b' l l' k j M x₀ B D₀ N T) (hg : Inner w.1.n (plc r α c 0 g).1) (ma : a ∈ palette w.1.col) (ha : a ≠ w.1.col g) (ht : t ≤ T)
    (S : Carried r α c b b' l l' g k a M Ξ D₀ t) (Z : w.1.col k ≠ a ∨ Shun r α c b b' l l' (rowOf w.1.col Ξ k) t) : SevenLastMono.Quiet r α c l l' t := by
  have D := A.opn.duo
  have kR : (plc r α c t k).2 = rowOf w.1.col Ξ k := sub_eq_zero.1 S.k0
  have good : ∀ p β, Leads (plc r α c t) β p → ¬ Snd w.1.col (plc r α c t) p := by
    intro p β hp hS
    have z1 : offs b (plc r α c t l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 p hS) S.rim.1
    have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' p hS) S.rim'.1
    obtain ⟨tm, home, K⟩ := carried_home A S z1 z2
    refine no_good_beside K tm home (D.inner t hg).foll ma ha S.g0.1 (Z.imp id fun Z => ⟨b', l', D.lead' t, ?_⟩) hp hS
    rw [kR]
    rcases Z with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨⟨h1, -⟩, -⟩ | ⟨h1, -⟩
    · exact fun h => by linarith
    · rw [z2] at h1; norm_num at h1
    · rw [z2] at h1; norm_num at h1
    · exact h1.ne
  refine ⟨?_, good l b (D.lead t), good l' b' (D.lead' t)⟩
  rintro ⟨H, h1, h2, -⟩
  have hk := h1 k (D.inner t A.ik)
  rcases Z with Z | Z
  · have h3 := h1 g (D.inner t hg)
    obtain ⟨g1, g2⟩ := abs_le.1 S.g0.1
    refine Z (rk_close (mem_palette _ _) ma ?_)
    unfold rowOf at kR
    unfold row at kR g1 g2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨R, hR⟩ : ∃ R, R = rowOf w.1.col Ξ k := ⟨_, rfl⟩
  rw [← hR] at Z kR
  obtain rfl : H = R := hk.symm.trans kR
  obtain ⟨⟨a1, a2⟩, a3⟩ := h2 b' l' (D.lead' t)
  obtain ⟨⟨c1, c2⟩, c3⟩ := h2 b l (D.lead t)
  rcases Z with ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨⟨h3, -⟩, h4, -⟩ | ⟨h3, -⟩
  · linarith
  · linarith
  · refine A.opn.no_wait ht ⟨H + 1 / 10, fun β p hp => ?_, fun i hi => by rw [h1 i hi]; linarith⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by linarith, by rw [c3]; linarith⟩
    · exact ⟨by linarith, by rw [a3]; linarith⟩
  · linarith

/-- **A foreign colour read, any number of old targets: the start is over in time**, even `n ≥ 6`, if there are `k` and `j` as in `SevenLastTwoOld.over_of_forbidden` for `M = offRows` (`k` rests and
is not `First` beside `M`; `j` is another follower outside `M`), and `k` has another colour than the one that `g` reads, or the leader `l'`, place and target, is more than `3/4` above the row
`R` of this colour, or under `R`.  All leaders are on their base columns with their targets; no target of a follower is above its place. -/
theorem over_of_foreign_keel (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hS : AllSink r α c t) (hg : Inner w.1.n (plc r α c t g).1) (hl : r.Looks t g)
    (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g) (kM : k ∉ offRows r α c X t) (hk : Inner w.1.n (plc r α c t k).1) (kt : tgt r α c t k = plc r α c t k)
    (free : ¬ SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k) (jM : j ∉ offRows r α c X t) (hj : Inner w.1.n (plc r α c t j).1) (ne : j ≠ k)
    (Z : w.1.col k ≠ a ∨ (row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t l').2 ∧ row X (rk (palette w.1.col) a) + 3 / 4 < (tgt r α c t l').2) ∨
      ((plc r α c t l').2 < row X (rk (palette w.1.col) a) ∧ (tgt r α c t l').2 < row X (rk (palette w.1.col) a)))
    (hE : r.EpochsBetween (J + N + 4) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have tT := epochs_le hE
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨hB, hrel⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have r0 : ∀ i, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) ∧ (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := fun i =>
    ⟨by exact_mod_cast rk_pos (mem_palette w.1.col i), by exact_mod_cast rk_le _ _⟩
  have ra1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  have ra2 : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have o := V.own.1
  obtain ⟨o1, o2⟩ := abs_le.1 o
  have eg : tgt r α c t g = plc r α c t g := (D.look hl).1
  have gM : g ∈ offRows r α c X t := mem_off.2 ⟨hg, by
    have h1 := off_own V.mem ha o
    rw [eg]
    have h2 : gap w.1.col (plc r α c t) X g = (plc r α c t g).2 - rowOf w.1.col X g := rfl
    rw [← h2]; linarith⟩
  have kg : k ≠ g := fun h => kM (h ▸ gM)
  have low : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 < X - 1 / 4 ∧ (tgt r α c t i).2 < X - 1 / 4 := fun i hi => by
    have h1 : (plc r α c t i).2 < X - 1 / 4 := by
      by_cases hig : i = g
      · rw [hig]; unfold row at o2; linarith
      · have h2 := (abs_le.1 (V.others i hig hi.foll).1).2
        rw [gap_eq] at h2; linarith [(r0 i).1]
    exact ⟨h1, (hS i hi).trans_lt h1⟩
  have dp : ∀ i, Inner w.1.n (plc r α c t i).1 →
      -((palette w.1.col).card + 1 : ℝ) ≤ gap w.1.col (plc r α c t) X i ∧ -((palette w.1.col).card + 1 : ℝ) ≤ (tgt r α c t i).2 - rowOf w.1.col X i := fun i hi => by
    by_cases hig : i = g
    · have h1 : -((palette w.1.col).card + 1 : ℝ) ≤ gap w.1.col (plc r α c t) X g := by
        rw [gap_eq]; unfold row at o1; linarith [(r0 g).1]
      rw [hig, eg]; exact ⟨h1, h1⟩
    · have h2 := (abs_le.1 (V.others i hig hi.foll).1).1
      have h3 := depth O (D.inner 0 hi) t tT
      refine ⟨by linarith, ?_⟩
      have h4 : gap w.1.col (plc r α c t) X i = (plc r α c t i).2 - rowOf w.1.col X i := rfl
      linarith
  have k0 : gap w.1.col (plc r α c t) X k = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, hq, -, K, -⟩ := (V.others k kg hk.foll).2 h0
    exact free ⟨β, p, hp, hq, fun q hqM hq' hqc => K q (fun h => hqM (h ▸ gM)) hq' hqc⟩
  have A : Hull r α c e b b' l l' k j (offRows r α c X t) (plc r α c t) (H + 4 * (palette w.1.col).card + 5) ((palette w.1.col).card + 1) N T :=
    ⟨O, hn, hB, hrel, by linarith, tm, fun i hi => D.inner 0 (mem_off.1 hi).1, D.inner 0 hk, D.inner 0 hj, kM, jM, ne, free, by linarith⟩
  have S : Carried r α c b b' l l' g k a (offRows r α c X t) X ((palette w.1.col).card + 1) t :=
    ⟨k0, by rw [kt]; exact k0, fun i hi hi' => ⟨(V.others i (fun h => hi (h ▸ gM)) hi'.foll).1, not_lt.1 fun h => hi (mem_off.2 ⟨hi', h⟩)⟩, low, dp, ⟨o, by rw [eg]; exact o⟩,
      rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2, rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2⟩
  have Z₀ : w.1.col k ≠ a ∨ Shun r α c b b' l l' (rowOf w.1.col X k) t := by
    by_cases hc : w.1.col k = a
    · refine .inr ?_
      unfold rowOf; rw [hc]
      exact (Z.resolve_left fun h => h hc).imp id fun h => .inr (.inr h)
    · exact .inl hc
  have key : ∀ τ, t ≤ τ → τ ≤ T → Carried r α c b b' l l' g k a (offRows r α c X t) X ((palette w.1.col).card + 1) τ ∧
      (w.1.col k ≠ a ∨ Shun r α c b b' l l' (rowOf w.1.col X k) τ) ∧ (2 / 5 ≤ offs b (plc r α c τ l).1 → 2 / 5 ≤ offs b (tgt r α c τ l).1) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, Z₀, fun h2 => by rw [(hb _ _ (D.lead t)).1, offs_base D.b0] at h2; norm_num at h2⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨S, Z, E⟩ := ih (by omega)
      have Q := carried_quiet A (D.inner 0 hg) V.mem ha (by omega) S Z
      exact ⟨carried_next A (D.inner 0 hg) V.mem (by omega) S Q, Z.imp id fun Z => shun_next O (by omega) Q (D.inner τ hk) (sub_eq_zero.1 S.k0).le E Z,
        edge_next D.symm E ⟨Q.1, Q.2.1⟩⟩
  refine blind_end O hB hrel (N := N) (by linarith) (D.inner 0 hk) (F := X - 2 * (palette w.1.col).card - 2) (y := rowOf w.1.col X k) J t S.rim'
    (fun τ h1 h2 => ?_) (fun τ h1 h2 i hi => ?_) (fun τ h1 h2 => ?_) ?_ (epochs_fewer hE (by omega))
  · obtain ⟨S, Z, -⟩ := key τ h1 h2
    have Q := carried_quiet A (D.inner 0 hg) V.mem ha h2 S Z
    exact ⟨Q.1, Q.2.2⟩
  · have h3 := ((key τ h1 h2).1.dp i hi).1
    rw [gap_eq] at h3; linarith [(r0 i).2]
  · have S := (key τ h1 h2).1
    have h3 : (plc r α c τ k).2 - rowOf w.1.col X k = 0 := S.k0
    rw [h3, S.k1, abs_zero]; norm_num
  · have h1 := ((hrel t tT).2 k hk).2.1
    have h2 := (low k hk).1
    linarith

/-! ## The two halves -/

/-- **A half is `FitAt`, so only its nearest follower may have an old target; or it is `KeptAt`, and then its leader is high**, place and target, if a follower `g` reads the level `X` and takes `a` for
its own colour. -/
theorem fit_or_high (K : HalfKept r α c b' l' t) (V : Views w.1.col (plc r α c t) g a X) : ∃ ν d, Nearest (plc r α c t) w.1.col b' ν d ∧
    ((FitAt r α c b' l' t ν d t ∧ ∀ i ∈ halfOf (plc r α c t) b', i ≠ ν → tgt r α c t i = plc r α c t i) ∨
      (KeptAt r α c b' l' ν d t ∧ row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t l').2 ∧ row X (rk (palette w.1.col) a) + 3 / 4 < (tgt r α c t l').2)) := by
  obtain ⟨ν, d, hN, h⟩ := K
  refine ⟨ν, d, hN, h.imp id fun K => ⟨K, ?_⟩⟩
  have h1 := reach_views V (mem_half.1 hN.mem).1
  obtain ⟨h2, h3, -⟩ := K
  exact ⟨by linarith, by linarith⟩

/-- **A pending follower `f` whose leader is neither high nor low**, half by half: the leader is exactly at the row `R` of `a` under `X`, its target is not above `R`, `f` is at most at `R`, and its target
is at least `1` above its row under `R`.  All followers beside `f`, `g` and one follower `f'` of the other half have the colour `a`. -/
theorem flat_of_fit (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (J : Indoors r α c b b' l l' t) (h1 : (plc r α c t l').1 = b') (V : Views w.1.col (plc r α c t) g a X)
    (ha : a ≠ w.1.col g) (hf' : f' ∉ halfOf (plc r α c t) b') (one : ∀ i, i ≠ f → i ≠ f' → i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) (hfg : f ≠ g)
    (hN : Nearest (plc r α c t) w.1.col b' f d) (F : FitAt r α c b' l' t f d t) (pend : (tgt r α c t f).2 < (plc r α c t f).2) (hR : R = row X (rk (palette w.1.col) a))
    (nh : ¬ ((R + 3 / 4 < (plc r α c t l').2 ∧ R + 3 / 4 < (tgt r α c t l').2) ∨ ((plc r α c t l').2 < R ∧ (tgt r α c t l').2 < R))) :
    (plc r α c t l').2 = R ∧ (tgt r α c t l').2 ≤ R ∧ (plc r α c t f).2 ≤ R ∧ rowOf w.1.col R f + 1 ≤ (tgt r α c t f).2 ∧
      ∃ k ∈ halfOf (plc r α c t) b', k ≠ f ∧ (plc r α c t k).2 = R := by
  have tm := team_le D (J.all D)
  have one' : ∀ i, i ≠ f → i ≠ f' → i ≠ g → Foll w.1.n (plc r α c t i).1 → w.1.col i = a := fun i h1 h2 h3 h4 => one i h1 h2 h3 (inner_of tm h4)
  have hf := hN.mem
  have hBb := (D.lead' t).1
  have r1 := reach_views V (mem_half.1 hf).1
  rw [← hR] at r1
  have high : ¬ Lie (below w.1.col f) d (-offs b' (plc r α c t l').1) (plc r α c t l').2 (-offs b' (tgt r α c t l').1) (tgt r α c t l').2 (plc r α c t f).2 :=
    fun ⟨h2, h3, _⟩ => nh (.inl ⟨by linarith, by linarith⟩)
  have leg := (F.leg.resolve_left high).1
  have vR : R ≤ (plc r α c t l').2 := not_lt.1 fun h => nh (.inr ⟨h, leg.trans_lt h⟩)
  obtain ⟨X', x1, x2, x3, x4⟩ := (F.pend pend).resolve_left high
  obtain ⟨Fa, -, hd, -⟩ := SevenLooseInner.nums_at D (by omega) J hN
  -- it is enough that another follower of the half is at `R`, and reads as the level of the half
  suffices key : X' = R ∧ ∃ k ∈ halfOf (plc r α c t) b', k ≠ f ∧ (plc r α c t k).2 = R by
    obtain ⟨rfl, k, hk, kf, k0⟩ := key
    have v0 := le_antisymm x3 vR
    refine ⟨v0, leg.trans v0.le, x2, ?_, k, hk, kf, k0⟩
    rcases x4 with h | ⟨-, h⟩
    · have : rowOf w.1.col X' f = X' - below w.1.col f := rfl
      rw [this]; exact h
    · have d0 : 0 < d := (Fa.pos k hk).1.trans (hd k hk kf)
      have h2 := (h (by rw [h1, offs_base D.b0', neg_zero]; exact d0)).2.1
      rw [h1, offs_base D.b0'] at h2
      linarith
  rcases half_on_row tm D.even n8 hBb V hf hf' one' with ⟨k, hk, kf, kg, k0⟩ | hgh
  · rw [← hR] at k0
    rcases x1 k hk kf with h | ⟨-, h⟩
    · have h : (plc r α c t k).2 = X' := h
      exact ⟨h.symm.trans k0, k, hk, kf, k0⟩
    · have h2 := F.others k hk kf h
      exact absurd (.inl ⟨by linarith, by linarith⟩) nh
  · obtain ⟨k, hk, kf, kg⟩ := half_other tm D.even n8 hBb f g
    have k1 := (mem_half.1 hk).1
    have k2 := half_not_above tm D.even n8 hBb V hf hf' one' hk kf kg
    rw [← hR] at k2
    have ck := one' k kf (fun h => hf' (h ▸ hk)) kg k1
    have k3 := (abs_le.1 (V.others k kg k1).1).1
    rw [gap_eq, ck] at k3
    have hR' : R = X - (rk (palette w.1.col) a + 1 / 2) := hR
    rcases x1 k hk kf with h | ⟨h, -⟩
    · have h : (plc r α c t k).2 = X' := h
      have h2 : X' = R := le_antisymm (h.symm.trans_le k2) (vR.trans x3)
      exact ⟨h2, k, hk, kf, h.trans h2⟩
    · -- `g` and `k` are on their rows under one level, and near one height, so they have one colour
      exfalso
      have h : (plc r α c t k).2 = X' - (rk (palette w.1.col) (w.1.col k) + 1 / 2) := h
      rw [ck] at h
      have ra : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
      obtain ⟨g1, g2⟩ := abs_le.1 V.own.1
      rw [← hR] at g1 g2
      rcases x1 g hgh hfg.symm with h4 | ⟨h4, -⟩
      · have h4 : (plc r α c t g).2 = X' := h4
        linarith
      · have h4 : (plc r α c t g).2 = X' - (rk (palette w.1.col) (w.1.col g) + 1 / 2) := h4
        exact ha (rk_close V.mem (mem_palette _ _) (abs_lt.2 ⟨by linarith, by linarith⟩))

/-- **And then `f` had its old target at `s` already, and did not look since.** -/
theorem old_of_flat (O : Opn r α c e b b' l l' T) (st : s ≤ t) (tT : t ≤ T) (JK : ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v)
    (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (V : Views w.1.col (plc r α c t) g a X) (hf : f ∈ halfOf (plc r α c t) b') (pend : (tgt r α c t f).2 < (plc r α c t f).2)
    (h0 : (plc r α c t l').2 = row X (rk (palette w.1.col) a)) (hk : k ∈ halfOf (plc r α c t) b') (kf : k ≠ f) (k0 : (plc r α c t k).2 = row X (rk (palette w.1.col) a)) :
    tgt r α c s f ≠ plc r α c s f ∧ ∀ v, s ≤ v → v < t → ¬ r.Looks v f := by
  have D := O.duo
  have hfi := inner_of (team_le D ((JK t st le_rfl).1.all D)) (mem_half.1 hf).1
  have hS : ∀ v, s ≤ v → v ≤ t → AllSink r α c v := fun v h1 h2 => (JK v h1 h2).2.loose.sink
  have nolook : ∀ v, s ≤ v → v < t → ¬ r.Looks v f := by
    intro v v1 v2 v3
    have h5 := Nat.findGreatest_spec (P := fun u => s ≤ u ∧ u < t ∧ r.Looks u f) v2.le ⟨v1, v2, v3⟩
    have quiet : ∀ u, Nat.findGreatest (fun u => s ≤ u ∧ u < t ∧ r.Looks u f) t < u → u < t → ¬ r.Looks u f := fun u h6 h7 h8 =>
      Nat.findGreatest_is_greatest h6 h7.le ⟨h5.1.trans h6.le, h7, h8⟩
    generalize Nat.findGreatest (fun u => s ≤ u ∧ u < t ∧ r.Looks u f) t = s₀ at h5 quiet
    obtain ⟨h5, h6, h7⟩ := h5
    rcases lead_not_flat O h6 tT (fun u h8 h9 => (JK u (h5.trans h8) h9).1) (fun u h8 h9 => hS u (h5.trans h8) h9) (fun u h8 h9 => (JK u (h5.trans h8) h9).2.half')
      (first s₀ h5 h6) h7 quiet V hf pend rfl hk kf k0 with h | h <;> linarith
  refine ⟨fun h => ?_, nolook⟩
  have h5 := tgt_quiet D st nolook
  have h6 := sinks D st hS hfi
  rw [← h, ← h5] at h6
  linarith

/-- **C2 with a foreign reading, any number of old targets**, even `n ≥ 8`.  `g` is called at the first last step `t` after `LooseOrder` at `s`, reads the level `X` and takes a colour `a` for its own that it does
not have; `R` is the row of `a` under `X`.  There are `k` and `j` outside `offRows` as in `SevenLastTwoOld.over_of_forbidden`, and all followers outside `offRows` have one colour.  Then the start is over
in time, **or** every follower beside `g` has the colour `a`, some follower has an old target, and every follower `i` with an old target is in the state (D2) of `SevenLastCrossLow.over_or_left_low`: it had this
target at `s` and did not look since, the leader of its half is exactly at `R` with a target not above `R`, and so on; and it is the only one in its half, so there are at most two. -/
theorem over_of_foreign_many (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (st : s ≤ t)
    (JK : ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hc : SevenLooseCut.Called r α c t g)
    (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g)
    (kj : ∃ k j, k ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t k).1 ∧ tgt r α c t k = plc r α c t k ∧ ¬ SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k ∧
      j ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t j).1 ∧ j ≠ k)
    (two : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t))
    (hE : r.EpochsBetween (J + N + 4 + (3 + sunkEpochs J N (SevenStartEnds.size δ w.1)) +
      SevenLastStart.startEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ((∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) ∧ (∃ i, Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i ≠ plc r α c t i) ∧
      ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → tgt r α c s i ≠ plc r α c s i ∧ (∀ v, s ≤ v → v < t → ¬ r.Looks v i) ∧
        rowOf w.1.col (row X (rk (palette w.1.col) a)) i + 1 ≤ (tgt r α c t i).2 ∧ (tgt r α c t i).2 < (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ row X (rk (palette w.1.col) a) ∧
        ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t i).1 ∧ (plc r α c t p).2 = row X (rk (palette w.1.col) a) ∧ (tgt r α c t p).2 ≤ row X (rk (palette w.1.col) a) ∧
          ∀ i', i' ≠ i → Inner w.1.n (plc r α c t i').1 → Own β (plc r α c t i').1 → tgt r α c t i' = plc r α c t i') := by
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  have tT := epochs_le hE
  have LO := (JK t st le_rfl).2
  have hS := LO.loose.sink
  have tm := team_le D ((JK t st le_rfl).1.all D)
  have E₁ : r.EpochsBetween (J + N + 4) t T := epochs_fewer hE (by omega)
  have E₂ : r.EpochsBetween (J + N + 5) t T := epochs_fewer hE (by omega)
  have eg : tgt r α c t g = plc r α c t g := (D.look hc.2.1).1
  obtain ⟨k, j, kM, hk, kt, free, jM, hj, ne⟩ := kj
  have ck : w.1.col k = a := by_contra fun h =>
    hO (over_of_foreign_keel D (by omega) hF hH hN hJ hb hS hc.1 hc.2.1 V ha kM hk kt free jM hj ne (.inl h) E₁)
  have nh' := fun h => hO (over_of_foreign_keel D (by omega) hF hH hN hJ hb hS hc.1 hc.2.1 V ha kM hk kt free jM hj ne (.inr h) E₁)
  have nh := fun h => hO (over_of_foreign_keel D.symm (by omega) hF hH.symm hN hJ hb hS hc.1 hc.2.1 V ha kM hk kt free jM hj ne (.inr h) E₁)
  obtain ⟨f', d', Nf', h'⟩ := fit_or_high LO.half V
  obtain ⟨Ff', rf'⟩ := h'.resolve_right fun h => nh (.inl h.2)
  obtain ⟨f, d, Nf, h⟩ := fit_or_high LO.half' V
  obtain ⟨Ff, rf⟩ := h.resolve_right fun h => nh' (.inl h.2)
  have split : ∀ i, i ∈ halfOf (plc r α c t) b → i ∉ halfOf (plc r α c t) b' := fun i h1 h2 =>
    D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 h1).1) (mem_half.1 h1).2 (mem_half.1 h2).2)
  have rest : ∀ i, i ≠ f → i ≠ f' → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i := fun i h1 h2 hi => by
    rcases SevenLastCaseOne.half_own D (plc r α c t i).1 with h | h
    · exact rf' i (mem_half.2 ⟨hi.foll, h⟩) h2
    · exact rf i (mem_half.2 ⟨hi.foll, h⟩) h1
  -- who rests and is not `g` is near its row, so it has the one colour
  have calm : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i → w.1.col i = a := fun i hig hi h => by_contra fun h1 => by
    refine two ⟨i, k, ⟨fun h2 => ?_, hi⟩, ⟨kM, hk⟩, by rw [ck]; exact h1⟩
    have h3 := (mem_off.1 h2).2
    rw [h] at h3
    exact absurd (V.others i hig hi.foll).1 (not_le.2 h3)
  have one : ∀ i, i ≠ f → i ≠ f' → i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a := fun i h1 h2 h3 hi => calm i h3 hi (rest i h1 h2 hi)
  have hcol : ∀ {i}, Inner w.1.n (plc r α c t i).1 → (tgt r α c t i).2 = (plc r α c t i).2 → tgt r α c t i = plc r α c t i := fun {i} hi h => by
    have hc' : Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
    refine Prod.ext ?_ h
    rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells t) hc' hi), Settle.inner_at D.n5 (D.cells t) hi]
  -- what holds for a pending follower
  have flat : ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → i ≠ g ∧ (i = f ∨ i = f') ∧ (tgt r α c t i).2 < (plc r α c t i).2 ∧
      (plc r α c t i).2 ≤ row X (rk (palette w.1.col) a) ∧ rowOf w.1.col (row X (rk (palette w.1.col) a)) i + 1 ≤ (tgt r α c t i).2 ∧
      (tgt r α c s i ≠ plc r α c s i ∧ ∀ v, s ≤ v → v < t → ¬ r.Looks v i) ∧
      ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t i).1 ∧ (plc r α c t p).2 = row X (rk (palette w.1.col) a) ∧ (tgt r α c t p).2 ≤ row X (rk (palette w.1.col) a) ∧
        ∀ i', i' ≠ i → Inner w.1.n (plc r α c t i').1 → Own β (plc r α c t i').1 → tgt r α c t i' = plc r α c t i' := fun i hi hp => by
    have hig : i ≠ g := fun h => hp (by rw [h]; exact eg)
    have pend := lt_of_le_of_ne (hS i hi) fun h => hp (hcol hi h)
    rcases SevenLastCaseOne.half_own D (plc r α c t i).1 with ho | ho
    · have him : i ∈ halfOf (plc r α c t) b := mem_half.2 ⟨hi.foll, ho⟩
      obtain rfl : i = f' := by_contra fun h1 => hp (rf' i him h1)
      obtain ⟨h1, h2, h3, h4, u, hu, uf, u0⟩ := flat_of_fit D.symm n8 (JK t st le_rfl).1.symm (hb _ _ (D.lead t)).1 V ha (fun h => split f h Nf.mem)
        (fun u h1 h2 h3 hu => one u h2 h1 h3 hu) hig Nf' Ff' pend rfl nh
      exact ⟨hig, .inr rfl, pend, h3, h4, old_of_flat O.symm st tT (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first V him pend h1 hu uf u0,
        b, l, D.lead t, ho, h1, h2, fun i' h5 h6 h7 => rf' i' (mem_half.2 ⟨h6.foll, h7⟩) h5⟩
    · have him : i ∈ halfOf (plc r α c t) b' := mem_half.2 ⟨hi.foll, ho⟩
      obtain rfl : i = f := by_contra fun h1 => hp (rf i him h1)
      obtain ⟨h1, h2, h3, h4, u, hu, uf, u0⟩ := flat_of_fit D n8 (JK t st le_rfl).1 (hb _ _ (D.lead' t)).1 V ha (split f' Nf'.mem) one hig Nf Ff pend rfl nh'
      exact ⟨hig, .inl rfl, pend, h3, h4, old_of_flat O st tT JK first V him pend h1 hu uf u0,
        b', l', D.lead' t, ho, h1, h2, fun i' h5 h6 h7 => rf i' (mem_half.2 ⟨h6.foll, h7⟩) h5⟩
  -- a pending follower has the colour `a` too: with another colour it would be between the two rows of a service, place and target
  have all : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a := fun i hig hi => by
    by_cases hp : tgt r α c t i = plc r α c t i
    · exact calm i hig hi hp
    obtain ⟨-, hff, pend, h3, h4, -⟩ := flat i hi hp
    by_contra ca
    have e1 : rowOf w.1.col (row X (rk (palette w.1.col) a)) i = X - rk (palette w.1.col) a - rk (palette w.1.col) (w.1.col i) - 1 := by unfold rowOf row; ring
    have h5 := abs_le.1 (V.others i hig hi.foll).1
    rw [gap_eq] at h5
    rw [e1] at h4
    have e2 : row X (rk (palette w.1.col) a) = X - rk (palette w.1.col) a - 1 / 2 := by unfold row; ring
    rw [e2] at h3
    have h6 : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col i) := by
      rcases Nat.lt_trichotomy (rk (palette w.1.col) (w.1.col i)) (rk (palette w.1.col) a) with h | h | h
      · have : (rk (palette w.1.col) (w.1.col i) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h
        linarith [h5.1]
      · exact absurd (rk_eq_of_mem (mem_palette _ _) V.mem h) ca
      · exact_mod_cast h
    have hM : ∀ u ∈ ({f, f', g} : Finset (Fin w.1.n)), Inner w.1.n (plc r α c t u).1 := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [inner_of tm (mem_half.1 Nf.mem).1, inner_of tm (mem_half.1 Nf'.mem).1, hc.1]
    have out : ∀ {u}, u ∉ ({f, f', g} : Finset (Fin w.1.n)) → u ≠ f ∧ u ≠ f' ∧ u ≠ g := fun {u} hu => by simpa [not_or] using hu
    refine hO (SevenLastPending.over_of_foreignCall (M := {f, f', g}) D (by omega) hF hH hN (by linarith) hb hS hc.2.1 V ha (by simp) hM (crowd_three D n8 f f' g)
      (.inr (.inr ⟨i, by rcases hff with h | h <;> simp [h], fun u hu hu' => ?_⟩)) (fun u hu hu' => ?_) E₂)
    · have cu := one u (out hu).1 (out hu).2.1 (out hu).2.2 hu'
      have e3 : rowOf w.1.col X u = row X (rk (palette w.1.col) a) := by unfold rowOf; rw [cu]
      rw [e3, e1, e2]
      exact .inr (.inl ⟨⟨by linarith [h5.2], by linarith⟩, by linarith [h5.2], by linarith⟩)
    · rw [rest u (out hu).1 (out hu).2.1 hu']
      exact tame_views V (by simp) hu hu'.foll
  by_cases hp : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i ≠ plc r α c t i
  · exact hx ⟨all, hp, fun i hi h => by
      obtain ⟨-, -, h1, h2, h3, h4, h5⟩ := flat i hi h
      exact ⟨h4.1, h4.2, h3, h1, h2, h5⟩⟩
  -- all followers rest
  push Not at hp
  have lev : ∀ i j, i ≠ g → j ≠ g → Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → (plc r α c t i).2 = (plc r α c t j).2 := fun i j h1 h2 h3 h4 =>
    by_contra fun h => hO (SevenLastMono.over_of_foreign_open D (by omega) hF hH hN (by linarith) hb hc.1 hc.2.1 V ha
      (fun i hi hi' => by rw [hp i hi']; exact V.calm hi hi'.foll) (.inr (.inr ⟨fun i _ => hp i, i, j, h1, h2, h3, h4, h⟩)) E₁)
  have s1 := (high_or_sink LO.half V rfl).resolve_left fun h => nh (.inl h)
  have s2 := (high_or_sink LO.half' V rfl).resolve_left fun h => nh' (.inl h)
  refine hO (over_of_one_row D n8 hF hH hN (by linarith) hp (fun β p hp => (hb β p hp).1) (fun β p hp => ⟨(hb β p hp).2, ?_⟩) hc.1 hc.2.1 V ha all lev hE)
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [s1, s2]

/-! ## C1: hardly any follower outside `offRows` rests -/

/-- **C1 with `n ≥ 8`: beside any two followers there is a third one with an old target.**  `g` reads the level `X`. -/
theorem third_old (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) (V : Views w.1.col (plc r α c t) g a X)
    (few : ¬ ∃ k j, k ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t k).1 ∧ tgt r α c t k = plc r α c t k ∧ ¬ SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k ∧
      j ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t j).1 ∧ j ≠ k) (f f' : Fin w.1.n) :
    ∃ i, i ≠ f ∧ i ≠ f' ∧ Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i ≠ plc r α c t i := by
  by_contra hno
  push Not at hno
  have ok : ∀ {i}, i ∉ ({f, f', g} : Finset (Fin w.1.n)) ∧ Inner w.1.n (plc r α c t i).1 →
      i ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i = plc r α c t i := fun {i} ⟨h1, hi⟩ => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
    have h2 := hno i h1.1 h1.2.1 hi
    refine ⟨fun h => ?_, hi, h2⟩
    have h3 := (mem_off.1 h).2
    rw [h2] at h3
    exact absurd (V.others i h1.2.2 hi.foll).1 (not_le.2 h3)
  obtain ⟨p, q, u, hp, hq, hu, qp, up, uq⟩ := crowd_three (t := t) D n8 f f' g
  exact rest_le_two tm D.even few (ok hp) (ok hq) (ok hu) qp up uq

/-- **C1 with exactly two old targets needs `n = 6`.** -/
theorem six_of_two (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) (V : Views w.1.col (plc r α c t) g a X)
    (few : ¬ ∃ k j, k ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t k).1 ∧ tgt r α c t k = plc r α c t k ∧ ¬ SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k ∧
      j ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t j).1 ∧ j ≠ k)
    (rest : ∀ i, i ≠ f → i ≠ f' → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) : w.1.n = 6 := by
  by_contra h6
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.1 D.even
  obtain ⟨i, h1, h2, h3, h4⟩ := third_old D (by omega) tm V few f f'
  exact h4 (rest i h1 h2 h3)

/-- **C1 with `n ≥ 8`: some half is `KeptAt`**, and its leader is, place and target, more than `3/4` above the row of the colour that `g` reads. -/
theorem kept_of_few (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) (K : LooseOrder r α c b b' l l' t) (V : Views w.1.col (plc r α c t) g a X)
    (few : ¬ ∃ k j, k ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t k).1 ∧ tgt r α c t k = plc r α c t k ∧ ¬ SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k ∧
      j ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t j).1 ∧ j ≠ k) :
    ∃ β p ν d, Leads (plc r α c t) β p ∧ Nearest (plc r α c t) w.1.col β ν d ∧ KeptAt r α c β p ν d t ∧ row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t p).2 ∧
      row X (rk (palette w.1.col) a) + 3 / 4 < (tgt r α c t p).2 := by
  obtain ⟨f', d', Nf', ⟨-, rf'⟩ | h⟩ := fit_or_high K.half V
  swap
  · exact ⟨b, l, f', d', D.lead t, Nf', h⟩
  obtain ⟨f, d, Nf, ⟨-, rf⟩ | h⟩ := fit_or_high K.half' V
  swap
  · exact ⟨b', l', f, d, D.lead' t, Nf, h⟩
  obtain ⟨i, h1, h2, hi, h3⟩ := third_old D n8 tm V few f f'
  rcases SevenLastCaseOne.half_own D (plc r α c t i).1 with h | h
  · exact absurd (rf' i (mem_half.2 ⟨hi.foll, h⟩) h2) h3
  · exact absurd (rf i (mem_half.2 ⟨hi.foll, h⟩) h1) h3

/-! ## From `LooseOrder` -/

/-- **From `LooseOrder`, what is left**, even `n ≥ 8`: `SevenLastCrossLow.over_or_left_low` with a smaller case C.  In case C two followers `i`, `j` have old targets, `RemainsMany` holds for what `g` reads, and
one of these is true.  (C1) There are no `k` and `j` outside `offRows` as in `SevenLastTwoOld.over_of_forbidden`; then three or more followers have old targets, and some half is `KeptAt` with a high leader.
(C2, true) `g` reads its true colour, all followers outside `offRows` have one colour, and some target is at least `3/4` below its row.  (C2, foreign) all followers beside `g` have the colour `a` that `g` reads,
and each follower with an old target is in the state (D2) of case D and is the only one in its half. -/
theorem over_or_left_many (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ SevenLooseReturn.Loose r α c b b' l l' t ∧
      ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) ∧
      ((¬ ∃ g, SevenLooseCut.Called r α c t g ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ ∃ g a X i j, SevenLooseCut.Called r α c t g ∧
          i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j ∧
          Views w.1.col (plc r α c t) g a X ∧ RemainsMany r α c l l' g a X t ∧
          (((¬ ∃ k j, k ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t k).1 ∧ tgt r α c t k = plc r α c t k ∧
                ¬ SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k ∧ j ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t j).1 ∧ j ≠ k) ∧
              (∀ f f', ∃ i, i ≠ f ∧ i ≠ f' ∧ Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i ≠ plc r α c t i) ∧
              ∃ β p ν d, Leads (plc r α c t) β p ∧ Nearest (plc r α c t) w.1.col β ν d ∧ KeptAt r α c β p ν d t ∧
                row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t p).2 ∧ row X (rk (palette w.1.col) a) + 3 / 4 < (tgt r α c t p).2) ∨
            (a = w.1.col g ∧ ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧
              ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) ∨
            (a ≠ w.1.col g ∧ (∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) ∧
              ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → tgt r α c s i ≠ plc r α c s i ∧ (∀ v, s ≤ v → v < t → ¬ r.Looks v i) ∧
                rowOf w.1.col (row X (rk (palette w.1.col) a)) i + 1 ≤ (tgt r α c t i).2 ∧ (tgt r α c t i).2 < (plc r α c t i).2 ∧
                (plc r α c t i).2 ≤ row X (rk (palette w.1.col) a) ∧
                ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t i).1 ∧ (plc r α c t p).2 = row X (rk (palette w.1.col) a) ∧
                  (tgt r α c t p).2 ≤ row X (rk (palette w.1.col) a) ∧
                  ∀ i', i' ≠ i → Inner w.1.n (plc r α c t i').1 → Own β (plc r α c t i').1 → tgt r α c t i' = plc r α c t i'))) ∨
        ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ ∃ g f a X, SevenLooseCut.Called r α c t g ∧ Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧
          (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) ∧ Views w.1.col (plc r α c t) g a X ∧ Crosses r α c l l' f g a X t ∧
          tgt r α c t f ≠ plc r α c t f ∧
          (a = w.1.col g ∨ (a ≠ w.1.col g ∧ tgt r α c s f ≠ plc r α c s f ∧ (∀ v, s ≤ v → v < t → ¬ r.Looks v f) ∧ w.1.col f = a ∧
            rowOf w.1.col (row X (rk (palette w.1.col) a)) f + 1 ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 < (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ row X (rk (palette w.1.col) a) ∧
            ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t f).1 ∧ (plc r α c t p).2 = row X (rk (palette w.1.col) a) ∧
              (tgt r α c t p).2 ≤ row X (rk (palette w.1.col) a))))) := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hH0 := hH.1
  -- the same first last step, with the number of epochs that follow it
  have more := fun k => SevenLastPending.over_or_first (J := J) (T := T) (k := k) D (by omega) hF hH hN (by linarith) K
  have left := SevenLastCrossLow.over_or_left_low D n8 hF hH hN hJ K (T := T)
  obtain ⟨A, hA⟩ : ∃ A, A = SevenLastCrossLow.oneMore w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) := ⟨_, rfl⟩
  have eA := SevenLastCrossLow.leftEpochs_eq w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)
  rw [← hA] at eA
  have A₁ : J + N + 4 + (3 + sunkEpochs J N (SevenStartEnds.size δ w.1)) + SevenLastStart.startEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) ≤ A :=
    hA ▸ SevenLastCrossLow.more_le _ _ _ _ _ _ _
  have A₂ : SevenLastPending.oneEpochs J N (SevenStartEnds.size δ w.1) ≤ A := by
    rw [hA]; unfold SevenLastCrossLow.oneMore; rw [Nat.add_assoc]; exact Nat.le_add_right _ _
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
  refine .inr ⟨t', st, tT, hL, first, S, LO, ?_⟩
  by_cases x1 : ∃ g, SevenLooseCut.Called r α c t' g ∧ ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β
  swap
  · exact .inl x1
  by_cases x2 : ∃ β p, Leads (plc r α c t') β p ∧ (tgt r α c t' p).1 ≠ β
  · exact .inr (.inl x2)
  rcases h with h | h | ⟨i, j, h1, h2, h3, h4, h5⟩ | h
  · exact absurd x1 h
  · exact absurd h x2
  swap
  · exact .inr (.inr (.inr h))
  obtain ⟨g, hc, hb₀⟩ := x1
  have hb : ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β ∧ (tgt r α c t' p).1 = β := fun β p hp => ⟨hb₀ β p hp, by_contra fun h => x2 ⟨β, p, hp, h⟩⟩
  have JK := LO fun β p h => by rw [(hb β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
  have tm := team_le D ((JK t' st le_rfl).1.all D)
  obtain ⟨a, X, V, R⟩ := (SevenLastTwoOld.over_or_many D (by omega) hF hH hN hJ hb S.sink hc (epochs_fewer E A₂)).resolve_left hO
  refine .inr (.inr (.inl ⟨hb, g, a, X, i, j, hc, h1, h2, h3, h4, h5, V, R, ?_⟩))
  by_cases few : ∃ k j, k ∉ offRows r α c X t' ∧ Inner w.1.n (plc r α c t' k).1 ∧ tgt r α c t' k = plc r α c t' k ∧
      ¬ SevenLastPending.First (offRows r α c X t') w.1.col (plc r α c t') k ∧ j ∉ offRows r α c X t' ∧ Inner w.1.n (plc r α c t' j).1 ∧ j ≠ k
  swap
  · exact .inl ⟨few, third_old D n8 tm V few, kept_of_few D n8 tm (JK t' st le_rfl).2 V few⟩
  obtain ⟨two, far⟩ := R.2.1.resolve_left fun h => h few
  by_cases ha : a = w.1.col g
  · exact .inr (.inl ⟨ha, two, far ha⟩)
  · obtain ⟨h6, -, h7⟩ := (over_of_foreign_many D n8 hF hH hN hJ st JK first hb hc V ha few two (epochs_fewer E A₁)).resolve_left hO
    exact .inr (.inr ⟨ha, h6, h7⟩)

end runs

end SevenLastManyOld

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
