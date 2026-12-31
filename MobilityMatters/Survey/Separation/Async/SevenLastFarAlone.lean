module

public import MobilityMatters.Survey.Separation.Async.SevenLastAloneRest

@[expose] public section

/-!
# Even teams, `n ≥ 6`: a last step of a leader with one follower pending, case A2.2 closed

Hub task 7712, after 7708 (`SevenLastAloneRest.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory
in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

`SevenLastAloneRest.over_or_left_rest` leaves A1, A2.1, A2.2, B, C, D at the first last step with moves pending.  **Here A2.2 is closed in full, so it is no longer a case.**  Of A2.1 only the part
in which a second follower is at a forbidden height is closed; **A2.1 stays open**, and A1, B, C, D are as before.

## Results

1. **A2.2 in full** (`over_of_wrongCaller`): `f` is pending, `g` rests at a height that `SevenHaltSix.Fit` forbids, and every other follower is `First` beside `f`.  The start is over in time.  The
   statement does not ask `n = 6`.
2. **What is behind it** (`over_of_served`): it is enough that for each leader some follower other than `f` and `g` has its colour and is the closest one of this colour (`Served`).
3. **A2.1 with a forbidden follower beside `f`** (`over_of_aloneWrong`): the start is over in time.
4. **The reduction without A2.2** (`over_or_left_far`), the new version of `over_or_left_rest`.  In its case A2.1 all followers other than `f` are at heights that `Fit` allows.

## Why

* **A2.2.**  A follower looks and does not stay only if it reads some level `Y`.  Off its row under `Y` may be only a follower that is the closest one of its colour for a leader of this colour.  `g` never
  is: for each leader another follower is closer.  So under every reading `g` is exactly on its row (`reads_on`), and the readers beside `f` take their true colour.  Hence `Y` is `X` moved by the
  height of `g`, and under `Y` the follower `g` is one that no leader can take for its caller.  From there `over_of_level` ends the start: by `SevenHaltSix.over_of_fit` if the target of `f` is allowed
  under `Y`, else by `SevenLastTwoOld.Hull.ends`.
* **If nobody ever reads a level**, `f` lands and all followers rest.  Two colours are left beside `f`, so there is no homecoming and every good view of a leader is one of the final phase.  Such a view
  ends the start by `SevenLastAlone.alone_core`; without one the leader is blind, and `SevenLastMono.blind_end` ends it.
* **A2.1 with a forbidden `g`.**  `g` calls the looking leader `p` under a colour that `p` has not.  So some follower `k` beside `f` and `g` is the closest one for no leader and is exactly on the row.
  `g` has the colour of `k` and another height, less than `1/4` away: no service fits both (`final_of_off`), and there is no homecoming.  `g` freezes all followers but `f`, which stays `3/4` off its
  row once it is there, and this excludes the final views.  Both leaders are blind.

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders.  *Frame* is `hF : IsFrame`.  *Low* is `hH`: in the frame each leader is at most `H` above each
follower.  *Sizes* are `hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + 8κ + 10 ≤ J(δ/α)`, with `κ` the number of colours.  *Epochs* is `hE`: that many epochs follow, up to `T`; the conclusion is
`Over` at some time `u ≤ T`, which may be before `t`.  *Home* is `hb`: each leader is on its base column and so is its target.  *Loose* is `L : SevenLooseReturn.Loose` at `t`.  *Final* is `hp`, `hX`:
the leader `p` has a final view under `X`.  *Others rest* is `rest`: each follower other than `f` has its place as its target.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_wrongCaller`** (A2.2) | `D`, `6 ≤ n`, Frame, Low, Sizes, Loose, Home, `hP` (`Present`), `hf` (`f` a follower), Others rest, Final, `gf`, `hg` (`g` another follower), `bg` (`Fit` forbids its height), `first` (all others are `First` beside `f`), Epochs (`2 aloneEpochs`) | PROVED here, over time |
| **`over_of_served`** | `D`, `6 ≤ n`, Frame, Low, Sizes, Loose, Home, `hP`, `hf`, `rest` (the others rest, at most `1/4` off their rows), `place`, `old` (`f` and its target from `κ + 1` below to `1/4` above its row), `hg`, `gf`, `hk`, `kf`, `k0` (`k` is on its row), `kg` (`k` and `g` have two colours), `S : Served`, Epochs (`2 aloneEpochs`) | PROVED here, over time |
| **`over_of_aloneWrong`** (part of A2.1) | `D`, `6 ≤ n`, Frame, Low, Sizes, Home, `hf`, Others rest, Final, `far` (the target of `f` at least `3/4` below its row), `one` (all others have one colour), `gf`, `hg`, `bg`, Epochs (`aloneEpochs`) | PROVED here, over time |
| **`over_or_left_far`** | `D`, `6 ≤ n`, Frame, Low, Sizes, `K : LooseOrder` at `s`, Epochs (`leftEpochs6 + 4 aloneEpochs`): over, or a first last step in A1, A2.1, B, C or D | PROVED here, over time; the five cases are OPEN |
| `over_of_level` | `D`, `6 ≤ n`, Frame, Low, Sizes, `home` (places of the leaders on their base columns), `R`, `R'` (both leaders `Rim`), `hf`, `rest` (the others rest, at most `1/4` off their rows under `Y`), `hg`, `gf`, `g0` (`g` on its row under `Y`), `free` (`g` not `First` beside `f`), `hk`, `kf`, `kg`, `pf` (`f` at most `1/4` off its row, or at rest), `low`, `dp` (`f` and its target under `Y - 1/4` and at most `κ + 2` below its row), `hP`, `pl` (if the target of `f` is allowed, all places are), Epochs (`aloneEpochs`) | PROVED here, over time |
| `reads_on` | `Team`, `n` even, `S : Served`, `hg`, `gf`, `hk`, `kf`, `hj`, `jf`, `jk` (`g`, `k`, `j` followers beside `f`, `j ≠ k`), `k0`, `near` (those beside `f` near their rows), `V` (`i` reads `Y`), `hi` | PROVED here, one view |
| `fits_of_views` | `V` (`i` reads `Y`), `hi`, `ha` (its true colour), `hj` | PROVED here, one view |
| `final_of_off` | `Team`, `home`, `hk`, `k0`, `hg`, `g0`, `g1` (`g` off its row, at most `1/4`), `kg` (one colour), `hp`, `hS` (a good view of a leader) | PROVED here, one view |
| `Served.same`, `Served.not_first` | two `Team`s with one `e`, `S`; `S`, `Team`, `n` even, `hg`, `gf` | PROVED here |
| `Served` | | DEFINED: a condition on one view |

**Not covered here.**  At the first last step `t`, `Loose` holds, some robot has an old target, and one of these is true.

* **A2.1.**  Home, the step of a leader `p` with a final view under `X`, one follower `f` pending, `Present`; the target of `f` is at least `3/4` below its row; all other followers have one colour, not
  that of `f`, rest, and are at heights that `Fit` allows.  The place of `f` may still be forbidden.  By hand, no Lean statement: if the colour of `f` comes before that of the others, a leader of the
  colour of `f` should stay above their row `R`, and then no service begins; if it comes after, both leaders can be at `R` when `f` passes its own row under `R`, a service can begin with `f` still
  pending, and what follows this service is what is missing.
* **A1.**  A leader strictly inside its base column with its target on it, all followers exactly on their rows, at most one of them with an old target: not touched.
* **B.**  Some leader has an old target off its base column, inside or outside: not touched.
* **C** (two or more followers with old targets) and **D** (the step of a called follower while one other follower is pending, with `Remains`) as in `SevenLastSixAway.lean`: not touched.

Also not covered: that a run comes to `LooseOrder` from every entry to the start; what follows such a last step in the five cases, so a bound for the whole start; `n = 4`; odd teams; the correctness of
the whole program and the headline row for Theorem 2.  No admitted run that is never over is given, and none is excluded in the cases A1, A2.1, B, C, D.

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

namespace SevenLastFarAlone

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_near final_off)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn Rel)
open SevenLoosePending (team_le)
open SevenLooseInner (LastStep row_ex)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseReturn (Loose LastRise)
open SevenOver (HomeX)
open SevenHaltSix
open SevenLastFalls (gap_eq look_read rk_close Views TwoBeside)
open SevenLastPending (Present TwoHues)
open SevenLastTwoOld (Keel Hull Afloat)
open SevenLastAlone (home_of absentEpochs aloneEpochs alone_core)
open SevenLastAloneRest (rim_go same_fst)

/-! ## One view: a follower that no leader can take for its caller fixes the level of every reading -/

section static

variable {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β Ξ X Y ρ : ℝ} {p i f g k j : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **Every leader is served without `f` and `g`**: some follower other than these two has its colour and is the closest one of this colour, `f` left out. -/
def Served (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (f g : Fin n) : Prop :=
  ∀ β p, Leads x β p → ∃ k, k ≠ f ∧ k ≠ g ∧ Foll n (x k).1 ∧ col k = col p ∧ ∀ q, q ≠ f → Foll n (x q).1 → col q = col p → |(x k).1 - β| ≤ |(x q).1 - β|

theorem Served.same (h : Team x col e) (h' : Team x' col e) (S : Served col x f g) : Served col x' f g := fun β p hp => by
  obtain ⟨k, k1, k2, k3, k4, k5⟩ := S β p ((h.same_lead h').1 hp)
  refine ⟨k, k1, k2, (h.same_foll h').2 k3, k4, fun q hq hqF hc => ?_⟩
  have hqF := (h.same_foll h').1 hqF
  rw [h.same_abs h' k3, h.same_abs h' hqF]
  exact k5 q hq hqF hc

/-- If every leader is served without `f` and `g`, then `g` is not `First` beside `f`. -/
theorem Served.not_first (S : Served col x f g) (h : Team x col e) (ho : ¬ Odd n) (hg : Foll n (x g).1) (gf : g ≠ f) : ¬ SevenLastPending.First {f} col x g :=
  fun ⟨β, p, hp, hc, H⟩ => by
    obtain ⟨k, k1, k2, k3, k4, k5⟩ := S β p hp
    exact k2 (only_one h ho hp.1 k3 hg (k5 g gf hg hc.symm) (H k (by simpa using k1) k3 (k4.trans hc)))

/-- **Who reads its true colour reads places that `Fit` allows.** -/
theorem fits_of_views (V : Views col x i a Y) (hi : Foll n (x i).1) (ha : a = col i) (hj : Foll n (x j).1) : Fit col x j (gap col x Y j) := by
  subst ha
  by_cases hij : j = i
  · subst hij
    refine ⟨V.own.1, fun h0 => ?_⟩
    obtain ⟨β, p, hp, hc, ht, H⟩ := V.own.2 h0
    refine ⟨β, p, hp, ⟨hi, hc.symm, fun q hq hqc => ?_⟩, ht⟩
    by_cases hqi : q = j
    · rw [hqi]
    · exact H q hqi hq (hqc.trans hc)
  · obtain ⟨h1, h2⟩ := V.others j hij hj
    refine ⟨h1, fun h0 => ?_⟩
    obtain ⟨β, p, hp, hc, ht, H, H'⟩ := h2 h0
    refine ⟨β, p, hp, ⟨hj, hc.symm, fun q hq hqc => ?_⟩, ht⟩
    by_cases hqi : q = i
    · rw [hqi]; exact H' (by rw [← hqi]; exact hqc.trans hc)
    · exact H q hqi hq (hqc.trans hc)

/-- **Every reading has `g` on its row.**  Every leader is served without `f` and `g`; the followers other than `f` are near their rows under `X`, and `k` is exactly on its row.  Whoever reads a level
`Y`, reads one at most `1/4` from `X` under which `g` is on its row; and who is not `f` reads its true colour. -/
theorem reads_on (h : Team x col e) (ho : ¬ Odd n) (S : Served col x f g) (hg : Foll n (x g).1) (gf : g ≠ f) (hk : Foll n (x k).1) (kf : k ≠ f)
    (hj : Foll n (x j).1) (jf : j ≠ f) (jk : j ≠ k) (k0 : gap col x X k = 0) (near : ∀ i, i ≠ f → Foll n (x i).1 → |gap col x X i| ≤ 1 / 4)
    (V : Views col x i a Y) (hi : Foll n (x i).1) : |Y - X| ≤ 1 / 4 ∧ (i ≠ f → a = col i) ∧ gap col x Y g = 0 := by
  have o1 := abs_le.1 V.own.1
  have own : i ≠ f → a = col i := fun hif => by
    refine rk_close V.mem (mem_palette col i) ?_
    have i1 := abs_le.1 (near i hif hi)
    rw [gap_eq] at i1
    unfold row at o1
    rw [abs_lt]
    by_cases hki : k = i
    · subst hki
      have j1 := abs_le.1 (near j jf hj)
      have j2 := abs_le.1 (V.others j jk hj).1
      rw [SevenHaltSix.gap_shift (Ξ := X)] at j2
      rw [gap_eq] at k0
      constructor <;> linarith [o1.1, o1.2, j1.1, j1.2, j2.1, j2.2]
    · have j2 := abs_le.1 (V.others k hki hk).1
      rw [SevenHaltSix.gap_shift (Ξ := X), k0] at j2
      constructor <;> linarith [o1.1, o1.2, i1.1, i1.2, j2.1, j2.2]
  refine ⟨?_, own, ?_⟩
  · by_cases hki : k = i
    · subst hki
      have ha := own kf
      subst ha
      rw [gap_eq] at k0
      unfold row at o1
      exact abs_le.2 ⟨by linarith [o1.2], by linarith [o1.1]⟩
    · have j2 := abs_le.1 (V.others k hki hk).1
      rw [SevenHaltSix.gap_shift (Ξ := X), k0] at j2
      exact abs_le.2 ⟨by linarith [j2.2], by linarith [j2.1]⟩
  · by_contra h0
    by_cases hig : g = i
    · subst hig
      have ha := own gf
      subst ha
      obtain ⟨β, p, hp, hc, -, H⟩ := V.own.2 h0
      obtain ⟨q, q1, q2, q3, q4, q5⟩ := S β p hp
      exact q2 (only_one h ho hp.1 q3 hg (q5 g gf hg hc.symm) (H q q2 q3 (q4.trans hc)))
    · obtain ⟨β, p, hp, hc, -, H, H'⟩ := (V.others g hig hg).2 h0
      obtain ⟨q, q1, q2, q3, q4, q5⟩ := S β p hp
      refine q2 (only_one h ho hp.1 q3 hg (q5 g gf hg hc.symm) ?_)
      by_cases hqi : q = i
      · subst hqi; exact H' ((own q1).trans (q4.trans hc))
      · exact H q hqi q3 (q4.trans hc)

end static

/-! ## Runs -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β H X Y Ξ B D₀ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g p k j : Fin w.1.n}
  {s t τ u v T N J : ℕ} {a : Fin w.1.m} {x₀ : Fin w.1.n → ℝ × ℝ}

/-- **A level `Y` under which `g` is on its row ends the start.**  All leaders are at places on their base columns, their targets may be outside; the followers other than `f` rest near their rows
under `Y`; `g` is exactly on its row and not `First` beside `f`; another follower `k` has another colour; and if the target of `f` is allowed, then so are all places. -/
theorem over_of_level (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (R : Rim r α c b l t) (R' : Rim r α c b' l' t) (hf : Inner w.1.n (plc r α c t f).1)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i ∧ |gap w.1.col (plc r α c t) Y i| ≤ 1 / 4)
    (hg : Inner w.1.n (plc r α c t g).1) (gf : g ≠ f) (g0 : gap w.1.col (plc r α c t) Y g = 0) (free : ¬ SevenLastPending.First {f} w.1.col (plc r α c t) g)
    (hk : Inner w.1.n (plc r α c t k).1) (kf : k ≠ f) (kg : w.1.col k ≠ w.1.col g)
    (pf : |gap w.1.col (plc r α c t) Y f| ≤ 1 / 4 ∨ tgt r α c t f = plc r α c t f)
    (low : (plc r α c t f).2 < Y - 1 / 4 ∧ (tgt r α c t f).2 < Y - 1 / 4)
    (dp : -((palette w.1.col).card + 2 : ℝ) ≤ gap w.1.col (plc r α c t) Y f ∧ -((palette w.1.col).card + 2 : ℝ) ≤ (tgt r α c t f).2 - rowOf w.1.col Y f)
    (hP : Present r α c l l')
    (pl : Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col Y f) → ∀ i, Inner w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) Y i))
    (hE : r.EpochsBetween (aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have tm := team_le D fun β p hp => (by rw [home β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have r1 : ∀ i, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := fun i => by exact_mod_cast rk_pos (mem_palette w.1.col i)
  have low' : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 < Y - 1 / 4 ∧ (tgt r α c t i).2 < Y - 1 / 4 := fun i hi => by
    by_cases hif : i = f
    · rw [hif]; exact low
    · obtain ⟨h1, h2⟩ := rest i hif hi
      have h3 := (abs_le.1 h2).2
      rw [gap_eq] at h3
      rw [h1]; constructor <;> linarith [r1 i]
  have dp' : ∀ i, Inner w.1.n (plc r α c t i).1 → -((palette w.1.col).card + 2 : ℝ) ≤ gap w.1.col (plc r α c t) Y i ∧
      -((palette w.1.col).card + 2 : ℝ) ≤ (tgt r α c t i).2 - rowOf w.1.col Y i := fun i hi => by
    by_cases hif : i = f
    · rw [hif]; exact dp
    · obtain ⟨h1, h2⟩ := rest i hif hi
      have h3 := (abs_le.1 h2).1
      have h4 : (tgt r α c t i).2 - rowOf w.1.col Y i = gap w.1.col (plc r α c t) Y i := by rw [h1]; rfl
      rw [h4]; constructor <;> linarith
  have near' : ∀ i, i ∉ ({f} : Finset (Fin w.1.n)) → Inner w.1.n (plc r α c t i).1 →
      |gap w.1.col (plc r α c t) Y i| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col Y i| ≤ 1 / 4 := fun i hi hi' => by
    obtain ⟨h1, h2⟩ := rest i (by simpa using hi) hi'
    rw [h1]; exact ⟨h2, h2⟩
  have g1 : (tgt r α c t g).2 - rowOf w.1.col Y g = 0 := by rw [(rest g gf hg).1]; exact g0
  have ne : k ≠ g := fun h => kg (by rw [h])
  have A : Hull r α c e b b' l l' g k {f} (plc r α c t) (H + 4 * (palette w.1.col).card + 5) ((palette w.1.col).card + 2) N T :=
    ⟨O, hn, hB, hR, by linarith, tm, fun i hi => by rw [Finset.mem_singleton.1 hi]; exact D.inner 0 hf, D.inner 0 hg, D.inner 0 hk, by simpa using gf, by simpa using kf, ne, free, by linarith⟩
  have S : Afloat r α c b b' l l' g {f} Y ((palette w.1.col).card + 2) t := ⟨g0, g1, near', low', dp', ⟨R.1, R.2.1⟩, ⟨R'.1, R'.2.1⟩,
    .inl ⟨k, g, by simpa using kf, by simpa using gf, D.inner 0 hk, D.inner 0 hg, kg⟩⟩
  have noh : ∀ τ, t ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ h1 h2 ⟨H, hH, _⟩ => by
    have S' := A.keeps S τ h1 h2
    have hk' := D.inner τ (D.inner 0 hk)
    have hg' := D.inner τ (D.inner 0 hg)
    exact kg (level_colour (S'.near k (by simpa using kf) hk').1 (S'.near g (by simpa using gf) hg').1 ((hH k hk').trans (hH g hg').symm))
  have out : ∀ {b b' l l'} (O : Opn r α c e b b' l l' T) (_ : ∀ t ≤ T, Rel r α c (H + 4 * (palette w.1.col).card + 5) l t ∧ Rel r α c (H + 4 * (palette w.1.col).card + 5) l' t)
      (_ : Rim r α c b' l' t), offs b' (tgt r α c t l').1 = 0 := by
    intro b b' l l' O hR R'
    refine le_antisymm (not_lt.1 fun h => ?_) R'.2.1
    obtain ⟨q, E, hq⟩ : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold aloneEpochs; omega)
    obtain ⟨q', q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look O.duo E l'
    exact O.outside_end hB hR (s := q') ⟨by rw [q3]; exact h, by rw [q4]; exact h⟩ (fun τ m1 m2 => noh τ (by omega) m2) (by linarith) (epochs_earlier q2.le hq)
  have hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β := fun β p hp => by
    refine ⟨home β p hp, ?_⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact base_of_offs D.b0 (out O.symm (fun t ht => (hR t ht).symm) R)
    · exact base_of_offs D.b0' (out O hR R')
  by_cases ff : Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col Y f)
  · have hT := epochs_le hE
    have hg1 := (low' g hg).1
    refine hO (over_of_fit D hn hF hH hN (Ξ := Y) (R := H + 4 * (palette w.1.col).card + 5) (by linarith) hP (fun β p hp => ⟨(hb β p hp).1, (hb β p hp).2, ?_⟩)
      (fun i hi => ⟨pl ff i hi, ?_⟩) (epochs_fewer hE (by unfold aloneEpochs; omega)))
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith [((hR t hT).1 g hg).2.1]
      · linarith [((hR t hT).2 g hg).2.1]
    · by_cases hif : i = f
      · rw [hif]; exact ff
      · rw [(rest i hif hi).1]; exact pl ff i hi
  · refine A.ends S (D.inner 0 hf) ff ?_ (by linarith) (epochs_fewer hE (by unfold aloneEpochs; omega))
    by_cases far : 3 / 4 ≤ |(tgt r α c t f).2 - rowOf w.1.col Y f|
    · exact .inr far
    · refine .inl fun i hi => ?_
      by_cases hif : i = f
      · subst hif
        refine ⟨?_, not_le.1 far⟩
        rcases pf with h | h
        · exact h.trans_lt (by norm_num)
        · rw [h] at far; exact not_le.1 far
      · obtain ⟨h1, h2⟩ := near' i (by simpa using hif) hi
        exact ⟨h1.trans_lt (by norm_num), h2.trans_lt (by norm_num)⟩

/-- **Every leader is served without the two followers `f` and `g`: over in time**, whatever the target of `f` is.  All leaders are on their base columns with their targets; the followers other than
`f` rest near their rows under `X`, one of them, `k`, exactly on its row, and `g` has another colour than `k`; `f` is at most `κ + 1` below and at most `1/4` above its row, place and target.  No
condition on `n` other than `n ≥ 6`, and none on the view of the leader that looks at `t`. -/
theorem over_of_served (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (L : Loose r α c b b' l l' t)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hP : Present r α c l l') (hf : Inner w.1.n (plc r α c t f).1)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i ∧ |gap w.1.col (plc r α c t) X i| ≤ 1 / 4)
    (place : -((palette w.1.col).card + 1 : ℝ) ≤ gap w.1.col (plc r α c t) X f ∧ gap w.1.col (plc r α c t) X f ≤ 1 / 4)
    (old : -((palette w.1.col).card + 1 : ℝ) ≤ (tgt r α c t f).2 - rowOf w.1.col X f ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ 1 / 4)
    (hg : Inner w.1.n (plc r α c t g).1) (gf : g ≠ f) (hk : Inner w.1.n (plc r α c t k).1) (kf : k ≠ f) (k0 : gap w.1.col (plc r α c t) X k = 0) (kg : w.1.col k ≠ w.1.col g)
    (S : Served w.1.col (plc r α c t) f g)
    (hE : r.EpochsBetween (aloneEpochs J N (SevenStartEnds.size δ w.1) + aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have hR' := fun t ht => (hR t ht).symm
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hN' : H + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  have tm₀ := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have r1 : ∀ i, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := fun i => by exact_mod_cast rk_pos (mem_palette w.1.col i)
  have r2 : ∀ i, (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := fun i => by exact_mod_cast rk_le _ _
  have re : ∀ i, rowOf w.1.col X i = X - (rk (palette w.1.col) (w.1.col i) + 1 / 2) := fun i => rfl
  have ne : g ≠ k := fun h => kg (by rw [h])
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have t1 := epochs_le E₂
  have E₃ : r.EpochsBetween (N + 2 + 1) T₁ T := epochs_fewer E₂ (by unfold aloneEpochs; omega)
  -- the state: `f` alone may be on its way
  let St : ℕ → Prop := fun τ => (∀ i, i ≠ f → Inner w.1.n (plc r α c τ i).1 → plc r α c τ i = plc r α c t i ∧ tgt r α c τ i = plc r α c t i) ∧ Rim r α c b l τ ∧ Rim r α c b' l' τ ∧
    Loose r α c b b' l l' τ ∧ tgt r α c τ f = tgt r α c t f ∧ -((palette w.1.col).card + 1 : ℝ) ≤ gap w.1.col (plc r α c τ) X f ∧ gap w.1.col (plc r α c τ) X f ≤ 1 / 4
  have near : ∀ τ, St τ → ∀ i, i ≠ f → Inner w.1.n (plc r α c τ i).1 → |gap w.1.col (plc r α c τ) X i| ≤ 1 / 4 := fun τ ⟨h, _⟩ i hif hi => by
    unfold gap; rw [(h i hif hi).1]; exact (rest i hif (D.inner t hi)).2
  have zero : ∀ τ, St τ → gap w.1.col (plc r α c τ) X k = 0 := fun τ ⟨h, _⟩ => by
    unfold gap; rw [(h k kf (D.inner τ hk)).1]; exact k0
  have noh : ∀ τ, St τ → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ K ⟨H, hH, _⟩ =>
    kg (level_colour (near τ K k kf (D.inner τ hk)) (near τ K g gf (D.inner τ hg)) ((hH k (D.inner τ hk)).trans (hH g (D.inner τ hg)).symm))
  have fin : ∀ τ, St τ → ∀ {p}, (∃ β, Leads (plc r α c τ) β p) → Team (plc r α c τ) w.1.col e → (∀ β p, Leads (plc r α c τ) β p → (plc r α c τ p).1 = β) →
      Snd w.1.col (plc r α c τ) p → ∃ a ∈ palette w.1.col, ∃ Z, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c τ) p a) Z := fun τ K p ⟨β, hp⟩ tm home hS => by
    refine SevenLastPending.good_final (M := {f}) (Ξ := X) tm home (.inl ⟨k, g, ⟨by simpa using kf, D.inner τ hk⟩, ⟨by simpa using gf, D.inner τ hg⟩, kg⟩)
      ⟨k, by simpa using kf, (D.inner τ hk).foll, zero τ K⟩ (fun j hj hj' => near τ K j (by simpa using hj) (inner_of tm hj')) (fun i hi => ?_) hp hS
    rw [Finset.mem_singleton.1 hi]
    have h1 := K.2.2.2.2.2.2
    rw [gap_eq] at h1
    linarith [r1 f]
  -- nobody gets a new target: a reading would end the start
  have stay : ∀ τ, t ≤ τ → τ ≤ T₁ → St τ → ∀ i, Inner w.1.n (plc r α c τ i).1 → r.Looks τ i → tgt r α c (τ + 1) i = plc r α c τ i := by
    intro τ h1 h2 K i hi hl
    obtain ⟨e0, -, hT⟩ := D.look hl
    rcases SevenLastMono.stay_or_home O (by omega) K.2.1 K.2.2.1 hi hT with h | ⟨z1, z2⟩
    · exact h
    obtain ⟨tm, home⟩ := home_of D z1 z2
    rcases look_read tm D.even hi.foll hT home with h | ⟨a, Y, V, -⟩
    · exact h
    exfalso
    have S' := S.same tm₀ tm
    have hg' := D.inner τ hg
    have hk' := D.inner τ hk
    have hf' := D.inner τ hf
    obtain ⟨y1, own, g0⟩ := reads_on tm D.even S' hg'.foll gf hk'.foll kf hg'.foll gf ne (zero τ K) (fun i hif hi => near τ K i hif (inner_of tm hi)) V hi.foll
    obtain ⟨y2, y3⟩ := abs_le.1 y1
    obtain ⟨K1, K2, K3, K4, K5, K6, K7⟩ := K
    have gs : ∀ i, gap w.1.col (plc r α c τ) Y i = gap w.1.col (plc r α c τ) X i - (Y - X) := fun i => SevenHaltSix.gap_shift
    have rs : rowOf w.1.col Y f = rowOf w.1.col X f + (Y - X) := by unfold rowOf row; ring
    refine hO (over_of_level (J := J) (Y := Y) D hn hF hH hN hJ home K2 K3 hf' (fun j hjf hj => ⟨(K1 j hjf hj).2.trans (K1 j hjf hj).1.symm, ?_⟩) hg' gf g0
      (S'.not_first tm D.even hg'.foll gf) hk' kf kg ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ hP (fun ff j hj => ?_) (epochs_earlier h2 E₂))
    · by_cases hji : j = i
      · subst hji
        have := V.own.1
        rw [own hjf] at this; exact this
      · exact (V.others j hji hj.foll).1
    · by_cases hif : i = f
      · rw [← hif]; exact .inr e0
      · exact .inl (V.others f (Ne.symm hif) hf'.foll).1
    · rw [gap_eq] at K7; linarith [r1 f]
    · rw [K5]; linarith [old.2, re f, r1 f]
    · rw [gs]; linarith
    · rw [K5, rs]; linarith [old.1]
    · by_cases ha : a = w.1.col i
      · exact fits_of_views V hi.foll ha hj.foll
      · -- `f` with a foreign colour is far off its row
        have hif : i = f := by_contra fun h => ha (own h)
        subst hif
        rw [e0] at ff
        have f1 := abs_le.1 ff.1
        have f2 := abs_le.1 V.own.1
        have e1 : rowOf w.1.col Y i = Y - (rk (palette w.1.col) (w.1.col i) + 1 / 2) := rfl
        unfold row at f2
        rw [e1] at f1
        exact absurd (rk_close V.mem (mem_palette w.1.col i) (abs_lt.2 ⟨by linarith [f1.1, f1.2, f2.1, f2.2], by linarith [f1.1, f1.2, f2.1, f2.2]⟩)) ha
  have calm : ∀ τ, t ≤ τ → τ ≤ T₁ → St τ → ¬ LastRise r α c τ := fun τ h1 h2 K ⟨i, hi, hl, h3, _⟩ => by
    rw [stay τ h1 h2 K i hi hl] at h3; exact lt_irrefl _ h3
  have key : ∀ τ, t ≤ τ → τ ≤ T₁ → St τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      exact fun _ => ⟨fun i hif hi => ⟨rfl, (rest i hif hi).1⟩, rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2, rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2,
        L, rfl, place.1, place.2⟩
    | succ τ hτ ih =>
      intro h
      have K := ih (by omega)
      have no := noh τ K
      refine ⟨fun i hif hi' => ?_, rim_go O.symm hn (by omega) K.2.2.1 K.2.1 no (fin τ K ⟨b, D.lead τ⟩), rim_go O hn (by omega) K.2.1 K.2.2.1 no (fin τ K ⟨b', D.lead' τ⟩),
        SevenLooseReturn.loose_step O hB hR hN' (epochs_earlier h E₃) K.2.2.2.1 (calm τ hτ (by omega) K), ?_⟩
      · have hi := D.inner τ hi'
        obtain ⟨k1, k2⟩ := K.1 i hif hi
        rcases D.one τ i with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e2, -⟩
        · exact ⟨by rw [e1, k2, k1]; exact mix_self _ _, e2.trans k2⟩
        · exact ⟨(congrFun e2 i).trans k1, (stay τ hτ (by omega) K i hi hl).trans k1⟩
      · obtain ⟨-, -, -, -, K5, K6, K7⟩ := id K
        rcases D.one τ f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e2, -⟩
        · have e3 : gap w.1.col (plc r α c (τ + 1)) X f =
              gap w.1.col (plc r α c τ) X f + β * ((tgt r α c t f).2 - rowOf w.1.col X f - gap w.1.col (plc r α c τ) X f) := by
            unfold gap; rw [e1, K5]; show _ + β * (_ - _) - _ = _; ring
          refine ⟨e2.trans K5, ?_, ?_⟩ <;> rw [e3]
          · exact SevenLastSixBelow.way_ge K6 old.1 b0 b1
          · exact SevenLastTwoOld.way_le K7 old.2 b0 b1
        · refine ⟨by rw [stay τ hτ (by omega) K f (D.inner τ hf) hl, ← e0, K5], ?_, ?_⟩ <;> · unfold gap at K6 K7 ⊢; rwa [e2]
  -- `f` lands; then all followers rest
  obtain ⟨T₂, ⟨u, E, E₄⟩, E₅⟩ := epochs_add _ (show r.EpochsBetween ((J + (N + 2 + 1) + 1 + 1) + (haltEpochs J N (SevenStartEnds.size δ w.1) + absentEpochs J N)) t T₁ from
    epochs_fewer E₁ (by unfold aloneEpochs; omega))
  have t2 := epochs_le E₅
  have E₄ : r.EpochsBetween (J + (N + 2 + 1) + 1) u T₂ := E₄
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E f
  have E₄ := epochs_earlier v2.le E₄
  have v4 := epochs_le E₄
  have land : ∀ τ, v ≤ τ → τ ≤ T₁ → plc r α c τ f = tgt r α c t f := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => v3
    | succ τ hτ ih =>
      intro h
      have i1 := ih (by omega)
      rcases D.one τ f with ⟨β, -, -, e1, -⟩ | ⟨-, -, e2, -⟩
      · rw [e1, i1, (key τ (by omega) (by omega)).2.2.2.2.1]; exact mix_self _ _
      · rw [e2]; exact i1
  have O₂ : Opn r α c e b b' l l' T₂ := ⟨D, hF, fun u hu => hO' u (by omega)⟩
  -- a good view of a leader is that of a final phase while all rest
  have blind : ∀ τ, v ≤ τ → τ ≤ T₂ → ¬ Snd w.1.col (plc r α c τ) l' := by
    intro τ h1 h2 hS
    have K := key τ (by omega) (by omega)
    have z1 : offs b (plc r α c τ l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead τ) h D.b0 l' hS) K.2.1.1
    have z2 : offs b' (plc r α c τ l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' τ) h D.b0' l' hS) K.2.2.1.1
    obtain ⟨tm, home⟩ := home_of D z1 z2
    obtain ⟨a, -, Z, hI⟩ := fin τ K ⟨b', D.lead' τ⟩ tm home hS
    have E₆ := epochs_earlier h2 E₅
    have E₇ : r.EpochsBetween (N + 2 + 1) τ T₁ := epochs_fewer E₆ (by unfold absentEpochs; omega)
    have cal : ∀ v, τ ≤ v → v < T₁ → ¬ LastRise r α c v := fun v m1 m2 => calm v (by omega) m2.le (key v (by omega) m2.le)
    have y1 : (tgt r α c τ l).1 = b := base_of_offs D.b0 (le_antisymm (not_lt.1 fun h => SevenLooseReturn.target_out_end O.symm hB hR' hN' E₃ K.2.2.2.1.symm cal h E₇) K.2.1.2.1)
    have y2 : (tgt r α c τ l').1 = b' := base_of_offs D.b0' (le_antisymm (not_lt.1 fun h => SevenLooseReturn.target_out_end O hB hR hN' E₃ K.2.2.2.1 cal h E₇) K.2.2.1.2.1)
    obtain ⟨u', hu', h⟩ := alone_core (T := T₁) D.symm hn hF (⟨hH.1, fun g => (hH.2 g).symm⟩ : Low r α c H l' l) hN (by linarith) K.2.2.2.1.symm (fun β p hp => ⟨home β p hp, by
        rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact y1
        · exact y2⟩)
      (fun i hi => by
        by_cases hif : i = f
        · rw [hif, land τ h1 (by omega)]; exact K.2.2.2.2.1
        · exact (K.1 i hif hi).2.trans (K.1 i hif hi).1.symm) hI E₆
    exact hO' u' (by omega) h
  have hk0 : (plc r α c t k).2 = rowOf w.1.col X k := sub_eq_zero.1 k0
  refine SevenLastMono.blind_end (F := X - 2 * (palette w.1.col).card - 3 / 2) (y := rowOf w.1.col X k) O₂ hB (fun t ht => hR t (by omega)) hN' (D.inner 0 hk) J v
    (key v v1 (by omega)).2.2.1 (fun τ h1 h2 => ⟨noh τ (key τ (by omega) (by omega)), blind τ h1 h2⟩) (fun τ h1 h2 i hi => ?_) (fun τ h1 h2 => ?_) ?_ E₄
  · have K := key τ (by omega) (by omega)
    by_cases hif : i = f
    · subst hif
      have h3 := K.2.2.2.2.2.1
      rw [gap_eq] at h3; linarith [r2 i]
    · have h3 := (abs_le.1 (near τ K i hif hi)).1
      rw [gap_eq] at h3; linarith [r2 i]
  · obtain ⟨h3, h4⟩ := (key τ (by omega) (by omega)).1 k kf (D.inner τ hk)
    rw [h3, h4, hk0, sub_self, abs_zero]; norm_num
  · have h1 := ((hR v (by omega)).2 k (D.inner v hk)).2.1
    rw [((key v v1 (by omega)).1 k kf (D.inner v hk)).1, hk0, re] at h1
    linarith [r1 k]

/-! ## Case A2.2 -/

/-- **Case A2.2 in full.**  A final view of a leader `p` under `X` with one follower `f` pending, all leaders on their base columns with their targets; a second follower `g` rests at a height that
`Fit` forbids, and every follower other than these two is `First` beside `f`.  The start is over in time. -/
theorem over_of_wrongCaller (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (L : Loose r α c b b' l l' t)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hP : Present r α c l l') (hf : Inner w.1.n (plc r α c t f).1)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (hp : Leads (plc r α c t) β p)
    (hX : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) (gf : g ≠ f) (hg : Inner w.1.n (plc r α c t g).1)
    (bg : ¬ Fit w.1.col (plc r α c t) g (gap w.1.col (plc r α c t) X g))
    (first : ∀ i, i ≠ f → i ≠ g → Inner w.1.n (plc r α c t i).1 → SevenLastPending.First {f} w.1.col (plc r α c t) i)
    (hE : r.EpochsBetween (aloneEpochs J N (SevenStartEnds.size δ w.1) + aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 := fun i hi => by
    rw [← lev_gap]; exact final_near hX hi (ne_of tm hi.foll hp)
  -- the two others are the closest ones for the two leaders
  obtain ⟨i₁, a1, a2, -, a3⟩ := foll_ne tm hn D.even f g g
  obtain ⟨i₂, c1, c2, c4, c3⟩ := foll_ne tm hn D.even f g i₁
  obtain ⟨β₁, p₁, m1, m2, m3⟩ := first i₁ a1 a2 (inner_of tm a3)
  obtain ⟨β₂, p₂, n1, n2, n3⟩ := first i₂ c1 c2 (inner_of tm c3)
  have hβ : β₁ ≠ β₂ := by
    rintro rfl
    obtain rfl := tm.lead_one m1 n1
    exact c4 (only_one tm D.even m1.1 c3 a3 (n3 i₁ (by simpa using a1) a3 (m2.symm.trans n2)) (m3 i₂ (by simpa using c1) c3 (n2.symm.trans m2)))
  have S : Served w.1.col (plc r α c t) f g := by
    have s1 : ∀ q, q ≠ f → Foll w.1.n (plc r α c t q).1 → w.1.col q = w.1.col p₁ → |(plc r α c t i₁).1 - β₁| ≤ |(plc r α c t q).1 - β₁| := fun q hq hqF hc =>
      m3 q (by simpa using hq) hqF (hc.trans m2)
    have s2 : ∀ q, q ≠ f → Foll w.1.n (plc r α c t q).1 → w.1.col q = w.1.col p₂ → |(plc r α c t i₂).1 - β₂| ≤ |(plc r α c t q).1 - β₂| := fun q hq hqF hc =>
      n3 q (by simpa using hq) hqF (hc.trans n2)
    intro β' q hq
    rcases D.third m1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases D.third n1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases D.third hq with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
      first
      | exact absurd (h1.trans h3.symm) hβ
      | (rw [h5, h6, ← h1, ← h2]; exact ⟨i₁, a1, a2, a3, m2.symm, s1⟩)
      | (rw [h5, h6, ← h3, ← h4]; exact ⟨i₂, c1, c2, c3, n2.symm, s2⟩)
  -- `g` calls the leader that looks, and has not its colour
  have g0 : gap w.1.col (plc r α c t) X g ≠ 0 := fun h => bg (by rw [h]; exact .zero)
  obtain ⟨β', q, hq, hc, h3, h4⟩ := final_off hX hg (ne_of tm hg.foll hp) (lev_ne g0)
  have cq : w.1.col g ≠ w.1.col q := fun h => bg ⟨near g hg, fun _ => ⟨β', q, hq, ⟨hg.foll, h, fun k hk hkc => h3 k (ne_of tm hk hp) (inner_of tm hk) (hkc.trans h.symm)⟩, towards_lev h4⟩⟩
  obtain ⟨k, k1, -, k3, k4, -⟩ := S β' q hq
  have kg : w.1.col k ≠ w.1.col g := fun h => cq (h.symm.trans k4)
  have k0 : gap w.1.col (plc r α c t) X k = 0 := by_contra fun h => kg ((reads_of_final tm hp hX).2 k g k3 hg.foll h g0)
  have f1 := abs_le.1 (near f hf)
  have f2 := SevenLastPending.depth O (D.inner 0 hf) t (epochs_le hE)
  have f3 := L.sink f hf
  have ge : gap w.1.col (plc r α c t) X f = (plc r α c t f).2 - rowOf w.1.col X f := rfl
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  exact hO (over_of_served D hn hF hH hN hJ L hb hP hf (fun i hif hi => ⟨rest i hif hi, near i hi⟩) ⟨by linarith [f1.1], f1.2⟩ ⟨by rw [ge] at f1; linarith [f1.1], by rw [ge] at f1; linarith [f1.2]⟩
    hg gf (inner_of tm k3) k1 k0 kg S hE)

/-! ## Case A2.1 with a forbidden follower beside `f` -/

/-- **A follower off the row of the others blocks every service**: `k` is exactly on its row under `X`, `g` has the same colour and is near this row but not on it.  A good view is then one of the
final phase. -/
theorem final_of_off {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β X : ℝ} {p g k : Fin n} (h : Team x col e)
    (home : ∀ b l, Leads x b l → (x l).1 = b) (hk : Foll n (x k).1) (k0 : gap col x X k = 0) (hg : Foll n (x g).1) (g0 : gap col x X g ≠ 0) (g1 : |gap col x X g| ≤ 1 / 4)
    (kg : col g = col k) (hp : Leads x β p) (hS : Snd col x p) : ∃ a ∈ palette col, ∃ Y, InFinal n (palette col) (seenBy col x p a) Y := by
  obtain ⟨a, ha, -, Y, hY | hY⟩ := id hS
  swap
  · exact ⟨a, ha, Y, hY⟩
  exfalso
  have r1 : (1 : ℝ) ≤ rk (palette col) (col k) := by exact_mod_cast rk_pos (mem_palette col k)
  obtain ⟨g2, g3⟩ := abs_le.1 g1
  have h1 := SevenLastMono.service_good h hp hY hk fun b q hq _ => home b q hq
  have h2 := SevenLastMono.service_good h hp hY hg fun b q hq _ => home b q hq
  rw [gap_eq] at h1 h2 k0 g0 g2 g3
  rw [kg] at h2 g0 g2 g3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact g0 (by linarith)
  · linarith
  · linarith
  · exact g0 (by linarith)

/-- **Case A2.1 with a forbidden height beside `f`.**  A final view of a leader `p` under `X`, one follower `f` pending with a target at least `3/4` below its row, all leaders on their base columns
with their targets, all other followers of one colour, not that of `f`; and some follower `g` other than `f` rests at a height that `Fit` forbids.  The start is over in time. -/
theorem over_of_aloneWrong (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (hp : Leads (plc r α c t) β p)
    (hX : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) (far : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4))
    (one : ∀ i j, i ≠ f → j ≠ f → Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → w.1.col i = w.1.col j)
    (gf : g ≠ f) (hg : Inner w.1.n (plc r α c t g).1) (bg : ¬ Fit w.1.col (plc r α c t) g (gap w.1.col (plc r α c t) X g))
    (hE : r.EpochsBetween (aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have tm₀ := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have r1 : ∀ i, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := fun i => by exact_mod_cast rk_pos (mem_palette w.1.col i)
  have r2 : ∀ i, (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := fun i => by exact_mod_cast rk_le _ _
  have re : ∀ i, rowOf w.1.col X i = X - (rk (palette w.1.col) (w.1.col i) + 1 / 2) := fun i => rfl
  have near₀ : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 := fun i hi => by
    rw [← lev_gap]; exact final_near hX hi (ne_of tm₀ hi.foll hp)
  have g0 : gap w.1.col (plc r α c t) X g ≠ 0 := fun h => bg (by rw [h]; exact .zero)
  -- `g` calls the leader that looks, and has not its colour
  obtain ⟨β', q, hq, hc, h3, h4⟩ := final_off hX hg (ne_of tm₀ hg.foll hp) (lev_ne g0)
  have cq : w.1.col g ≠ w.1.col q := fun h => bg ⟨near₀ g hg, fun _ => ⟨β', q, hq, ⟨hg.foll, h, fun k hk hkc => h3 k (ne_of tm₀ hk hp) (inner_of tm₀ hk) (hkc.trans h.symm)⟩, towards_lev h4⟩⟩
  -- so one of two others is the closest one for no leader, and is exactly on its row
  obtain ⟨k, kf, kg, hk, free⟩ : ∃ k, k ≠ f ∧ k ≠ g ∧ Inner w.1.n (plc r α c t k).1 ∧ ¬ SevenLastPending.First {f} w.1.col (plc r α c t) k := by
    by_contra hno
    push Not at hno
    obtain ⟨i₁, a1, a2, -, a3⟩ := foll_ne tm₀ hn D.even f g g
    obtain ⟨i₂, c1, c2, c4, c3⟩ := foll_ne tm₀ hn D.even f g i₁
    obtain ⟨β₁, p₁, m1, m2, m3⟩ := hno i₁ a1 a2 (inner_of tm₀ a3)
    obtain ⟨β₂, p₂, n1, n2, n3⟩ := hno i₂ c1 c2 (inner_of tm₀ c3)
    have o1 := one i₁ g a1 gf (inner_of tm₀ a3) hg
    have o2 := one i₂ g c1 gf (inner_of tm₀ c3) hg
    have same : β₁ = β₂ ∧ p₁ = p₂ := by
      have x1 : p₁ ≠ q := fun h => cq (by rw [← h, m2, o1])
      have x2 : p₂ ≠ q := fun h => cq (by rw [← h, n2, o2])
      rcases D.third m1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases D.third n1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases D.third hq with ⟨-, h6⟩ | ⟨-, h6⟩ <;>
        first
        | exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
        | exact absurd (h2.trans h6.symm) x1
        | exact absurd (h4.trans h6.symm) x2
    obtain ⟨rfl, rfl⟩ := same
    exact c4 (only_one tm₀ D.even m1.1 c3 a3 (n3 i₁ (by simpa using a1) a3 (o1.trans o2.symm)) (m3 i₂ (by simpa using c1) c3 (o2.trans o1.symm)))
  have k0 : gap w.1.col (plc r α c t) X k = 0 := by
    by_contra h0
    have hkF : Fit w.1.col (plc r α c t) k (gap w.1.col (plc r α c t) X k) := by_contra fun h => kg (SevenLastAloneRest.one_wrong tm₀ D.even hp hX hk.foll h hg.foll bg)
    obtain ⟨β, q, hq, hc, -⟩ := hkF.2 h0
    exact free ⟨β, q, hq, hc.2.1.symm, fun i _ hi hic => hc.2.2 i hi (hic.trans hc.2.1)⟩
  have gk : w.1.col g = w.1.col k := one g k gf kf hg hk
  have f1 := abs_le.1 (near₀ f hf)
  have ge : gap w.1.col (plc r α c t) X f = (plc r α c t f).2 - rowOf w.1.col X f := rfl
  have dp : -((palette w.1.col).card + 1 : ℝ) ≤ (tgt r α c t f).2 - rowOf w.1.col X f := by
    have := SevenLastPending.depth O (D.inner 0 hf) t (epochs_le hE)
    rw [ge] at f1; linarith [f1.1]
  -- the state: the others rest, `f` goes far below its row and stays there
  let St : ℕ → Prop := fun τ => (∀ i, i ≠ f → Inner w.1.n (plc r α c τ i).1 → plc r α c τ i = plc r α c t i ∧ tgt r α c τ i = plc r α c t i) ∧ Rim r α c b l τ ∧ Rim r α c b' l' τ ∧
    (-((palette w.1.col).card + 1 : ℝ) ≤ gap w.1.col (plc r α c τ) X f ∧ gap w.1.col (plc r α c τ) X f ≤ 1 / 4) ∧
    -((palette w.1.col).card + 1 : ℝ) ≤ (tgt r α c τ f).2 - rowOf w.1.col X f ∧ (tgt r α c τ f).2 - rowOf w.1.col X f ≤ -(3 / 4)
  have gp : ∀ τ, St τ → ∀ i, i ≠ f → Inner w.1.n (plc r α c τ i).1 → gap w.1.col (plc r α c τ) X i = gap w.1.col (plc r α c t) X i := fun τ ⟨h, _⟩ i hif hi => by
    unfold gap; rw [(h i hif hi).1]
  have noh : ∀ τ, St τ → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ K ⟨H, hH, _⟩ => by
    have h1 := gp τ K g gf (D.inner τ hg)
    have h2 := gp τ K k kf (D.inner τ hk)
    rw [gap_eq, hH g (D.inner τ hg)] at h1
    rw [k0, gap_eq, hH k (D.inner τ hk), ← gk] at h2
    exact g0 (h1.symm.trans h2)
  have fin : ∀ τ, St τ → ∀ {p}, (∃ β, Leads (plc r α c τ) β p) → Team (plc r α c τ) w.1.col e → (∀ β p, Leads (plc r α c τ) β p → (plc r α c τ p).1 = β) →
      Snd w.1.col (plc r α c τ) p → ∃ a ∈ palette w.1.col, ∃ Z, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c τ) p a) Z := fun τ K p ⟨β, hp⟩ tm home hS => by
    have h1 := gp τ K g gf (D.inner τ hg)
    exact final_of_off tm home (D.inner τ hk).foll ((gp τ K k kf (D.inner τ hk)).trans k0) (D.inner τ hg).foll (by rw [h1]; exact g0) (by rw [h1]; exact near₀ g hg) gk hp hS
  have keel : ∀ τ, St τ → Team (plc r α c τ) w.1.col e → Keel {f} w.1.col (plc r α c τ) X k g := fun τ K tm =>
    ⟨by simpa using kf, (D.inner τ hk).foll, fun h => free (h.same tm tm₀ (D.inner τ hk).foll), (gp τ K k kf (D.inner τ hk)).trans k0, by simpa using gf, (D.inner τ hg).foll, Ne.symm kg,
      fun i hi hi' => by rw [gp τ K i (by simpa using hi) (inner_of tm hi')]; exact near₀ i (D.inner t (inner_of tm hi'))⟩
  have key : ∀ τ, t ≤ τ → τ ≤ T → St τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      exact fun _ => ⟨fun i hif hi => ⟨rfl, rest i hif hi⟩, rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2, rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2,
        ⟨by linarith [f1.1], f1.2⟩, dp, far⟩
    | succ τ hτ ih =>
      intro h
      have K := ih (by omega)
      have no := noh τ K
      refine ⟨fun i hif hi' => ?_, rim_go O.symm hn (by omega) K.2.2.1 K.2.1 no (fin τ K ⟨b, D.lead τ⟩), rim_go O hn (by omega) K.2.1 K.2.2.1 no (fin τ K ⟨b', D.lead' τ⟩), ?_⟩
      · have hi := D.inner τ hi'
        obtain ⟨k1, k2⟩ := K.1 i hif hi
        rcases D.one τ i with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hT⟩
        · exact ⟨by rw [e1, k2, k1]; exact mix_self _ _, e2.trans k2⟩
        · refine ⟨(congrFun e2 i).trans k1, ?_⟩
          rcases SevenLastMono.stay_or_home O (by omega) K.2.1 K.2.2.1 hi hT with h | ⟨z1, z2⟩
          · exact h.trans k1
          · obtain ⟨tm, home⟩ := home_of D z1 z2
            refine ((keel τ K tm).frozen tm D.even home hi.foll hT ?_ (D.inner τ hg).foll fun h => bg ?_).trans k1
            · rw [gp τ K i hif hi]; exact (near₀ i (D.inner t hi)).trans_lt (by norm_num)
            · rw [gp τ K g gf (D.inner τ hg)] at h; exact h.same tm tm₀
      · obtain ⟨-, R, R', ⟨K6, K7⟩, K8, K9⟩ := id K
        rcases D.one τ f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e2, hT⟩
        · have e3 : gap w.1.col (plc r α c (τ + 1)) X f =
              gap w.1.col (plc r α c τ) X f + β * ((tgt r α c τ f).2 - rowOf w.1.col X f - gap w.1.col (plc r α c τ) X f) := by
            unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
          rw [e2, e3]
          exact ⟨⟨SevenLastSixBelow.way_ge K6 K8 b0 b1, SevenLastTwoOld.way_le K7 (by linarith) b0 b1⟩, K8, K9⟩
        · have hf' := D.inner τ hf
          have e3 : gap w.1.col (plc r α c (τ + 1)) X f = gap w.1.col (plc r α c τ) X f := by rw [e2]
          have K9' : gap w.1.col (plc r α c τ) X f ≤ -(3 / 4) := by rw [e0] at K9; exact K9
          rw [e3]
          refine ⟨⟨K6, K7⟩, ?_⟩
          rcases SevenLastMono.stay_or_home O (by omega) R R' hf' hT with h | ⟨z1, z2⟩
          · rw [h]; exact ⟨K6, K9'⟩
          · obtain ⟨tm, home⟩ := home_of D z1 z2
            obtain ⟨m1, -, -, -, m3⟩ := (keel τ K tm).look_any (D₀ := (palette w.1.col).card + 1) tm D.even home hf'.foll hT (by rw [gap_eq] at K7; linarith [r1 f]) K6 (by linarith)
            exact ⟨m3, m1 K9'⟩
  -- once `f` is there, no leader has a good view
  obtain ⟨u, E, E₄⟩ := epochs_fewer hE (show (J + (N + 2 + 1) + 1) + 1 ≤ _ by unfold aloneEpochs; omega)
  have E₄ : r.EpochsBetween (J + (N + 2 + 1) + 1) u T := E₄
  obtain ⟨v, v1, v2, -, v3, v5⟩ := SevenLooseCut.next_look D E f
  have E₄ := epochs_earlier v2.le E₄
  have v4 := epochs_le E₄
  have land : ∀ τ, v ≤ τ → τ ≤ T → gap w.1.col (plc r α c τ) X f ≤ -(3 / 4) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; unfold gap; rw [v3]; exact far
    | succ τ hτ ih =>
      intro h
      have i1 := ih (by omega)
      rcases D.one τ f with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
      · have e3 : gap w.1.col (plc r α c (τ + 1)) X f =
            gap w.1.col (plc r α c τ) X f + β * ((tgt r α c τ f).2 - rowOf w.1.col X f - gap w.1.col (plc r α c τ) X f) := by
          unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
        rw [e3]; exact SevenLastTwoOld.way_le i1 (key τ (by omega) (by omega)).2.2.2.2.2 b0 b1
      · rw [e2]; exact i1
  have blind : ∀ τ, v ≤ τ → τ ≤ T → ¬ Snd w.1.col (plc r α c τ) l' := by
    intro τ h1 h2 hS
    have K := key τ (by omega) h2
    have z1 : offs b (plc r α c τ l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead τ) h D.b0 l' hS) K.2.1.1
    have z2 : offs b' (plc r α c τ l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' τ) h D.b0' l' hS) K.2.2.1.1
    obtain ⟨tm, home⟩ := home_of D z1 z2
    obtain ⟨a, -, Z, hI⟩ := fin τ K ⟨b', D.lead' τ⟩ tm home hS
    have h3 := land τ h1 h2
    exact (keel τ K tm).no_final tm (D.inner τ hf).foll (by rw [abs_of_nonpos (by linarith)]; linarith) (D.lead' τ) hI
  have hk0 : (plc r α c t k).2 = rowOf w.1.col X k := sub_eq_zero.1 k0
  refine SevenLastMono.blind_end (F := X - 2 * (palette w.1.col).card - 3 / 2) (y := rowOf w.1.col X k) O hB hR (by linarith) (D.inner 0 hk) J v
    (key v v1 v4).2.2.1 (fun τ h1 h2 => ⟨noh τ (key τ (by omega) h2), blind τ h1 h2⟩) (fun τ h1 h2 i hi => ?_) (fun τ h1 h2 => ?_) ?_ E₄
  · have K := key τ (by omega) h2
    by_cases hif : i = f
    · subst hif
      have h3 := K.2.2.2.1.1
      rw [gap_eq] at h3; linarith [r2 i]
    · have h3 := (abs_le.1 (near₀ i (D.inner t hi))).1
      rw [← gp τ K i hif hi, gap_eq] at h3; linarith [r2 i]
  · obtain ⟨h3, h4⟩ := (key τ (by omega) h2).1 k kf (D.inner τ hk)
    rw [h3, h4, hk0, sub_self, abs_zero]; norm_num
  · have h1 := ((hR v v4).2 k (D.inner v hk)).2.1
    rw [((key v v1 v4).1 k kf (D.inner v hk)).1, hk0, re] at h1
    linarith [r1 k]

/-! ## The reduction without case A2.2 -/

/-- **`SevenLastAloneRest.over_or_left_rest` without A2.2**, every even `n ≥ 6`.  From `LooseOrder`, in time the start is over, or there is a first last step `t` with moves pending, and one of these
is true.
* (A1) as before: a leader strictly inside with its target on its base column, all followers exactly on their rows, at most one of them with an old target.
* (A2.1) The step is that of a leader `p` with a final view under `X`, all leaders are on their base columns with their targets, exactly one follower `f` has an old target, at least `3/4` below its
  row; the colours of the leaders are `Present`; all other followers have one colour, not that of `f`, **and all of them are at heights that `Fit` allows**.
* (B), (C), (D) as before. -/
theorem over_or_left_far (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLooseInner.LooseOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastSixAway.leftEpochs6 w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + aloneEpochs J N (SevenStartEnds.size δ w.1) +
      aloneEpochs J N (SevenStartEnds.size δ w.1) +
      (aloneEpochs J N (SevenStartEnds.size δ w.1) + aloneEpochs J N (SevenStartEnds.size δ w.1))) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ Loose r α c b b' l l' t ∧
      ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → SevenLooseInner.LooseOrder r α c b b' l l' t) ∧ tgt r α c t ≠ plc r α c t ∧
      ((∃ β q X, Leads (plc r α c t) β q ∧ offs β (plc r α c t q).1 < 0 ∧ (tgt r α c t q).1 = β ∧
          (∀ i, Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = 0) ∧
          ∀ i j, Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → tgt r α c t i ≠ plc r α c t i → tgt r α c t j ≠ plc r α c t j → i = j) ∨
        (∃ β p f X, Leads (plc r α c t) β p ∧ r.Looks t p ∧ (∀ β q, Leads (plc r α c t) β q → (plc r α c t q).1 = β ∧ (tgt r α c t q).1 = β) ∧
          Inner w.1.n (plc r α c t f).1 ∧ tgt r α c t f ≠ plc r α c t f ∧ (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) ∧
          (∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) ∧ Present r α c l l' ∧
          (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4) ∧ (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ w.1.col f ∧
            ∀ j, j ≠ f → Inner w.1.n (plc r α c t j).1 → w.1.col i = w.1.col j) ∧
          ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i)) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        (∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j) ∨
        ∃ g f a X, SevenLooseCut.Called r α c t g ∧ Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧ SevenLastFalls.Views w.1.col (plc r α c t) g a X ∧
          SevenLastSixAway.Remains r α c l l' f g a X t) := by
  obtain ⟨T', E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  rcases SevenLastAloneRest.over_or_left_rest D hn hF hH hN hJ K E₁ with ⟨u, hu, h⟩ | ⟨t, t1, t2, hL, first, S, LO, h0, h⟩
  · exact .inl ⟨u, hu.trans hT, h⟩
  have E₃ := epochs_earlier t2 E₂
  rcases h with h | ⟨β, p, f, X, hp, hl, hb, hf, hft, rest, ⟨a, ha, hX⟩, hP, ⟨far, one⟩ | ⟨-, g, gf, hg, bg, -, two⟩⟩ | h
  · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, .inl h⟩
  · by_cases hfit : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i)
    · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, .inr (.inl ⟨β, p, f, X, hp, hl, hb, hf, hft, rest, ⟨a, ha, hX⟩, hP, far, one, hfit⟩)⟩
    · push Not at hfit
      obtain ⟨g, gf, hg, bg⟩ := hfit
      exact .inl (over_of_aloneWrong D hn hF hH hN hJ hb hf rest hp hX far (fun i j h1 h2 h3 h4 => (one i h1 h3).2 j h2 h4) gf hg bg (epochs_fewer E₃ (Nat.le_add_right _ _)))
  · exact .inl (over_of_wrongCaller D hn hF hH hN hJ S hb hP hf rest hp hX gf hg bg two E₃)
  · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, .inr (.inr h)⟩

end SevenLastFarAlone

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
