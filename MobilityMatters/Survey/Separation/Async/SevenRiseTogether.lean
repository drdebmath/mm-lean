module

public import MobilityMatters.Survey.Separation.Async.SevenKeptLegs

@[expose] public section

/-!
# Seventh revision for `separation/async`: followers that rise together on one leg, odd `n ≥ 7`

Hub task 7281, which continues 7264 (`Async/SevenKeptLegs.lean`), items 1 to 3 of its list.  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final
phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113),
never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

A *leg* goes from a *Look* of the leader to a time before or at its next *Look*.  `SevenKeptLegs.signal_kinds` left two kinds of legs, off
the middle column, that end with a signal and on which all others change their heights without using up an earlier signal: at least `n - 4`
followers rise, either all others from their rows, or all of these but at most one from one height `X`.

* **The first kind never occurs**, for any odd `n ≥ 7` (`rows_never`).
* **The second kind never occurs for `n ≥ 9`**: at most three followers rise from one height (`top_few`).  For `n = 7` it is not excluded;
  `Few` says what it looks like.
* So for odd `n ≥ 9` such a signal, called *turned* here, always uses up an earlier one (`uses_up_nine`), which is turned **and** misread,
  or was given on a leg from the middle column.  **Item 2, in part**: turned signals do not start again by themselves.

| source | Lean | status |
|---|---|---|
| p. 188: who rises on a leg, and where it is since its last signal | `SevenRiseTogether.pending`, `last_one` | PROVED (CONDITIONAL: `Part`, `Leg`, off the middle column at both ends, 1 epoch) |
| p. 188: all others rise from their rows | `SevenRiseTogether.rows_never` | EXCLUDED, odd `n ≥ 7` (CONDITIONAL: the same) |
| p. 188: followers that rise from one height | `SevenRiseTogether.top_shape`, `top_few` | PROVED: at most three (CONDITIONAL: the same) |
| ours: a turned signal uses up an earlier signal, or `Few` | `SevenRiseTogether.uses_up` | PROVED (CONDITIONAL: `Part`, 3 epochs before the leg) |
| ours: the same without the exit | `SevenRiseTogether.uses_up_nine` | PROVED for odd `n ≥ 9` (CONDITIONAL: the same) |
| ours: every block of four epochs before a turned signal holds a signal that is used up, or a signal on a leg from the middle column comes at or after its start | `SevenRiseTogether.block_holds` | PROVED for odd `n ≥ 9` (CONDITIONAL: `Part`) |
| ours: no turned signal after a block without one | `SevenRiseTogether.never_again`, `right_for_ever` | PROVED for odd `n ≥ 9` (CONDITIONAL: `Part`, no signal on a leg from the middle column) |
| ours: such a block exists; `LateKept`; a bound for `inside_of_few` | none | NOT STATED, open |

`SevenOddLate.Part`, the hypothesis of all of them, is about a stretch from `s` to `T`: an admitted run in a frame, odd `n ≥ 7`, two
colours, the leader less than `1/3` from the middle column, place and target, and each of its *Looks* sees a homecoming, a service or a
final phase.  It is not proved to hold in a run.  No open Prop is used.

## Why

1. **A last signal reads exact rows** (`SevenSeenOdd.Reads`).  All followers but the reader are on their rows under the reading `Ξ`, but
   for followers of one colour and one distance to the middle column, so at most two.  `SevenKeptLegs.Track` keeps only that all are
   within `1/4`.
2. **The latest of the last signals** (`last_one`).  Who rises on the leg obeyed a last signal before it and is still on its way.  When the
   latest one, `m`, looks, the others are at most `1/4` below their heights at the start of the leg, and not above them.
3. **From the rows** (`rows_never`).  Of the four or more others one is exactly on its row under `Ξ`.  So `X - 1/4 ≤ Ξ ≤ X`, and `m`
   gets a target that is not above its own row under `X`, also if it reads a wrong colour for its own (`blocked`).  But `m` rises above it.
4. **From one height** (`top_shape`).  If another one were exactly on its row under `Ξ`, then `m` could not rise above `X`, by the same
   lemma.  So all others that rise from `X` are among the at most two that are not exact.
5. **Counting** (`uses_up`).  At most three rise from `X`; two that rise from their rows leave nobody on `X` (`SevenKeptLegs.two_rows`), so
   then it is the first kind; and at most two fall without using up a signal.  This makes at most six others, and there are `n - 2`.
6. **No new start** (`never_again`).  What is used up is again turned, so the claim can be repeated, down to the block.

## What is left (a flat list)

1. `n = 7`: two or three followers rise from `X`, as `Few` says.  Neither excluded nor shown to occur.
2. Signals on a leg that starts on the middle column (`SevenKeptLegs.FromMid`): how often they come.  They can start turned signals.
3. That a late block of four epochs without a turned and misread signal exists.  No quantity that only falls was found.
4. `SevenOddLasts.LateKept`, which speaks of all times on a leg, not only of those with a signal; and a bound for `inside_of_few`.

## Search: evidence, not a proof

Done before the proof (first note of task 7281).  Own random walks with the literal rules in exact arithmetic (integer vectors over a basis
of a real cyclotomic field, no tolerance), about 13 CPU-minutes, two colours, `n = 7` and `n = 9`.

* **Idle starts**, with no pending target, planted on rows and in places of a service or of a final phase: 7826 walks, 38136 signals and
  16535 last signals.  No signal came on a leg on which all others had changed their heights, and no leg with a signal had two or more risers
  (the search note of the task does not say whether a single follower rose on such a leg).
* **Planted old targets**: 37525 walks, 295 signals, none turned, at most one riser.  *Looks* of the leader off the middle column with all
  others changed: 135, 124 of them with a riser, all in the epochs 0 and 1.
* **Control**: the homecoming of task 7160 (`n = 6`) was found 741 times by the same code.
* Neither kind was met, so the search says nothing for or against a run with one.  Three colours were not run.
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

namespace SevenRiseTogether

open SevenSpan (plc tgt)
open SevenNoSink (Moves looks_same)
open SevenSeenInside (lev)
open SevenSeenOdd (foll_ne Reads two_abs)
open SevenSeenService (On Obeyed LastSignal halfOf mem_half sigA sigD below far)
open SevenSeenService.Sys (look_in)
open SevenOddLate (Part)
open SevenOddLasts (Leg)
open SevenKeptLegs (Track Fits Misread FromMid track fits_of riser_run two_rows)

/-! ## A move that is still pending -/

section numbers

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {H : Finset (Fin w.1.n)} {q : Fin w.1.n}
  {a d ρ κ : Fin w.1.n → ℝ} {h z : ℕ → Fin w.1.n → ℝ} {p v p' v' : ℕ → ℝ} {R lam : ℝ} {s T : ℕ}

/-- **On its way up a follower is at most `1/4` below the height that it has later.**  `c` looked last at `k`, its target is at most
`1/4` above its place, and at the time `u` it is still below this target. -/
theorem climb (S : Track r H q a d ρ κ h z p v p' v' R lam s T) {k τ u : ℕ} (hk : s ≤ k) (h1 : k < τ) (h2 : τ ≤ u) (hu : u ≤ T)
    {c : Fin w.1.n} (hc : c ∈ H) (hz : h u c < z (k + 1) c) (hs : z (k + 1) c ≤ h (k + 1) c + 1 / 4)
    (hn : ∀ j, k < j → j < u → ¬ r.Looks j c) : h (k + 1) c ≤ h u c ∧ h u c - 1 / 4 ≤ h τ c ∧ h τ c ≤ h u c := by
  obtain ⟨-, γ, g0, g1, e⟩ := S.glide (u := k + 1) (t := u) (by omega) (by omega) hu hc fun j j1 j2 => hn j (by omega) j2
  have hlt : h (k + 1) c < z (k + 1) c := by
    by_contra hx
    nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 (not_lt.1 hx))]
  obtain ⟨a1, γ', g0', g1', e'⟩ := S.glide (u := k + 1) (t := τ) (by omega) h1 (by omega) hc fun j j1 j2 =>
    hn j (by omega) (by omega)
  obtain ⟨-, η, n0, n1, e''⟩ := S.glide (u := τ) (t := u) (by omega) h2 hu hc fun j j1 j2 => hn j (by omega) j2
  rw [a1] at e''
  have m1 := mul_nonneg g0 (sub_nonneg.2 hlt.le)
  have m2 := mul_nonneg g0' (sub_nonneg.2 hlt.le)
  have m3 := mul_nonneg (sub_nonneg.2 g1') (sub_nonneg.2 hlt.le)
  have m4 : 0 ≤ z (k + 1) c - h τ c := by rw [e']; linarith
  have m5 := mul_nonneg n0 m4
  exact ⟨by linarith, by linarith, by linarith⟩

end numbers

/-! ## One last signal -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l i : Fin n} {Ξ : ℝ}

/-- Of three followers one is exactly on its row under the reading of a last signal of `i`. -/
theorem one_exact (h : Team x col e) (ho : Odd n) (hl : Leads x 0 l) (H : Reads col x l i Ξ) (S : Finset (Fin n))
    (hS : ∀ j ∈ S, j ≠ l ∧ j ≠ i) (hc : 2 < S.card) : ∃ j ∈ S, lev col x j = Ξ := by
  by_contra hx
  push Not at hx
  have := two_abs h S (fun j hj => (foll_ne h ho hl).2 (hS j hj).1) fun j hj k hk =>
    (H.2 j k (hS j hj).1 (hS k hk).1 (hS j hj).2 (hS k hk).2 (hx j hj) (hx k hk)).2
  omega

end places

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l : Fin w.1.n} {s T : ℕ}

/-- **When a last signal lifts nobody above `B`.**  Let `Ξ` be the reading of the last signal of `i`.  If `Ξ` is at most `1/4` below the
height that lies one row of some colour above `B`, and not above it, and `i` is not above `B`, then its target is not above `B`, whatever
colour `i` reads for its own. -/
theorem blocked (P : Part r α c e l s T) {k : ℕ} (h1 : s ≤ k) (h2 : k < T) {i : Fin w.1.n} (hL : LastSignal r α c k i) :
    ∃ Ξ, Reads w.1.col (plc r α c k) l i Ξ ∧ ∀ (g : Fin w.1.n) (B : ℝ), B + below w.1.col g - 1 / 4 ≤ Ξ →
      Ξ ≤ B + below w.1.col g → (plc r α c k i).2 ≤ B → (tgt r α c (k + 1) i).2 ≤ B := by
  obtain ⟨-, -, Ξ, a, -, hR, ⟨m1, -⟩, ⟨-, m4⟩, -⟩ := SevenOddLasts.leaves P h1 h2 hL
  refine ⟨Ξ, hR, fun g B b1 b2 b3 => ?_⟩
  unfold below at b1 b2
  rcases le_or_gt (rk (palette w.1.col) (w.1.col g)) (rk (palette w.1.col) a) with hr | hr
  · have : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast hr
    linarith
  · exfalso
    have : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast hr
    linarith

section leg

variable (P : Part r α c e l s T) {s₁ s₂ s₃ u t : ℕ}

include P

/-- **Who rises on a leg off the middle column**: its last signal, and where it is from then to the start of the leg. -/
theorem pending (E : r.Epoch s s₁) (hu : s₁ ≤ u) (ht : t ≤ T) (I : Leg r l u t) (h0 : (plc r α c u l).1 ≠ 0)
    (hp : (plc r α c t l).1 ≠ 0) {g : Fin w.1.n} (hg : g ≠ l) (hr : (plc r α c u g).2 < (plc r α c t g).2) :
    ∃ k, s ≤ k ∧ k < u ∧ LastSignal r α c k g ∧ (plc r α c t g).2 ≤ (tgt r α c (k + 1) g).2 ∧
      (plc r α c k g).2 ≤ (plc r α c u g).2 ∧
      ∀ τ, k < τ → τ ≤ u → (plc r α c u g).2 - 1 / 4 ≤ (plc r α c τ g).2 ∧ (plc r α c τ g).2 ≤ (plc r α c u g).2 := by
  have e0 := E.1
  have ut := I.2.1
  have S := track P (by omega)
  have gH := P.mem (show s ≤ u by omega) (by omega) hg
  obtain ⟨k, k1, k2, k3, k4, -, k6⟩ := riser_run P E hu ht I h0 hp hg hr
  obtain ⟨-, -, Ξ, a, -, -, -, -, k7⟩ := SevenOddLasts.leaves P k1 (by omega) k3
  have k8 := (abs_le.1 k7).2
  have k9 : (plc r α c (k + 1) g).2 = (plc r α c k g).2 := by rw [(P.solo.look k3.2.1.1).2.1]
  have key : ∀ τ, k < τ → τ ≤ u → (plc r α c (k + 1) g).2 ≤ (plc r α c u g).2 ∧
      (plc r α c u g).2 - 1 / 4 ≤ (plc r α c τ g).2 ∧ (plc r α c τ g).2 ≤ (plc r α c u g).2 := fun τ t1 t2 =>
    climb S k1 t1 t2 (by omega) gH (lt_of_lt_of_le hr k4)
      (by show (tgt r α c (k + 1) g).2 ≤ (plc r α c (k + 1) g).2 + 1 / 4; linarith) k6
  exact ⟨k, k1, k2, k3, k4, k9 ▸ (key u k2 le_rfl).1, fun τ t1 t2 => (key τ t1 t2).2⟩

/-- **The last of the last signals.**  Let all of `U` rise on the leg.  One of them, `m`, obeyed its last signal after all others, and at
that time `k` each other one was at most `1/4` below its height at the start of the leg, and not above it. -/
theorem last_one (E : r.Epoch s s₁) (hu : s₁ ≤ u) (ht : t ≤ T) (I : Leg r l u t) (h0 : (plc r α c u l).1 ≠ 0)
    (hp : (plc r α c t l).1 ≠ 0) {U : Finset (Fin w.1.n)}
    (hU : ∀ i ∈ U, i ≠ l ∧ (plc r α c u i).2 < (plc r α c t i).2) (ne : U.Nonempty) :
    ∃ m ∈ U, ∃ k, s ≤ k ∧ k < u ∧ LastSignal r α c k m ∧ (plc r α c t m).2 ≤ (tgt r α c (k + 1) m).2 ∧
      (plc r α c k m).2 ≤ (plc r α c u m).2 ∧ ∀ j ∈ U, j ≠ m →
        (plc r α c u j).2 - 1 / 4 ≤ (plc r α c k j).2 ∧ (plc r α c k j).2 ≤ (plc r α c u j).2 := by
  have H := fun i (hi : i ∈ U) => pending P E hu ht I h0 hp (hU i hi).1 (hU i hi).2
  choose! K hK using H
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image U K ne
  obtain ⟨k1, k2, k3, k4, k5, -⟩ := hK m hm
  refine ⟨m, hm, K m, k1, k2, k3, k4, k5, fun j hj hjm => ?_⟩
  obtain ⟨-, -, j3, -, -, j6⟩ := hK j hj
  refine j6 (K m) (lt_of_le_of_ne (hmax j hj) fun h => hjm ?_) k2.le
  have h3 := j3.2.1.1
  rw [h] at h3
  exact looks_same h3 k3.2.1.1

/-- **Item (1), first kind: never.**  On no leg off the middle column do all followers but at most one rise from their rows under one
`X`.  At the last of their last signals one of the others is exactly on its row under the reading, so this reading is not above `X`. -/
theorem rows_never (E : r.Epoch s s₁) (hu : s₁ ≤ u) (ht : t ≤ T) (I : Leg r l u t) (h0 : (plc r α c u l).1 ≠ 0)
    (hp : (plc r α c t l).1 ≠ 0) {X : ℝ} {f : Fin w.1.n}
    (hA : ∀ i, i ≠ l → i ≠ f → (plc r α c u i).2 = rowOf w.1.col X i ∧ (plc r α c u i).2 < (plc r α c t i).2) : False := by
  have e0 := E.1
  have ut := I.2.1
  have n7 := P.solo.n7
  set A : Finset (Fin w.1.n) := (Finset.univ.erase l).erase f with hAd
  have mA : ∀ {j}, j ∈ A → j ≠ l ∧ j ≠ f := fun {j} hj => by
    rw [hAd, Finset.mem_erase, Finset.mem_erase] at hj; exact ⟨hj.2.1, hj.1⟩
  have cA : w.1.n ≤ A.card + 2 := by
    have a1 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin w.1.n))) (a := l)
    have a2 := Finset.pred_card_le_card_erase (s := (Finset.univ.erase l : Finset (Fin w.1.n))) (a := f)
    rw [Finset.card_univ, Fintype.card_fin] at a1
    rw [← hAd] at a2
    omega
  obtain ⟨m, hm, k, k1, k2, k3, k4, k5, k6⟩ := last_one P E hu ht I h0 hp (U := A)
    (fun i hi => ⟨(mA hi).1, (hA i (mA hi).1 (mA hi).2).2⟩) (Finset.card_pos.1 (by omega))
  obtain ⟨Ξ, hR, hB⟩ := blocked P k1 (by omega) k3
  have hT := P.team k1 (show k ≤ T by omega)
  have cm := Finset.card_erase_add_one hm
  obtain ⟨j, hj, ej⟩ := one_exact hT P.solo.odd (P.solo.lead k) hR (A.erase m)
    (fun j hj => ⟨(mA (Finset.mem_of_mem_erase hj)).1, Finset.ne_of_mem_erase hj⟩) (by omega)
  have jA := Finset.mem_of_mem_erase hj
  obtain ⟨j1, j2⟩ := k6 j jA (Finset.ne_of_mem_erase hj)
  have r1 := (hA j (mA jA).1 (mA jA).2).1
  have r2 := hA m (mA hm).1 (mA hm).2
  rw [SevenSeenService.row_at] at r1
  have r3 := r2.1
  rw [SevenSeenService.row_at] at r3
  have lj : (plc r α c k j).2 + below w.1.col j = Ξ := by rw [← ej]; unfold lev below; ring
  have := hB m ((plc r α c u m).2) (by linarith) (by linarith) k5
  linarith [r2.2]

/-- **Item (1), second kind.**  Let all of `U` rise on a leg off the middle column, from one height `X`.  Then all of them but the one
that obeyed its last signal last have one colour and one distance to the middle column. -/
theorem top_shape (E : r.Epoch s s₁) (hu : s₁ ≤ u) (ht : t ≤ T) (I : Leg r l u t) (h0 : (plc r α c u l).1 ≠ 0)
    (hp : (plc r α c t l).1 ≠ 0) {X : ℝ} {U : Finset (Fin w.1.n)}
    (hU : ∀ i ∈ U, i ≠ l ∧ (plc r α c u i).2 = X ∧ X < (plc r α c t i).2) (ne : U.Nonempty) :
    ∃ m ∈ U, ∃ k, s ≤ k ∧ k < u ∧ LastSignal r α c k m ∧ ∀ i ∈ U, ∀ j ∈ U, i ≠ m → j ≠ m →
      w.1.col i = w.1.col j ∧ |(plc r α c k i).1| = |(plc r α c k j).1| := by
  have e0 := E.1
  have ut := I.2.1
  obtain ⟨m, hm, k, k1, k2, k3, k4, k5, k6⟩ := last_one P E hu ht I h0 hp (U := U)
    (fun i hi => ⟨(hU i hi).1, by rw [(hU i hi).2.1]; exact (hU i hi).2.2⟩) ne
  obtain ⟨Ξ, hR, hB⟩ := blocked P k1 (by omega) k3
  have off : ∀ j ∈ U, j ≠ m → lev w.1.col (plc r α c k) j ≠ Ξ := by
    intro j hj hjm ej
    obtain ⟨j1, j2⟩ := k6 j hj hjm
    rw [(hU j hj).2.1] at j1 j2
    have lj : (plc r α c k j).2 + below w.1.col j = Ξ := by rw [← ej]; unfold lev below; ring
    have := hB j X (by linarith) (by linarith) (by rw [← (hU m hm).2.1]; exact k5)
    linarith [(hU m hm).2.2]
  exact ⟨m, hm, k, k1, k2, k3, fun i hi j hj him hjm =>
    hR.2 i j (hU i hi).1 (hU j hj).1 him hjm (off i hi him) (off j hj hjm)⟩

/-- **At most three followers rise from one height** on a leg off the middle column. -/
theorem top_few (E : r.Epoch s s₁) (hu : s₁ ≤ u) (ht : t ≤ T) (I : Leg r l u t) (h0 : (plc r α c u l).1 ≠ 0)
    (hp : (plc r α c t l).1 ≠ 0) {X : ℝ} {U : Finset (Fin w.1.n)}
    (hU : ∀ i ∈ U, i ≠ l ∧ (plc r α c u i).2 = X ∧ X < (plc r α c t i).2) : U.card ≤ 3 := by
  have e0 := E.1
  have ut := I.2.1
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨m, hm, k, k1, k2, -, k4⟩ := top_shape P E hu ht I h0 hp hU ne
  have hT := P.team k1 (show k ≤ T by omega)
  have h2 := two_abs hT (U.erase m) (fun j hj => (foll_ne hT P.solo.odd (P.solo.lead k)).2 (hU j (Finset.mem_of_mem_erase hj)).1)
    fun i hi j hj => (k4 i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hi)
      (Finset.ne_of_mem_erase hj)).2
  have := Finset.card_erase_add_one hm
  omega

/-! ## What a signal uses up on a leg on which all others changed their heights -/

omit P in
/-- **A turned signal**: the follower `g` moves on a signal at the time `k`, on the leg of the leader that starts at `u`; the leader is off
the middle column at both times, and every other follower has at `k` another height than at `u`. -/
def Turned (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (u k : ℕ) (g : Fin w.1.n) : Prop :=
  g ≠ l ∧ Leg r l u k ∧ Moves r α c k g ∧ (plc r α c u l).1 ≠ 0 ∧ (plc r α c k l).1 ≠ 0 ∧
    ∀ j, j ≠ l → j ≠ g → (plc r α c k j).2 ≠ (plc r α c u j).2

omit P in
/-- **What is used up**: a turned signal that is also misread, or a signal on a leg from the middle column. -/
def Spent (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (u k : ℕ) (g : Fin w.1.n) : Prop :=
  g ≠ l ∧ ((Turned r α c l u k g ∧ Misread r α c l u k g) ∨ FromMid r α c l u k g)

/-- **A fall to the row uses up an earlier signal**: `SevenKeptLegs.used`, with the addition that the misread signal is turned. -/
theorem spent (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (hu : s₃ ≤ u) (ht : t ≤ T) (I : Leg r l u t)
    (h0 : (plc r α c u l).1 ≠ 0) (hp : (plc r α c t l).1 ≠ 0) {X : ℝ}
    (V : SevenOddRest.Sight (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col)
      (far (plc r α c s) 0) (fun g => (plc r α c u g).2) X ((plc r α c u l).1 - 0) (plc r α c u l).2 ((tgt r α c (u + 1) l).1 - 0)
      (tgt r α c (u + 1) l).2) {i g : Fin w.1.n} (hi : i ≠ l) (hg : g ≠ l) (hκ : |(plc r α c u g).1| < |(plc r α c u i).1|)
    (hiX : (plc r α c u i).2 = X) (hgX : (plc r α c u g).2 = X) (hit : (plc r α c t i).2 ≤ X + 5 / 12 - below w.1.col i)
    (hat : ¬ On (sigA w.1.col (plc r α c s) 0 i) (sigD w.1.col (plc r α c s) 0 i) X 1 ((plc r α c t l).1 - 0) (plc r α c t l).2) :
    ∃ u' k, s₁ ≤ u' ∧ s₂ ≤ k ∧ k < t ∧ Spent r α c l u' k i := by
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have ut := I.2.1
  have S := track P (by omega)
  have iH := P.mem (show s ≤ u by omega) (by omega) hi
  have gH := P.mem (show s ≤ u by omega) (by omega) hg
  have h₀ := P.team le_rfl (show s ≤ T by omega)
  have h := P.team (show s ≤ u by omega) (show u ≤ T by omega)
  have ho := fun k (k1 : u ≤ k) (k2 : k < t) => S.off (by omega) ht I (by simpa using h0) (by simpa using hp) k1 k2.le
  have mk : ∀ {k u' X' Z}, s ≤ u' → k < T → Leg r l u' k → (plc r α c u' l).1 ≠ 0 →
      Track.Sees (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col)
        (far (plc r α c s) 0) (fun t g => (plc r α c t g).2) (fun t => (plc r α c t l).1 - 0) (fun t => (plc r α c t l).2)
        (fun t => (tgt r α c t l).1 - 0) (fun t => (tgt r α c t l).2) u' X' → (tgt r α c (k + 1) i).2 ≠ (plc r α c k i).2 →
      Track.Heeds r (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col)
        (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2) (fun t => (plc r α c t l).1 - 0)
        (fun t => (plc r α c t l).2) k i Z →
      X' < Z → Z ≤ X' + 5 / 12 → Spent r α c l u' k i := by
    intro k u' X' Z a1 a2 a3 a0 a4 a5 ⟨a6, a7, O⟩ a8 a9
    have := a3.2.1
    have hmv : Moves r α c k i := ⟨a6, fun hx => a5 (congrArg Prod.snd hx)⟩
    have a7' : (plc r α c k l).1 ≠ 0 := by simpa using a7
    refine ⟨hi, .inl ⟨⟨hi, a3, hmv, a0, a7', fun j hj hji hx => a8.ne' ?_⟩, a3, hmv, a7', X', Z, a8, a9,
      fits_of P a1 (by omega) a4, fun j hj hji => ?_⟩⟩
    · obtain ⟨β, b0, b1, f1, f2, -⟩ := S.leg a1 (by omega) a3
      beta_reduce at O f1 f2
      rw [f1, f2] at O
      exact a4.see.kept S.geo b0 b1 O (P.mem (show s ≤ k by omega) a2.le hj) hji hx
    · obtain ⟨-, -, -, -, -, -, -, h7, -⟩ := O
      exact h7 j (P.mem (show s ≤ k by omega) a2.le hj) hji
  by_cases hs : ∃ k Z, u ≤ k ∧ k < t ∧ Track.Heeds r (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0)
      (sigD w.1.col (plc r α c s) 0) (below w.1.col) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2)
      (fun t => (plc r α c t l).1 - 0) (fun t => (plc r α c t l).2) k i Z ∧ (tgt r α c (k + 1) i).2 ≠ (plc r α c k i).2
  · obtain ⟨k, Z, k1, k2, k3, k4⟩ := hs
    have huk : u < k := by
      rcases k1.eq_or_lt with rfl | k1
      · exact absurd (looks_same k3.1 I.1) hi
      · exact k1
    have I' := I.cut huk k2.le
    obtain ⟨β, b0, b1, f1, f2, -⟩ := S.leg (by omega) (by omega) I'
    have O := k3.2.2
    beta_reduce at O f1 f2
    rw [f1, f2] at O
    have hZ : X ≤ Z ∧ Z ≤ X + 5 / 12 := by
      obtain ⟨A, D, W, hD, hn, hA, hv, -⟩ := O
      exact (V.see.aim.seg b0 b1).circle S.geo hD hn hA hv
    refine ⟨u, k, by omega, by omega, k2, mk (by omega) (by omega) I' h0 V k4 k3 (lt_of_le_of_ne hZ.1 ?_) hZ.2⟩
    rintro rfl
    exact hat (S.stays_at (by omega) ht I V huk k2.le iH hiX k3)
  · push Not at hs
    have hκ' : far (plc r α c s) 0 g < far (plc r α c s) 0 i := by
      have a1 := h₀.same_abs h (mem_half.1 gH).1
      have a2 := h₀.same_abs h (mem_half.1 iH).1
      unfold SevenSeenService.far
      rw [sub_zero, sub_zero, ← a1, ← a2]
      exact hκ
    obtain ⟨u', k, X', Z, k1, k2, k3, I', V', k4, -, -, k5, k6, k7⟩ := S.chain E₁ E₂ E₃ hu ut.le ht ho iH gH hκ' hiX hgX hit hs
    refine ⟨u', k, k1, k2, by omega, ?_⟩
    by_cases h0' : (plc r α c u' l).1 = 0
    · exact ⟨hi, .inr ⟨I', ⟨k4.1, fun hx => k7.ne (congrArg Prod.snd hx)⟩, by simpa using k4.2.1, h0'⟩⟩
    · exact mk (by omega) (by omega) I' h0' V' k7.ne k4 (k6.resolve_left fun hx => h0' (by simpa using hx)) k5

omit P in
/-- **What is left of item (1), for `n = 7` only**: on the leg from `u` to `t` two or three followers rise from one height, and all of
them but the one with the latest last signal have one colour and one distance to the middle column. -/
def Few (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (u t : ℕ) (f : Fin w.1.n) : Prop :=
  w.1.n = 7 ∧ ∃ (X : ℝ) (U : Finset (Fin w.1.n)), 2 ≤ U.card ∧ U.card ≤ 3 ∧
    (∀ i ∈ U, i ≠ l ∧ i ≠ f ∧ (plc r α c u i).2 = X ∧ X < (plc r α c t i).2) ∧
    ∃ m ∈ U, ∃ k, k < u ∧ LastSignal r α c k m ∧ ∀ i ∈ U, ∀ j ∈ U, i ≠ m → j ≠ m →
      w.1.col i = w.1.col j ∧ |(plc r α c k i).1| = |(plc r α c k j).1|

/-- **A turned signal uses up an earlier signal**, odd `n ≥ 7`, three epochs after `s`: one that is turned and misread, or one on a leg from
the middle column, obeyed later than two epochs after `s`.  For `n = 7` there is the exit `Few`. -/
theorem uses_up (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (hu : s₃ ≤ u) (ht : t < T) {f : Fin w.1.n}
    (hf : Turned r α c l u t f) : (∃ i u' k, s₁ ≤ u' ∧ s₂ ≤ k ∧ k < t ∧ Spent r α c l u' k i) ∨ Few r α c l u t f := by
  obtain ⟨hfl, I, hm, h0, hp, hN⟩ := hf
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have ut := I.2.1
  have n7 := P.solo.n7
  have hT := P.team (show s ≤ u by omega) (show u ≤ T by omega)
  have S := track P (by omega)
  have G := S.geo
  obtain ⟨X, V⟩ := S.sees (by omega) ht.le I (by simpa using hp)
  obtain ⟨Y, O, -⟩ := SevenOddRest.obeyed P (by omega) ht hfl hm hp
  obtain ⟨c1, c2, sh⟩ := S.signal_shape E₁ (by omega) ht.le I (by simpa using h0) (by simpa using hp) V O
  have row := fun (Z : ℝ) (j : Fin w.1.n) => SevenSeenService.row_at (col := w.1.col) (Ξ := Z) (g := j)
  have hat : ∀ i, i ≠ l → i ≠ f → ¬ On (sigA w.1.col (plc r α c s) 0 i) (sigD w.1.col (plc r α c s) 0 i) X 1
      ((plc r α c t l).1 - 0) (plc r α c t l).2 := fun i hi hif o => by
    obtain ⟨A, D, W, hD, hn, hA, hv, -, hd, -⟩ := O
    have iH := P.mem (show s ≤ t by omega) ht.le hi
    obtain rfl := G.at_point iH o hD hn hA hv
    exact hif (hd i iH (by linarith [o.1]) (by linarith [o.2])).1
  -- the three kinds of followers
  have kind : ∀ i, i ≠ l → i ≠ f → ((plc r α c u i).2 = X ∧ (plc r α c u i).2 < (plc r α c t i).2) ∨
      ((plc r α c u i).2 = rowOf w.1.col X i ∧ (plc r α c u i).2 < (plc r α c t i).2) ∨
      ((plc r α c u i).2 = X ∧ (plc r α c t i).2 = rowOf w.1.col Y i) := by
    intro i hi hif
    have ne := hN i hi hif
    have iH := P.mem (show s ≤ t by omega) ht.le hi
    rcases sh i iH hif with ⟨-, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | ⟨-, h1, h2, h3⟩
    · exact absurd h ne
    · exact .inl ⟨h1, lt_of_le_of_ne (by linarith) (Ne.symm ne)⟩
    · exact .inr (.inl ⟨by rw [row]; exact h1, lt_of_le_of_ne (by linarith) (Ne.symm ne)⟩)
    · exact .inr (.inr ⟨h.1, by rw [row]; exact h.2⟩)
    · exfalso
      obtain ⟨y1, y2⟩ := V.see.stay i iH h3 h1.ne'
      obtain ⟨y3, y4⟩ := h3
      obtain ⟨β, -, -, e1, e2, -⟩ := S.leg (by omega) ht.le I
      beta_reduce at y1 y2 y3 y4 e1 e2
      exact hat i hi hif ⟨by rw [e1, y3, y1]; ring, by rw [e2, y4, y2]; ring⟩
  by_cases hC : ∃ i u' k, s₁ ≤ u' ∧ s₂ ≤ k ∧ k < t ∧ Spent r α c l u' k i
  · exact .inl hC
  right
  set A : Finset (Fin w.1.n) := (Finset.univ.erase l).erase f with hAd
  have mA : ∀ {j}, j ∈ A ↔ j ≠ l ∧ j ≠ f := fun {j} => by simp [hAd, and_comm]
  have cA : w.1.n ≤ A.card + 2 := by
    have a1 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin w.1.n))) (a := l)
    have a2 := Finset.pred_card_le_card_erase (s := (Finset.univ.erase l : Finset (Fin w.1.n))) (a := f)
    rw [Finset.card_univ, Fintype.card_fin] at a1
    rw [← hAd] at a2
    omega
  set U := A.filter fun j => (plc r α c u j).2 = X ∧ (plc r α c u j).2 < (plc r α c t j).2 with hUd
  set Q := A.filter fun j => (plc r α c u j).2 = rowOf w.1.col X j ∧ (plc r α c u j).2 < (plc r α c t j).2 with hQd
  set F := A.filter fun j => (plc r α c u j).2 = X ∧ (plc r α c t j).2 = rowOf w.1.col Y j with hFd
  have cov : A.card ≤ U.card + Q.card + F.card := by
    have b1 : A ⊆ (U ∪ Q) ∪ F := fun j hj => by
      obtain ⟨j1, j2⟩ := mA.1 hj
      rcases kind j j1 j2 with k | k | k
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, k⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, k⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, k⟩)
    have b2 := Finset.card_le_card b1
    have b3 := Finset.card_union_le (U ∪ Q) F
    have b4 := Finset.card_union_le U Q
    omega
  have fall : ∀ j ∈ F, j ≠ l ∧ j ≠ f ∧ (plc r α c u j).2 = X ∧ (plc r α c t j).2 = rowOf w.1.col Y j := fun j hj => by
    obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
    exact ⟨(mA.1 j1).1, (mA.1 j1).2, j2⟩
  -- those that fall to their rows are at one distance
  have same : ∀ i ∈ F, ∀ g ∈ F, |(plc r α c u g).1| ≤ |(plc r α c u i).1| := by
    intro i hi g hg
    by_contra hx
    push Not at hx
    obtain ⟨g1, g2, g3, g4⟩ := fall g hg
    obtain ⟨i1, -, i3, -⟩ := fall i hi
    obtain ⟨u', k, y⟩ := spent P E₁ E₂ E₃ hu ht.le I h0 hp V g1 i1 hx g3 i3 (by rw [g4, row]; linarith) (hat g g1 g2)
    exact hC ⟨g, u', k, y⟩
  have cF : F.card ≤ 2 := two_abs hT F (fun j hj => (foll_ne hT P.solo.odd (P.solo.lead u)).2 (fall j hj).1)
    fun i hi j hj => le_antisymm (same j hj i hi) (same i hi j hj)
  have hUf : ∀ i ∈ U, i ≠ l ∧ i ≠ f ∧ (plc r α c u i).2 = X ∧ X < (plc r α c t i).2 := fun i hi => by
    obtain ⟨i1, i2, i3⟩ := Finset.mem_filter.1 hi
    exact ⟨(mA.1 i1).1, (mA.1 i1).2, i2, lt_of_eq_of_lt i2.symm i3⟩
  have hUf' : ∀ i ∈ U, i ≠ l ∧ (plc r α c u i).2 = X ∧ X < (plc r α c t i).2 := fun i hi => ⟨(hUf i hi).1, (hUf i hi).2.2⟩
  have cU := top_few P E₁ (by omega) ht.le I h0 hp hUf'
  have cQ : Q.card ≤ 1 := by
    by_contra hx
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 hx)
    obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.1 ha
    obtain ⟨b1, b2, b3⟩ := Finset.mem_filter.1 hb
    have low := two_rows P E₁ E₂ (by omega) ht.le I h0 hp (mA.1 a1).1 (mA.1 b1).1 hab a2 b2 a3 b3
    refine rows_never P E₁ (by omega) ht.le I h0 hp (X := X) (f := f) fun i hi hif => ?_
    have := low i hi
    rcases kind i hi hif with ⟨k1, -⟩ | k | ⟨k1, -⟩
    · linarith
    · exact k
    · linarith
  have n7' : w.1.n = 7 := by
    obtain ⟨j, hj⟩ := P.solo.odd
    omega
  have two : 2 ≤ U.card := by omega
  obtain ⟨m, hm', k, -, k2, k3, k4⟩ := top_shape P E₁ (by omega) ht.le I h0 hp hUf' (Finset.card_pos.1 (by omega))
  exact ⟨n7', X, U, two, cU, hUf, m, hm', k, k2, k3, k4⟩

/-- **For odd `n ≥ 9` a turned signal always uses up an earlier one**: item (1) of the task without an exit. -/
theorem uses_up_nine (n9 : 9 ≤ w.1.n) (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (hu : s₃ ≤ u) (ht : t < T)
    {f : Fin w.1.n} (hf : Turned r α c l u t f) : ∃ i u' k, s₁ ≤ u' ∧ s₂ ≤ k ∧ k < t ∧ Spent r α c l u' k i :=
  (uses_up P E₁ E₂ E₃ hu ht hf).resolve_right fun h => by have := h.1; omega

/-! ## Turned signals do not start again -/

/-- **Without a signal to use up there is no turned signal any more**, odd `n ≥ 9`.  The window has four epochs, from `s` to `s₄`.  If from
`s₂` to `s₄` no signal is turned and misread, and from `s₂` on none comes on a leg from the middle column, then from `s₄` on none is turned. -/
theorem never_again (n9 : 9 ≤ w.1.n) {s₄ : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄)
    (hW : ∀ u k g, s₂ ≤ k → k < s₄ → Turned r α c l u k g → ¬ Misread r α c l u k g)
    (hM : ∀ u k g, g ≠ l → s₂ ≤ k → k < T → ¬ FromMid r α c l u k g) :
    ∀ t, s₄ ≤ t → t < T → ∀ u g, ¬ Turned r α c l u t g := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro h1 h2 u g hg
    obtain ⟨j, j1, j2, j3⟩ := look_in E₄ l
    have hu : s₃ ≤ u := by
      by_contra hx
      exact hg.2.1.2.2 j (by omega) (by omega) j3
    obtain ⟨i, u', k, -, k2, k3, k4, ⟨k5, k6⟩ | k5⟩ := uses_up_nine P n9 E₁ E₂ E₃ hu h2 hg
    · by_cases hk : k < s₄
      · exact hW u' k i k2 hk k5 k6
      · exact ih k k3 (by omega) (by omega) u' i k5
    · exact hM u' k i k4 k2 (by omega) k5

/-- **A signal that is not turned is right**: the leader is at the signal point for the true colour of `g` under the reading `Ξ` of its
last *Look*, and the target of `g` is not below its row under `Ξ`. -/
theorem right_signal (hu : s ≤ u) (ht : t < T) (I : Leg r l u t) (h0 : (plc r α c u l).1 ≠ 0) (hp : (plc r α c t l).1 ≠ 0)
    {g : Fin w.1.n} (hg : g ≠ l) (hm : Moves r α c t g) (hn : ¬ Turned r α c l u t g) :
    ∃ Ξ, Fits r α c l u Ξ ∧ plc r α c t l = signalFor w.1.col (plc r α c t) 0 Ξ g ∧ rowOf w.1.col Ξ g ≤ (tgt r α c (t + 1) g).2 ∧
      (tgt r α c (t + 1) g).2 ≤ (plc r α c t g).2 := by
  have ut := I.2.1
  have S := track P (by omega)
  obtain ⟨X, V⟩ := S.sees hu ht.le I (by simpa using hp)
  obtain ⟨Y, O, -⟩ := SevenOddRest.obeyed P (by omega) ht hg hm hp
  have hx : ∃ j, j ≠ l ∧ j ≠ g ∧ (plc r α c t j).2 = (plc r α c u j).2 := by
    by_contra hx
    push Not at hx
    exact hn ⟨hg, I, hm, h0, hp, hx⟩
  obtain ⟨j, j1, j2, j3⟩ := hx
  obtain ⟨β, b0, b1, f1, f2, -⟩ := S.leg hu ht.le I
  have O' := O
  rw [f1, f2] at O'
  obtain rfl := V.see.kept S.geo b0 b1 O' (P.mem (show s ≤ t by omega) ht.le j1) j2 j3
  obtain ⟨g1, g2, g3, -⟩ := V.see.right S.geo b0 b1 O'
  rw [← f1, ← f2] at g1
  exact ⟨Y, fits_of P hu (by omega) V, (P.on_at (show s ≤ t by omega) ht.le hg).1 g1, by rw [SevenSeenService.row_at]; exact g2, g3⟩

/-- **After such a window all signals are right**, odd `n ≥ 9`, as long as none comes on a leg from the middle column. -/
theorem right_for_ever (n9 : 9 ≤ w.1.n) {s₄ : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄)
    (hW : ∀ u k g, s₂ ≤ k → k < s₄ → Turned r α c l u k g → ¬ Misread r α c l u k g)
    (hM : ∀ u k g, g ≠ l → s₂ ≤ k → k < T → ¬ FromMid r α c l u k g) (h1 : s₄ ≤ t) (h2 : t < T) {g : Fin w.1.n} (hg : g ≠ l)
    (hm : Moves r α c t g) (hp : (plc r α c t l).1 ≠ 0) :
    ∃ u Ξ, Leg r l u t ∧ Fits r α c l u Ξ ∧ plc r α c t l = signalFor w.1.col (plc r α c t) 0 Ξ g ∧
      rowOf w.1.col Ξ g ≤ (tgt r α c (t + 1) g).2 ∧ (tgt r α c (t + 1) g).2 ≤ (plc r α c t g).2 := by
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E₄.1
  obtain ⟨j, j1, j2, j3⟩ := look_in E₄ l
  obtain ⟨u, u1, I⟩ := Leg.exists (t := t) ⟨j, j1, by omega, j3⟩
  have h0 : (plc r α c u l).1 ≠ 0 := fun h => hM u t g hg (by omega) h2 ⟨I, hm, hp, h⟩
  obtain ⟨Ξ, y⟩ := right_signal P (by omega) h2 I h0 hp hg hm (never_again P n9 E₁ E₂ E₃ E₄ hW hM t h1 h2 u g)
  exact ⟨u, Ξ, I, y⟩

/-- **Every block of four epochs before a turned signal holds one that is used up**, odd `n ≥ 9`: a turned signal at `t`, after the block
from `s` to `s₄`, has after `s₂` and before it a signal that is turned and misread before `s₄`, or one on a leg from the middle column. -/
theorem block_holds (n9 : 9 ≤ w.1.n) {s₄ : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄)
    (h1 : s₄ ≤ t) (h2 : t < T) {f : Fin w.1.n} (hf : Turned r α c l u t f) :
    (∃ i u' k, s₂ ≤ k ∧ k < s₄ ∧ Turned r α c l u' k i ∧ Misread r α c l u' k i) ∨
      ∃ i u' k, i ≠ l ∧ s₂ ≤ k ∧ k < t ∧ FromMid r α c l u' k i := by
  by_contra hx
  push Not at hx
  obtain ⟨y1, y2⟩ := hx
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E₄.1
  obtain ⟨j, j1, j2, j3⟩ := look_in E₄ l
  have hu : s₃ ≤ u := by
    by_contra hx
    exact hf.2.1.2.2 j (by omega) (by omega) j3
  obtain ⟨i, u', k, -, k2, k3, k4, ⟨k5, k6⟩ | k5⟩ := uses_up_nine P n9 E₁ E₂ E₃ hu h2 hf
  · by_cases hk : k < s₄
    · exact y1 i u' k k2 hk k5 k6
    · exact never_again (P.mono le_rfl h2.le) n9 E₁ E₂ E₃ E₄ (fun u k g a1 a2 a3 => y1 g u k a1 a2 a3)
        (fun u k g a0 a1 a2 => y2 g u k a0 a1 a2) k (by omega) k3 u' i k5
  · exact y2 i u' k k4 k2 k3 k5

end leg

end runs

end SevenRiseTogether

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
