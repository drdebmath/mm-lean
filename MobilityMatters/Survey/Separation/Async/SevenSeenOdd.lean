module

public import MobilityMatters.Survey.Separation.Async.SevenSeenOver

@[expose] public section

/-!
# Seventh revision for `separation/async`: `SevenSeen.InsideEnds` without a view of a service, odd `n ≥ 7`

Hub task 7211.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189; the rule LAST SIGNAL and the final phase are on pp. 187-188.  **The program is our
own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right
or wrong.  No survey row is booked.

**`SevenSeen.InsideEnds` stays OPEN.**  Proved is its conclusion for odd `n ≥ 7` and stretches in which the leader sees no
service (`NoService`), with `21 · size` epochs: `over_of_noService`.  This is the odd case of `SevenSeenOver.over_of_noService`
(task 7203, even `n ≥ 8`).

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: the same for odd `n ≥ 7` without a view of a service | `SevenSeenOdd.over_of_noService` | PROVED (CONDITIONAL: `n ≥ 7`, `n` odd, `NoService`, and the hypotheses `Seen`, `Inside` of `InsideEnds`) |
| ours: the leader arrives on the middle column in `2 · size` epochs and stays there | `SevenSeenOdd.leader_arrives` | PROVED (CONDITIONAL: the same) |
| ours: one `Ξ`, seven epochs after the arrival | `SevenSeenOdd.Mid.stage` | PROVED (CONDITIONAL: `Mid`) |
| ours: everybody but the callers comes to its row in `5 + size` epochs | `SevenSeenOdd.Stage.exact` | PROVED (CONDITIONAL: `Stage`) |
| ours: from there to `Over` in six epochs | `SevenSeenOdd.Stage.ends` | PROVED (CONDITIONAL: `Stage`, and all but the callers on their rows) |
| ours: one *Look* brings the leader nearer to the middle column by `δ / (n α)` | `SevenSeenOdd.lead_nearer` | PROVED (CONDITIONAL: a homecoming or a final phase is seen), one *Look* |
| p. 188, LAST SIGNAL: one *Look* of the leader that sees a final phase, odd `n` | `SevenSeenOdd.lead_look` | PROVED, one *Look* |
| p. 188, LAST SIGNAL: one *Look* of a follower, the leader on the middle column | `SevenSeenOdd.foll_look` | PROVED, one *Look* |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `SevenStartEnds.Seen`: each *Look* of the leader is in a sound view (a service or a final phase, for some own colour that is
  present) or a homecoming, unless the break is complete.
* `SevenSeen.Inside`: place and target of the leader are less than `1/3` from the middle column, in units of the spacing.
* `SevenSeenInside.NoService`: no *Look* of the leader sees `InService`, whatever own colour it takes.

`Raw` is what these three give for a run with its one leader named (`raw_of`); `Mid` is the same once the leader is on the middle
column (`Raw.mid`), and `Stage` is `Mid` with one `Ξ`.  They are used only inside this file.

## Why

The *level* of a follower is the `Ξ` for which it is on its row.  For odd `n` the one leader serves both halves, so every last
signal is *below* a row.  Hence in each view `Ξ` is the highest level of the followers, and at most two followers, of one colour
and on opposite columns, are lower, by at most `1/4` (`Reads`).  The *callers* (`Front`) are the closest followers of the colour
of the leader; there are at most two, so for `n ≥ 7` each view has a follower that is no caller and is exactly on its row
(`Reads.spare`).

1. **Arrival** (`Raw.arrives`).  Off the middle column the leader is on a homecoming line of slope `1/4` or on the ray to a signal
   point, and it goes to the middle column.  The horizontal part of its step is at least `1/n` of the step.
2. **One `Ξ`** (`Mid.stage`).  After one epoch targets are at most `1/4` from places.  After a *Look* of the leader all levels
   stay in a window shorter than one row, so each follower takes its true colour.  Then only callers go down, the highest level is
   constant, and after one more *Look* of each caller all levels are in `[Ξ - 1/4, Ξ]`.
3. **The other followers** (`Stage.exact`).  Suppose one that is no caller is off its row, of colour `a`.  Then the leader takes the
   colour `a` in each view, no caller starts, and nobody goes down.  A follower at `1/4` below its row finds the final phase and
   goes up; then the leader stands still, and the follower comes up by `δ / α` in each *Look*.
4. **The end** (`Stage.ends`).  If the leader is on the row of its colour, the state is clean.  Otherwise no caller comes back, and
   at a *Look* of the leader the state is clean, or all followers are on their rows and the leader is on the row of another colour.
   In the last case a caller goes down at its next *Look*, so the next *Look* of the leader is not of this kind.

## What is left for `InsideEnds` (a flat list)

1. Odd `n ≥ 7`: stretches in which the leader sees a service, so `NoService` fails.
2. `n = 5`: not tried here.  `Reads.spare` needs three followers that are no callers besides the one that looks.
3. Even `n`: stretches in which a leader sees a service.  Without one, even `n ≥ 6` is done in `Async/SevenSeenOver.lean` and
   `Async/SevenSeenSix.lean`.

No search and no simulation was run for this file.  The constant `21` is not claimed to be the best one.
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

namespace SevenSeenOdd

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn)
open SevenSeenInside (seenBy lev mem_seenBy)
open SevenSeenOver (OnRay off_ray no_live final_down seenBy_down home_place)

/-! ## Views while the leader is on the middle column -/

section units

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l : Fin n} {a : Fin m} {Ξ Ξ' ρ : ℝ}
  {z : ℝ × ℝ}

/-- For odd `n` the followers are the robots other than the leader. -/
theorem foll_ne (h : Team x col e) (ho : Odd n) (hl : Leads x 0 l) : Foll n (x j).1 ↔ j ≠ l := by
  constructor
  · rintro hf rfl; exact h.not_foll hl hf
  · intro hj
    rcases h.foll_or j with hf | ⟨b, hb⟩
    · exact hf
    · obtain rfl := (base_odd ho).1 hb.1
      exact absurd (h.lead_one hb hl) hj

theorem own_mid (u : ℝ) : Own 0 u := by show 0 ≤ u * 0; rw [mul_zero]

theorem inner_of (h : Team x col e) (hf : Foll n (x j).1) : Inner n (x j).1 := fun _ hb hw => h.not_foll ⟨hb, hw⟩ hf

/-- At most two followers have the same distance to the middle column. -/
theorem two_abs (h : Team x col e) (S : Finset (Fin n)) (hS : ∀ j ∈ S, Foll n (x j).1)
    (hu : ∀ j ∈ S, ∀ j' ∈ S, |(x j).1| = |(x j').1|) : S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨j0, h0⟩
  · simp
  have hs : S.image (fun j => (x j).1) ⊆ {(x j0).1, -(x j0).1} := by
    intro u hu'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu'
    rcases abs_eq_abs.1 (hu j hj j0 h0) with h | h <;> simp [h]
  rw [← Finset.card_image_of_injOn (f := fun j => (x j).1) (fun j hj k hk e' => h.foll_inj (hS j hj) (hS k hk) e')]
  exact (Finset.card_le_card hs).trans Finset.card_le_two

/-- Follower `j` is a **caller**: a closest one of the colour of the leader `l`. -/
def Front (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l j : Fin n) : Prop :=
  col j = col l ∧ ∀ k, k ≠ l → col k = col l → |(x j).1| ≤ |(x k).1|

/-- **For `n ≥ 7` there is a follower that is no caller, is not `i` and not in `O`**, if all robots of `O` have one distance. -/
theorem spare (h : Team x col e) (ho : Odd n) (hl : Leads x 0 l) (hn : 7 ≤ n) (O : Fin n → Prop) (i : Fin n)
    (hO : ∀ j j', j ≠ l → j' ≠ l → j ≠ i → j' ≠ i → O j → O j' → |(x j).1| = |(x j').1|) :
    ∃ j, j ≠ l ∧ j ≠ i ∧ ¬ Front col x l j ∧ ¬ O j := by
  by_contra hcon
  have h1 := two_abs h (Finset.univ.filter fun j => j ≠ l ∧ j ≠ i ∧ O j)
    (fun j hj => (foll_ne h ho hl).2 (Finset.mem_filter.1 hj).2.1)
    (fun j hj k hk => by
      obtain ⟨-, a1, a2, a3⟩ := Finset.mem_filter.1 hj
      obtain ⟨-, b1, b2, b3⟩ := Finset.mem_filter.1 hk
      exact hO j k a1 b1 a2 b2 a3 b3)
  have h2 := two_abs h (Finset.univ.filter fun j => j ≠ l ∧ Front col x l j)
    (fun j hj => (foll_ne h ho hl).2 (Finset.mem_filter.1 hj).2.1)
    (fun j hj k hk => by
      obtain ⟨-, a1, a2, a3⟩ := Finset.mem_filter.1 hj
      obtain ⟨-, b1, b2, b3⟩ := Finset.mem_filter.1 hk
      exact le_antisymm (a3 k b1 b2) (b3 j a1 a2))
  have h3 : (Finset.univ : Finset (Fin n)) ⊆ ((Finset.univ.filter fun j => j ≠ l ∧ j ≠ i ∧ O j) ∪
      (Finset.univ.filter fun j => j ≠ l ∧ Front col x l j)) ∪ {l, i} := by
    intro j _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    by_contra h4
    push Not at h4
    exact hcon ⟨j, h4.2.1, h4.2.2, h4.1.2 h4.2.1, h4.1.1 h4.2.1 h4.2.2⟩
  have h4 := Finset.card_le_card h3
  have h5 := Finset.card_union_le ((Finset.univ.filter fun j => j ≠ l ∧ j ≠ i ∧ O j) ∪
      (Finset.univ.filter fun j => j ≠ l ∧ Front col x l j)) {l, i}
  have h6 := Finset.card_union_le (Finset.univ.filter fun j => j ≠ l ∧ j ≠ i ∧ O j)
      (Finset.univ.filter fun j => j ≠ l ∧ Front col x l j)
  have h7 : ({l, i} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_fin] at h4
  omega

/-- **What a view of the final phase says about the followers other than `i`**: the reading `Ξ` is their greatest level, and
those that are lower have one colour and one distance to the middle column. -/
def Reads (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l i : Fin n) (Ξ : ℝ) : Prop :=
  (∀ j, j ≠ l → j ≠ i → Ξ - 1 / 4 ≤ lev col x j ∧ lev col x j ≤ Ξ) ∧
  ∀ j j', j ≠ l → j' ≠ l → j ≠ i → j' ≠ i → lev col x j ≠ Ξ → lev col x j' ≠ Ξ → col j = col j' ∧ |(x j).1| = |(x j').1|

theorem Reads.spare (h : Team x col e) (ho : Odd n) (hl : Leads x 0 l) (hn : 7 ≤ n) (H : Reads col x l i Ξ) :
    ∃ j, j ≠ l ∧ j ≠ i ∧ ¬ Front col x l j ∧ lev col x j = Ξ := by
  obtain ⟨j, h1, h2, h3, h4⟩ := SevenSeenOdd.spare h ho hl hn (fun j => lev col x j ≠ Ξ) i
    fun j j' a b c d p q => (H.2 j j' a b c d p q).2
  exact ⟨j, h1, h2, h3, not_not.1 h4⟩

/-- **The reading is unique.** -/
theorem Reads.unique (h : Team x col e) (ho : Odd n) (hl : Leads x 0 l) (hn : 7 ≤ n) (H : Reads col x l i Ξ)
    (H' : Reads col x l i Ξ') : Ξ' = Ξ := by
  obtain ⟨j, a1, a2, -, a3⟩ := H.spare h ho hl hn
  obtain ⟨k, b1, b2, -, b3⟩ := H'.spare h ho hl hn
  have := (H'.1 j a1 a2).2
  have := (H.1 k b1 b2).2
  exact le_antisymm (by linarith) (by linarith)

theorem Reads.skip (H : Reads col x l l Ξ) (i : Fin n) : Reads col x l i Ξ :=
  ⟨fun j a _ => H.1 j a a, fun j j' a b _ _ => H.2 j j' a b a b⟩

theorem off_low (v : ℝ) (j : Fin n) : off (palette col) Ξ (((x j).1, (x j).2 - v), col j) = lev col x j - (Ξ + v) := by
  unfold off row lev; simp only; ring

/-- For odd `n` a last signal is always given from below the row. -/
theorem calls_low (ho : Odd n) {W : GridView m} {q : (ℝ × ℝ) × Fin m} {b : ℝ} (hC : Calls n (palette col) W Ξ q b) :
    b = 0 ∧ off (palette col) Ξ q < 0 ∧ Closest n W q 0 := by
  obtain ⟨hb, hc, hs⟩ := hC
  obtain rfl := (base_odd ho).1 hb
  exact ⟨rfl, (hs.resolve_right fun h => h.2 (own_mid _)).1, hc⟩

theorem reads_of (h : Team x col e) (ho : Odd n) (hl : Leads x 0 l) {W : GridView m} {v : ℝ}
    (hW : ∀ j, j ≠ l → j ≠ i → ((((x j).1, (x j).2 - v) : ℝ × ℝ), col j) ∈ W) (hP : OnePattern n (palette col) W Ξ) :
    Reads col x l i (Ξ + v) := by
  obtain ⟨⟨-, hP, -⟩, hL⟩ := hP
  have foll : ∀ {j}, j ≠ l → Foll n (x j).1 := fun hj => (foll_ne h ho hl).2 hj
  refine ⟨fun j a b => ?_, fun j j' a b c d p q => ?_⟩
  · obtain ⟨h1, h2⟩ := hP _ (hW j a b) (foll a)
    rw [off_low] at h1 h2
    refine ⟨by linarith [(abs_le.1 h1).1], ?_⟩
    by_contra hlt
    obtain ⟨b, hC⟩ := h2 (sub_ne_zero.2 (ne_of_gt (not_le.1 hlt)))
    have := (calls_low ho hC).2.1
    rw [off_low] at this
    linarith
  · obtain ⟨-, h2⟩ := hP _ (hW j a c) (foll a)
    obtain ⟨-, h3⟩ := hP _ (hW j' b d) (foll b)
    rw [off_low] at h2 h3
    obtain ⟨_, hC⟩ := h2 (sub_ne_zero.2 p)
    obtain ⟨_, hC'⟩ := h3 (sub_ne_zero.2 q)
    have hc : col j = col j' := hL _ (hW j a c) _ (hW j' b d) (foll a) (foll b) (by rw [off_low]; exact sub_ne_zero.2 p)
      (by rw [off_low]; exact sub_ne_zero.2 q)
    have k1 := (calls_low ho hC).2.2 _ (hW j' b d) (foll b) hc.symm
    have k2 := (calls_low ho hC').2.2 _ (hW j a c) (foll a) hc
    simp only [sub_zero] at k1 k2
    exact ⟨hc, le_antisymm k1 k2⟩

/-- **A final view of the leader**: who is off its row has the colour `a` that the leader takes for its own, and is a closest
one of this colour. -/
theorem final_reads (h : Team x col e) (ho : Odd n) (hl : Leads x 0 l) (hI : InFinal n (palette col) (seenBy col x l a) Ξ) :
    Reads col x l l Ξ ∧ ∀ j, j ≠ l → lev col x j ≠ Ξ → col j = a ∧ ∀ k, k ≠ l → col k = a → |(x j).1| ≤ |(x k).1| := by
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => inner_of h ((foll_ne h ho hl).2 hj)
  have key : ∀ j, j ≠ l → lev col x j ≠ Ξ → lev col x j < Ξ ∧ col j = a ∧ ∀ k, k ≠ l → col k = a → |(x j).1| ≤ |(x k).1| := by
    intro j hj hne
    obtain ⟨β, q, hq, hc, hcl, hs⟩ := SevenSeenInside.final_off hI (inn hj) hj hne
    obtain rfl := (base_odd ho).1 hq.1
    obtain rfl := h.lead_one hq hl
    rw [ite_eq_left rfl] at hc
    refine ⟨(hs.resolve_right fun h => h.2 (own_mid _)).1, hc.symm, fun k hk e' => ?_⟩
    have := hcl k hk (inn hk) (e'.trans hc)
    simpa only [sub_zero] using this
  refine ⟨⟨fun j a _ => ⟨by linarith [(abs_le.1 (SevenSeenInside.final_near hI (inn a) a)).1], ?_⟩,
    fun j j' a b _ _ p q => ?_⟩, fun j a p => (key j a p).2⟩
  · by_cases hx : lev col x j = Ξ
    · exact hx.le
    · exact (key j a hx).1.le
  · obtain ⟨-, c1, m1⟩ := key j a p
    obtain ⟨-, c2, m2⟩ := key j' b q
    exact ⟨c1.trans c2.symm, le_antisymm (m1 j' b c2) (m2 j a c1)⟩

/-- **A final view of the leader, built**: the converse of `final_reads` and `final_place`. -/
theorem mk_final (h : Team x col e) (ho : Odd n) (hl : Leads x 0 l) (h0 : (x l).1 = 0)
    (h1 : ∀ j, j ≠ l → Ξ - 1 / 4 ≤ lev col x j ∧ lev col x j ≤ Ξ)
    (h2 : ∀ j, j ≠ l → lev col x j ≠ Ξ → col j = a ∧ ∀ k, k ≠ l → col k = a → |(x j).1| ≤ |(x k).1|)
    (h3 : ((x l).2 = row Ξ (rk (palette col) a) ∧ ∃ f, f ≠ l ∧ col f = a) ∨ (x l).2 = Ξ ∨
      (row Ξ (rk (palette col) a) ≤ (x l).2 ∧ (x l).2 ≤ Ξ ∧ ∃ f, f ≠ l ∧ col f = a ∧ lev col x f = Ξ - 1 / 4)) :
    InFinal n (palette col) (seenBy col x l a) Ξ := by
  have foll : ∀ {j}, Foll n (x j).1 ↔ j ≠ l := foll_ne h ho hl
  have memL : (x l, a) ∈ seenBy col x l a := Finset.mem_image.2 ⟨l, Finset.mem_univ _, by simp⟩
  have low : ∀ j, j ≠ l → lev col x j ≠ Ξ → Calls n (palette col) (seenBy col x l a) Ξ (x j, col j) 0 := by
    intro j hj hne
    obtain ⟨c1, m1⟩ := h2 j hj hne
    refine ⟨hl.1, fun q hq hf hc => ?_, .inl ⟨?_, own_mid _⟩⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
      have hk : k ≠ l := foll.1 hf
      rw [ite_eq_right hk] at hc
      simp only [sub_zero]
      exact m1 k hk (hc.trans c1)
    · rw [SevenSeenInside.off_lev]; exact sub_neg.2 (lt_of_le_of_ne (h1 j hj).2 hne)
  refine ⟨fun q hq hf => ?_, fun b hb q hq hw => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    have hj : j ≠ l := foll.1 hf
    rw [ite_eq_right hj, SevenSeenInside.off_lev]
    refine ⟨abs_le.2 ⟨by linarith [(h1 j hj).1], by linarith [(h1 j hj).2]⟩, fun hne => ?_⟩
    have hne := sub_ne_zero.1 hne
    obtain ⟨c1, m1⟩ := h2 j hj hne
    refine ⟨fun q' hq' hf' h' => ?_, ⟨0, _, memL, hl.2, c1.symm, low j hj hne⟩, fun b hb q' hq' hw => ?_⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq'
      have hk : k ≠ l := foll.1 hf'
      rw [ite_eq_right hk, SevenSeenInside.off_lev] at h'
      rw [ite_eq_right hk]
      exact (h2 k hk (sub_ne_zero.1 h')).1.trans c1.symm
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq'
      obtain rfl := (base_odd ho).1 hb
      obtain rfl := h.lead_one ⟨hb, hw⟩ hl
      simp only [ite_true]
      refine ⟨fun hp => ?_, fun hlt => absurd hlt (by rw [c1]; exact lt_irrefl _), fun hlt => absurd hlt (by rw [c1]; exact lt_irrefl _)⟩
      rw [SevenSeenInside.off_lev] at hp
      linarith [(h1 j hj).2]
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
    obtain rfl := (base_odd ho).1 hb
    obtain rfl := h.lead_one ⟨hb, hw⟩ hl
    simp only [ite_true]
    rcases h3 with ⟨h3, f, hf, hc⟩ | h3 | ⟨h3, h4, f, hf, hc, hg⟩
    · exact .inl ⟨⟨_, mem_seenBy hf, foll.2 hf, hc⟩, h0, h3⟩
    · exact .inr (.inl (Prod.ext h0 h3))
    · refine .inr (.inr (.inl ⟨h0, h3, h4, _, mem_seenBy hf, foll.2 hf, hc, low f hf (by rw [hg]; linarith), ?_⟩))
      rw [SevenSeenInside.off_lev, hg, abs_of_neg (by linarith)]; ring

/-- **Where the leader is in a final view**, if it is on the middle column: on the row of `a`, at `Ξ`, or between them while a
follower of the colour `a` gives a complete call. -/
theorem final_place (h : Team x col e) (ho : Odd n) (hl : Leads x 0 l) (h0 : (x l).1 = 0) (ha : a ∈ palette col)
    (hI : InFinal n (palette col) (seenBy col x l a) Ξ) :
    ((x l).2 = row Ξ (rk (palette col) a) ∧ ∃ f, f ≠ l ∧ col f = a) ∨ (x l).2 = Ξ ∨
      (row Ξ (rk (palette col) a) ≤ (x l).2 ∧ (x l).2 ≤ Ξ ∧ ∃ f, f ≠ l ∧ col f = a ∧ lev col x f = Ξ - 1 / 4) := by
  have foll : ∀ {j}, Foll n (x j).1 ↔ j ≠ l := foll_ne h ho hl
  have hp := home_place h (fun f hf => foll.1 hf) hI hl h0
  simp only [ite_true] at hp
  rcases hp with ⟨h1, f, hf, hc⟩ | h1 | ⟨h1, h2, f, hf, hc, hC, hg⟩ | ⟨h1, -⟩
  · rw [ite_eq_right (foll.1 hf)] at hc
    exact .inl ⟨h1, f, foll.1 hf, hc⟩
  · exact .inr (.inl h1)
  · have hf := foll.1 hf
    rw [ite_eq_right hf] at hc hC hg
    have := (calls_low ho hC).2.1
    rw [SevenSeenInside.off_lev] at this hg
    rw [abs_of_neg this] at hg
    exact .inr (.inr ⟨h1, h2, f, hf, hc, by linarith⟩)
  · exfalso
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    by_cases hk : k = l
    · obtain ⟨k', h2, h3⟩ := h.twice k
      have h4 : k' ≠ l := fun e' => h2 (e'.trans hk.symm)
      exact h1 k' (foll.2 h4) (by rw [ite_eq_right h4]; exact h3)
    · exact h1 k (foll.2 hk) (by rw [ite_eq_right hk])

/-! ## One *Look* of a follower -/

/-- Follower `i`, if it takes `c` for its own colour, has to call the leader. -/
def Wants (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l i : Fin n) (Ξ : ℝ) (c : Fin m) : Prop :=
  col l = c ∧ lev col x l ≠ Ξ ∧ ∀ k, k ≠ l → k ≠ i → col k = c → |(x i).1| ≤ |(x k).1|

/-- The leader rests at `Ξ` or on a row, and the followers of colours other than `c` are on their rows. -/
def Still (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l i : Fin n) (Ξ : ℝ) (c : Fin m) : Prop :=
  ((x l).2 = Ξ ∨ ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x l).2 = row Ξ k) ∧
    ∀ k, k ≠ l → k ≠ i → col k ≠ c → lev col x k = Ξ

/-- **One *Look* of a follower, odd `n ≥ 7`, the leader on the middle column.**  Either it stays and the places are no final
phase for any colour of the leader; or it reads some `Ξ` and some own colour `c`, and stays, or calls, or goes to its row. -/
theorem foll_look (h : Team x col e) (ho : Odd n) (hn : 7 ≤ n) (hl : Leads x 0 l) (h0 : (x l).1 = 0) (hi : i ≠ l)
    (hT : Turn col x i ρ z) :
    (z = x i ∧ ∀ a ∈ palette col, ∀ Ξ, ¬ InFinal n (palette col) (seenBy col x l a) Ξ) ∨
    ∃ Ξ c, c ∈ palette col ∧ Reads col x l i Ξ ∧
      (Ξ - 1 / 4 ≤ (x i).2 + rk (palette col) c + 1 / 2 ∧ (x i).2 + rk (palette col) c + 1 / 2 ≤ Ξ) ∧
      ((z = x i ∧ Wants col x l i Ξ c ∧ ¬ Still col x l i Ξ c) ∨
        ∃ d β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z = ((x i).1, (x i).2 + β * (Ξ + d - ((x i).2 + rk (palette col) c + 1 / 2))) ∧
          (β = 1 ∨ ρ ^ 2 ≤ (z.2 - (x i).2) ^ 2) ∧
          ((d = -(1 / 4) ∧ Wants col x l i Ξ c ∧ Still col x l i Ξ c) ∨ (d = 0 ∧ ¬ Wants col x l i Ξ c))) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have foll : ∀ {j}, Foll n (x j).1 ↔ j ≠ l := foll_ne h ho hl
  have hif := foll.2 hi
  have hu : Inner n (x i).1 := inner_of h hif
  have b00 : ∀ {b}, Base n b → b = 0 := fun hb => (base_odd ho).1 hb
  have stay : t = ((x i).1, 0) → z = x i := fun h => by rw [hz, h]; exact SevenSpan.way_self (x i) β
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hTd : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  have hR := hQ.all (sub_self _)
  have hx0 : ∀ {j}, (x j).1 = 0 → j = l := fun {j} hj => by
    by_contra hne
    exact foll.2 hne 0 hl.1 (by unfold Near; rw [hj, sub_zero, abs_zero]; norm_num)
  -- the view with the own colour `c`
  have mem : ∀ c, ∀ j, j ≠ i → ((((x j).1, (x j).2 - (x i).2) : ℝ × ℝ), col j) ∈ insert (((x i).1, (0 : ℝ)), c) Q :=
    fun c j hj => Finset.mem_insert_of_mem (hQ.mem hj)
  have hWm : ∀ q, q ∈ insert (((x i).1, (0 : ℝ)), col i) Q ↔ ∃ j, q = ((((x j).1, (x j).2 - (x i).2) : ℝ × ℝ), col j) :=
    fun q => hR q
  -- a final view of the leader opens the gate and gives a reading
  have opens : ∀ a ∈ palette col, ∀ Ξ, InFinal n (palette col) (seenBy col x l a) Ξ → Gate n (palette col) Q (x i).1 ∧
      ∃ Ξ', Reading n (palette col) (insert (((x i).1, (0 : ℝ)), col i) Q) Ξ' := by
    intro a ha Ξ hI
    constructor
    · refine ⟨col i, mem_palette col i, fun _ => a, fun _ => ha, ?_⟩
      have e1 : Paint n (fun _ => a) (insert (((x i).1, (0 : ℝ)), col i) Q) = Length.down (x i).2 (seenBy col x l a) := by
        have e2 : insert (((x i).1, (0 : ℝ)), col i) Q =
            Finset.univ.image fun j => ((((x j).1, (x j).2 - (x i).2) : ℝ × ℝ), col j) := by
          ext q; rw [hWm, Finset.mem_image]; simp only [Finset.mem_univ, true_and, eq_comm]
        rw [e2]
        unfold Paint Length.down seenBy
        rw [Finset.image_image, Finset.image_image]
        refine Finset.image_congr fun j _ => Prod.ext rfl ?_
        show (if Inner n (x j).1 then col j else a) = if j = l then a else col j
        by_cases hj : j = l
        · rw [ite_eq_left hj, ite_eq_right]
          exact fun hin => foll.1 hin.foll hj
        · rw [ite_eq_right hj, ite_eq_left (inner_of h (foll.2 hj))]
      rw [e1]
      refine Length.sound_down _ ⟨fun b hb q hq hw => ?_, Ξ, .inr hI⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
      obtain rfl := b00 hb
      obtain rfl := h.lead_one ⟨hb, hw⟩ hl
      refine ⟨h.lead_near hl, ?_⟩
      show ¬ Outside 0 (x k).1
      unfold Outside; rw [ite_eq_left rfl, h0, abs_zero]; norm_num
    · obtain ⟨hRd, hoff⟩ := final_reads h ho hl hI
      have offe : ∀ j, off (palette col) (Ξ - (x i).2) ((((x j).1, (x j).2 - (x i).2) : ℝ × ℝ), col j) = lev col x j - Ξ :=
        fun j => by rw [off_low, sub_add_cancel]
      have cne : ∀ {j b}, Calls n (palette col) (insert (((x i).1, (0 : ℝ)), col i) Q) (Ξ - (x i).2)
          (((x j).1, (x j).2 - (x i).2), col j) b → lev col x j ≠ Ξ := fun {j b} hC => by
        have := (calls_low ho hC).2.1
        rw [offe] at this
        intro h; linarith
      have hO : OnePattern n (palette col) (insert (((x i).1, (0 : ℝ)), col i) Q) (Ξ - (x i).2) := by
        refine ⟨⟨?_, fun q hq hf => ?_, fun q hq q' hq' hf hf' b hc hc' => ?_⟩, fun q hq q' hq' hf hf' hg hg' => ?_⟩
        · obtain ⟨j, j1, -, -, j2⟩ := hRd.spare h ho hl hn
          exact ⟨_, (hWm _).2 ⟨j, rfl⟩, foll.2 j1, sub_eq_zero.1 ((offe j).trans (sub_eq_zero.2 j2))⟩
        · obtain ⟨j, rfl⟩ := (hWm q).1 hq
          have hj := foll.1 hf
          rw [offe]
          have hb := hRd.1 j hj hj
          refine ⟨abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩, fun hne => ⟨0, hl.1, fun q' hq' hf' hc => ?_,
            .inl ⟨by rw [offe]; exact lt_of_le_of_ne (by linarith [hb.2]) hne, own_mid _⟩⟩⟩
          obtain ⟨k, rfl⟩ := (hWm q').1 hq'
          obtain ⟨c1, m1⟩ := hoff j hj (sub_ne_zero.1 hne)
          simp only [sub_zero]
          exact m1 k (foll.1 hf') (Eq.trans hc c1)
        · obtain ⟨j, rfl⟩ := (hWm q).1 hq
          obtain ⟨k, rfl⟩ := (hWm q').1 hq'
          exact (hoff j (foll.1 hf) (cne hc)).1.trans (hoff k (foll.1 hf') (cne hc')).1.symm
        · obtain ⟨j, rfl⟩ := (hWm q).1 hq
          obtain ⟨k, rfl⟩ := (hWm q').1 hq'
          rw [offe] at hg hg'
          exact (hoff j (foll.1 hf) (sub_ne_zero.1 hg)).1.trans (hoff k (foll.1 hf') (sub_ne_zero.1 hg')).1.symm
      have uni : ∀ Ξ', OnePattern n (palette col) (insert (((x i).1, (0 : ℝ)), col i) Q) Ξ' → Ξ' = Ξ - (x i).2 := fun Ξ' hO' => by
        have h1 := reads_of (i := i) h ho hl (fun j _ hj => mem (col i) j hj) hO'
        have := (hRd.skip i).unique h ho hl hn h1
        linarith
      refine ⟨Ξ - (x i).2, hO, ?_, fun Ξ' hO' _ => (uni Ξ' hO').le⟩
      by_cases hL : Legit n (palette col) (insert (((x i).1, (0 : ℝ)), col i) Q) (Ξ - (x i).2)
      · exact .inl hL
      · exact .inr fun Ξ' hO' => by rw [uni Ξ' hO']; exact hL
  -- the rules
  have shut : ∀ {P : Prop}, t = ((x i).1, 0) → (Gate n (palette col) Q (x i).1 →
      (∃ Ξ', Reading n (palette col) (insert (((x i).1, (0 : ℝ)), col i) Q) Ξ') → False) →
      (z = x i ∧ ∀ a ∈ palette col, ∀ Ξ, ¬ InFinal n (palette col) (seenBy col x l a) Ξ) ∨ P := fun ht hno =>
    .inl ⟨stay ht, fun a ha Ξ hI => hno (opens a ha Ξ hI).1 (opens a ha Ξ hI).2⟩
  have atL : ∀ {c b : _} {q : (ℝ × ℝ) × Fin m}, Base n b → q ∈ insert (((x i).1, (0 : ℝ)), c) Q → Near q.1.1 b →
      q = ((((x l).1, (x l).2 - (x i).2) : ℝ × ℝ), col l) := by
    intro c b q hb hq hN
    obtain rfl := b00 hb
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact absurd hN (hif 0 hb)
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      obtain rfl := h.lead_one ⟨hb, wide_of_near hN⟩ hl
      rfl
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨⟨H, hW⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exfalso
    obtain ⟨b, k, hk, hne⟩ := ((SevenOver.homeAt_iff hA).1 hH).2.2
    obtain rfl := b00 hk.1
    obtain rfl := h.lead_one hk hl
    exact hne h0
  · exfalso
    have := (((SevenOver.waitAt_iff hA).1 hW).1 0 l hl).1
    rw [h0] at this
    unfold offs at this
    rw [ite_eq_left rfl, abs_zero] at this
    norm_num at this
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨hno, ht⟩
  swap
  · exact shut ht fun hG _ => hno hG
  unfold Three.FollowerStep at ht
  rw [hTd] at ht
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨⟨b, hb, q, hq, hw, hne⟩, -⟩ | ⟨-, ⟨-, c, hc, Ξ, hRd, hS⟩ | ⟨hno, ht⟩⟩⟩
  · exfalso
    obtain ⟨b', hb', q, hq, hN, Ξ', k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    obtain rfl := b00 hb'
    obtain rfl := h.lead_one ⟨hb', wide_of_near hN⟩ hl
    have hs1 := congrArg Prod.fst hs1
    exact SevenMixed.sig_off hb' (h.onCol hg) hog hg k1 k2 (hs1.symm.trans h0)
  · exfalso
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain rfl := b00 hb
    obtain rfl := h.lead_one ⟨hb, hw⟩ hl
    exact hne h0
  swap
  · exact shut ht fun _ ⟨Ξ', hR'⟩ => hno ⟨col i, mem_palette col i, Ξ', hR'⟩
  right
  have hO := hRd.1
  have own : (((x i).1, (0 : ℝ)), c) ∈ insert (((x i).1, (0 : ℝ)), c) Q := Finset.mem_insert_self _ _
  have offI : off (palette col) Ξ (((x i).1, (0 : ℝ)), c) = rk (palette col) c + 1 / 2 - Ξ := by
    unfold off row; simp only; ring
  have wants : ∀ {b}, Needs n (palette col) (insert (((x i).1, (0 : ℝ)), c) Q) Ξ (x i).1 c b → b = 0 ∧ Wants col x l i (Ξ + (x i).2) c := by
    rintro b ⟨hb, hcl, q, hq, q1, q2, q3⟩
    obtain rfl := atL hb hq (by unfold Near; rw [q1, sub_self, abs_zero]; norm_num)
    obtain rfl := b00 hb
    refine ⟨rfl, q2, fun h => q3 ?_, fun k hk hki hkc => ?_⟩
    · show (x l).2 - (x i).2 = row Ξ (rk (palette col) c)
      rw [← (q2 : col l = c)]
      unfold lev at h; unfold row; linarith
    · have := hcl _ (mem c k hki) (foll.2 hk) hkc
      simpa only [sub_zero] using this
  have needs : Wants col x l i (Ξ + (x i).2) c → Needs n (palette col) (insert (((x i).1, (0 : ℝ)), c) Q) Ξ (x i).1 c 0 := by
    rintro ⟨w1, w2, w3⟩
    refine ⟨hl.1, fun q hq hf hqc => ?_, _, mem c l (Ne.symm hi), h0, w1, fun h => w2 ?_⟩
    · rcases Finset.mem_insert.1 hq with rfl | hq
      · exact le_rfl
      · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
        simp only [sub_zero]
        exact w3 j (foll.1 hf) hj hqc
    · have h : (x l).2 - (x i).2 = row Ξ (rk (palette col) c) := h
      rw [← w1] at h
      unfold lev; unfold row at h; linarith
  have still : Three.Settled n (palette col) (insert (((x i).1, (0 : ℝ)), c) Q) Ξ c ↔ Still col x l i (Ξ + (x i).2) c := by
    constructor
    · rintro ⟨s1, s2⟩
      refine ⟨?_, fun k hk hki hkc => ?_⟩
      · obtain ⟨-, s1⟩ := s1 0 hl.1 _ (mem c l (Ne.symm hi)) (h.lead_near hl)
        rcases s1 with s1 | ⟨k, k1, k2, s1⟩
        · exact .inl (by have s1 : (x l).2 - (x i).2 = Ξ := s1; linarith)
        · exact .inr ⟨k, k1, k2, by have s1 : (x l).2 - (x i).2 = row Ξ k := s1; unfold row at s1 ⊢; linarith⟩
      · have := sub_eq_zero.2 (s2 _ (mem c k hki) (foll.2 hk) hkc)
        exact sub_eq_zero.1 ((off_low (x i).2 k).symm.trans this)
    · rintro ⟨s1, s2⟩
      refine ⟨fun b hb q hq hN => ?_, fun q hq hf hqc => ?_⟩
      · obtain rfl := atL hb hq hN
        obtain rfl := b00 hb
        refine ⟨h0, s1.imp (fun s1 => ?_) fun ⟨k, k1, k2, s1⟩ => ⟨k, k1, k2, ?_⟩⟩
        · show (x l).2 - (x i).2 = Ξ
          linarith
        · show (x l).2 - (x i).2 = row Ξ k
          unfold row at s1 ⊢; linarith
      · rcases Finset.mem_insert.1 hq with rfl | hq
        · exact absurd rfl hqc
        · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
          exact sub_eq_zero.1 ((off_low (x i).2 j).trans (sub_eq_zero.2 (s2 j (foll.1 hf) hj hqc)))
  refine ⟨Ξ + (x i).2, c, hc, reads_of h ho hl (fun j _ hj => mem c j hj) hO, ?_, ?_⟩
  · obtain ⟨p1, p2⟩ := hO.1.2.1 _ own hif
    rw [offI] at p1 p2
    refine ⟨by linarith [(abs_le.1 p1).1], ?_⟩
    by_contra hlt
    obtain ⟨b, hC⟩ := p2 (fun h => hlt (by linarith))
    have := (calls_low ho hC).2.1
    rw [offI] at this
    exact hlt (by linarith)
  have aim : ∀ d : ℝ, t = ((x i).1, row Ξ (rk (palette col) c) + d) →
      z = ((x i).1, (x i).2 + β * (Ξ + (x i).2 + d - ((x i).2 + rk (palette col) c + 1 / 2))) ∧
        (β = 1 ∨ ρ ^ 2 ≤ (z.2 - (x i).2) ^ 2) := by
    intro d ht
    have e1 : z = ((x i).1, (x i).2 + β * (Ξ + (x i).2 + d - ((x i).2 + rk (palette col) c + 1 / 2))) := by
      rw [hz, ht]
      unfold partWay row
      refine Prod.ext ?_ ?_
      · simp only; ring
      · simp only; ring
    refine ⟨e1, hd.imp_right fun hd => ?_⟩
    have e2 : z.1 = (x i).1 := by rw [e1]
    unfold Service.sqDist at hd
    rw [e2] at hd
    linarith
  rcases hS with ⟨⟨hno, -⟩, -⟩ | ⟨-, ⟨⟨⟨b, hN⟩, -⟩, ⟨hSt, ⟨-, ht⟩ | ⟨hno, -⟩⟩ | ⟨hSt, ht⟩⟩ | ⟨hno, ht⟩⟩
  · exact absurd ho hno
  · obtain ⟨e1, e2⟩ := aim (-(1 / 4)) (by rw [ht]; rfl)
    exact .inr ⟨_, β, b0, b1, e1, e2, .inl ⟨rfl, (wants hN).2, still.1 hSt⟩⟩
  · obtain ⟨rfl, -⟩ := wants hN
    exact absurd ⟨0, hN, own_mid _⟩ hno
  · exact .inl ⟨stay ht, (wants hN).2, fun h => hSt (still.2 h)⟩
  · obtain ⟨e1, e2⟩ := aim 0 (by rw [ht, add_zero])
    refine .inr ⟨_, β, b0, b1, e1, e2, .inr ⟨rfl, fun hw => hno ⟨⟨0, needs hw⟩, ?_⟩⟩⟩
    rintro ⟨b, hb, q, hq, hN, hlt, -⟩
    obtain rfl := atL hb hq hN
    have hlt : col l < c := hlt
    rw [hw.1] at hlt
    exact lt_irrefl _ hlt

/-! ## One *Look* of the leader -/

/-- **A leader that sees a final phase follows the rule LAST SIGNAL**, odd `n ≥ 7`, one leader. -/
theorem lead_look (h : Team x col e) (ho : Odd n) (hn : 7 ≤ n) (hl : Leads x 0 l) (hT : Turn col x l ρ z)
    (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hin : ¬ Outside 0 (x l).1) (ha : a ∈ palette col)
    (hI : InFinal n (palette col) (seenBy col x l a) Ξ) :
    ∃ (zt : ℝ × ℝ) (β : ℝ), 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x l) zt β ∧ (β = 1 ∨ ρ ^ 2 ≤ Service.sqDist (x l) z) ∧
      (((x l).1 ≠ 0 ∧ zt = (0, Ξ)) ∨ ((x l).1 = 0 ∧
        ((∃ f, f ≠ l ∧ lev col x f = Ξ - 1 / 4 ∧ zt = (0, row Ξ (rk (palette col) (col f)))) ∨
          ((∀ f, f ≠ l → lev col x f ≠ Ξ - 1 / 4) ∧ (zt = x l ∨
            ((x l).2 ≠ Ξ ∧ ∀ k, 1 ≤ k → k ≤ (palette col).card → (x l).2 ≠ row Ξ k)))))) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have foll : ∀ {j}, Foll n (x j).1 ↔ j ≠ l := foll_ne h ho hl
  have b00 : ∀ {b}, Base n b → b = 0 := fun hb => (base_odd ho).1 hb
  refine ⟨(t.1, t.2 + (x l).2), β, b0, b1, hz, hd, ?_⟩
  rcases hs with ⟨⟨H, hH'⟩, -⟩ | ⟨-, ⟨⟨H, hW'⟩, -⟩ | ⟨-, ⟨hu', -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  · exact absurd hl.2 (hu' 0 hl.1)
  obtain rfl := b00 hb'
  have hall : ∀ f, Foll n (x f).1 → ((((x f).1, (x f).2 - (x l).2) : ℝ × ℝ), col f) ∈ Q := fun f hf => hQ.mem (foll.1 hf)
  have h' : Team (lower (x l).2 x) col e := Service.team_shift h _
  rcases hs with ⟨-, ht⟩ | ⟨hno, -⟩
  swap
  · refine absurd ⟨a, ha, ?_⟩ hno
    rw [Length.sight_insert _ hQ rfl]
    refine Length.sound_down _ ⟨fun b hb q hq hw => ?_, Ξ, .inr hI⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
    obtain rfl := b00 hb
    obtain rfl := h.lead_one ⟨hb, hw⟩ hl
    exact ⟨h.lead_near hl, hin⟩
  have hTd : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  obtain ⟨hRd, hoff⟩ := final_reads h ho hl hI
  have nolead : ∀ q ∈ Q, ∀ b, Base n b → ¬ Near q.1.1 b := by
    intro q hq b hb hN
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact foll.2 hj b hb hN
  have offe : ∀ j, off (palette col) (Ξ - (x l).2) ((((x j).1, (x j).2 - (x l).2) : ℝ × ℝ), col j) = lev col x j - Ξ :=
    fun j => by rw [off_low, sub_add_cancel]
  have hO : OnePattern n (palette col) Q (Ξ - (x l).2) := by
    have cne : ∀ {j b}, Calls n (palette col) Q (Ξ - (x l).2) (((x j).1, (x j).2 - (x l).2), col j) b → lev col x j ≠ Ξ :=
      fun {j b} hC => by
        have := (calls_low ho hC).2.1
        rw [offe] at this
        intro h; linarith
    refine ⟨⟨?_, fun q hq hf => ?_, fun q hq q' hq' hf hf' b hc hc' => ?_⟩, fun q hq q' hq' hf hf' hg hg' => ?_⟩
    · obtain ⟨j, j1, -, -, j2⟩ := hRd.spare h ho hl hn
      exact ⟨_, hall j (foll.2 j1), foll.2 j1, sub_eq_zero.1 ((offe j).trans (sub_eq_zero.2 j2))⟩
    · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      show |off (palette col) (Ξ - (x l).2) (((x j).1, (x j).2 - (x l).2), col j)| ≤ 1 / 4 ∧
        (off (palette col) (Ξ - (x l).2) (((x j).1, (x j).2 - (x l).2), col j) ≠ 0 → _)
      rw [offe]
      have hb := hRd.1 j hj hj
      refine ⟨abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩, fun hne => ⟨0, hl.1, fun q' hq' hf' hc => ?_,
        .inl ⟨lt_of_eq_of_lt (offe j) (lt_of_le_of_ne (by linarith [hb.2]) hne), own_mid _⟩⟩⟩
      obtain ⟨k, hk, rfl⟩ := (hQ q').1 hq'
      obtain ⟨c1, m1⟩ := hoff j hj (sub_ne_zero.1 hne)
      simp only [sub_zero]
      exact m1 k hk (Eq.trans hc c1)
    · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      obtain ⟨k, hk, rfl⟩ := (hQ q').1 hq'
      exact (hoff j hj (cne hc)).1.trans (hoff k hk (cne hc')).1.symm
    · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      obtain ⟨k, hk, rfl⟩ := (hQ q').1 hq'
      have hg := fun h => hg ((offe j).trans h)
      have hg' := fun h => hg' ((offe k).trans h)
      exact (hoff j hj (sub_ne_zero.1 hg)).1.trans (hoff k hk (sub_ne_zero.1 hg')).1.symm
  have hLeg : ∀ Ξ', Legit n (palette col) Q Ξ' := fun Ξ' q _ _ b hC q' hq' hN => absurd hN (nolead q' hq' b hC.1)
  have uni : ∀ Ξ', OnePattern n (palette col) Q Ξ' → Ξ' = Ξ - (x l).2 := fun Ξ' hO' => by
    have h1 := reads_of (i := l) h ho hl (fun j _ hj => hQ.mem hj) hO'
    have := hRd.unique h ho hl hn h1
    linarith
  have hRdg : Reading n (palette col) Q (Ξ - (x l).2) := ⟨hO, .inl (hLeg _), fun Ξ' hO' _ => (uni Ξ' hO').le⟩
  have nolive : ∀ Ξ', ¬ Two.Live n (palette col) Q 0 ((x l).1, 0) Ξ' := by
    intro Ξ' hLv
    have hp : (lower (x l).2 x l).1 = 0 ∨ SevenSeenOver.OnRay col (lower (x l).2 x) (Ξ - (x l).2) 0 l := by
      by_cases hx : (x l).1 = 0
      · exact .inl hx
      · exact .inr (SevenSeenOver.OnRay.down (off_ray hI (fun f hf => foll.1 hf) hl hx) _)
    refine no_live (l := l) h' (fun q hq => ?_) (fun f hf => hQ.mem (foll.1 hf)) hl hp Ξ' ?_
    · obtain ⟨j, -, hj⟩ := (hQ q).1 hq; exact ⟨j, hj⟩
    · have : lower (x l).2 x l = ((x l).1, 0) := Prod.ext rfl (sub_self _)
      rw [this]; exact hLv
  unfold Three.LeaderStep at ht
  rw [hTd] at ht
  rcases ht with ⟨⟨Ξ', hLv⟩, -⟩ | ⟨-, ⟨⟨-, hB⟩, -⟩ | ⟨-, ⟨⟨Ξ', b', hb', hne, -⟩, -⟩ | ⟨-, ht⟩⟩⟩
  · exact absurd hLv (nolive Ξ')
  · exfalso
    rcases hB with hB | ⟨q, hq, b', hb', hne, -⟩
    · exact hin hB
    · exact hne (b00 hb')
  · exact absurd (b00 hb') hne
  have hC : CallStep n (palette col) Q 0 (x l).1 (Ξ - (x l).2) t := by
    rcases ht with ⟨-, Ξ', ⟨hR', -⟩, ht⟩ | ⟨hno, -⟩
    · rw [← uni Ξ' hR'.1]; exact ht
    · exact absurd ⟨_, hRdg, hLeg _⟩ hno
  have hrow : ∀ k, row (Ξ - (x l).2) k + (x l).2 = row Ξ k := fun k => by unfold row; ring
  have cal : ∀ k, Called n (palette col) Q 0 (Ξ - (x l).2) k ↔ ∃ f, f ≠ l ∧ lev col x f = Ξ - 1 / 4 ∧
      rk (palette col) (col f) = k := by
    intro k
    constructor
    · rintro ⟨q, hq, hqf, hk, hc⟩
      obtain ⟨f, hf, rfl⟩ := (hQ q).1 hq
      have hc := (hc.resolve_right fun h => h.1 (own_mid _)).2
      exact ⟨f, hf, by have := (offe f).symm.trans hc; linarith, hk⟩
    · rintro ⟨f, hf, hc, hk⟩
      exact ⟨_, hQ.mem hf, foll.2 hf, hk, .inl ⟨own_mid _, (offe f).trans (by linarith)⟩⟩
  rcases hC with ⟨hx | ⟨b', hb', hne, -⟩, rfl⟩ | ⟨hnx, hC⟩
  · exact .inl ⟨hx, Prod.ext rfl (sub_add_cancel _ _)⟩
  · exact absurd (b00 hb') hne
  refine .inr ⟨by by_contra hx; exact hnx (.inl hx), ?_⟩
  have h0 : (x l).1 = 0 := by by_contra hx; exact hnx (.inl hx)
  rcases hC with ⟨-, k, hk, rfl⟩ | ⟨hnk, hC⟩
  · obtain ⟨f, hf, hc, rfl⟩ := (cal k).1 hk
    exact .inl ⟨f, hf, hc, Prod.ext rfl (hrow _)⟩
  have none : ∀ f, f ≠ l → lev col x f ≠ Ξ - 1 / 4 := by
    intro f hf hc
    refine hnk ⟨_, (cal _).2 ⟨f, hf, hc, rfl⟩, fun k hk => ?_⟩
    obtain ⟨g, hg, hc', rfl⟩ := (cal k).1 hk
    rw [(hoff g hg (by rw [hc']; linarith)).1, (hoff f hf (by rw [hc]; linarith)).1]
  refine .inr ⟨none, ?_⟩
  rcases hC with ⟨⟨h1, h2⟩, -⟩ | ⟨-, rfl⟩
  · exact .inr ⟨fun h => h1 (by linarith), fun k k1 k2 h => h2 k k1 k2 (by linarith [hrow k])⟩
  · exact .inl (Prod.ext rfl (zero_add _))

/-- **A signal point is far enough from the middle column**, odd `n`: its distance `1/3` to `(0, Ξ)` is at most `n` times its
distance to the column. -/
theorem sig_wide (ho : Odd n) {κ k : ℕ} {u : ℝ} (hu : OnCol n u) (hf : Foll n u) (k1 : 1 ≤ k) (k2 : k ≤ κ) (Ξ : ℝ) :
    ∃ c d : ℝ, sig n κ 0 Ξ u k = (0 + c, Ξ - d) ∧ c ^ 2 + d ^ 2 = 1 / 9 ∧ 1 / 9 ≤ (n : ℝ) ^ 2 * c ^ 2 := by
  obtain ⟨i, s, hi, hi2, hs, rfl⟩ := col_offset ((base_odd ho).2 rfl) hu (own_mid _) hf
  obtain ⟨t0, t1⟩ := theta_mem hi hi2 k1 k2
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨_, _, sig_eval n κ 0 Ξ k hi hs, ?_, ?_⟩
  · have := Real.sin_sq_add_cos_sq (theta n κ i k)
    rw [mul_pow, hs2]; linarith
  have hi3 : 2 * (i : ℝ) + 1 ≤ n := by exact_mod_cast hi2
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hn0 : (0 : ℝ) < n := by linarith
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have k2' : (k : ℝ) ≤ κ := by exact_mod_cast k2
  have hκ0 : (0 : ℝ) < κ := by linarith
  have h1 : theta n κ i k ≤ Real.pi / 2 - Real.pi / (2 * n) := by
    have e1 : Real.pi / 2 - Real.pi / (2 * n) = ((n : ℝ) / 2 - 1 / 2) * κ * (Real.pi / (n * κ)) := by field_simp
    rw [e1]
    unfold theta
    refine mul_le_mul_of_nonneg_right ?_ (div_pos Real.pi_pos (mul_pos hn0 hκ0)).le
    nlinarith
  have hpos : 0 < Real.pi / (2 * n) := div_pos Real.pi_pos (by linarith)
  have h2 : 1 / n ≤ Real.cos (theta n κ i k) := by
    have h3 : Real.cos (Real.pi / 2 - Real.pi / (2 * n)) ≤ Real.cos (theta n κ i k) :=
      Real.cos_le_cos_of_nonneg_of_le_pi t0.le (by linarith [Real.pi_pos]) h1
    rw [Real.cos_pi_div_two_sub] at h3
    refine le_trans ?_ h3
    have h4 := Real.mul_le_sin (x := Real.pi / (2 * n)) hpos.le
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith))
    have e2 : 2 / Real.pi * (Real.pi / (2 * n)) = 1 / n := by
      have := Real.pi_pos.ne'
      field_simp
    rwa [e2] at h4
  have h5 : 1 ≤ n * Real.cos (theta n κ i k) := by
    rw [div_le_iff₀ hn0] at h2; linarith
  rw [mul_pow, hs2]
  nlinarith

/-- **One good *Look* brings the leader nearer to the middle column**, by `ρ / n` at least: in a homecoming on the slope `1/4`,
in a final view on the ray of a signal. -/
theorem lead_nearer (h : Team x col e) (ho : Odd n) (hn : 7 ≤ n) (hl : Leads x 0 l) (hT : Turn col x l ρ z)
    (hW : ¬ ∃ H, WaitX x H) (hin : ¬ Outside 0 (x l).1)
    (hV : (∃ H, HomeX x H) ∨ ∃ a ∈ palette col, ∃ Ξ, InFinal n (palette col) (seenBy col x l a) Ξ) :
    |z.1| ≤ max 0 (|(x l).1| - ρ / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (7 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨zt, β, b0, b1, hz, hd, hc⟩ : ∃ (zt : ℝ × ℝ) (β : ℝ), 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x l) zt β ∧
      (β = 1 ∨ ρ ^ 2 ≤ Service.sqDist (x l) z) ∧ zt.1 = 0 ∧
        ((x l).1 ≠ 0 → (x l).1 ^ 2 + ((x l).2 - zt.2) ^ 2 ≤ (n : ℝ) ^ 2 * (x l).1 ^ 2) := by
    by_cases hH : ∃ H, HomeX x H
    · obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
      have hA := SevenSpan.pts_iff hQ
      refine ⟨_, β, b0, b1, hz, hd, ?_⟩
      rcases hs with ⟨-, H, hH', ⟨hu, -⟩ | ⟨-, b, hb, hw, rfl⟩⟩ | ⟨hno, -⟩
      · exact absurd hl.2 (hu 0 hl.1)
      · obtain rfl := (base_odd ho).1 hb
        refine ⟨rfl, fun _ => ?_⟩
        have h1 := (((SevenOver.homeAt_iff hA).1 hH').2.1 0 l hl).2
        unfold offs at h1
        rw [ite_eq_left rfl] at h1
        have e1 : (x l).2 - (H + (x l).2) = |(x l).1| / 4 := by linarith
        show (x l).1 ^ 2 + ((x l).2 - (H + (x l).2)) ^ 2 ≤ _
        rw [e1, div_pow, sq_abs]
        nlinarith [sq_nonneg (x l).1, mul_self_nonneg ((n : ℝ) - 7)]
      · obtain ⟨H, hH⟩ := hH
        exact absurd ⟨H - (x l).2, (SevenOver.homeAt_iff hA).2 (by rwa [sub_add_cancel])⟩ hno
    · obtain ⟨a, ha, Ξ, hI⟩ := hV.resolve_left hH
      obtain ⟨zt, β, b0, b1, hz, hd, hc⟩ := lead_look h ho hn hl hT hH hW hin ha hI
      refine ⟨zt, β, b0, b1, hz, hd, ?_⟩
      rcases hc with ⟨hx, rfl⟩ | ⟨hx, hc⟩
      · refine ⟨rfl, fun _ => ?_⟩
        obtain ⟨-, f, hf, -, s, -, -, hs⟩ := off_ray hI (fun f hf => (foll_ne h ho hl).1 hf) hl hx
        obtain ⟨c, d, e1, e2, e3⟩ := sig_wide ho (h.onCol hf) hf (rk_pos (mem_palette col f)) (rk_le (palette col) (col f)) Ξ
        have e1 : signalFor col x 0 Ξ f = (0 + c, Ξ - d) := e1
        rw [hs, e1]
        unfold onWay
        simp only
        have : 0 ≤ s ^ 2 * ((n : ℝ) ^ 2 * c ^ 2 - 1 / 9) := mul_nonneg (sq_nonneg s) (by linarith)
        rw [← e2] at this
        nlinarith
      · refine ⟨?_, fun h => absurd hx h⟩
        rcases hc with ⟨f, -, -, rfl⟩ | ⟨none, rfl | ⟨h1, h2⟩⟩
        · rfl
        · exact hx
        · exfalso
          rcases final_place h ho hl hx ha hI with ⟨h3, -⟩ | h3 | ⟨-, -, f, hf, -, hg⟩
          · exact h2 _ (rk_pos ha) (rk_le _ _) h3
          · exact h1 h3
          · exact none f hf hg
  have e1 : z.1 = (1 - β) * (x l).1 := by rw [hz]; unfold partWay; simp only; rw [hc.1]; ring
  by_cases hx : (x l).1 = 0
  · rw [e1, hx, mul_zero, abs_zero]; exact le_max_left _ _
  rcases hd with rfl | hd
  · rw [e1, sub_self, zero_mul, abs_zero]; exact le_max_left _ _
  refine le_max_of_le_right ?_
  have h3 : Service.sqDist (x l) z = β ^ 2 * ((x l).1 ^ 2 + ((x l).2 - zt.2) ^ 2) := by
    rw [hz]; unfold Service.sqDist partWay; simp only; rw [hc.1]; ring
  rw [h3] at hd
  have h4 : ρ ^ 2 ≤ (β * n * |(x l).1|) ^ 2 := by
    have h5 := mul_le_mul_of_nonneg_left (hc.2 hx) (sq_nonneg β)
    rw [mul_pow, mul_pow, sq_abs]; linarith
  have h5 := Service.le_of_sq (mul_nonneg (mul_nonneg b0 hn0.le) (abs_nonneg _)) h4
  have h6 : ρ / n ≤ β * |(x l).1| := by rw [div_le_iff₀ hn0]; linarith
  rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
  linarith

end units

/-! ## The run with one leader -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l : Fin w.1.n} {s T : ℕ}

/-- **The setting for odd `n ≥ 7`**: an admitted run of a team in a frame, with its only leader `l`. -/
structure Solo (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) : Prop where
  pos : 0 < δ
  team : SevenSeen.Team r α c e
  n7 : 7 ≤ w.1.n
  odd : Odd w.1.n
  lead : ∀ t, Leads (plc r α c t) 0 l

namespace Solo

variable (D : Solo r α c e l)

include D

theorem step_pos : 0 < δ / α := div_pos D.pos (D.team.stay 0).1

/-- **A *Look***, with the least length of a move. -/
theorem look {t : ℕ} {i : Fin w.1.n} (h : r.Looks t i) : tgt r α c t i = plc r α c t i ∧
    plc r α c (t + 1) = plc r α c t ∧ Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) := by
  have hFr := (D.team.stay t).framed
  have hn := D.team.n5
  have hx := hFr.inj hn
  have he := (D.team.stay t).2
  have hα := (D.team.stay t).1
  obtain ⟨z, σ, d, β, O, hi, hp, hg, hv, -, hσ, b0, b1, hz, hd, hD⟩ :=
    (run_event D.team.adm (fun a b e => hx (congrArg (fun q : P => q 0) e))).2 i h
  obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units hn D.team.two hFr (fun i => (he i).1) hv hσ hD
  refine ⟨by unfold plc tgt shape; rw [hi], by unfold plc; rw [hp], Q, σ, β, s, hσ, hQ, hs, b0, b1, ?_, hd.imp_right fun hd => ?_⟩
  · have e1 : tgt r α c (t + 1) i = partWay (plc r α c t i) (spot w.1.n α c 0 d) β := by
      unfold plc tgt shape
      rw [hg, Function.update_self]
      exact shape_mix hn (e i).isLt (he i).1 hcD b0 b1 hz
    rw [e1, ← eD]
    congr 1
    unfold plc shape spot
    refine Prod.ext rfl ?_
    simp only; ring
  · have cz : FCol w.1.n (e i) (fold w.1.n ((z 0 - c) / α)) := by
      rw [hz 0]; exact plane_between hn hα (he i).1 hcD (on_way b0 b1)
    have h5 := Service.sqDist_spot (h := 0) hn (e i).isLt D.pos.le (he i).1 cz hd
    have h6 : spot w.1.n α c 0 z = tgt r α c (t + 1) i := by
      unfold tgt shape; rw [hg, Function.update_self]
    rw [h6] at h5
    exact h5

end Solo

/-! ### The leader arrives -/

/-- **The hypotheses of `SevenSeen.InsideEnds` on a stretch without a view of a service**, for one leader. -/
structure Raw (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (s T : ℕ) :
    Prop where
  solo : Solo r α c e l
  near : ∀ t, s ≤ t → t ≤ T → |(plc r α c t l).1| < 1 / 3 ∧ |(tgt r α c t l).1| < 1 / 3
  view : ∀ t, s ≤ t → t < T → r.Looks t l → (∃ H, HomeX (plc r α c t) H) ∨
    ∃ a ∈ palette w.1.col, ∃ Ξ, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Ξ

theorem team_at (D : Solo r α c e l) {t : ℕ} (h : |(plc r α c t l).1| < 1 / 3) : Team (plc r α c t) w.1.col e := by
  refine ⟨D.team.n5, fun j => ?_, D.team.two, w.2.2.2⟩
  rcases D.team.cells t j with ⟨hb, hw⟩ | h'
  · refine .inl ⟨hb, ?_⟩
    have hj : Leads (plc r α c t) _ j := ⟨hb, hw⟩
    have h0 := (base_odd D.odd).1 hb
    rw [h0] at hj ⊢
    obtain rfl := SevenSpan.lead_one D.team.n5 (D.team.cells t) hj (D.lead t)
    unfold Near; rwa [sub_zero]
  · exact .inr h'

theorem not_wait (D : Solo r α c e l) {t : ℕ} (h : |(plc r α c t l).1| < 1 / 3) : ¬ ∃ H, WaitX (plc r α c t) H := by
  rintro ⟨H, hW, -⟩
  have := (hW 0 l (D.lead t)).1
  unfold offs at this
  rw [ite_eq_left rfl] at this
  linarith

theorem not_out {u : ℝ} (h : |u| < 1 / 3) : ¬ Outside 0 u := by
  unfold Outside; rw [ite_eq_left rfl]; exact not_le.2 h

namespace Raw

variable (R : Raw r α c e l s T)

include R

theorem nearer {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hl : r.Looks t l) :
    |(tgt r α c (t + 1) l).1| ≤ max 0 (|(plc r α c t l).1| - δ / α / w.1.n) := by
  have D := R.solo
  have hx := (R.near t h1 h2.le).1
  exact lead_nearer (team_at D hx) D.odd D.n7 (D.lead t) (D.look hl).2.2 (not_wait D hx) (not_out hx) (R.view t h1 h2 hl)

/-- **The leader arrives on the middle column** in `N` epochs, `n / 3 ≤ N δ / α`, and stays there. -/
theorem arrives {N v : ℕ} (hN : 1 / 3 ≤ N * (δ / α / w.1.n)) (hE : r.EpochsBetween N s v) :
    ∀ t, v ≤ t → t ≤ T → (plc r α c t l).1 = 0 ∧ (tgt r α c t l).1 = 0 := by
  intro t h1 h2
  have D := R.solo
  have hq : 0 ≤ δ / α / w.1.n := div_nonneg D.step_pos.le (Nat.cast_nonneg _)
  have hst := (epochs_le hE).trans h1
  have full := SevenOver.epochs_falls (r := r) (i := l) (d := δ / α / w.1.n) hq (X := fun t => |(plc r α c t l).1|)
    (Y := fun t => |(tgt r α c t l).1|) N (epochs_later hE h1)
    (fun u k1 k2 => by
      rcases D.team.one u l with ⟨β, b0, b1, x1, x2⟩ | hl
      · refine ⟨by simp only [x2]; exact le_rfl, ?_⟩
        have e1 : (plc r α c (u + 1) l).1 = (1 - β) * (plc r α c u l).1 + β * (tgt r α c u l).1 := by
          rw [x1]; unfold partWay; simp only; ring
        show |(plc r α c (u + 1) l).1| ≤ _
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg (sub_nonneg.2 b1)]
        have m1 := le_max_left |(plc r α c u l).1| |(tgt r α c u l).1|
        have m2 := le_max_right |(plc r α c u l).1| |(tgt r α c u l).1|
        nlinarith [mul_le_mul_of_nonneg_left m1 (sub_nonneg.2 b1), mul_le_mul_of_nonneg_left m2 b0]
      · obtain ⟨x1, x2, -⟩ := D.look hl
        refine ⟨(R.nearer k1 (by omega) hl).trans (max_le (abs_nonneg _) ?_), by simp only [x2]; exact le_max_left _ _⟩
        simp only [x1]; linarith)
    (fun u k1 k2 => ⟨fun hl => R.nearer k1 (by omega) hl, fun hc => by
      show |(plc r α c (u + 1) l).1| = |(tgt r α c u l).1|
      rw [show plc r α c (u + 1) l = tgt r α c u l from SevenOver.completes_aims hc]⟩)
  obtain ⟨n1, n2⟩ := R.near s le_rfl (hst.trans h2)
  have h0 : max |(plc r α c t l).1| |(tgt r α c t l).1| ≤ 0 := by
    refine full.trans (max_le le_rfl ?_)
    have := max_lt n1 n2
    linarith
  exact ⟨abs_nonpos_iff.1 ((le_max_left _ _).trans h0), abs_nonpos_iff.1 ((le_max_right _ _).trans h0)⟩

end Raw

/-! ### From the arrival to one `Ξ` -/

/-- **The leader stays on the middle column** from time `s` to `T`, and each of its *Looks* sees a final phase. -/
structure Mid (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (s T : ℕ) :
    Prop where
  solo : Solo r α c e l
  home : ∀ t, s ≤ t → t ≤ T → (plc r α c t l).1 = 0 ∧ (tgt r α c t l).1 = 0
  view : ∀ t, s ≤ t → t < T → r.Looks t l → ∃ a ∈ palette w.1.col, ∃ Ξ,
    InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Ξ

/-- The level of the place of robot `j`: the `Ξ` for which it is on its row. -/
abbrev L (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (j : Fin w.1.n) : ℝ := lev w.1.col (plc r α c t) j

/-- The level of the target of robot `j`. -/
abbrev G (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (j : Fin w.1.n) : ℝ := lev w.1.col (tgt r α c t) j

/-- The places at time `t` are no final phase, whatever colour the leader has. -/
def Blocked (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  ∀ a ∈ palette w.1.col, ∀ Ξ, ¬ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Ξ

/-- **Follower `i` looks at time `t`, reads `Ξ` and takes its true colour.** -/
def True' (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t : ℕ) (i : Fin w.1.n) (Ξ : ℝ) : Prop :=
  Reads w.1.col (plc r α c t) l i Ξ ∧ (Ξ - 1 / 4 ≤ L r α c t i ∧ L r α c t i ≤ Ξ) ∧
    ((G r α c (t + 1) i = L r α c t i ∧ Wants w.1.col (plc r α c t) l i Ξ (w.1.col i) ∧
        ¬ Still w.1.col (plc r α c t) l i Ξ (w.1.col i)) ∨
      ∃ d β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ G r α c (t + 1) i = L r α c t i + β * (Ξ + d - L r α c t i) ∧
        (β = 1 ∨ (δ / α) ^ 2 ≤ (G r α c (t + 1) i - L r α c t i) ^ 2) ∧
        ((d = -(1 / 4) ∧ Wants w.1.col (plc r α c t) l i Ξ (w.1.col i) ∧ Still w.1.col (plc r α c t) l i Ξ (w.1.col i)) ∨
          (d = 0 ∧ ¬ Wants w.1.col (plc r α c t) l i Ξ (w.1.col i))))

theorem mix_mem {p q β A B : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hp : A ≤ p ∧ p ≤ B) (hq : A ≤ q ∧ q ≤ B) :
    A ≤ p + β * (q - p) ∧ p + β * (q - p) ≤ B := by
  constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 hq.1), mul_nonneg b0 (sub_nonneg.2 hq.2),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hp.1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hp.2)]

/-- An epoch contains a *Look* of every robot. -/
theorem look_in {a b : ℕ} (h : r.Epoch a b) (i : Fin w.1.n) : ∃ t, a ≤ t ∧ t < b ∧ r.Looks t i := by
  obtain ⟨t, d, h1, h2, h3, hl, -⟩ := h.2 i
  exact ⟨t, h1, by omega, hl⟩

/-- One event for the height of a robot. -/
theorem go (D : Solo r α c e l) (t : ℕ) (j : Fin w.1.n) : (∃ β, 0 ≤ β ∧ β ≤ 1 ∧
      L r α c (t + 1) j = L r α c t j + β * (G r α c t j - L r α c t j) ∧ G r α c (t + 1) j = G r α c t j) ∨
    (r.Looks t j ∧ G r α c t j = L r α c t j ∧ L r α c (t + 1) j = L r α c t j) := by
  rcases D.team.one t j with ⟨β, b0, b1, x1, x2⟩ | hl
  · refine .inl ⟨β, b0, b1, ?_, by unfold G lev; rw [x2]⟩
    unfold L G lev; rw [x1]; unfold partWay; simp only; ring
  · obtain ⟨x1, x2, -⟩ := D.look hl
    exact .inr ⟨hl, by unfold G L lev; rw [x1], by unfold L; rw [x2]⟩

/-- A robot whose target is never below its place does not go down. -/
theorem climb (D : Solo r α c e l) {j : Fin w.1.n} {t t' : ℕ} (h : ∀ u, t ≤ u → u ≤ t' → L r α c u j ≤ G r α c u j)
    (h1 : t ≤ t') : L r α c t j ≤ L r α c t' j := by
  induction t', h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ u hu ih =>
    refine (ih fun v k1 k2 => h v k1 (by omega)).trans ?_
    rcases go D u j with ⟨β, b0, b1, x1, x2⟩ | ⟨-, -, x2⟩
    · rw [x1]; exact le_add_of_nonneg_right (mul_nonneg b0 (sub_nonneg.2 (h u hu (by omega))))
    · rw [x2]

/-- A robot whose target is never above its place does not go up. -/
theorem sink (D : Solo r α c e l) {j : Fin w.1.n} {t t' : ℕ} (h : ∀ u, t ≤ u → u ≤ t' → G r α c u j ≤ L r α c u j)
    (h1 : t ≤ t') : L r α c t' j ≤ L r α c t j := by
  induction t', h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ u hu ih =>
    refine le_trans ?_ (ih fun v k1 k2 => h v k1 (by omega))
    rcases go D u j with ⟨β, b0, b1, x1, x2⟩ | ⟨-, -, x2⟩
    · rw [x1]; nlinarith [mul_nonneg b0 (sub_nonneg.2 (h u hu (by omega)))]
    · rw [x2]

namespace Mid

variable (M : Mid r α c e l s T)

include M

theorem mono {s' T' : ℕ} (h : s ≤ s') (h' : T' ≤ T) : Mid r α c e l s' T' :=
  ⟨M.solo, fun t a b => M.home t (h.trans a) (b.trans h'), fun t a b => M.view t (h.trans a) (by omega)⟩

theorem team {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e :=
  team_at M.solo (by rw [(M.home t h1 h2).1, abs_zero]; norm_num)

theorem same {t t' : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) (h1' : s ≤ t') (h2' : t' ≤ T) {j : Fin w.1.n} (hj : j ≠ l) :
    (plc r α c t' j).1 = (plc r α c t j).1 :=
  (M.team h1 h2).same_abs (M.team h1' h2') ((foll_ne (M.team h1 h2) M.solo.odd (M.solo.lead t)).2 hj)

/-- Who is a caller does not depend on the time. -/
theorem front {t t' : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) (h1' : s ≤ t') (h2' : t' ≤ T) {j : Fin w.1.n} (hj : j ≠ l)
    (h : Front w.1.col (plc r α c t) l j) : Front w.1.col (plc r α c t') l j :=
  ⟨h.1, fun k hk hc => by rw [M.same h1 h2 h1' h2' hj, M.same h1 h2 h1' h2' hk]; exact h.2 k hk hc⟩

/-- One *Look* of a follower. -/
theorem read {t : ℕ} (h1 : s ≤ t) (h2 : t < T) {i : Fin w.1.n} (hi : i ≠ l) (hl : r.Looks t i) :
    (G r α c (t + 1) i = L r α c t i ∧ Blocked r α c l t) ∨
    ∃ Ξ M', Reads w.1.col (plc r α c t) l i Ξ ∧ (Ξ - 1 / 4 ≤ M' ∧ M' ≤ Ξ) ∧
      (G r α c (t + 1) i = L r α c t i ∨ ∃ d β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (d = -(1 / 4) ∨ d = 0) ∧
        G r α c (t + 1) i = L r α c t i + β * (Ξ + d - M')) ∧
      ((Ξ - 1 < L r α c t i ∧ L r α c t i < Ξ + 3 / 4) → True' r α c l t i Ξ) := by
  have D := M.solo
  have hte := M.team h1 h2.le
  rcases foll_look hte D.odd D.n7 (D.lead t) (M.home t h1 h2.le).1 hi (D.look hl).2.2 with ⟨hz, hb⟩ | ⟨Ξ, a, ha, hR, hM, hz⟩
  · exact .inl ⟨by unfold G L lev; rw [hz], hb⟩
  refine .inr ⟨Ξ, _, hR, hM, ?_, fun hb => ?_⟩
  · rcases hz with ⟨hz, -⟩ | ⟨d, β, b0, b1, hz, -, hd⟩
    · exact .inl (by unfold G L lev; rw [hz])
    · exact .inr ⟨d, β, b0, b1, hd.imp And.left And.left, by unfold G L lev; rw [hz]; ring⟩
  · have hae : a = w.1.col i := by
      by_contra hne
      have hr : rk (palette w.1.col) a ≠ rk (palette w.1.col) (w.1.col i) :=
        fun h => hne (rk_eq_of_mem ha (mem_palette _ i) h)
      have hL : L r α c t i = (plc r α c t i).2 + rk (palette w.1.col) (w.1.col i) + 1 / 2 := rfl
      rw [hL] at hb
      rcases lt_or_gt_of_ne hr with hlt | hlt
      · have : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast hlt
        linarith [hb.2, hM.1]
      · have : (rk (palette w.1.col) (w.1.col i) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast hlt
        linarith [hb.1, hM.2]
    subst hae
    refine ⟨hR, hM, ?_⟩
    rcases hz with ⟨hz, hw⟩ | ⟨d, β, b0, b1, hz, hq, hd⟩
    · exact .inl ⟨by unfold G L lev; rw [hz], hw⟩
    · refine .inr ⟨d, β, b0, b1, by unfold G L lev; rw [hz]; ring, hq.imp_right fun hq => ?_, hd⟩
      have : G r α c (t + 1) i - L r α c t i = (tgt r α c (t + 1) i).2 - (plc r α c t i).2 := by unfold G L lev; ring
      rw [this]; exact hq

/-- A *Look* with the true colour, by a follower that is no caller, does not go down. -/
theorem true_up {t : ℕ} {i : Fin w.1.n} {Ξ : ℝ} (hf : ¬ Front w.1.col (plc r α c t) l i)
    (h : True' r α c l t i Ξ) : L r α c t i ≤ G r α c (t + 1) i ∧ G r α c (t + 1) i ≤ Ξ := by
  have := M.solo
  obtain ⟨-, hb, ⟨h, -⟩ | ⟨d, β, b0, b1, h, -, ⟨-, hw, -⟩ | ⟨rfl, -⟩⟩⟩ := h
  · rw [h]; exact ⟨le_rfl, hb.2⟩
  · refine absurd ⟨hw.1.symm, fun k hk hc => ?_⟩ hf
    by_cases hki : k = i
    · rw [hki]
    · exact hw.2.2 k hk hki (hc.trans hw.1)
  · rw [h, add_zero]; exact ⟨le_add_of_nonneg_right (mul_nonneg b0 (sub_nonneg.2 hb.2)), (mix_mem b0 b1 ⟨hb.1, hb.2⟩ ⟨by linarith, le_rfl⟩).2⟩

/-- The leader's view gives a reading for all followers. -/
theorem lead_reads {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hl : r.Looks t l) : ∃ Ξ, Reads w.1.col (plc r α c t) l l Ξ := by
  obtain ⟨a, -, Ξ, hI⟩ := M.view t h1 h2 hl
  exact ⟨Ξ, (final_reads (M.team h1 h2.le) M.solo.odd (M.solo.lead t) hI).1⟩

theorem spare_at {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) {i : Fin w.1.n} {Ξ : ℝ} (H : Reads w.1.col (plc r α c t) l i Ξ) :
    ∃ j, j ≠ l ∧ j ≠ i ∧ ¬ Front w.1.col (plc r α c s) l j ∧ L r α c t j = Ξ := by
  obtain ⟨j, a, b, c, d⟩ := H.spare (M.team h1 h2) M.solo.odd (M.solo.lead t) M.solo.n7
  exact ⟨j, a, b, fun hf => c (M.front le_rfl (h1.trans h2) h1 h2 a hf), d⟩

end Mid

/-- **The final phase of one `Ξ`** from time `s` to `T`, one leader: all levels of places and targets are in `[Ξ - 1/4, Ξ]`, every
reading is `Ξ`, and only callers go down. -/
structure Stage (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (Ξ : ℝ)
    (s T : ℕ) : Prop where
  mid : Mid r α c e l s T
  win : ∀ t, s ≤ t → t ≤ T → ∀ j, j ≠ l → (Ξ - 1 / 4 ≤ L r α c t j ∧ L r α c t j ≤ Ξ) ∧ (Ξ - 1 / 4 ≤ G r α c t j ∧ G r α c t j ≤ Ξ)
  uni : ∀ t, s ≤ t → t ≤ T → ∀ i Ξ', Reads w.1.col (plc r α c t) l i Ξ' → Ξ' = Ξ
  up : ∀ t, s ≤ t → t ≤ T → ∀ j, j ≠ l → ¬ Front w.1.col (plc r α c s) l j → L r α c t j ≤ G r α c t j

/-- **One `Ξ`, odd `n ≥ 7`**: seven epochs after the arrival all places, targets and readings belong to one `Ξ`. -/
theorem Mid.stage (M : Mid r α c e l s T) {v : ℕ} (hE : r.EpochsBetween 7 s v) (hv : v ≤ T) : ∃ Ξ, Stage r α c e l Ξ v T := by
  have D := M.solo
  obtain ⟨s₁, E₁, s₂, E₂, s₃, E₃, s₄, E₄, s₅, E₅, s₆, E₆, s₇, E₇, h7⟩ := hE
  have h7 : s₇ ≤ v := h7
  have o1 := E₁.1; have o2 := E₂.1; have o3 := E₃.1; have o4 := E₄.1; have o5 := E₅.1; have o6 := E₆.1; have o7 := E₇.1
  -- targets are near
  have near : ∀ j, j ≠ l → ∀ t, s₁ ≤ t → t ≤ T → |G r α c t j - L r α c t j| ≤ 1 / 4 := fun j hj =>
    SevenSeenOver.settle E₁ j (by omega) fun t h1 h2 hP => by
      rcases go D t j with ⟨β, b0, b1, x1, x2⟩ | ⟨hl, x1, x2⟩
      · by_cases hl : r.Looks t j
        · obtain ⟨y1, y2, -⟩ := D.look hl
          rcases M.read h1 h2 hj hl with ⟨hz, -⟩ | ⟨Ξ, M', -, hM, hz | ⟨d, β, b0, b1, hd, hz⟩, -⟩
          · rw [hz]; unfold L; rw [y2, sub_self, abs_zero]; norm_num
          · rw [hz]; unfold L; rw [y2, sub_self, abs_zero]; norm_num
          · have e1 : L r α c (t + 1) j = L r α c t j := by unfold L; rw [y2]
            rw [hz, e1, add_sub_cancel_left, abs_mul, abs_of_nonneg b0]
            have : |Ξ + d - M'| ≤ 1 / 4 := by
              rw [abs_le]; rcases hd with rfl | rfl <;> constructor <;> linarith [hM.1, hM.2]
            nlinarith [abs_nonneg (Ξ + d - M')]
        · have hP := hP.resolve_right hl
          rw [x1, x2, show G r α c t j - (L r α c t j + β * (G r α c t j - L r α c t j)) =
            (1 - β) * (G r α c t j - L r α c t j) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
          nlinarith [abs_nonneg (G r α c t j - L r α c t j)]
      · rcases M.read h1 h2 hj hl with ⟨hz, -⟩ | ⟨Ξ, M', -, hM, hz | ⟨d, β, b0, b1, hd, hz⟩, -⟩
        · rw [hz, x2, sub_self, abs_zero]; norm_num
        · rw [hz, x2, sub_self, abs_zero]; norm_num
        · rw [hz, x2, add_sub_cancel_left, abs_mul, abs_of_nonneg b0]
          have : |Ξ + d - M'| ≤ 1 / 4 := by
            rw [abs_le]; rcases hd with rfl | rfl <;> constructor <;> linarith [hM.1, hM.2]
          nlinarith [abs_nonneg (Ξ + d - M')]
  -- the first view of the leader after that
  obtain ⟨T₀, p1, p2, hl₀⟩ := look_in E₂ l
  obtain ⟨Ξ₀, hR₀⟩ := M.lead_reads (by omega) (by omega) hl₀
  have band : ∀ t, T₀ ≤ t → t ≤ T → ∀ j, j ≠ l →
      ((Ξ₀ - 1 / 2 ≤ L r α c t j ∧ L r α c t j ≤ Ξ₀ + 1 / 4) ∧ (Ξ₀ - 1 / 2 ≤ G r α c t j ∧ G r α c t j ≤ Ξ₀ + 1 / 4)) ∧
      (¬ Front w.1.col (plc r α c s) l j → L r α c T₀ j = Ξ₀ → Ξ₀ - 1 / 4 ≤ L r α c t j ∧ Ξ₀ - 1 / 4 ≤ G r α c t j) := by
    refine SevenSeen.Team.keeps (s := T₀) (fun t h1 h2 hP j hj => ?_) le_rfl fun j hj => ?_
    · obtain ⟨⟨a1, a2⟩, a3⟩ := hP j hj
      by_cases hl : r.Looks t j
      swap
      · rcases go D t j with ⟨β, b0, b1, x1, x2⟩ | ⟨hl', -⟩
        · rw [x1, x2]
          exact ⟨⟨mix_mem b0 b1 a1 a2, a2⟩, fun h h' => ⟨(mix_mem b0 b1 ⟨(a3 h h').1, a1.2⟩ ⟨(a3 h h').2, a2.2⟩).1, (a3 h h').2⟩⟩
        · exact absurd hl' hl
      have x2 : L r α c (t + 1) j = L r α c t j := by unfold L; rw [(D.look hl).2.1]
      rw [x2]
      rcases M.read (by omega) h2 hj hl with ⟨hz, -⟩ | ⟨Ξ, M', hR, -, -, hTr⟩
      · rw [hz]; exact ⟨⟨a1, a1⟩, fun h h' => ⟨(a3 h h').1, (a3 h h').1⟩⟩
      obtain ⟨j₁, q1, q2, q3, q4⟩ := M.spare_at (by omega) (by omega) (hR₀.skip j)
      obtain ⟨j₂, q5, q6, q7, q8⟩ := M.spare_at (by omega) h2.le hR
      have g1 := ((hP j₁ q1).2 q3 q4).1
      have g2 := (hR.1 j₁ q1 q2).2
      have g3 := (hP j₂ q5).1.1.2
      have hTr := hTr ⟨by linarith [a1.1], by linarith [a1.2]⟩
      have g4 : lev w.1.col (plc r α c t) j₁ = L r α c t j₁ := rfl
      refine ⟨⟨a1, ?_⟩, fun h h' => ⟨(a3 h h').1, ((a3 h h').1).trans (M.true_up (fun hf => h
        (M.front (by omega) h2.le le_rfl (by omega) hj hf)) hTr).1⟩⟩
      obtain ⟨-, hb, ⟨h, -⟩ | ⟨d, β, b0, b1, h, -, hd⟩⟩ := hTr
      · rw [h]; exact a1
      · rw [h]
        have : d = -(1 / 4) ∨ d = 0 := hd.imp And.left And.left
        refine mix_mem b0 b1 a1 ?_
        rcases this with rfl | rfl <;> constructor <;> linarith
    · have hb : Ξ₀ - 1 / 4 ≤ L r α c T₀ j ∧ L r α c T₀ j ≤ Ξ₀ := hR₀.1 j hj hj
      have hn := abs_le.1 (near j hj T₀ (by omega) (by omega))
      exact ⟨⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, by linarith [hb.1, hn.1], by linarith [hb.2, hn.2]⟩,
        fun _ h => ⟨hb.1, by rw [h] at hn; linarith [hn.1]⟩⟩
  -- so nobody takes a wrong colour
  have colour : ∀ t, T₀ ≤ t → t < T → ∀ j, j ≠ l → r.Looks t j →
      G r α c (t + 1) j = L r α c t j ∨ ∃ Ξ, True' r α c l t j Ξ := by
    intro t h1 h2 j hj hl
    rcases M.read (by omega) h2 hj hl with ⟨hz, -⟩ | ⟨Ξ, M', hR, -, -, hTr⟩
    · exact .inl hz
    obtain ⟨j₁, q1, q2, q3, q4⟩ := M.spare_at (by omega) (by omega) (hR₀.skip j)
    obtain ⟨j₂, q5, q6, q7, q8⟩ := M.spare_at (by omega) h2.le hR
    have g1 := ((band t h1 h2.le j₁ q1).2 q3 q4).1
    have g2 : L r α c t j₁ ≤ Ξ := (hR.1 j₁ q1 q2).2
    have g3 := (band t h1 h2.le j₂ q5).1.1.2
    have a1 := (band t h1 h2.le j hj).1.1
    exact .inr ⟨Ξ, hTr ⟨by linarith [a1.1], by linarith [a1.2]⟩⟩
  -- who is no caller does not go down
  have rise : ∀ j, j ≠ l → ¬ Front w.1.col (plc r α c s) l j → ∀ t, s₃ ≤ t → t ≤ T → L r α c t j ≤ G r α c t j :=
    fun j hj hf => SevenSeenOver.settle E₃ j (by omega) fun t h1 h2 hP => by
      by_cases hl : r.Looks t j
      · have x2 : L r α c (t + 1) j = L r α c t j := by unfold L; rw [(D.look hl).2.1]
        rw [x2]
        rcases colour t (by omega) h2 j hj hl with h | ⟨Ξ, h⟩
        · exact h.ge
        · exact (M.true_up (fun h' => hf (M.front (by omega) h2.le le_rfl (by omega) hj h')) h).1
      · rcases go D t j with ⟨β, b0, b1, x1, x2⟩ | ⟨hl', -⟩
        · have hP := hP.resolve_right hl
          rw [x1, x2]; nlinarith
        · exact absurd hl' hl
  have mono : ∀ j, j ≠ l → ¬ Front w.1.col (plc r α c s) l j → ∀ t t', s₃ ≤ t → t ≤ t' → t' ≤ T →
      L r α c t j ≤ L r α c t' j := fun j hj hf t t' h1 h2 h3 =>
    climb D (fun u k1 k2 => rise j hj hf u (h1.trans k1) (k2.trans h3)) h2
  -- targets are not above the places
  have capped : ∀ j, j ≠ l → ¬ Front w.1.col (plc r α c s) l j → ∀ t, s₄ ≤ t → t ≤ T →
      ∃ k, k ≠ l ∧ ¬ Front w.1.col (plc r α c s) l k ∧ G r α c t j ≤ L r α c t k :=
    fun j hj hf => SevenSeenOver.settle E₄ j (by omega) fun t h1 h2 hP => by
      by_cases hl : r.Looks t j
      · have x2 : ∀ k, L r α c (t + 1) k = L r α c t k := fun k => by unfold L; rw [(D.look hl).2.1]
        rcases colour t (by omega) h2 j hj hl with h | ⟨Ξ, h⟩
        · exact ⟨j, hj, hf, by rw [h, x2]⟩
        · obtain ⟨k, q5, q6, q7, q8⟩ := M.spare_at (by omega) h2.le h.1
          exact ⟨k, q5, q7, by
            rw [x2, q8]
            exact (M.true_up (fun h' => hf (M.front (by omega) h2.le le_rfl (by omega) hj h')) h).2⟩
      · rcases go D t j with ⟨β, b0, b1, x1, x2⟩ | ⟨hl', -⟩
        · obtain ⟨k, hk, hkf, h⟩ := hP.resolve_right hl
          exact ⟨k, hk, hkf, by rw [x2]; exact h.trans (mono k hk hkf t (t + 1) h1 (by omega) (by omega))⟩
        · exact absurd hl' hl
  -- the second view of the leader
  obtain ⟨T₁, p3, p4, hl₁⟩ := look_in E₅ l
  obtain ⟨Ξ, hR₁⟩ := M.lead_reads (by omega) (by omega) hl₁
  have top : ∀ t, T₁ ≤ t → t ≤ T → ∀ j, j ≠ l → ¬ Front w.1.col (plc r α c s) l j → G r α c t j ≤ Ξ := by
    refine SevenSeen.Team.keeps (s := T₁) (fun t h1 h2 hP j hj hf => ?_) le_rfl fun j hj hf => ?_
    · by_cases hl : r.Looks t j
      · have h0 : L r α c t j ≤ Ξ := (rise j hj hf t (by omega) h2.le).trans (hP j hj hf)
        rcases colour t (by omega) h2 j hj hl with h | ⟨Ξ', h⟩
        · rw [h]; exact h0
        · obtain ⟨k, q5, q6, q7, q8⟩ := M.spare_at (by omega) h2.le h.1
          refine ((M.true_up (fun h' => hf (M.front (by omega) h2.le le_rfl (by omega) hj h')) h).2).trans ?_
          rw [← q8]
          exact (rise k q5 q7 t (by omega) h2.le).trans (hP k q5 q7)
      · rcases go D t j with ⟨β, b0, b1, x1, x2⟩ | ⟨hl', -⟩
        · rw [x2]; exact hP j hj hf
        · exact absurd hl' hl
    · obtain ⟨k, hk, -, h⟩ := capped j hj hf T₁ (by omega) (by omega)
      exact h.trans (hR₁.1 k hk hk).2
  have uni : ∀ t, T₁ ≤ t → t ≤ T → ∀ i Ξ', Reads w.1.col (plc r α c t) l i Ξ' → Ξ' = Ξ := by
    intro t h1 h2 i Ξ' hR
    obtain ⟨j₁, q1, q2, q3, q4⟩ := M.spare_at (by omega) (by omega) (hR₁.skip i)
    obtain ⟨j₂, q5, q6, q7, q8⟩ := M.spare_at (by omega) h2 hR
    have g1 := mono j₁ q1 q3 T₁ t (by omega) h1 h2
    have g2 : L r α c t j₁ ≤ Ξ' := (hR.1 j₁ q1 q2).2
    have g3 := (rise j₂ q5 q7 t (by omega) h2).trans (top t h1 h2 j₂ q5 q7)
    exact le_antisymm (by linarith) (by linarith)
  -- the callers
  have half : ∀ j, j ≠ l → ∀ t, s₆ ≤ t → t ≤ T → G r α c t j = L r α c t j ∨
      ((Ξ - 1 / 4 ≤ L r α c t j ∧ L r α c t j ≤ Ξ) ∧ (Ξ - 1 / 4 ≤ G r α c t j ∧ G r α c t j ≤ Ξ)) :=
    fun j hj => SevenSeenOver.settle E₆ j (by omega) fun t h1 h2 hP => by
      by_cases hl : r.Looks t j
      · have x2 : L r α c (t + 1) j = L r α c t j := by unfold L; rw [(D.look hl).2.1]
        rw [x2]
        rcases colour t (by omega) h2 j hj hl with h | ⟨Ξ', h⟩
        · exact .inl h
        · obtain rfl := uni t (by omega) h2.le j Ξ' h.1
          obtain ⟨-, hb, ⟨h, -⟩ | ⟨d, β, b0, b1, h, -, hd⟩⟩ := h
          · exact .inl h
          · refine .inr ⟨hb, ?_⟩
            rw [h]
            have : d = -(1 / 4) ∨ d = 0 := hd.imp And.left And.left
            refine mix_mem b0 b1 hb ?_
            rcases this with rfl | rfl <;> constructor <;> linarith
      · rcases go D t j with ⟨β, b0, b1, x1, x2⟩ | ⟨hl', -⟩
        · rw [x1, x2]
          rcases hP.resolve_right hl with h | ⟨h, h'⟩
          · exact .inl (by rw [h]; ring)
          · exact .inr ⟨mix_mem b0 b1 h h', h'⟩
        · exact absurd hl' hl
  obtain ⟨T₂, p5, p6, hl₂⟩ := look_in E₇ l
  obtain ⟨Ξ₂, hR₂⟩ := M.lead_reads (by omega) (by omega) hl₂
  obtain rfl := uni T₂ (by omega) (by omega) l Ξ₂ hR₂
  have win : ∀ t, T₂ ≤ t → t ≤ T → ∀ j, j ≠ l →
      (Ξ₂ - 1 / 4 ≤ L r α c t j ∧ L r α c t j ≤ Ξ₂) ∧ (Ξ₂ - 1 / 4 ≤ G r α c t j ∧ G r α c t j ≤ Ξ₂) := by
    refine SevenSeen.Team.keeps (s := T₂) (fun t h1 h2 hP j hj => ?_) le_rfl fun j hj => ?_
    · obtain ⟨a1, a2⟩ := hP j hj
      rcases half j hj (t + 1) (by omega) (by omega) with h | h
      · have : Ξ₂ - 1 / 4 ≤ L r α c (t + 1) j ∧ L r α c (t + 1) j ≤ Ξ₂ := by
          rcases go D t j with ⟨β, b0, b1, x1, x2⟩ | ⟨-, -, x2⟩
          · rw [x1]; exact mix_mem b0 b1 a1 a2
          · rw [x2]; exact a1
        rw [h]; exact ⟨this, this⟩
      · exact h
    · have hb : Ξ₂ - 1 / 4 ≤ L r α c T₂ j ∧ L r α c T₂ j ≤ Ξ₂ := hR₂.1 j hj hj
      rcases half j hj T₂ (by omega) (by omega) with h | h
      · rw [h]; exact ⟨hb, hb⟩
      · exact h
  exact ⟨Ξ₂, M.mono (by omega) le_rfl, fun t h1 h2 => win t (by omega) h2, fun t h1 h2 => uni t (by omega) h2,
    fun t h1 h2 j hj hf => rise j hj (fun h => hf (M.front le_rfl (by omega) (by omega) hv hj h)) t (by omega) h2⟩

/-! ### The followers that are no callers come to their rows -/

namespace Stage

variable {Ξ : ℝ} (S : Stage r α c e l Ξ s T)

include S

/-- One *Look* of a follower: it finds no final phase and stays, or it reads `Ξ` and takes its true colour. -/
theorem read {t : ℕ} (h1 : s ≤ t) (h2 : t < T) {i : Fin w.1.n} (hi : i ≠ l) (hl : r.Looks t i) :
    (G r α c (t + 1) i = L r α c t i ∧ Blocked r α c l t) ∨ True' r α c l t i Ξ := by
  rcases S.mid.read h1 h2 hi hl with h | ⟨Ξ', M', hR, -, -, hTr⟩
  · exact .inl h
  · obtain rfl := S.uni t h1 h2.le i Ξ' hR
    obtain ⟨a1, a2⟩ := (S.win t h1 h2.le i hi).1
    exact .inr (hTr ⟨by linarith, by linarith⟩)

/-- The gate is open. -/
theorem gate {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) {a : Fin w.1.m} (ha : a ∈ palette w.1.col)
    (h3 : ∀ j, j ≠ l → L r α c t j ≠ Ξ → w.1.col j = a ∧ ∀ k, k ≠ l → w.1.col k = a →
      |(plc r α c t j).1| ≤ |(plc r α c t k).1|)
    (h4 : ((plc r α c t l).2 = row Ξ (rk (palette w.1.col) a) ∧ ∃ f, f ≠ l ∧ w.1.col f = a) ∨ (plc r α c t l).2 = Ξ ∨
      (row Ξ (rk (palette w.1.col) a) ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ Ξ ∧
        ∃ f, f ≠ l ∧ w.1.col f = a ∧ L r α c t f = Ξ - 1 / 4)) : ¬ Blocked r α c l t := fun hb =>
  hb a ha Ξ (mk_final (S.mid.team h1 h2) S.mid.solo.odd (S.mid.solo.lead t) (S.mid.home t h1 h2).1
    (fun j hj => (S.win t h1 h2 j hj).1) h3 h4)

/-- **One *Look* of the leader** on the middle column. -/
theorem lead {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hl : r.Looks t l) : ∃ a ∈ palette w.1.col,
    (∀ j, j ≠ l → L r α c t j ≠ Ξ → w.1.col j = a ∧ ∀ k, k ≠ l → w.1.col k = a →
      |(plc r α c t j).1| ≤ |(plc r α c t k).1|) ∧
    (((plc r α c t l).2 = row Ξ (rk (palette w.1.col) a) ∧ ∃ f, f ≠ l ∧ w.1.col f = a) ∨ (plc r α c t l).2 = Ξ ∨
      (row Ξ (rk (palette w.1.col) a) ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ Ξ ∧
        ∃ f, f ≠ l ∧ w.1.col f = a ∧ L r α c t f = Ξ - 1 / 4)) ∧
    ((∃ f, f ≠ l ∧ L r α c t f = Ξ - 1 / 4 ∧ ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c (t + 1) l).2 =
        (plc r α c t l).2 + β * (row Ξ (rk (palette w.1.col) (w.1.col f)) - (plc r α c t l).2)) ∨
      ((∀ f, f ≠ l → L r α c t f ≠ Ξ - 1 / 4) ∧ (tgt r α c (t + 1) l).2 = (plc r α c t l).2)) := by
  have M := S.mid
  have D := M.solo
  have h := M.team h1 h2.le
  have h0 := (M.home t h1 h2.le).1
  have hx : |(plc r α c t l).1| < 1 / 3 := by rw [h0, abs_zero]; norm_num
  obtain ⟨a, ha, Ξ', hI⟩ := M.view t h1 h2 hl
  obtain ⟨hR, hc⟩ := final_reads h D.odd (D.lead t) hI
  obtain rfl := S.uni t h1 h2.le l Ξ' hR
  have hp := final_place h D.odd (D.lead t) h0 ha hI
  refine ⟨a, ha, hc, hp, ?_⟩
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, -, -, b, p, hb, hne⟩
    obtain rfl := (base_odd D.odd).1 hb.1
    obtain rfl := SevenSpan.lead_one D.team.n5 (D.team.cells t) hb (D.lead t)
    exact hne h0
  obtain ⟨zt, β, b0, b1, hz, -, ⟨hx', -⟩ | ⟨-, ⟨f, hf, hg, rfl⟩ | ⟨none, rfl | ⟨h3, h4⟩⟩⟩⟩ :=
    lead_look h D.odd D.n7 (D.lead t) (D.look hl).2.2 hH (not_wait D hx) (not_out hx) ha hI
  · exact absurd h0 hx'
  · exact .inl ⟨f, hf, hg, β, b0, b1, by rw [hz]; unfold partWay; simp only⟩
  · exact .inr ⟨none, by rw [hz]; unfold partWay; simp only; ring⟩
  · exfalso
    rcases hp with ⟨h5, -⟩ | h5 | ⟨-, -, f, hf, -, hg⟩
    · exact h4 _ (rk_pos ha) (rk_le _ _) h5
    · exact h3 h5
    · exact none f hf hg

omit S in
/-- One event for the height of the leader. -/
theorem lead_go (D : Solo r α c e l) (t : ℕ) : (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (t + 1) l).2 =
      (plc r α c t l).2 + β * ((tgt r α c t l).2 - (plc r α c t l).2) ∧ (tgt r α c (t + 1) l).2 = (tgt r α c t l).2) ∨
    (r.Looks t l ∧ (tgt r α c t l).2 = (plc r α c t l).2 ∧ (plc r α c (t + 1) l).2 = (plc r α c t l).2) := by
  rcases D.team.one t l with ⟨β, b0, b1, x1, x2⟩ | hl
  · exact .inl ⟨β, b0, b1, by rw [x1]; unfold partWay; simp only, by rw [x2]⟩
  · obtain ⟨x1, x2, -⟩ := D.look hl
    exact .inr ⟨hl, by rw [x1], by rw [x2]⟩

/-- **Who is no caller comes to its row**, after `5 + N` epochs with `1/4 ≤ N δ / α`. -/
theorem exact {N v : ℕ} (hN : 1 / 4 ≤ N * (δ / α)) (hE : r.EpochsBetween (5 + N) s v) (hv : v ≤ T) :
    ∀ i, i ≠ l → ¬ Front w.1.col (plc r α c s) l i → ∀ t, v ≤ t → t ≤ T → L r α c t i = Ξ ∧ G r α c t i = Ξ := by
  intro i hi hf
  have M := S.mid
  have D := M.solo
  have hsv := epochs_le hE
  have mono : ∀ t t', s ≤ t → t ≤ t' → t' ≤ T → L r α c t i ≤ L r α c t' i := fun t t' h1 h2 h3 =>
    climb D (fun u k1 k2 => S.up u (h1.trans k1) (k2.trans h3) i hi hf) h2
  suffices hL : L r α c v i = Ξ by
    intro t h1 h2
    have a1 := mono v t hsv h1 h2
    have a2 := S.win t (hsv.trans h1) h2 i hi
    have a3 := S.up t (hsv.trans h1) h2 i hi hf
    exact ⟨le_antisymm a2.1.2 (by linarith), le_antisymm a2.2.2 (by linarith)⟩
  by_contra hne
  have off : ∀ t, s ≤ t → t ≤ v → L r α c t i < Ξ := fun t h1 h2 =>
    lt_of_le_of_lt (mono t v h1 h2 hv) (lt_of_le_of_ne (S.win v hsv hv i hi).1.2 hne)
  obtain ⟨u, ⟨s₁, E₁, s₂, E₂, s₃, E₃, s₄, E₄, s₅, E₅, h5⟩, E₆⟩ := epochs_add 5 hE
  have h5 : s₅ ≤ u := h5
  have h6 := epochs_le E₆
  have o1 := E₁.1; have o2 := E₂.1; have o3 := E₃.1; have o4 := E₄.1; have o5 := E₅.1
  -- the colour of `i` is not the colour of the leader
  have hcol : w.1.col i ≠ w.1.col l := by
    obtain ⟨t, k1, k2, hl⟩ := look_in E₁ l
    obtain ⟨a, -, hc, -⟩ := S.lead k1 (by omega) hl
    obtain ⟨c1, c2⟩ := hc i hi (off t k1 (by omega)).ne
    intro h
    exact hf (M.front k1 (by omega) le_rfl (by omega) hi ⟨h, fun k hk hk' => c2 k hk (hk'.trans (h.symm.trans c1))⟩)
  -- nobody goes down
  have rise : ∀ j, j ≠ l → ∀ t, s₁ ≤ t → t ≤ v → L r α c t j ≤ G r α c t j := fun j hj =>
    SevenSeenOver.settle E₁ j (by omega) fun t h1 h2 hP => by
      by_cases hl : r.Looks t j
      · have x2 : L r α c (t + 1) j = L r α c t j := by unfold L; rw [(D.look hl).2.1]
        rw [x2]
        rcases S.read h1 (by omega) hj hl with ⟨h, -⟩ | ⟨-, hb, ⟨h, -⟩ | ⟨d, β, b0, b1, h, -, ⟨-, hw, hs⟩ | ⟨rfl, -⟩⟩⟩
        · exact h.ge
        · exact h.ge
        · exact absurd (hs.2 i hi (fun h => hcol (h ▸ hw.1.symm)) fun h => hcol (h.trans hw.1.symm)) (off t h1 h2.le).ne
        · rw [h, add_zero]; exact le_add_of_nonneg_right (mul_nonneg b0 (sub_nonneg.2 hb.2))
      · rcases go D t j with ⟨β, b0, b1, x1, x2⟩ | ⟨hl', -⟩
        · have hP := hP.resolve_right hl
          rw [x1, x2]; nlinarith
        · exact absurd hl' hl
  have up : ∀ j, j ≠ l → ∀ t t', s₁ ≤ t → t ≤ t' → t' ≤ v → L r α c t j ≤ L r α c t' j := fun j hj t t' h1 h2 h3 =>
    climb D (fun u k1 k2 => rise j hj u (h1.trans k1) (k2.trans h3)) h2
  -- the view of the leader
  obtain ⟨t₁, k1, k2, hl₁⟩ := look_in E₂ l
  obtain ⟨a, ha, hc₁, hp₁, hy₁⟩ := S.lead (by omega) (by omega) hl₁
  have hia : w.1.col i = a := (hc₁ i hi (off t₁ (by omega) (by omega)).ne).1
  have offs : ∀ t, t₁ ≤ t → t ≤ v → ∀ j, j ≠ l → L r α c t j ≠ Ξ → w.1.col j = a ∧ ∀ k, k ≠ l → w.1.col k = a →
      |(plc r α c t j).1| ≤ |(plc r α c t k).1| := by
    intro t h1 h2 j hj h0
    obtain ⟨c1, c2⟩ := hc₁ j hj fun h => h0 (le_antisymm (S.win t (by omega) (by omega) j hj).1.2
      (h ▸ up j hj t₁ t (by omega) h1 h2))
    exact ⟨c1, fun k hk hk' => by
      rw [M.same (t := t₁) (by omega) (by omega) (by omega) (by omega) hj,
        M.same (t := t₁) (t' := t) (by omega) (by omega) (by omega) (by omega) hk]
      exact c2 k hk hk'⟩
  have hra : row Ξ (rk (palette w.1.col) a) ≤ Ξ := Service.row_card_le Ξ _
  -- the leader is between its row and `Ξ`
  have look : ∀ t, t₁ ≤ t → t < v → r.Looks t l →
      (row Ξ (rk (palette w.1.col) a) ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ Ξ) ∧
      (row Ξ (rk (palette w.1.col) a) ≤ (tgt r α c (t + 1) l).2 ∧ (tgt r α c (t + 1) l).2 ≤ Ξ) := by
    intro t h1 h2 hl
    obtain ⟨a', -, hc, hp, hy⟩ := S.lead (by omega) (by omega) hl
    obtain rfl : a' = a := ((hc i hi (off t (by omega) h2.le).ne).1).symm.trans hia
    have hx : row Ξ (rk (palette w.1.col) a') ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ Ξ := by
      rcases hp with ⟨h, -⟩ | h | ⟨h, h', -⟩
      · rw [h]; exact ⟨le_rfl, hra⟩
      · rw [h]; exact ⟨hra, le_rfl⟩
      · exact ⟨h, h'⟩
    refine ⟨hx, ?_⟩
    rcases hy with ⟨f, hf, hg, β, b0, b1, h⟩ | ⟨-, h⟩
    · rw [h, (hc f hf (by rw [hg]; linarith)).1]; exact mix_mem b0 b1 hx ⟨le_rfl, hra⟩
    · rw [h]; exact hx
  have band : ∀ t, t₁ + 1 ≤ t → t ≤ v → (row Ξ (rk (palette w.1.col) a) ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ Ξ) ∧
      (row Ξ (rk (palette w.1.col) a) ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ Ξ) := by
    refine SevenSeen.Team.keeps (s := t₁ + 1) (fun t h1 h2 hP => ?_) le_rfl ?_
    · rcases lead_go D t with ⟨β, b0, b1, x1, x2⟩ | ⟨hl, -, x2⟩
      · rw [x1, x2]; exact ⟨mix_mem b0 b1 hP.1 hP.2, hP.2⟩
      · rw [x2]; exact look t (by omega) h2 hl
    · rw [show plc r α c (t₁ + 1) = plc r α c t₁ from (D.look hl₁).2.1]; exact look t₁ le_rfl (by omega) hl₁
  -- soon no call is full
  have goes : ∀ t, t₁ + 1 ≤ t → t < v → ∀ j, j ≠ l → w.1.col j ≠ w.1.col l → r.Looks t j → ¬ Blocked r α c l t →
      ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ G r α c (t + 1) j = L r α c t j + β * (Ξ - L r α c t j) ∧
        (β = 1 ∨ (δ / α) ^ 2 ≤ (G r α c (t + 1) j - L r α c t j) ^ 2) := by
    intro t h1 h2 j hj hjl hl hb
    rcases S.read (by omega) (by omega) hj hl with ⟨-, h⟩ | ⟨-, -, ⟨-, hw, -⟩ | ⟨d, β, b0, b1, h, hq, ⟨-, hw, -⟩ | ⟨rfl, -⟩⟩⟩
    · exact absurd h hb
    · exact absurd hw.1.symm hjl
    · exact absurd hw.1.symm hjl
    · exact ⟨β, b0, b1, by rw [h, add_zero], hq⟩
  have full : ∀ j, j ≠ l → ∀ t, s₃ ≤ t → t ≤ v → Ξ - 1 / 4 < G r α c t j := fun j hj =>
    SevenSeenOver.settle E₃ j (by omega) fun t h1 h2 hP => by
      by_cases hl : r.Looks t j
      · by_cases hg : L r α c t j = Ξ - 1 / 4
        · have hja := (offs t (by omega) h2.le j hj (by rw [hg]; linarith)).1
          obtain ⟨β, b0, b1, h, hq⟩ := goes t (by omega) h2 j hj (by rw [hja, ← hia]; exact hcol) hl
            (S.gate (by omega) (by omega) ha (offs t (by omega) h2.le)
              (.inr (.inr ⟨(band t (by omega) h2.le).1.1, (band t (by omega) h2.le).1.2, j, hj, hja, hg⟩)))
          have hβ : β ≠ 0 := by
            rintro rfl
            rcases hq with hq | hq
            · norm_num at hq
            · rw [h] at hq; nlinarith [pow_pos D.step_pos 2]
          have : 0 < β := lt_of_le_of_ne b0 (Ne.symm hβ)
          rw [h, hg]; linarith
        · have a1 := (S.win t (by omega) (by omega) j hj).1.1
          have a2 := rise j hj (t + 1) (by omega) (by omega)
          have x2 : L r α c (t + 1) j = L r α c t j := by unfold L; rw [(D.look hl).2.1]
          rw [x2] at a2
          exact lt_of_lt_of_le (lt_of_le_of_ne a1 (Ne.symm hg)) a2
      · rcases go D t j with ⟨β, b0, b1, x1, x2⟩ | ⟨hl', -⟩
        · rw [x2]; exact hP.resolve_right hl
        · exact absurd hl' hl
  have none : ∀ j, j ≠ l → ∀ t, s₄ ≤ t → t ≤ v → L r α c t j ≠ Ξ - 1 / 4 := by
    intro j hj
    have : ∀ t, s₄ ≤ t → t ≤ v → Ξ - 1 / 4 < L r α c t j := SevenSeenOver.settle E₄ j (by omega) fun t h1 h2 hP => by
      have a1 := full j hj t h1 h2.le
      rcases go D t j with ⟨β, b0, b1, x1, x2⟩ | ⟨-, x1, x2⟩
      · by_cases hl : r.Looks t j
        · obtain ⟨y1, y2, -⟩ := D.look hl
          have : L r α c (t + 1) j = G r α c t j := by unfold L G lev; rw [y2, y1]
          rw [this]; exact a1
        · have hP := hP.resolve_right hl
          exact hP.trans_le (up j hj t (t + 1) (by omega) (by omega) (by omega))
      · rw [x2, ← x1]; exact a1
    exact fun t h1 h2 => (this t h1 h2).ne'
  -- the leader stands still
  obtain ⟨t₂, k3, k4, hl₂⟩ := look_in E₅ l
  have stand : ∀ t, t₂ + 1 ≤ t → t ≤ v → ((plc r α c t l).2 = row Ξ (rk (palette w.1.col) a) ∨ (plc r α c t l).2 = Ξ) ∧
      (tgt r α c t l).2 = (plc r α c t l).2 := by
    have at_look : ∀ t, t₂ ≤ t → t < v → r.Looks t l →
        ((plc r α c t l).2 = row Ξ (rk (palette w.1.col) a) ∨ (plc r α c t l).2 = Ξ) ∧
          (tgt r α c (t + 1) l).2 = (plc r α c t l).2 := by
      intro t h1 h2 hl
      obtain ⟨a', -, hc, hp, hy⟩ := S.lead (by omega) (by omega) hl
      obtain rfl : a' = a := ((hc i hi (off t (by omega) h2.le).ne).1).symm.trans hia
      refine ⟨?_, ?_⟩
      · rcases hp with ⟨h, -⟩ | h | ⟨-, -, f, hf, -, hg⟩
        · exact .inl h
        · exact .inr h
        · exact absurd hg (none f hf t (by omega) h2.le)
      · rcases hy with ⟨f, hf, hg, -⟩ | ⟨-, h⟩
        · exact absurd hg (none f hf t (by omega) h2.le)
        · exact h
    refine SevenSeen.Team.keeps (s := t₂ + 1) (fun t h1 h2 hP => ?_) le_rfl ?_
    · rcases lead_go D t with ⟨β, b0, b1, x1, x2⟩ | ⟨hl, -, x2⟩
      · rw [x1, x2, hP.2, sub_self, mul_zero, add_zero]; exact ⟨hP.1, rfl⟩
      · rw [x2]; exact at_look t (by omega) h2 hl
    · rw [show plc r α c (t₂ + 1) = plc r α c t₂ from (D.look hl₂).2.1]; exact at_look t₂ le_rfl (by omega) hl₂
  -- so `i` goes up at each *Look*
  have fall := SevenOver.epochs_falls (r := r) (i := i) (d := δ / α) D.step_pos.le (X := fun t => Ξ - L r α c t i)
    (Y := fun t => Ξ - G r α c t i) N E₆
    (fun t h1 h2 => by
      rcases go D t i with ⟨β, b0, b1, x1, x2⟩ | ⟨hl, x1, x2⟩
      · refine ⟨by simp only [x2]; exact le_rfl, ?_⟩
        have := mono t (t + 1) (by omega) (by omega) (by omega)
        exact le_max_of_le_left (by simp only; linarith)
      · have := rise i hi (t + 1) (by omega) (by omega)
        refine ⟨by simp only; linarith, by simp only [x2]; exact le_max_left _ _⟩)
    (fun t h1 h2 => ⟨fun hl => by
      obtain ⟨β, b0, b1, h, hq⟩ := goes t (by omega) h2 i hi hcol hl
        (S.gate (by omega) (by omega) ha (offs t (by omega) h2.le)
          ((stand t (by omega) h2.le).1.imp (fun h => ⟨h, i, hi, hia⟩) .inl))
      simp only
      rcases hq with rfl | hq
      · rw [h]; exact le_max_of_le_left (by linarith)
      · have h0 : 0 ≤ G r α c (t + 1) i - L r α c t i := by
          rw [h, add_sub_cancel_left]; exact mul_nonneg b0 (sub_nonneg.2 (off t (by omega) h2.le).le)
        have := Service.le_of_sq h0 hq
        exact le_max_of_le_right (by linarith), fun hc => by
      show Ξ - L r α c (t + 1) i = Ξ - G r α c t i
      unfold L G lev
      rw [show plc r α c (t + 1) i = tgt r α c t i from SevenOver.completes_aims hc]⟩)
  have a0 := S.win u (by omega) (by omega) i hi
  have h0 : max (Ξ - L r α c v i) (Ξ - G r α c v i) ≤ 0 := by
    refine fall.trans (max_le le_rfl ?_)
    have : max (Ξ - L r α c u i) (Ξ - G r α c u i) ≤ 1 / 4 := max_le (by linarith [a0.1.1]) (by linarith [a0.2.1])
    linarith
  have := (le_max_left _ _).trans h0
  linarith [off v hsv le_rfl]

end Stage

/-! ### The end of the start -/

namespace Stage

variable {Ξ : ℝ} (S : Stage r α c e l Ξ s T)

include S

/-- **Which states are clean**: everybody but the callers is on its row, and the leader waits on its row, or nobody takes a call
back and the leader waits on `Ξ` or is on the way down for a full call. -/
theorem isOver {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T)
    (hex : ∀ j, j ≠ l → ¬ Front w.1.col (plc r α c t) l j → L r α c t j = Ξ ∧ G r α c t j = Ξ)
    (h : ((plc r α c t l).2 = rowOf w.1.col Ξ l ∧ (tgt r α c t l).2 = (plc r α c t l).2) ∨
      ((∀ j, j ≠ l → G r α c t j ≤ L r α c t j) ∧
        (((plc r α c t l).2 = Ξ ∧ (tgt r α c t l).2 = (plc r α c t l).2) ∨
          (rowOf w.1.col Ξ l ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ Ξ ∧
            ∃ f, f ≠ l ∧ L r α c t f = Ξ - 1 / 4)))) : Over r α c t := by
  have M := S.mid
  have D := M.solo
  have hte := M.team h1 h2
  have hl := D.lead t
  obtain ⟨x0, y0⟩ := M.home t h1 h2
  have hne : ∀ {j}, Foll w.1.n (plc r α c t j).1 ↔ j ≠ l := foll_ne hte D.odd hl
  have one : ∀ {b p}, Leads (plc r α c t) b p → b = 0 ∧ p = l := fun {b p} hp => by
    obtain rfl := (base_odd D.odd).1 hp.1
    exact ⟨rfl, SevenSpan.lead_one D.team.n5 (D.team.cells t) hp hl⟩
  have gx : ∀ j, gap w.1.col (plc r α c t) Ξ j = L r α c t j - Ξ := fun j => by unfold gap rowOf row L lev; ring
  have gy : ∀ j, gap w.1.col (tgt r α c t) Ξ j = G r α c t j - Ξ := fun j => by unfold gap rowOf row G lev; ring
  have pr : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l := by
    obtain ⟨f, hf, hc⟩ := w.2.2.2 l
    exact ⟨f, hne.2 hf, hc⟩
  have call : ∀ f, f ≠ l → Front w.1.col (plc r α c t) l f → Caller w.1.col (plc r α c t) 0 l f := fun f hf hF =>
    ⟨hne.2 hf, hF.1, fun k hk hc => by rw [sub_zero, sub_zero]; exact hF.2 k (hne.1 hk) hc⟩
  have front : ∀ f, f ≠ l → (L r α c t f ≠ Ξ ∨ G r α c t f ≠ Ξ) → Front w.1.col (plc r α c t) l f := fun f hf h0 => by
    by_contra hF
    obtain ⟨a1, a2⟩ := hex f hf hF
    exact h0.elim (fun h => h a1) fun h => h a2
  have colu : ∀ f, Foll w.1.n (plc r α c t f).1 → (tgt r α c t f).1 = (plc r α c t f).1 := fun f hf => by
    have hc : Cells (tgt r α c t) e := fun j => ((D.team.stay t).2 j).2
    have hi := inner_of hte hf
    rw [Settle.inner_at D.team.n5 hc (Settle.same_inner D.team.n5 (D.team.cells t) hc hi),
      Settle.inner_at D.team.n5 (D.team.cells t) hi]
  have done : (plc r α c t l).2 = rowOf w.1.col Ξ l ∧ (tgt r α c t l).2 = (plc r α c t l).2 →
      LeadDone w.1.col (plc r α c t) (tgt r α c t) Ξ 0 l := fun h =>
    ⟨pr, Prod.ext x0 h.1, Prod.ext (y0.trans x0.symm) h.2⟩
  have hF : Finish w.1.col (plc r α c t) (tgt r α c t) Ξ := by
    refine ⟨fun f hf => ⟨colu f hf, ?_, ?_⟩, fun f hf h0 => ?_, fun f hf h0 => ?_, fun f hf h0 b p hp ho hc => ?_,
      fun b p hp => ?_, fun f hf h0 => ⟨fun f' hf' h0' => ?_, fun b p hp => ?_⟩⟩
    · have := (S.win t h1 h2 f (hne.1 hf)).1
      rw [gx, abs_le]; constructor <;> linarith
    · have := (S.win t h1 h2 f (hne.1 hf)).2
      rw [gy, abs_le]; constructor <;> linarith
    · have hw := S.win t h1 h2 f (hne.1 hf)
      rw [gx] at h0 ⊢
      rw [gy]
      have hlt : L r α c t f - Ξ < 0 := lt_of_le_of_ne (by linarith [hw.1.2]) h0
      refine ⟨0, l, hl, call f (hne.1 hf) (front f (hne.1 hf) (.inl fun h => h0 (by rw [h, sub_self]))),
        .inl ⟨hlt, own_mid _⟩, fun hr => ?_⟩
      rcases h with h | ⟨h, -⟩
      · exact done h
      · nlinarith [h f (hne.1 hf)]
    · have hw := S.win t h1 h2 f (hne.1 hf)
      rw [gy] at h0 ⊢
      have hlt : G r α c t f - Ξ < 0 := lt_of_le_of_ne (by linarith [hw.2.2]) h0
      exact ⟨0, l, hl, call f (hne.1 hf) (front f (hne.1 hf) (.inr fun h => h0 (by rw [h, sub_self]))),
        .inl ⟨hlt, own_mid _⟩, fun _ => .inl D.odd⟩
    · have hw := S.win t h1 h2 f (hne.1 hf)
      rw [gx, gy] at h0
      rcases h0 with h0 | h0
      · linarith [hw.1.2]
      · linarith [hw.2.2]
    · obtain ⟨rfl, rfl⟩ := one hp
      rcases h with h | ⟨hG, h | ⟨h3, h4, h5, f, hf, hg⟩⟩
      · exact .inl (done h)
      · exact .inr (.inl ⟨Prod.ext x0 h.1, Prod.ext (y0.trans x0.symm) h.2⟩)
      · have hw := (S.win t h1 h2 f hf).2.1
        have hG := hG f hf
        have e1 : G r α c t f = L r α c t f := le_antisymm hG (by rw [hg]; exact hw)
        refine .inr (.inr (.inl ⟨x0, y0, h3, h4, h5, f, call f hf (front f hf (.inl (by rw [hg]; linarith))), ?_, ?_, ?_⟩))
        · refine Prod.ext (colu f (hne.2 hf)) ?_
          unfold G L lev at e1; linarith
        · rw [gx, hg, abs_of_neg (by linarith)]; ring
        · exact .inl ⟨by rw [gx, hg]; linarith, own_mid _⟩
    · rw [gx, gy] at h0 h0'
      have a1 := front f (hne.1 hf) (h0.imp (fun h h' => h (by rw [h', sub_self])) fun h h' => h (by rw [h', sub_self]))
      have a2 := front f' (hne.1 hf') (h0'.imp (fun h h' => h (by rw [h', sub_self])) fun h h' => h (by rw [h', sub_self]))
      exact a2.1.trans a1.1.symm
    · obtain ⟨rfl, rfl⟩ := one hp
      rw [gx, gy] at h0
      have a1 := front f (hne.1 hf) (h0.imp (fun h h' => h (by rw [h', sub_self])) fun h h' => h (by rw [h', sub_self]))
      exact ⟨fun h => absurd a1.1.symm h.ne, fun h => absurd a1.1 h.ne⟩
  refine .inl ((Service.clean_iff D.team.n5 D.team.two w.2.2.2).2 ⟨(D.team.stay t).framed, fun b p hp => ?_, Ξ, .inr hF,
    fun b p hp hab => ?_⟩)
  · obtain ⟨rfl, rfl⟩ := one hp
    show Near (plc r α c t p).1 0
    unfold Near; rw [x0, sub_zero, abs_zero]; norm_num
  · obtain ⟨rfl, rfl⟩ := one hp
    obtain ⟨f, hf, hc⟩ := pr
    exact absurd hc (hab f hf)

/-- **The end**: once everybody but the callers is on its row, six epochs contain a clean state. -/
theorem ends {u v : ℕ} (hu : s ≤ u)
    (hex : ∀ i, i ≠ l → ¬ Front w.1.col (plc r α c s) l i → ∀ t, u ≤ t → t ≤ T → L r α c t i = Ξ ∧ G r α c t i = Ξ)
    (hE : r.EpochsBetween 6 u v) (hv : v ≤ T) : ∃ t ≤ v, Over r α c t := by
  have M := S.mid
  have D := M.solo
  by_contra hno
  have hno : ∀ t, t ≤ v → ¬ Over r α c t := fun t h h' => hno ⟨t, h, h'⟩
  obtain ⟨s₁, E₁, s₂, E₂, s₃, E₃, s₄, E₄, s₅, E₅, s₆, E₆, h6⟩ := hE
  have h6 : s₆ ≤ v := h6
  have o1 := E₁.1; have o2 := E₂.1; have o3 := E₃.1; have o4 := E₄.1; have o5 := E₅.1; have o6 := E₆.1
  have ex : ∀ t, u ≤ t → t ≤ v → ∀ j, j ≠ l → ¬ Front w.1.col (plc r α c t) l j → L r α c t j = Ξ ∧ G r α c t j = Ξ :=
    fun t h1 h2 j hj hf => hex j hj (fun h => hf (M.front le_rfl (by omega) (by omega) (by omega) hj h)) t h1 (by omega)
  have offc : ∀ t, u ≤ t → t ≤ v → ∀ j, j ≠ l → L r α c t j ≠ Ξ → Front w.1.col (plc r α c t) l j :=
    fun t h1 h2 j hj h0 => by
      by_contra hf
      exact h0 (ex t h1 h2 j hj hf).1
  have hrl : rowOf w.1.col Ξ l ≤ Ξ := Service.row_card_le Ξ _
  -- the leader waits, or it goes down
  have chain : ∀ t, s₁ ≤ t → t ≤ v → (tgt r α c t l).2 = (plc r α c t l).2 ∨
      (rowOf w.1.col Ξ l ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ Ξ) :=
    SevenSeenOver.settle E₁ l (by omega) fun t h1 h2 hP => by
      by_cases hl : r.Looks t l
      · have x2 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 := by rw [(D.look hl).2.1]
        rw [x2]
        obtain ⟨a, -, hc, hp, ⟨f, hf, hg, β, b0, b1, h⟩ | ⟨-, h⟩⟩ := S.lead (by omega) (by omega) hl
        · have hne : L r α c t f ≠ Ξ := by rw [hg]; linarith
          have hfl := (offc t h1 h2.le f hf hne).1
          have hx : rowOf w.1.col Ξ l ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ Ξ := by
            have hal : a = w.1.col l := (hc f hf hne).1.symm.trans hfl
            subst hal
            rcases hp with ⟨h, -⟩ | h | ⟨h, h', -⟩
            · exact ⟨h.ge, h.le.trans hrl⟩
            · exact ⟨hrl.trans h.ge, h.le⟩
            · exact ⟨h, h'⟩
          right
          rw [h, hfl]
          have := mix_mem b0 b1 hx (⟨le_rfl, hrl⟩ : rowOf w.1.col Ξ l ≤ rowOf w.1.col Ξ l ∧ rowOf w.1.col Ξ l ≤ Ξ)
          exact ⟨this.1, by
            have : β * (rowOf w.1.col Ξ l - (plc r α c t l).2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos b0 (by linarith [hx.1])
            unfold rowOf at this; linarith, hx.2⟩
        · exact .inl h
      · rcases lead_go D t with ⟨β, b0, b1, x1, x2⟩ | ⟨hl', -⟩
        · rw [x1, x2]
          rcases hP.resolve_right hl with h | ⟨h3, h4, h5⟩
          · exact .inl (by rw [h]; ring)
          · exact .inr ⟨h3, by nlinarith, by nlinarith⟩
        · exact absurd hl' hl
  -- it is never on its row
  have nrow : ∀ t, s₁ ≤ t → t ≤ v → (plc r α c t l).2 ≠ rowOf w.1.col Ξ l := fun t h1 h2 h =>
    hno t h2 (S.isOver (by omega) (by omega) (ex t (by omega) h2) (.inl ⟨h, by
      rcases chain t h1 h2 with h' | ⟨h3, h4, -⟩
      · exact h'
      · exact le_antisymm h4 (by rw [h]; exact h3)⟩))
  have nlev : ∀ t, s₁ ≤ t → t ≤ v → lev w.1.col (plc r α c t) l ≠ Ξ := fun t h1 h2 h =>
    nrow t h1 h2 (by unfold lev at h; unfold rowOf row; linarith)
  -- so nobody takes a call back
  have down : ∀ j, j ≠ l → ∀ t, s₂ ≤ t → t ≤ v → G r α c t j ≤ L r α c t j := fun j hj =>
    SevenSeenOver.settle E₂ j (by omega) fun t h1 h2 hP => by
      by_cases hl : r.Looks t j
      · have x2 : L r α c (t + 1) j = L r α c t j := by unfold L; rw [(D.look hl).2.1]
        by_cases hf : Front w.1.col (plc r α c t) l j
        · rw [x2]
          rcases S.read (by omega) (by omega) hj hl with ⟨h, -⟩ | ⟨-, hb, ⟨h, -⟩ | ⟨d, β, b0, b1, h, -, ⟨rfl, -⟩ | ⟨-, hw⟩⟩⟩
          · exact h.le
          · exact h.le
          · rw [h]; nlinarith [hb.1]
          · exact absurd ⟨hf.1.symm, nlev t h1 h2.le, fun k hk _ hc => hf.2 k hk (hc.trans hf.1)⟩ hw
        · have := ex (t + 1) (by omega) (by omega) j hj fun h => hf
            (M.front (t := t + 1) (by omega) (by omega) (by omega) (by omega) hj h)
          rw [this.1, this.2]
      · rcases go D t j with ⟨β, b0, b1, x1, x2⟩ | ⟨hl', -⟩
        · have hP := hP.resolve_right hl
          rw [x1, x2]; nlinarith
        · exact absurd hl' hl
  have fall : ∀ j, j ≠ l → ∀ t t', s₂ ≤ t → t ≤ t' → t' ≤ v → L r α c t' j ≤ L r α c t j := fun j hj t t' h1 h2 h3 =>
    sink D (fun u k1 k2 => down j hj u (h1.trans k1) (k2.trans h3)) h2
  -- at each *Look* of the leader all followers are on their rows, and the leader is on the row of another colour
  have at_look : ∀ t, s₂ ≤ t → t < v → r.Looks t l → (∀ j, j ≠ l → L r α c t j = Ξ) ∧
      (∃ a ∈ palette w.1.col, (plc r α c t l).2 = row Ξ (rk (palette w.1.col) a) ∧ ∃ f, f ≠ l ∧ w.1.col f = a) ∧
      (tgt r α c (t + 1) l).2 = (plc r α c t l).2 := by
    intro t h1 h2 hl
    have hx : plc r α c (t + 1) = plc r α c t := (D.look hl).2.1
    have hov := S.isOver (t := t + 1) (by omega) (by omega) (ex (t + 1) (by omega) (by omega))
    have hn := hno (t + 1) (by omega)
    have dn : ∀ j, j ≠ l → G r α c (t + 1) j ≤ L r α c (t + 1) j := fun j hj => down j hj (t + 1) (by omega) (by omega)
    have xl : (plc r α c (t + 1) l).2 = (plc r α c t l).2 := by rw [hx]
    have xL : ∀ j, L r α c (t + 1) j = L r α c t j := fun j => by unfold L; rw [hx]
    obtain ⟨a, ha, hc, hp, hy⟩ := S.lead (by omega) (by omega) hl
    have hfull : ∀ f, f ≠ l → L r α c t f = Ξ - 1 / 4 → False := by
      intro f hf hg
      have hne : L r α c t f ≠ Ξ := by rw [hg]; linarith
      have hal : a = w.1.col l := (hc f hf hne).1.symm.trans (offc t (by omega) h2.le f hf hne).1
      have hxx : (plc r α c t l).2 ≤ Ξ := by
        rcases hp with ⟨h, -⟩ | h | ⟨-, h, -⟩
        · rw [h]; exact Service.row_card_le Ξ _
        · exact h.le
        · exact h
      have hxr : rowOf w.1.col Ξ l ≤ (plc r α c t l).2 := by
        subst hal
        rcases hp with ⟨h, -⟩ | h | ⟨h, -, -⟩
        · exact h.ge
        · exact hrl.trans h.ge
        · exact h
      refine hn (hov (.inr ⟨dn, .inr ?_⟩))
      rcases chain (t + 1) (by omega) (by omega) with h | ⟨h3, h4, h5⟩
      · exact ⟨by rw [h, xl]; exact hxr, h.le, by rw [xl]; exact hxx, f, hf, by rw [xL]; exact hg⟩
      · exact ⟨h3, h4, h5, f, hf, by rw [xL]; exact hg⟩
    have hy : (tgt r α c (t + 1) l).2 = (plc r α c t l).2 := by
      rcases hy with ⟨f, hf, hg, -⟩ | ⟨-, h⟩
      · exact (hfull f hf hg).elim
      · exact h
    rcases hp with ⟨h, f, hf, hfa⟩ | h | ⟨-, -, f, hf, -, hg⟩
    · refine ⟨fun j hj => ?_, ⟨a, ha, h, f, hf, hfa⟩, hy⟩
      by_contra h0
      have hal : a = w.1.col l := (hc j hj h0).1.symm.trans (offc t (by omega) h2.le j hj h0).1
      exact nrow t (by omega) h2.le (by rw [h, hal]; rfl)
    · exact absurd (hov (.inr ⟨dn, .inl ⟨by rw [xl]; exact h, by rw [hy, xl]⟩⟩)) hn
    · exact (hfull f hf hg).elim
  -- two such *Looks*, with *Looks* of a caller between them
  obtain ⟨t₁, k1, k2, hl₁⟩ := look_in E₃ l
  obtain ⟨t₂, k3, k4, hl₂⟩ := look_in E₆ l
  have all : ∀ t, t₁ ≤ t → t ≤ t₂ → ∀ j, j ≠ l → L r α c t j = Ξ := fun t h1 h2 j hj =>
    le_antisymm (S.win t (by omega) (by omega) j hj).1.2 (by
      rw [← (at_look t₂ (by omega) (by omega) hl₂).1 j hj]
      exact fall j hj t t₂ (by omega) h2 (by omega))
  have stand : ∀ t, t₁ + 1 ≤ t → t ≤ t₂ →
      (∃ a ∈ palette w.1.col, (plc r α c t l).2 = row Ξ (rk (palette w.1.col) a) ∧ ∃ f, f ≠ l ∧ w.1.col f = a) ∧
      (tgt r α c t l).2 = (plc r α c t l).2 := by
    refine SevenSeen.Team.keeps (s := t₁ + 1) (fun t h1 h2 hP => ?_) le_rfl ?_
    · rcases lead_go D t with ⟨β, b0, b1, x1, x2⟩ | ⟨hl, -, x2⟩
      · rw [x1, x2, hP.2, sub_self, mul_zero, add_zero]; exact ⟨hP.1, rfl⟩
      · rw [x2]; exact (at_look t (by omega) (by omega) hl).2
    · rw [show plc r α c (t₁ + 1) = plc r α c t₁ from (D.look hl₁).2.1]; exact (at_look t₁ (by omega) (by omega) hl₁).2
  obtain ⟨g, hg, hgf⟩ : ∃ g, g ≠ l ∧ Front w.1.col (plc r α c t₁) l g := by
    obtain ⟨f, hf, hc⟩ := w.2.2.2 l
    obtain ⟨g, hgm, hmin⟩ := (Finset.univ.filter fun k => k ≠ l ∧ w.1.col k = w.1.col l).exists_min_image
      (fun k => |(plc r α c t₁ k).1|) ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf, hc⟩⟩
    obtain ⟨-, g1, g2⟩ := Finset.mem_filter.1 hgm
    exact ⟨g, g1, g2, fun k hk hc => hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, hc⟩)⟩
  have calls : ∀ t, s₄ ≤ t → t ≤ t₂ → G r α c t g < Ξ := SevenSeenOver.settle E₄ g (by omega) fun t h1 h2 hP => by
    by_cases hl : r.Looks t g
    · have h0 := all t (by omega) h2.le
      obtain ⟨⟨a, ha, hx, f, hf, hfa⟩, -⟩ := stand t (by omega) h2.le
      have hF := M.front (by omega) (by omega) (t' := t) (by omega) (by omega) hg hgf
      rcases S.read (by omega) (by omega) hg hl with ⟨-, h⟩ | ⟨-, -, ⟨-, -, hs⟩ | ⟨d, β, b0, b1, h, hq, ⟨rfl, -⟩ | ⟨-, hw⟩⟩⟩
      · exact absurd h (S.gate (by omega) (by omega) ha (fun j hj hne => absurd (h0 j hj) hne) (.inl ⟨hx, f, hf, hfa⟩))
      · exact absurd ⟨.inr ⟨_, rk_pos ha, rk_le _ _, hx⟩, fun k hk _ _ => h0 k hk⟩ hs
      · rw [h0 g hg] at h hq
        have hβ : β ≠ 0 := by
          rintro rfl
          rcases hq with hq | hq
          · norm_num at hq
          · rw [h] at hq; nlinarith [pow_pos D.step_pos 2]
        have : 0 < β := lt_of_le_of_ne b0 (Ne.symm hβ)
        rw [h]; linarith
      · exact absurd ⟨hF.1.symm, nlev t (by omega) (by omega), fun k hk _ hc => hF.2 k hk (hc.trans hF.1)⟩ hw
    · rcases go D t g with ⟨β, b0, b1, x1, x2⟩ | ⟨hl', -⟩
      · rw [x2]; exact hP.resolve_right hl
      · exact absurd hl' hl
  obtain ⟨t₃, k5, k6, hl₃⟩ := look_in E₅ g
  have h3 := calls t₃ k5 (by omega)
  have h4 : G r α c t₃ g = L r α c t₃ g := by unfold G L lev; rw [(D.look hl₃).1]
  exact h3.ne (h4.trans (all t₃ (by omega) (by omega) g hg))

end Stage

/-! ### From the hypotheses of `SevenSeen.InsideEnds` -/

/-- In a run from a start that is a frame, with an odd number of robots, there is one leader, and it is the same all the time. -/
theorem solo_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 7 ≤ w.1.n) (ho : Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) :
    ∃ e l, Solo r α c e l := by
  obtain ⟨e, Te⟩ := SevenSeen.team_of hδ hr (by omega) h2 hF
  obtain ⟨b, l, hl⟩ := Settle.lead_ex Te.n5 (Te.cells 0)
  obtain rfl := (base_odd ho).1 hl.1
  exact ⟨e, l, hδ, Te, hn, ho, fun t => Settle.same_lead Te.n5 (Te.cells 0) (Te.cells t) hl⟩

/-- **From the hypotheses of `SevenSeen.InsideEnds` and `NoService` to `Raw`.** -/
theorem raw_of (D : Solo r α c e l) (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hN : SevenSeenInside.NoService r α c s T) : Raw r α c e l s T := by
  have near : ∀ t, s ≤ t → t ≤ T → |(plc r α c t l).1| < 1 / 3 ∧ |(tgt r α c t l).1| < 1 / 3 := fun t h1 h2 => by
    obtain ⟨o1, o2⟩ := hI t h1 h2 0 l (D.lead t)
    unfold Outside at o1 o2
    rw [ite_eq_left rfl, not_le] at o1 o2
    exact ⟨o1, o2⟩
  refine ⟨D, near, fun t h1 h2 hl => ?_⟩
  have hL : LeadLooks r α c t l := ⟨hl, ⟨0, D.lead t⟩, fun h => not_wait D (near t h1 h2.le).1 (SevenSeen.wait_iff.1 h)⟩
  rcases hS l t h1 h2 hL with h | ⟨a, ha, -, Ξ, h | h⟩
  · exact .inl (SevenSeen.home_iff.1 h)
  · exact absurd h (hN t h1 h2 0 l (D.lead t) hl a Ξ)
  · exact .inr ⟨a, ha, Ξ, h⟩

/-- **From the arrival to `Mid`**: on the middle column the leader sees no homecoming. -/
theorem Raw.mid (R : Raw r α c e l s T) {v : ℕ} (hv : s ≤ v)
    (h : ∀ t, v ≤ t → t ≤ T → (plc r α c t l).1 = 0 ∧ (tgt r α c t l).1 = 0) : Mid r α c e l v T := by
  have D := R.solo
  refine ⟨D, h, fun t h1 h2 hl => (R.view t (hv.trans h1) h2 hl).resolve_left ?_⟩
  rintro ⟨H, -, -, b, p, hb, hne⟩
  obtain rfl := (base_odd D.odd).1 hb.1
  obtain rfl := SevenSpan.lead_one D.team.n5 (D.team.cells t) hb (D.lead t)
  exact hne (h t h1 h2.le).1

/-- `size` epochs are enough for the way to the middle column. -/
theorem size_one (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (D : Solo r α c e l)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) :
    1 / 3 ≤ ((2 * SevenStartEnds.size δ w.1 : ℕ) : ℝ) * (δ / α / w.1.n) := by
  have h := SevenSeenOver.size_steps hδ hr D.team.n5 D.team.two (D.team.stay 0).1 hF
  push_cast
  calc (1 / 3 : ℝ) ≤ _ := h
    _ = _ := by ring

/-- `size` epochs are enough for the way of a follower to its row. -/
theorem size_two (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (D : Solo r α c e l)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) : 1 / 4 ≤ (SevenStartEnds.size δ w.1 : ℝ) * (δ / α) := by
  have h := SevenSeenOver.size_steps hδ hr D.team.n5 D.team.two (D.team.stay 0).1 hF
  have hn : (7 : ℝ) ≤ w.1.n := by exact_mod_cast D.n7
  have hn0 : (0 : ℝ) < w.1.n := by linarith
  rw [← mul_div_assoc, le_div_iff₀ hn0] at h
  linarith

end runs

/-- **The leader arrives**, odd `n ≥ 7`: under the hypotheses of `SevenSeen.InsideEnds` and `NoService`, after `2 · size` epochs
place and target of the leader are on the middle column for the rest of the stretch. -/
theorem leader_arrives {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {s v T : ℕ} (hδ : 0 < δ)
    (hr : EAdmitted (axesAt δ) w.1 r) (hn : 7 ≤ w.1.n) (ho : Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hE : r.EpochsBetween (2 * SevenStartEnds.size δ w.1) s v)
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hN : SevenSeenInside.NoService r α c s T) : ∀ t, v ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l →
      b = 0 ∧ (plc r α c t l).1 = 0 ∧ (tgt r α c t l).1 = 0 := by
  obtain ⟨e, l, D⟩ := solo_of hδ hr hn ho h2 hF
  intro t h1 h3 b p hp
  obtain rfl := (base_odd ho).1 hp.1
  obtain rfl := SevenSpan.lead_one D.team.n5 (D.team.cells t) hp (D.lead t)
  exact ⟨rfl, (raw_of D hS hI hN).arrives (size_one hδ hr D hF) hE t h1 h3⟩

/-- **`SevenSeen.InsideEnds` for odd `n ≥ 7` and stretches in which the leader sees no service**: `21 · size` epochs contain a
time at which the start is over.  The hypotheses after the epochs are those of `InsideEnds` and `NoService`. -/
theorem over_of_noService : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 7 ≤ w.1.n → Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    SevenSeenInside.NoService r α c s T → ∃ u ≤ T, Over r α c u := by
  refine ⟨21, fun δ hδ w hn ho h2 r hr α c hF s T hE ⟨hS, hI⟩ hN => ?_⟩
  obtain ⟨e, l, D⟩ := solo_of hδ hr hn ho h2 hF
  have hp := SevenSeen.size_pos hδ w
  obtain ⟨v₁, E₁, E₂⟩ := epochs_add (2 * SevenStartEnds.size δ w.1) (b := 7 + (5 + SevenStartEnds.size δ w.1 + 6))
    (epochs_fewer hE (by omega))
  obtain ⟨v₂, E₂, E₃⟩ := epochs_add 7 E₂
  obtain ⟨v₃, E₃, E₄⟩ := epochs_add (5 + SevenStartEnds.size δ w.1) E₃
  have h3 := epochs_le E₃
  have h4 := epochs_le E₄
  have R := raw_of D hS hI hN
  obtain ⟨Ξ, S⟩ := (R.mid (epochs_le E₁) (R.arrives (size_one hδ hr D hF) E₁)).stage E₂ (h3.trans h4)
  exact S.ends h3 (S.exact (size_two hδ hr D hF) E₃ h4) E₄ le_rfl

end SevenSeenOdd

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
