module

public import MobilityMatters.Survey.Separation.Async.SevenLastSent

@[expose] public section

/-!
# Even teams: how often a leader comes back to a good view, counted from any time on

Hub task 7577, after 7571 (`SevenLastSent.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without
memory in the asynchronous scheduler (ASYNCH).  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This does not close the task**: that the start is over in
time when the other leader `l'` looks from strictly inside its base (state `SevenLastLeft.Sent`), or in case (i), is still OPEN.  Here is the count of returns that both need, and
the first stage: as long as two followers of one colour rest on the level, the run is not open for long (`Steady.ends`), under the hypotheses named below.

`SevenGoodViews.Stretch.views_lt` counts the returns of a leader to a good view only for halves with two colours and from time `0` on (`SevenRowsNear.Reads`).  In the state `Sent` the half
of `l'` has one colour, and the level is not the only one that an own colour can read.  The version here needs neither.

## Results

1. **`good_service`**: if two followers of one half are on the level `R`, the leader that looks is not above `R`, and two followers do not fit to one final phase, then a good view is that
   of a service under `R`, in order.  No other level can be read: under a lower one nobody is on `R`; under a higher one both followers would be on the way down, and one leader would be at
   the signal points of both.
2. **`good_ray`**: the place and the new target of the leader are on the ray of one follower `f` of its half; off `(b, R)` the followers nearer than `f` are on their rows.
3. **`Behind.next`**: that `l'` is not above the ray of `f`, and that no nearer follower is above its row, is kept by every event of the stretch.
4. **`Behind.farther`**: after a bad look, the first good look is on the ray of a **strictly farther** follower.
5. **`returns_lt`**: `m` returns, with a bad look before each, need `2 (m + 1) < n`.  **`returns_of_sent`**: the same from the state `Sent` on.
6. **`leaves`**: a leader at `(b, R)` in a service that still has a follower to serve gets a new target that is not its place.
7. **`last_look`**, `others_stay`: with the leaders on their base columns only `g` can move, and only within `1/4` of `R`.
8. **`Calm.ends`**: 27 epochs with good views only are not open.  After two looks of `l` the last signal of `g` is excluded (`Calm.no_last`), and 25 epochs of a service end in a clean state.
9. **`Steady.ends`**: while `k₀`, `k₁` are on `R`, no leader is outside, `g` does not fit to a final phase with `k₀`, and the band holds, the run is open for less than `n (2 N + 31)`
   epochs.  **`steady_of_sent_ends`**: the same from the state `Sent` on.
10. **`no_outside`**, **`below_of_sent_ends`**: while `k₀` rests on `R` and `g` is below `R`, place and target, no leader goes outside if `N + 2` epochs are left
   (`SevenLastSent.parted_ends`).  `below_of_sent_ends` does **not** say whatever the leaders do: it asks that both leaders are not outside at `s` (`hl`, `hl'`), that `k₀` rests on `R` and that `g` is below `R`, place and target, up to `T'`.  So that hypothesis of `steady_of_sent_ends` is only needed at its first time.

## Status

`D` is `Duo` (an admitted run of an even team with its two leaders), `O` is `Opn` (`D`, a frame at the start, and the start is not over up to `T`).

| Statement | Hypotheses | Status |
|---|---|---|
| `good_service` | `Team`; `p` leads and is not above `R`; `k₀ ≠ k₁` of one half on `R`; two followers whose gaps differ by more than `1/2`; a sound view of `p` | PROVED here |
| `good_ray` | `n ≥ 5`, `Cells`, `Team`; `p` leads; places in order under `R`; a follower on `R`; one look of `p` | PROVED here |
| `nearest` | `n ≥ 6` even, `Cells`, `Team`, a base | PROVED here |
| `Held.service`, `Held.good` | `Held` on `[s, T]`, `D`, `n ≥ 6`, `s ≤ t ≤ T`, `l'` not above `R`, a good view of `l'` | PROVED here |
| `Held.falls_look` | `Held`, `O`, `s ≤ t ≤ T`, a look of a follower of the half of `l'` | PROVED here |
| `Behind.bad` | `Behind`, `Held`, `O`, `s ≤ t ≤ T`, a bad look of `l'` | PROVED here |
| `Behind.next`, `Behind.keeps`, `Falls.next`, `Falls.keeps` | `Behind` or `Falls`, `Held`, `O`, `n ≥ 6`, times in `[s, T]` | PROVED here, over time |
| `Held.behind` | `Held`, `D`, `n ≥ 6`, `s ≤ t ≤ T`, `Falls` at `t`, a good look of `l'` | PROVED here |
| `Behind.farther` | `Behind` at `t`, `Falls` at `s`, `Held`, `O`, `n ≥ 6`, a bad look at `t`, a good look later in the stretch | PROVED here, over time |
| `returns_lt` | `Falls` at `s`, `Held`, `O`, `n ≥ 6`, the good looks and a bad look between any two that follow each other | PROVED here, over time |
| `falls_of_sent` | `Sent`, `Base8`, `Nest` | PROVED here |
| `returns_of_sent` | `Sent`, `Base8`, `Nest`; up to `T'`: no leader outside, `k₀` and `k₁` on `R`, `g` at most `1/4` below `R` or within `1/4` of its row; the looks as in `returns_lt` | PROVED here, over time |
| `leaves`, `read_level`, `last_look`, `others_stay`, `ray_one` | one view, `Team`, the places of `k₀`, `k₁`; two colours for `last_look` | PROVED here |
| `Calm.ends` | `Calm` (all looks of the leaders are good) on `[s, T]`, `Lies` at `s`, `O`, `n ≥ 6`, 27 epochs | PROVED here, over time |
| `Steady.bad_in` | `Steady` on `[s, T]`, `Falls` of both leaders at `s`, `O`, `n ≥ 6`, 28 epochs | PROVED here, over time |
| `Steady.ends` | `Steady` and `Band` on `[s, T]`, `Falls` of both leaders at `s`, `O`, `n ≥ 6`, `n (2 N + 31)` epochs | PROVED here, over time |
| `steady_of_sent_ends` | `Sent`, `Base8`, `Nest`; the hypotheses of `returns_of_sent` up to `T'`; `Band` | PROVED here, over time |
| `first_outside` | `D`, a base not `0`, the leader not outside at `s`, outside at `t ≥ s` | PROVED here, over time |
| `no_outside` | `O`, `Low`, the size of `N`; the leader not outside at `s`; up to `u`: `k₀` rests on `R`, `g` below `R`, place and target; `N + 2` epochs after `u` | PROVED here, over time |
| `below_of_sent_ends` | `Sent`, `Base8`, `Nest`; **both** leaders not outside at `s`; up to `T'`: `k₀` rests on `R`, `k₁` on `R`, `g` below `R`, place and target, and at most `1/4` below `R` or within `1/4` of its row; `Band`; `N + 2` epochs after `T'` | PROVED here, over time |
| `Held`, `Steady` or `Band` for a whole start | `k₀`, `k₁` leave `R` when they are served, and `g` may be sent below its row | NOT PROVED, and false in general; hypotheses |
| What comes after a steady stretch: a leader outside while `k₀` is called or `g` is not below `R`, `k₀` or `k₁` off `R`, `g` on the way down past `k₀`'s gap, a follower out of the band | | OPEN |
| A leader strictly inside (`Sent`), or case (i): the start is over in time | | OPEN |
| `over_of_foreign` and `over_of_restStep` without `TwoBeside` for `n ≥ 8` | | OPEN |

`returns_lt` counts returns, not good looks and not epochs; `Steady.ends` counts epochs.

A search came first (doubles, not exact, `n = 8` and `10`, `g` of rank 1 and 2, guided random runs from `Begins`; evidence, not a proof).  It gave more stops to a leader that falls than
the searches of 7558 and 7571: the heights of the signal points of the other followers.  At most one return of each leader in a run was seen.  Wrong ranks were read also by the
second follower of a half, and also with `g` of rank 1.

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

namespace SevenLastInside

open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenLooseHalt (inner_of)
open SevenLastFalls (look_read)
open SevenLooseBreak (Opn)
open SevenLastMono (team_in no_home_in)
open SevenLastHeld (order_look)
open SevenRowGroups (Fol sg fol_iff at_col on_col foll_far)
open SevenSeenService (serve_of serve_notLow foll_look half_two)
open SevenGoodViews (Half away cross cross_self cross_base cross_mix cross_ray cross_far cross_down cross_down_lt far_of_cross polar)

/-! ## One good look, whatever the heights of the other robots are -/

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β R ρ : ℝ} {p k₀ k₁ i j f g : Fin n} {z : ℝ × ℝ}

/-- **Only the level `R` can be read, and only a service**: the leader `p` is not above `R`, two followers of one half are on `R`, and two followers do not fit to one final phase. -/
theorem good_service (h : Team x col e) (hp : Leads x b p) (low : (x p).2 ≤ R) (hb : Base n β) (h0 : Foll n (x k₀).1) (h1 : Foll n (x k₁).1) (o0 : Own β (x k₀).1)
    (o1 : Own β (x k₁).1) (ne : k₀ ≠ k₁) (r0 : (x k₀).2 = R) (r1 : (x k₁).2 = R) (hi : Foll n (x i).1) (hj : Foll n (x j).1)
    (apart : 1 / 2 < |gap col x R i - gap col x R j|) (hS : Snd col x p) : Service.InOrder col x x R := by
  obtain ⟨a, -, -, Ξ, hI | hF⟩ := hS
  swap
  · exfalso
    have key : ∀ {f}, Foll n (x f).1 → |gap col x Ξ f| ≤ 1 / 4 := fun {f} hf => by
      have h2 := (hF.1 _ (SevenSeenInside.mem_seenBy (a := a) (col := col) fun h' => h.not_foll hp (h' ▸ hf)) hf).1
      exact h2
    have a1 := abs_le.1 (key hi)
    have a2 := abs_le.1 (key hj)
    have e1 : gap col x R i - gap col x R j = gap col x Ξ i - gap col x Ξ j := by unfold gap rowOf row; ring
    rw [e1] at apart
    have := abs_le.2 (⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩ : -(1 / 2) ≤ gap col x Ξ i - gap col x Ξ j ∧ _ ≤ (1 / 2 : ℝ))
    linarith
  obtain ⟨S, O⟩ := serve_of h hp hI
  have rl : ∀ f, rowOf col Ξ f ≤ Ξ - 3 / 2 := fun f => by
    have : (1 : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast rk_pos (mem_palette col f)
    unfold rowOf row; linarith
  obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := S.lead b p hp
  have hhi := (h.way_facts (col := col) (Ξ := Ξ) hp.1 hf ho s0 s1).2.2.2.1
  rw [← ex] at hhi
  have at0 : ∀ {k}, Foll n (x k).1 → Own β (x k).1 → (x k).2 = R → Ξ = R ∨ (R ≤ Ξ ∧ ∃ q, Leads x β q ∧ x q = signalFor col x β Ξ k) := fun {k} hk ok rk' => by
    rcases (S.foll k hk).2 with ⟨-, h2 | h2⟩ | ⟨-, -, h2, β', q, hq, oq, h3, -⟩
    · exact .inl (by rw [← h2, rk'])
    · have := rl k; exfalso; linarith
    · obtain rfl := own_unique hq.1 hb (h.onCol hk) oq ok
      exact .inr ⟨by rw [← rk']; exact h2, q, hq, h3⟩
  have : Ξ = R := by
    rcases at0 h0 o0 r0 with h2 | ⟨-, q, hq, e1⟩
    · exact h2
    rcases at0 h1 o1 r1 with h2 | ⟨-, q', hq', e2⟩
    · exact h2
    obtain rfl := h.lead_one hq hq'
    exact absurd (h.signal_inj (Ξ := Ξ) hb h0 o0 h1 o1 zero_le_one le_rfl (by rw [onWay_one, ← e1, e2])).2 ne
  subst this
  exact ⟨.inl ⟨S, O⟩, serve_notLow h S⟩

/-- The signal point told from the column is the one told from the place. -/
theorem sg_eq (hn : 5 ≤ n) (hc : Settle.Cells x e) (hf : Fol e f) : signalFor col x b R f = sg e col b R f := by
  unfold signalFor sg; rw [at_col hn hc hf]

theorem half_of (hn : 5 ≤ n) (hc : Settle.Cells x e) (h : Team x col e) (hf : Foll n (x f).1) (ho : Own b (x f).1) : Half e b f := by
  have h1 := (fol_iff hn hc).2 (inner_of h hf)
  exact ⟨h1, by rw [← at_col hn hc h1]; exact ho⟩

theorem of_half (hn : 5 ≤ n) (hc : Settle.Cells x e) (h : Half e b f) : Inner n (x f).1 ∧ Own b (x f).1 ∧ |(x f).1 - b| = away e b f :=
  ⟨(fol_iff hn hc).1 h.1, by rw [at_col hn hc h.1]; exact h.2, by rw [at_col hn hc h.1]; rfl⟩

/-- **Where a leader is in a good view and where it goes**, with a service under `R` only: on the ray of one follower `f` of its half, outwards only if `f` is not on its row, and if the
place or the new target is off `(b, R)`, the nearer followers of the half are on their rows. -/
theorem good_ray (hn : 5 ≤ n) (hc : Settle.Cells x e) (h : Team x col e) (hp : Leads x b p) (hC : Service.InOrder col x x R) (hk : Foll n (x k₀).1) (rk0 : (x k₀).2 = R)
    (hT : Turn col x p ρ z) : ∃ f, Half e b f ∧ ∃ s s' : ℝ, 0 ≤ s ∧ 0 ≤ s' ∧ x p = partWay (b, R) (sg e col b R f) s ∧ z = partWay (b, R) (sg e col b R f) s' ∧ x p = onWay b R (signalFor col x b R f) s ∧
      s ≤ 1 ∧ s' ≤ 1 ∧ (s < s' → (x f).2 ≠ rowOf col R f) ∧ (0 < s ∨ 0 < s' → ∀ g, Half e b g → away e b g < away e b f → (x g).2 = rowOf col R g) ∧
      (s' < s → (x f).2 = rowOf col R f) := by
  have h1 := order_look h hC hT rfl
  rcases h1.1 with ⟨S, O⟩ | F
  swap
  · exfalso
    have h3 := (abs_le.1 (F.foll k₀ hk).2.1).2
    unfold gap at h3
    have : (1 : ℝ) ≤ rk (palette col) (col k₀) := by exact_mod_cast rk_pos (mem_palette col k₀)
    unfold rowOf row at h3
    linarith
  obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', e1, e2, h2, h3⟩ := S.lead b p hp
  rw [Function.update_self] at e2
  have hH := half_of hn hc h hf ho
  have es := sg_eq (col := col) (b := b) (R := R) hn hc hH.1
  refine ⟨f, hH, s, s', s0, s0', by rw [e1, es]; rfl, by rw [e2, es]; rfl, e1, s1, s1', h2, fun hpos g hg lt => ?_, h3⟩
  obtain ⟨g1, g2, g3⟩ := of_half hn hc hg
  obtain ⟨O1, O2⟩ := O b p hp
  have lt' : |(x g).1 - b| < |(x f).1 - b| := by rw [g3, (of_half hn hc hH).2.2]; exact lt
  rcases hpos with hs | hs
  · exact O1 f hf ho s hs s1 e1 g g1.foll g2 lt'
  · exact O2 f hf ho s' hs s1' (by rw [Function.update_self]; exact e2) g g1.foll g2 lt'

/-- A half has a nearest follower. -/
theorem nearest (hn : 6 ≤ n) (hodd : ¬ Odd n) (hc : Settle.Cells x e) (h : Team x col e) (hb : Base n b) :
    ∃ f, Half e b f ∧ ∀ g, Half e b g → ¬ away e b g < away e b f := by
  obtain ⟨g₁, h1⟩ := Finset.card_pos.1 (by have := half_two h hodd hn hb; omega : 0 < (SevenSeenService.halfOf x b).card)
  obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 h1
  obtain ⟨f, h4, h5⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Half e b f) (fun f => away e b f)
    ⟨g₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, half_of (by omega) hc h h2 h3⟩⟩
  exact ⟨f, (Finset.mem_filter.1 h4).2, fun g hg => not_lt.2 (h5 g (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩))⟩

end view

/-! ## The run from a time `s` -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β R : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k₀ k₁ f g : Fin w.1.n} {s t t' T : ℕ}

/-- A follower that looks gets no target above its place, if two others do not fit to one final phase. -/
theorem fall_of {j k : Fin w.1.n} (O : Opn r α c e b b' l l' T) (h2 : t ≤ T) (z1 : offs b (plc r α c t l).1 ≤ 0) (z2 : offs b' (plc r α c t l').1 ≤ 0)
    (hg : Inner w.1.n (plc r α c t g).1) (hl : r.Looks t g) (hj : j ≠ g) (hk : k ≠ g) (ij : Inner w.1.n (plc r α c t j).1) (ik : Inner w.1.n (plc r α c t k).1)
    (ap : 1 / 2 < |gap w.1.col (plc r α c t) R j - gap w.1.col (plc r α c t) R k|) : (tgt r α c (t + 1) g).2 ≤ (plc r α c t g).2 := by
  have D := O.duo
  have tm := team_in D z1 z2
  obtain ⟨-, -, hT⟩ := D.look hl
  rcases foll_look tm (O.no_wait h2) (no_home_in D z1 z2) hg.foll hT with h | h | ⟨_, _, -, -, _, _, -, -, -, -, -, -, h⟩
  · rw [h]
  · rcases look_read tm D.even hg.foll hT h with h | ⟨a, X, V, -⟩
    · rw [h]
    · exfalso
      have a1 := abs_le.1 (V.others j hj ij.foll).1
      have a2 := abs_le.1 (V.others k hk ik.foll).1
      have e1 : gap w.1.col (plc r α c t) R j - gap w.1.col (plc r α c t) R k = gap w.1.col (plc r α c t) X j - gap w.1.col (plc r α c t) X k := by unfold gap rowOf row; ring
      rw [e1] at ap
      rcases lt_abs.1 ap with h | h
      · linarith [a1.2, a2.1]
      · linarith [a1.1, a2.2]
  · exact h

/-- A move keeps this: the target is not above the place, or both are within `1/4` of `R`. -/
theorem fall_mix {y y' γ : ℝ} (b0 : 0 ≤ γ) (b1 : γ ≤ 1) (h : y' ≤ y ∨ (|y - R| ≤ 1 / 4 ∧ |y' - R| ≤ 1 / 4)) :
    y' ≤ y + γ * (y' - y) ∨ (|y + γ * (y' - y) - R| ≤ 1 / 4 ∧ |y' - R| ≤ 1 / 4) := by
  rcases h with h | ⟨h, h'⟩
  · left
    nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)]
  · right
    refine ⟨?_, h'⟩
    obtain ⟨p1, p2⟩ := abs_le.1 h
    obtain ⟨q1, q2⟩ := abs_le.1 h'
    exact abs_le.2 ⟨by nlinarith [mul_nonneg (sub_nonneg.2 b1) (by linarith : 0 ≤ y - R + 1 / 4), mul_nonneg b0 (by linarith : 0 ≤ y' - R + 1 / 4)],
      by nlinarith [mul_nonneg (sub_nonneg.2 b1) (by linarith : 0 ≤ 1 / 4 - (y - R)), mul_nonneg b0 (by linarith : 0 ≤ 1 / 4 - (y' - R))]⟩

/-- **What is assumed of the stretch from `s` to `T`**: no leader is outside; `k₀` and `k₁`, two followers of one half `β`, are on `R`; two followers do not fit to one final phase; and
a follower of the half of `b'` that looks gets no target above its place, unless both are within `1/4` of `R`. -/
structure Held (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' β : ℝ) (l l' k₀ k₁ : Fin w.1.n) (R : ℝ) (s T : ℕ) : Prop where
  inl : ∀ t, s ≤ t → t ≤ T → offs b (plc r α c t l).1 ≤ 0
  inr : ∀ t, s ≤ t → t ≤ T → offs b' (plc r α c t l').1 ≤ 0
  base : Base w.1.n β
  i0 : ∀ t, Inner w.1.n (plc r α c t k₀).1
  i1 : ∀ t, Inner w.1.n (plc r α c t k₁).1
  o0 : ∀ t, Own β (plc r α c t k₀).1
  o1 : ∀ t, Own β (plc r α c t k₁).1
  ne : k₀ ≠ k₁
  r0 : ∀ t, s ≤ t → t ≤ T → (plc r α c t k₀).2 = R
  r1 : ∀ t, s ≤ t → t ≤ T → (plc r α c t k₁).2 = R
  apart : ∀ t, s ≤ t → t ≤ T → ∃ j k, Inner w.1.n (plc r α c t j).1 ∧ Inner w.1.n (plc r α c t k).1 ∧ 1 / 2 < |gap w.1.col (plc r α c t) R j - gap w.1.col (plc r α c t) R k|
  fall : ∀ t, s ≤ t → t ≤ T → ∀ i, Inner w.1.n (plc r α c t i).1 → Own b' (plc r α c t i).1 → r.Looks t i →
    (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∨ (|(plc r α c t i).2 - R| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - R| ≤ 1 / 4)

/-- **The leader `l'` is not above the ray of `f`**, place and target, and the followers of its half that are nearer than `f` are not above their rows. -/
structure Behind (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l' : Fin w.1.n) (R : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop where
  half : Half e b' f
  low : (plc r α c t l').2 ≤ R ∧ (tgt r α c t l').2 ≤ R
  ray : 0 ≤ cross e w.1.col b' R f (plc r α c t l') ∧ 0 ≤ cross e w.1.col b' R f (tgt r α c t l')
  near : ∀ g, Half e b' g → away e b' g < away e b' f → (plc r α c t g).2 ≤ rowOf w.1.col R g ∧ (tgt r α c t g).2 ≤ rowOf w.1.col R g

/-- A good look: `l'` looks, and its view is sound. -/
def GoodAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop := r.Looks t l' ∧ Snd w.1.col (plc r α c t) l'

/-- A bad look: `l'` looks, and its view is not sound. -/
def BadAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop := r.Looks t l' ∧ ¬ Snd w.1.col (plc r α c t) l'

theorem Held.team (W : Held r α c b b' β l l' k₀ k₁ R s T) (D : Duo r α c e b b' l l') (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e :=
  team_in D (W.inl t h1 h2) (W.inr t h1 h2)

theorem Held.service (W : Held r α c b b' β l l' k₀ k₁ R s T) (D : Duo r α c e b b' l l') (_n6 : 6 ≤ w.1.n) (h1 : s ≤ t) (h2 : t ≤ T) (low : (plc r α c t l').2 ≤ R)
    (hG : Snd w.1.col (plc r α c t) l') : Service.InOrder w.1.col (plc r α c t) (plc r α c t) R := by
  have tm := W.team D h1 h2
  obtain ⟨j, k, hj, hk, ap⟩ := W.apart t h1 h2
  exact good_service tm (D.lead' t) low W.base (W.i0 t).foll (W.i1 t).foll (W.o0 t) (W.o1 t) W.ne (W.r0 t h1 h2) (W.r1 t h1 h2) hj.foll hk.foll ap hG

/-- **What a good look of `l'` does**, as `good_ray`. -/
theorem Held.good (W : Held r α c b b' β l l' k₀ k₁ R s T) (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (h1 : s ≤ t) (h2 : t ≤ T) (low : (plc r α c t l').2 ≤ R)
    (hG : GoodAt r α c l' t) : ∃ f, Half e b' f ∧ ∃ s s' : ℝ, 0 ≤ s ∧ 0 ≤ s' ∧ plc r α c t l' = partWay (b', R) (sg e w.1.col b' R f) s ∧
      tgt r α c (t + 1) l' = partWay (b', R) (sg e w.1.col b' R f) s' ∧ (s < s' → (plc r α c t f).2 ≠ rowOf w.1.col R f) ∧ (tgt r α c (t + 1) l').2 ≤ R ∧
      (0 < s ∨ 0 < s' → ∀ g, Half e b' g → away e b' g < away e b' f → (plc r α c t g).2 = rowOf w.1.col R g) := by
  have tm := W.team D h1 h2
  obtain ⟨f, hf, u, u', u0, u0', e1, e2, -, -, -, m, n, -⟩ := good_ray D.n5 (D.cells t) tm (D.lead' t) (W.service D n6 h1 h2 low hG.2) (W.i0 t).foll (W.r0 t h1 h2) (D.look hG.1).2.2
  refine ⟨f, hf, u, u', u0, u0', e1, e2, m, ?_, n⟩
  have := (SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even (D.lead' t).1 hf.1 hf.2).2.1
  rw [e2]
  show R + u' * ((sg e w.1.col b' R f).2 - R) ≤ R
  nlinarith

/-- **A follower of the half of `l'` gets no target above its place**, unless both are within `1/4` of `R`. -/
theorem Held.falls_look (W : Held r α c b b' β l l' k₀ k₁ R s T) (O : Opn r α c e b b' l l' T) (h1 : s ≤ t) (h2 : t ≤ T) (hg : Half e b' g) (hl : r.Looks t g) :
    (tgt r α c (t + 1) g).2 ≤ (plc r α c t g).2 ∨ (|(plc r α c t g).2 - R| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) g).2 - R| ≤ 1 / 4) := by
  obtain ⟨g1, g2, -⟩ := of_half O.duo.n5 (O.duo.cells t) hg
  exact W.fall t h1 h2 g g1 g2 hl

theorem mix_le {a b q s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (ha : a ≤ q) (hb : b ≤ q) : a + s * (b - a) ≤ q := by
  nlinarith [mul_nonneg s0 (sub_nonneg.2 hb), mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 ha)]

/-- **A bad look sends `l'` strictly beyond the ray.** -/
theorem Behind.bad (B : Behind r α c b' e l' R f t) (W : Held r α c b b' β l l' k₀ k₁ R s T) (O : Opn r α c e b b' l l' T) (h1 : s ≤ t) (h2 : t ≤ T) (hb : BadAt r α c l' t) :
    (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 ∧ 0 < cross e w.1.col b' R f (tgt r α c (t + 1) l') := by
  have D := O.duo
  have hH := no_home_in D (W.inl t h1 h2) (W.inr t h1 h2)
  obtain ⟨m1, m2⟩ := D.bad_mono hb.1 ⟨hH, hb.2⟩
  refine ⟨m2, cross_down_lt D.n5 D.even (D.lead' t).1 B.half B.low.1 B.ray.1 m1 m2 fun _ hz => ?_⟩
  obtain ⟨L, -, -, o₁, h₁, γ, b0, b1, hA, e1, e2, hd⟩ := O.bad_look h2 hb.1 hH hb.2
  have in' := W.inr t h1 h2
  have hγ : γ = 1 := by
    rcases hd with h | h
    · exact h
    · rw [hz, sub_self, sub_self] at h
      have := pow_pos D.step_pos 2
      linarith
  rw [hz, hγ] at e1 e2
  rcases hA with ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -, h'⟩ <;> linarith

/-- **One event keeps the state.** -/
theorem Behind.next (B : Behind r α c b' e l' R f t) (W : Held r α c b b' β l l' k₀ k₁ R s T) (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (h1 : s ≤ t) (h2 : t ≤ T) :
    Behind r α c b' e l' R f (t + 1) := by
  have D := O.duo
  have hb := (D.lead' t).1
  refine ⟨B.half, ?_, ?_, fun g hg lt => ?_⟩
  · rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e1, e2]; exact ⟨mix_le b0 b1 B.low.1 B.low.2, B.low.2⟩
    · rw [e2]; refine ⟨B.low.1, ?_⟩
      by_cases hG : Snd w.1.col (plc r α c t) l'
      · obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := W.good D n6 h1 h2 B.low.1 ⟨hl, hG⟩
        exact h
      · exact (B.bad W O h1 h2 ⟨hl, hG⟩).1.trans B.low.1
  · rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e1, e2, cross_mix D.b0']
      exact ⟨by nlinarith [mul_nonneg b0 B.ray.2, mul_nonneg (sub_nonneg.2 b1) B.ray.1], B.ray.2⟩
    · rw [e2]; refine ⟨B.ray.1, ?_⟩
      by_cases hG : Snd w.1.col (plc r α c t) l'
      swap
      · exact (B.bad W O h1 h2 ⟨hl, hG⟩).2.le
      obtain ⟨h, hh, u, u', u0, u0', p1, p2, m1, -, m2⟩ := W.good D n6 h1 h2 B.low.1 ⟨hl, hG⟩
      rw [p2, cross_ray D.b0']
      rcases u0'.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      refine mul_nonneg u0' (SevenGoodViews.cross_notNear D.n5 D.even hb B.half hh fun lt => ?_)
      -- `h` is nearer than `f`, so it is not above its row; the place is not above the ray of `f`, so it is `(b', R)`
      have q0 := B.ray.1
      rw [p1, cross_ray D.b0'] at q0
      have q1 := cross_far (col := w.1.col) (Ξ := R) D.n5 D.even hb hh B.half lt
      rw [SevenGoodViews.cross_swap] at q1
      have uz : u = 0 := by
        rcases u0.eq_or_lt with h | h
        · exact h.symm
        · nlinarith [mul_pos h (neg_pos.2 (neg_pos.1 q1))]
      have ne := m1 (by rw [uz]; exact h0)
      have le := (B.near h hh lt).1
      -- a follower of a service is not below its row
      have tm := W.team D h1 h2
      have hS := W.service D n6 h1 h2 B.low.1 hG
      have hf := (of_half D.n5 (D.cells t) hh).1.foll
      have rl : rowOf w.1.col R h ≤ (plc r α c t h).2 := by
        rcases hS.1 with ⟨S, -⟩ | F
        · rcases (S.foll h hf).2 with ⟨-, h3 | h3⟩ | ⟨h3, -⟩
          · rw [h3]; linarith [rowOf_le w.1.col R h]
          · exact h3.ge
          · exact h3
        · exfalso
          have h3 := (abs_le.1 (F.foll k₀ (W.i0 t).foll).2.1).2
          unfold gap at h3
          have : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col k₀) := by exact_mod_cast rk_pos (mem_palette w.1.col k₀)
          rw [W.r0 t h1 h2] at h3
          unfold rowOf row at h3
          linarith
      exact ne (le_antisymm le rl)
  · obtain ⟨n1, n2⟩ := B.near g hg lt
    rcases D.one t g with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e1, e2]; exact ⟨mix_le b0 b1 n1 n2, n2⟩
    · rw [e2]
      rcases W.falls_look O h1 h2 hg hl with h | ⟨h, -⟩
      · exact ⟨n1, h.trans n1⟩
      · linarith [(abs_le.1 h).1, rowOf_le w.1.col R g]

theorem Behind.keeps (B : Behind r α c b' e l' R f t) (W : Held r α c b b' β l l' k₀ k₁ R s T) (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (h1 : s ≤ t) (h : t ≤ t') (h2 : t' ≤ T) :
    Behind r α c b' e l' R f t' := by
  induction t', h using Nat.le_induction with
  | base => exact B
  | succ q hq ih => exact (ih (by omega)).next W O n6 (by omega) (by omega)

/-- The leader `l'` is not above `R`, place and target, and no follower of its half has a target above its place, unless both are within `1/4` of `R`. -/
structure Falls (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l' : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop where
  low : (plc r α c t l').2 ≤ R ∧ (tgt r α c t l').2 ≤ R
  foll : ∀ g, Half e b' g → (tgt r α c t g).2 ≤ (plc r α c t g).2 ∨ (|(plc r α c t g).2 - R| ≤ 1 / 4 ∧ |(tgt r α c t g).2 - R| ≤ 1 / 4)

theorem Falls.next (F : Falls r α c b' e l' R t) (W : Held r α c b b' β l l' k₀ k₁ R s T) (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (h1 : s ≤ t) (h2 : t ≤ T) :
    Falls r α c b' e l' R (t + 1) := by
  have D := O.duo
  refine ⟨?_, fun g hg => ?_⟩
  · rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e1, e2]; exact ⟨mix_le b0 b1 F.low.1 F.low.2, F.low.2⟩
    · rw [e2]; refine ⟨F.low.1, ?_⟩
      by_cases hG : Snd w.1.col (plc r α c t) l'
      · obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := W.good D n6 h1 h2 F.low.1 ⟨hl, hG⟩
        exact h
      · exact (D.bad_mono hl ⟨no_home_in D (W.inl t h1 h2) (W.inr t h1 h2), hG⟩).2.trans F.low.1
  · have h := F.foll g hg
    rcases D.one t g with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e1, e2]; exact fall_mix b0 b1 h
    · rw [e2]; exact W.falls_look O h1 h2 hg hl

theorem Falls.keeps (F : Falls r α c b' e l' R s) (W : Held r α c b b' β l l' k₀ k₁ R s T) (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (h1 : s ≤ t) (h2 : t ≤ T) :
    Falls r α c b' e l' R t := by
  induction t, h1 using Nat.le_induction with
  | base => exact F
  | succ q hq ih => exact (ih (by omega)).next W O n6 hq (by omega)

/-- On the ray of `f`, off `(b', R)`, the leader `l'` is `Behind` this ray when it looks. -/
theorem Falls.on_ray {u : ℝ} (F : Falls r α c b' e l' R t) (D : Duo r α c e b b' l l') (et : tgt r α c t l' = plc r α c t l') (hf : Half e b' f)
    (p : plc r α c t l' = partWay (b', R) (sg e w.1.col b' R f) u) (hr : ∀ g, Half e b' g → away e b' g < away e b' f → (plc r α c t g).2 = rowOf w.1.col R g) :
    Behind r α c b' e l' R f t := by
  refine ⟨hf, F.low, ?_, fun g hg lt => ⟨(hr g hg lt).le, ?_⟩⟩
  swap
  · rcases F.foll g hg with h | ⟨h, -⟩
    · exact h.trans (hr g hg lt).le
    · linarith [(abs_le.1 h).1, rowOf_le w.1.col R g, hr g hg lt]
  rw [et, p, cross_ray D.b0', cross_self, mul_zero]; exact ⟨le_rfl, le_rfl⟩

/-- **From every good look on**, `l'` is not above the ray of some follower. -/
theorem Held.behind (W : Held r α c b b' β l l' k₀ k₁ R s T) (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (h1 : s ≤ t) (h2 : t ≤ T) (F : Falls r α c b' e l' R t)
    (hG : GoodAt r α c l' t) : ∃ f, Behind r α c b' e l' R f t := by
  obtain ⟨f, hf, u, _, u0, _, p1, _, _, _, m2⟩ := W.good D n6 h1 h2 F.low.1 hG
  have et := (D.look hG.1).1
  rcases u0.eq_or_lt with h0 | h0
  · obtain ⟨f₀, h3, h4⟩ := nearest n6 D.even (D.cells t) (W.team D h1 h2) (D.lead' t).1
    refine ⟨f₀, h3, F.low, ?_, fun g hg lt => absurd lt (h4 g hg)⟩
    rw [et, p1, ← h0, cross_ray D.b0', zero_mul]; exact ⟨le_rfl, le_rfl⟩
  · exact ⟨f, F.on_ray D et hf p1 (m2 (.inl h0))⟩

/-- **The return is strictly farther, from a time `s` on.**  Let `l'` be behind the ray of `f`, and look at `t` in a bad view.  If it has a good look at `t' > t`, then at its first good
look after `t` it is on the ray of a follower `f'` that is strictly farther than `f`, off `(b', R)`, and from then on it is behind the ray of `f'`. -/
theorem Behind.farther (B : Behind r α c b' e l' R f t) (F : Falls r α c b' e l' R s) (W : Held r α c b b' β l l' k₀ k₁ R s T) (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n)
    (h1 : s ≤ t) (hb : BadAt r α c l' t) (lt : t < t') (h2 : t' ≤ T) (hG : GoodAt r α c l' t') :
    ∃ f' v, away e b' f < away e b' f' ∧ t < v ∧ v ≤ t' ∧ GoodAt r α c l' v ∧ Behind r α c b' e l' R f' v ∧
      ∃ u : ℝ, 0 < u ∧ plc r α c v l' = partWay (b', R) (sg e w.1.col b' R f') u := by
  have D := O.duo
  have hex : ∃ v, t < v ∧ v ≤ t' ∧ GoodAt r α c l' v := ⟨t', lt, le_rfl, hG⟩
  obtain ⟨⟨v1, v2, v3⟩, hmin⟩ := And.intro (Nat.find_spec hex) (fun q (hq : q < Nat.find hex) => Nat.find_min hex hq)
  generalize Nat.find hex = v at v1 v2 v3 hmin
  have all : ∀ q, t + 1 ≤ q → q ≤ v → 0 < cross e w.1.col b' R f (tgt r α c q l') := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => exact fun _ => (B.bad W O h1 (by omega) hb).2
    | succ q hq ih =>
      intro h
      rcases D.one q l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, -, -⟩
      · rw [e2]; exact ih (by omega)
      · exact ((B.keeps W O n6 h1 (by omega) (by omega)).bad W O (by omega) (by omega) ⟨hl, fun h' => hmin q (by omega) ⟨by omega, by omega, hl, h'⟩⟩).2
  have hv := all v v1 le_rfl
  have et := (D.look v3.1).1
  have Fv := F.keeps W O n6 (by omega : s ≤ v) (by omega)
  obtain ⟨f', hf', u, _, u0, _, p1, _, _, _, m2⟩ := W.good D n6 (by omega) (by omega) Fv.low.1 v3
  rw [et, p1, cross_ray D.b0'] at hv
  have up : 0 < u := lt_of_le_of_ne u0 fun h => by rw [← h, zero_mul] at hv; exact lt_irrefl _ hv
  exact ⟨f', v, far_of_cross D.n5 D.even (D.lead' t).1 B.half hf' (pos_of_mul_pos_right hv u0), v1, v2, v3, Fv.on_ray D et hf' p1 (m2 (.inl up)), u, up, p1⟩

/-- **The number of returns is bounded from any time on.**  If `l'` has good looks at `u 0 < u 1 < … < u m` in the stretch, and a bad look between any two that follow each other, then
`2 (m + 1) < n`: fewer than `n / 2 - 1` returns, whatever the followers' colours are and whatever the run did before `s`. -/
theorem returns_lt (F : Falls r α c b' e l' R s) (W : Held r α c b b' β l l' k₀ k₁ R s T) (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) {u : ℕ → ℕ} {m : ℕ}
    (hu : ∀ i ≤ m, s ≤ u i ∧ u i ≤ T ∧ GoodAt r α c l' (u i)) (hb : ∀ i < m, ∃ q, u i ≤ q ∧ q < u (i + 1) ∧ BadAt r α c l' q) : 2 * (m + 1) < w.1.n := by
  have D := O.duo
  have key : ∀ i ≤ m, ∃ f, Behind r α c b' e l' R f (u i) ∧ (i : ℝ) + 1 ≤ away e b' f := by
    intro i
    induction i with
    | zero =>
      intro h
      obtain ⟨a1, a2, a3⟩ := hu 0 h
      obtain ⟨f, B⟩ := W.behind D n6 a1 a2 (F.keeps W O n6 a1 a2) a3
      obtain ⟨k, k1, -, k2, -⟩ := polar (col := w.1.col) (Ξ := R) D.n5 D.even (D.lead' 0).1 B.half
      exact ⟨f, B, by rw [k2]; have : (1 : ℝ) ≤ k := by exact_mod_cast k1
                      push_cast; linarith⟩
    | succ i ih =>
      intro h
      obtain ⟨f, B, hf⟩ := ih (by omega)
      obtain ⟨q, q1, q2, q3⟩ := hb i (by omega)
      obtain ⟨a1, -, -⟩ := hu i (by omega)
      obtain ⟨c1, c2, c3⟩ := hu (i + 1) h
      obtain ⟨f', v, lt, v1, v2, -, B', -⟩ := (B.keeps W O n6 a1 q1 (by omega)).farther F W O n6 (by omega) q3 q2 c2 c3
      obtain ⟨k, -, -, k2, -⟩ := polar (col := w.1.col) (Ξ := R) D.n5 D.even (D.lead' 0).1 B.half
      obtain ⟨k', -, -, k2', -⟩ := polar (col := w.1.col) (Ξ := R) D.n5 D.even (D.lead' 0).1 B'.half
      refine ⟨f', B'.keeps W O n6 (by omega) v2 c2, ?_⟩
      rw [k2, k2'] at lt
      rw [k2] at hf
      rw [k2']
      have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast lt
      push_cast; linarith
  obtain ⟨f, B, hf⟩ := key m le_rfl
  obtain ⟨k, -, k1, k2, -⟩ := polar (col := w.1.col) (Ξ := R) D.n5 D.even (D.lead' 0).1 B.half
  rw [k2] at hf
  have : m + 1 ≤ k := by exact_mod_cast hf
  omega

/-! ## The state `Sent` gives the hypotheses -/

/-- `g` and `k` of different ranks do not fit to one final phase while `k` is on `R`, and `g` is at most `1/4` below `R` or within `1/4` of its row. -/
theorem apart_of {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {g k : Fin n} (hc : col k ≠ col g) (hk : (x k).2 = R)
    (h : |(x g).2 - R| ≤ 1 / 4 ∨ |gap col x R g| ≤ 1 / 4) : 1 / 2 < |gap col x R g - gap col x R k| := by
  have r1 : (1 : ℝ) ≤ rk (palette col) (col k) := by exact_mod_cast rk_pos (mem_palette col k)
  have rr : 1 ≤ |(rk (palette col) (col g) : ℝ) - rk (palette col) (col k)| := by
    by_contra hlt
    exact hc (SevenLastFalls.rk_close (mem_palette col g) (mem_palette col k) (not_le.1 hlt)).symm
  have ek : gap col x R k = rk (palette col) (col k) + 1 / 2 := by unfold gap rowOf row; rw [hk]; ring
  rcases h with h | h
  · have e1 : gap col x R g - gap col x R k = ((x g).2 - R) + ((rk (palette col) (col g) : ℝ) - rk (palette col) (col k)) := by
      rw [ek]; unfold gap rowOf row; ring
    rw [e1]
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rcases le_abs.1 rr with h3 | h3
    · exact lt_abs.2 (.inl (by linarith))
    · exact lt_abs.2 (.inr (by linarith))
  · rw [ek]
    exact lt_abs.2 (.inr (by linarith [(abs_le.1 h).2]))

/-- **`Falls` holds in the state `Sent`**, for both leaders. -/
theorem falls_of_sent {a : Fin w.1.m} {H : ℝ} {N J : ℕ} {x₀ : Fin w.1.n → ℝ × ℝ} {Z : ℝ × ℝ} {u : Fin w.1.n} (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z t)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) : Falls r α c b' e l' R t ∧ Falls r α c b e l R t := by
  have D := K.O.duo
  have ll := SevenLastSent.leaders_ne D
  have k0 := (SevenLastSent.foll_ne_lead D (M.f0 t)).1
  obtain ⟨h1, h2⟩ := I.ord
  have hS : Serve w.1.col (Function.update (plc r α c t) l Z) (Function.update (tgt r α c t) l Z) R := by
    rcases h2.1 with h | F
    · exact h.1
    exfalso
    have h3 := (abs_le.1 (F.foll k₀ (by rw [Function.update_of_ne k0]; exact (M.f0 t).foll)).2.1).2
    unfold gap at h3
    rw [Function.update_of_ne k0, I.r0.1] at h3
    linarith [rowOf_le w.1.col R k₀]
  have hlead : Leads (Function.update (plc r α c t) l Z) b' l' := ⟨(D.lead' t).1, by rw [Function.update_of_ne ll]; exact (D.lead' t).2⟩
  have falls : ∀ f, Inner w.1.n (plc r α c t f).1 → (tgt r α c t f).2 ≤ (plc r α c t f).2 := fun f hi => by
    have fl := (SevenLastSent.foll_ne_lead D hi).1
    have h3 := (hS.foll f (by rw [Function.update_of_ne fl]; exact hi.foll)).2
    rw [Function.update_of_ne fl, Function.update_of_ne fl] at h3
    rcases h3 with ⟨h3, -⟩ | ⟨-, h3, -⟩
    · rw [h3]
    · exact h3
  refine ⟨⟨?_, fun f hf => .inl (falls f (of_half D.n5 (D.cells t) hf).1)⟩, ?_, fun f hf => .inl (falls f (of_half D.n5 (D.cells t) hf).1)⟩
  · obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', e1, e2, -⟩ := hS.lead b' l' hlead
    have a1 := (h1.way_facts (col := w.1.col) (Ξ := R) hlead.1 hf ho s0 s1).2.2.1
    have a2 := (h1.way_facts (col := w.1.col) (Ξ := R) hlead.1 hf ho s0' s1').2.2.1
    rw [← e1, Function.update_of_ne ll] at a1
    rw [← e2, Function.update_of_ne ll] at a2
    exact ⟨a1, a2⟩
  · have hZ : Leads (Function.update (plc r α c t) l Z) b l := by
      have hc : Settle.Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
      have := (Settle.same_lead D.n5 (D.cells t) hc (D.lead t)).2
      rw [I.aim] at this
      exact ⟨(D.lead t).1, by rw [Function.update_self]; exact this⟩
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, e1, -⟩ := hS.lead b l hZ
    have a1 := (h1.way_facts (col := w.1.col) (Ξ := R) hZ.1 hf ho s0 s1).2.2.1
    rw [← e1, Function.update_self] at a1
    obtain ⟨q, q0, q1, hq⟩ := I.ray
    rw [I.aim, hq]
    exact ⟨mix_le q0.le q1 le_rfl a1, a1⟩

/-- **From `Sent` on, few returns of the other leader.**  As long as no leader is outside, `k₀` and `k₁` are on `R`, and `g` is at most `1/4` below `R` or within `1/4` of its row, the other
leader has at most `n / 2 - 2` returns to a good view. -/
theorem returns_of_sent {a : Fin w.1.m} {H : ℝ} {N J : ℕ} {x₀ : Fin w.1.n → ℝ × ℝ} {Z : ℝ × ℝ} {z : Fin w.1.n} {T' : ℕ} (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ z) (hT : T' ≤ T)
    (inl : ∀ t, s ≤ t → t ≤ T' → offs b (plc r α c t l).1 ≤ 0) (inr : ∀ t, s ≤ t → t ≤ T' → offs b' (plc r α c t l').1 ≤ 0)
    (r0 : ∀ t, s ≤ t → t ≤ T' → (plc r α c t k₀).2 = R ∧ (plc r α c t k₁).2 = R)
    (hg : ∀ t, s ≤ t → t ≤ T' → |(plc r α c t g).2 - R| ≤ 1 / 4 ∨ |gap w.1.col (plc r α c t) R g| ≤ 1 / 4) {u : ℕ → ℕ} {m : ℕ}
    (hu : ∀ i ≤ m, s ≤ u i ∧ u i ≤ T' ∧ GoodAt r α c l' (u i)) (hb : ∀ i < m, ∃ q, u i ≤ q ∧ q < u (i + 1) ∧ BadAt r α c l' q) : 2 * (m + 1) < w.1.n := by
  have D := K.O.duo
  have O' : Opn r α c e b b' l l' T' := ⟨D, K.O.frame, fun t ht => K.O.opn t (ht.trans hT)⟩
  have W : Held r α c b b' b l l' k₀ k₁ R s T' := by
    refine ⟨inl, inr, (D.lead 0).1, M.f0, M.f1, M.o0, M.o1, fun h => ?_, fun t h1 h2 => (r0 t h1 h2).1, fun t h1 h2 => (r0 t h1 h2).2, fun t h1 h2 => ?_, fun t h1 h2 i hi ho hl => ?_⟩
    · have := M.lt 0
      rw [h] at this; exact lt_irrefl _ this
    · exact ⟨g, k₀, M.fg t, M.f0 t, apart_of (by rw [K.one k₀ M.n0 (M.f0 0)]; exact K.ne) (r0 t h1 h2).1 (hg t h1 h2)⟩
    · have tm := team_in D (inl t h1 h2) (inr t h1 h2)
      have off : ∀ {k}, Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → k ≠ i := fun {k} hk ok h => by
        subst h; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hk.foll) ok ho)
      exact .inl (fall_of O' h2 (inl t h1 h2) (inr t h1 h2) hi hl (off (M.fg t) (M.og t)) (off (M.f0 t) (M.o0 t)) (M.fg t) (M.f0 t)
        (apart_of (by rw [K.one k₀ M.n0 (M.f0 0)]; exact K.ne) (r0 t h1 h2).1 (hg t h1 h2)))
  exact returns_lt (falls_of_sent I K M).1 W O' (by have := K.n8; omega) hu hb

/-! ## A stretch with good views only -/

section calm

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b R X ρ u s : ℝ} {p k₀ k₁ i j f g : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- Two followers that do not fit to one final phase: no final phase is seen by a leader, whatever own colour it takes. -/
theorem no_final (h : Team x col e) (hp : Leads x b p) (hi : Foll n (x i).1) (hj : Foll n (x j).1) (apart : 1 / 2 < |gap col x R i - gap col x R j|) :
    ¬ ∃ a ∈ palette col, ∃ Ξ, InFinal n (palette col) (SevenSeenInside.seenBy col x p a) Ξ := by
  rintro ⟨a, -, Ξ, hF⟩
  have key : ∀ {f}, Foll n (x f).1 → |gap col x Ξ f| ≤ 1 / 4 := fun {f} hf => by
    have h2 := (hF.1 _ (SevenSeenInside.mem_seenBy (a := a) (col := col) fun h' => h.not_foll hp (h' ▸ hf)) hf).1
    exact h2
  have a1 := abs_le.1 (key hi)
  have a2 := abs_le.1 (key hj)
  have e1 : gap col x R i - gap col x R j = gap col x Ξ i - gap col x Ξ j := by unfold gap rowOf row; ring
  rw [e1] at apart
  rcases lt_abs.1 apart with h | h <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- **A leader at home that still has a follower to serve really leaves**: at `(b, R)`, in a service under `R`, with a follower of its half off its row, its new target is not its place. -/
theorem leaves (h : Team x col e) (hC : Service.InOrder col x x R) (hp : Leads x b p) (home : x p = (b, R)) (hk : Foll n (x k₀).1) (rk0 : (x k₀).2 = R)
    (hi : Foll n (x i).1) (oi : Own b (x i).1) (off : (x i).2 ≠ rowOf col R i) (hρ : 0 < ρ) (hT : Turn col x p ρ z) : z ≠ x p := by
  have S : Serve col x x R := by
    rcases hC.1 with ⟨S, -⟩ | F
    · exact S
    · exfalso
      have h3 := (abs_le.1 (F.foll k₀ hk).2.1).2
      unfold gap at h3
      rw [rk0] at h3
      linarith [rowOf_le col R k₀]
  obtain ⟨Q, σ, β, t, -, hQ, hs, -, -, hz, hd⟩ := hT
  have hT' := Service.team_shift h (x p).2
  have hO' := Service.inOrder_shift (x p).2 hC
  have h0 : (lower (x p).2 x p).2 = 0 := sub_self _
  have h3 := (Service.look_same hT' hO' hQ h0).1 ((look_six hT' hO' hQ h0).1 hs)
  have x1 : (x p).1 = b := by rw [home]
  have x2 : (x p).2 = R := by rw [home]
  have hpo := (Service.offRow_shift (col := col) (x := x) (Ξ := R) (x p).2 i).2 ⟨hi, off⟩
  have ne : i ≠ p := fun h' => h.not_foll hp (h' ▸ hi)
  have tn : t.1 ≠ (x p).1 := by
    rcases h3 with ⟨hin, -⟩ | ⟨-, b', hb', hw', h3⟩
    · exact absurd hp.2 (hin b hp.1)
    have eb := wide_unique h.n5 hb' hp.1 hw' hp.2
    rw [eb] at h3
    rcases Service.leader_go hT' (serve_shift (x p).2 S) hQ h0 ⟨i, hpo⟩ (show Leads (lower (x p).2 x) b p from hp) h3 with
      ⟨-, g, hg⟩ | ⟨-, ⟨-, q, hq, hqt, -, rfl⟩ | ⟨hno, -⟩⟩ | ⟨hnb, -⟩
    · exfalso
      obtain ⟨g1, g2, -, -, g3⟩ := (Service.obeys_shift _).1 hg
      exact SevenMixed.sig_off hp.1 (h.onCol g1) g2 g1 (rk_pos (mem_palette col g)) (rk_le _ _) ((congrArg Prod.fst g3).symm.trans x1)
    · obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
      rw [x1]
      exact SevenMixed.sig_off hp.1 (h.onCol (j := g) hqt.1) hqt.2.1 hqt.1 (rk_pos (mem_palette col g)) (rk_le _ _)
    · exact absurd ⟨_, hQ.mem ne, hpo.1, oi, hpo.2⟩ hno
    · exact absurd ⟨x1, by rw [x2, sub_self]⟩ hnb
  intro hzx
  rcases hd with h1 | h1
  · rw [h1] at hz
    have e1 : (x p).1 + 1 * (t.1 - (x p).1) = (x p).1 := congrArg Prod.fst (hz.symm.trans hzx)
    exact tn (by linarith)
  · have h2 : Service.sqDist (x p) (x p) = 0 := by unfold Service.sqDist; ring
    rw [hzx, h2] at h1
    linarith [pow_pos hρ 2]

/-- **The level that `g` reads while `k₀` and `k₁`, two followers of one half and one colour, are on `R`** is the one for which `R` is the row of this colour: they have the same
gap, and only the closest follower of a colour is ever off its row. -/
theorem read_level (h : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (f0 : Foll n (x k₀).1) (f1 : Foll n (x k₁).1) (o0 : Own b (x k₀).1) (o1 : Own b (x k₁).1) (n0 : k₀ ≠ g)
    (n1 : k₁ ≠ g) (ne : k₀ ≠ k₁) (r0 : (x k₀).2 = R) (r1 : (x k₁).2 = R) (ck : col k₁ = col k₀) (V : SevenLastFalls.Views col x g a X) :
    X = R + rk (palette col) (col k₀) + 1 / 2 := by
  have g0 : gap col x X k₀ = R + rk (palette col) (col k₀) + 1 / 2 - X := by rw [SevenLastFalls.gap_eq, r0]
  have g1 : gap col x X k₁ = R + rk (palette col) (col k₀) + 1 / 2 - X := by rw [SevenLastFalls.gap_eq, r1, ck]
  by_contra hne
  have G : R + rk (palette col) (col k₀) + 1 / 2 - X ≠ 0 := fun h' => hne (by linarith)
  obtain ⟨β, q, hq, -, t0, c0, -⟩ := (V.others k₀ n0 f0).2 (by rw [g0]; exact G)
  obtain ⟨β', q', hq', -, t1, c1, -⟩ := (V.others k₁ n1 f1).2 (by rw [g1]; exact G)
  rw [g0] at t0
  rw [g1] at t1
  have eb : β = β' := by
    rcases t0 with ⟨s0, t0⟩ | ⟨s0, t0⟩ <;> rcases t1 with ⟨s1, t1⟩ | ⟨s1, t1⟩
    · exact (own_unique hq.1 hb (h.onCol f0) t0 o0).trans (own_unique hb hq'.1 (h.onCol f1) o1 t1)
    · linarith
    · linarith
    · by_contra hbb
      have o2 : Own β' (x k₀).1 := by
        by_contra o2
        exact hbb (not_own_one hq.1 hq'.1 t0 o2)
      have := own_unique hq'.1 hb (h.onCol f0) o2 o0
      exact t1 (this ▸ o1)
  subst eb
  exact ne (h.foll_inj f0 f1 (dist_one ho hq.1 (h.onCol f0) (h.onCol f1) (le_antisymm (c0 k₁ n1 f1 ck) (c1 k₀ n0 f0 ck.symm))))

/-- **One look of `g` while the leaders are on their base columns**: it stays, or its place and its new target are within `1/4` of `R`, the row of the other colour. -/
theorem last_look (h : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (f0 : Foll n (x k₀).1) (f1 : Foll n (x k₁).1) (o0 : Own b (x k₀).1) (o1 : Own b (x k₁).1) (n0 : k₀ ≠ g)
    (n1 : k₁ ≠ g) (ne : k₀ ≠ k₁) (r0 : (x k₀).2 = R) (r1 : (x k₁).2 = R) (ck : col k₁ = col k₀) (two : ∀ i, col i = col k₀ ∨ col i = col g)
    (apart : 1 / 2 < |gap col x R g - gap col x R k₀|) (hg : Foll n (x g).1) (hT : Turn col x g ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x g ∨ (|(x g).2 - R| ≤ 1 / 4 ∧ |z.2 - R| ≤ 1 / 4) := by
  rcases look_read h ho hg hT home with h1 | ⟨a, X, V, β, v, b0, b1, hz, hv, -⟩
  · exact .inl h1
  right
  have eX := read_level h ho hb f0 f1 o0 o1 n0 n1 ne r0 r1 ck V
  have own := V.own.1
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 V.mem
  have ea : a = col k₀ := by
    rcases two i with h2 | h2
    · rw [← hi, h2]
    · exfalso
      rw [← hi, h2] at own
      have e1 : gap col x R g - gap col x R k₀ = (x g).2 - row X (rk (palette col) (col g)) := by
        rw [SevenLastFalls.gap_eq, SevenLastFalls.gap_eq, r0]; unfold row; rw [eX]; ring
      rw [e1] at apart
      linarith
  have er : row X (rk (palette col) a) = R := by rw [ea, eX]; unfold row; ring
  rw [er] at own hz
  refine ⟨own, ?_⟩
  obtain ⟨p1, p2⟩ := abs_le.1 own
  obtain ⟨q1, q2⟩ := abs_le.1 hv
  have e1 : z.2 - R = (1 - β) * ((x g).2 - R) + β * v := by rw [hz]; ring
  rw [e1]
  exact abs_le.2 ⟨by nlinarith [mul_nonneg (sub_nonneg.2 b1) (by linarith : 0 ≤ (x g).2 - R + 1 / 4), mul_nonneg b0 (by linarith : 0 ≤ v + 1 / 4)],
    by nlinarith [mul_nonneg (sub_nonneg.2 b1) (by linarith : 0 ≤ 1 / 4 - ((x g).2 - R)), mul_nonneg b0 (by linarith : 0 ≤ 1 / 4 - v)]⟩

/-- No other follower moves while the leaders are on their base columns. -/
theorem others_stay (h : Team x col e) (ho : ¬ Odd n) (f0 : Foll n (x k₀).1) (f1 : Foll n (x k₁).1) (ne : k₀ ≠ k₁) (r0 : (x k₀).2 = R)
    (r1 : (x k₁).2 = R) (ck : col k₁ = col k₀) (apart : 1 / 2 < |gap col x R g - gap col x R k₀|) (hg : Foll n (x g).1) (hi : Foll n (x i).1) (hig : i ≠ g)
    (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) : z = x i := by
  rcases look_read h ho hi hT home with h1 | ⟨a, X, V, -⟩
  · exact h1
  exfalso
  have a1 := abs_le.1 (V.others g hig.symm hg).1
  have a2 : |gap col x X k₀| ≤ 1 / 4 := by
    by_cases h0 : i = k₀
    · have := (V.others k₁ (fun h' => ne (h0.symm.trans h'.symm)) f1).1
      rw [SevenLastFalls.gap_eq, r1, ck] at this
      rw [SevenLastFalls.gap_eq, r0]; exact this
    · exact (V.others k₀ (fun h' => h0 h'.symm) f0).1
  have a2 := abs_le.1 a2
  have e1 : gap col x R g - gap col x R k₀ = gap col x X g - gap col x X k₀ := by unfold gap rowOf row; ring
  rw [e1] at apart
  rcases lt_abs.1 apart with h | h <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- Off `(b, R)` a point is on the ray of one follower only. -/
theorem ray_one (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hf : Half e b f) (hg : Half e b g) (u0 : 0 < u) (s0 : 0 ≤ s)
    (h : partWay (b, R) (sg e col b R f) s = partWay (b, R) (sg e col b R g) u) : f = g ∧ s = u := by
  have hb0 := SevenRowGroups.ne_zero hn hodd hb
  have a1 := (SevenRowGroups.sg_point (col := col) (Ξ := R) hn hodd hb hf.1 hf.2).2.1
  have a2 := (SevenRowGroups.sg_point (col := col) (Ξ := R) hn hodd hb hg.1 hg.2).2.1
  have e2 : R + s * ((sg e col b R f).2 - R) = R + u * ((sg e col b R g).2 - R) := congrArg Prod.snd h
  have sp : 0 < s := by
    rcases s0.eq_or_lt with h0 | h0
    · rw [← h0] at e2; nlinarith [mul_pos u0 (sub_pos.2 a2)]
    · exact h0
  have c1 : s * cross e col b R g (sg e col b R f) = 0 := by rw [← cross_ray hb0, h, cross_ray hb0, cross_self, mul_zero]
  have c2 := (mul_eq_zero.1 c1).resolve_left sp.ne'
  have hfg : f = g := by
    rcases lt_trichotomy (away e b f) (away e b g) with h1 | h1 | h1
    · have := cross_far (col := col) (Ξ := R) hn hodd hb hf hg h1
      rw [SevenGoodViews.cross_swap] at this; linarith
    · exact SevenRowGroups.dist_inj hn hodd hb h1
    · have := cross_far (col := col) (Ξ := R) hn hodd hb hg hf h1
      linarith
  subst hfg
  refine ⟨rfl, ?_⟩
  have h3 : (s - u) * ((sg e col b R f).2 - R) = 0 := by linear_combination e2
  have := (mul_eq_zero.1 h3).resolve_right (by linarith [a1] : (sg e col b R f).2 - R < 0).ne
  linarith

end calm

/-- **A steady stretch from `s` to `T`**: no leader is outside; `k₀` and `k₁`, two followers of one colour in the half of `b`, are on `R`; `g`, the nearest follower of this half, has the
only other colour and does not fit to a final phase with `k₀`. -/
structure Steady (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' k₀ k₁ g : Fin w.1.n) (R : ℝ) (s T : ℕ) : Prop where
  inl : ∀ t, s ≤ t → t ≤ T → offs b (plc r α c t l).1 ≤ 0
  inr : ∀ t, s ≤ t → t ≤ T → offs b' (plc r α c t l').1 ≤ 0
  f0 : ∀ t, Inner w.1.n (plc r α c t k₀).1
  f1 : ∀ t, Inner w.1.n (plc r α c t k₁).1
  o0 : ∀ t, Own b (plc r α c t k₀).1
  o1 : ∀ t, Own b (plc r α c t k₁).1
  hg : Half e b g
  n0 : k₀ ≠ g
  n1 : k₁ ≠ g
  ne : k₀ ≠ k₁
  ck : w.1.col k₁ = w.1.col k₀
  two : ∀ i, w.1.col i = w.1.col k₀ ∨ w.1.col i = w.1.col g
  first : ∀ i, Half e b i → ¬ away e b i < away e b g
  r0 : ∀ t, s ≤ t → t ≤ T → (plc r α c t k₀).2 = R
  r1 : ∀ t, s ≤ t → t ≤ T → (plc r α c t k₁).2 = R
  apart : ∀ t, s ≤ t → t ≤ T → 1 / 2 < |gap w.1.col (plc r α c t) R g - gap w.1.col (plc r α c t) R k₀|

theorem Steady.gi (C : Steady r α c e b b' l l' k₀ k₁ g R s T) (D : Duo r α c e b b' l l') (t : ℕ) : Inner w.1.n (plc r α c t g).1 := (of_half D.n5 (D.cells t) C.hg).1

theorem Steady.mono {s' T' : ℕ} (C : Steady r α c e b b' l l' k₀ k₁ g R s T) (h : s ≤ s') (h' : T' ≤ T) : Steady r α c e b b' l l' k₀ k₁ g R s' T' :=
  { C with
    inl := fun t h1 h2 => C.inl t (h.trans h1) (h2.trans h')
    inr := fun t h1 h2 => C.inr t (h.trans h1) (h2.trans h')
    r0 := fun t h1 h2 => C.r0 t (h.trans h1) (h2.trans h')
    r1 := fun t h1 h2 => C.r1 t (h.trans h1) (h2.trans h')
    apart := fun t h1 h2 => C.apart t (h.trans h1) (h2.trans h') }

/-- **No follower gets a target above its place**, unless both are within `1/4` of `R`. -/
theorem Steady.fall (C : Steady r α c e b b' l l' k₀ k₁ g R s T) (O : Opn r α c e b b' l l' T) (h1 : s ≤ t) (h2 : t ≤ T) {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c t i).1)
    (hl : r.Looks t i) : (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∨ (|(plc r α c t i).2 - R| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - R| ≤ 1 / 4) := by
  have D := O.duo
  by_cases hig : i = g
  · subst hig
    have tm := team_in D (C.inl t h1 h2) (C.inr t h1 h2)
    have hT := (D.look hl).2.2
    rcases foll_look tm (O.no_wait h2) (no_home_in D (C.inl t h1 h2) (C.inr t h1 h2)) hi.foll hT with h | h | ⟨_, _, -, -, _, _, -, -, -, -, -, -, h⟩
    · rw [h]; exact .inl le_rfl
    · rcases last_look tm D.even (D.lead t).1 (C.f0 t).foll (C.f1 t).foll (C.o0 t) (C.o1 t) C.n0 C.n1 C.ne (C.r0 t h1 h2) (C.r1 t h1 h2) C.ck C.two (C.apart t h1 h2) hi.foll hT h with h | h
      · rw [h]; exact .inl le_rfl
      · exact .inr h
    · exact .inl h
  · left
    have ap := C.apart t h1 h2
    by_cases h0 : i = k₀
    · have e1 : gap w.1.col (plc r α c t) R k₀ = gap w.1.col (plc r α c t) R k₁ := by rw [SevenLastFalls.gap_eq, SevenLastFalls.gap_eq, C.r0 t h1 h2, C.r1 t h1 h2, C.ck]
      rw [e1] at ap
      exact fall_of O h2 (C.inl t h1 h2) (C.inr t h1 h2) hi hl (Ne.symm hig) (fun h => C.ne (h0.symm.trans h.symm)) (C.gi D t) (C.f1 t) ap
    · exact fall_of O h2 (C.inl t h1 h2) (C.inr t h1 h2) hi hl (Ne.symm hig) (Ne.symm h0) (C.gi D t) (C.f0 t) ap

/-- A steady stretch is `Held` for the leader `l'` of the other half ... -/
theorem Steady.held' (C : Steady r α c e b b' l l' k₀ k₁ g R s T) (O : Opn r α c e b b' l l' T) : Held r α c b b' b l l' k₀ k₁ R s T :=
  ⟨C.inl, C.inr, (O.duo.lead 0).1, C.f0, C.f1, C.o0, C.o1, C.ne, C.r0, C.r1, fun t h1 h2 => ⟨g, k₀, C.gi O.duo t, C.f0 t, C.apart t h1 h2⟩, fun _ h1 h2 _ hi _ hl => C.fall O h1 h2 hi hl⟩

/-- ... and for the leader `l` of the half of `g`, `k₀`, `k₁`. -/
theorem Steady.held (C : Steady r α c e b b' l l' k₀ k₁ g R s T) (O : Opn r α c e b b' l l' T) : Held r α c b' b b l' l k₀ k₁ R s T :=
  ⟨C.inr, C.inl, (O.duo.lead 0).1, C.f0, C.f1, C.o0, C.o1, C.ne, C.r0, C.r1, fun t h1 h2 => ⟨g, k₀, C.gi O.duo t, C.f0 t, C.apart t h1 h2⟩, fun _ h1 h2 _ hi _ hl => C.fall O h1 h2 hi hl⟩

/-- **A calm stretch**: a steady one in which every leader that looks has a good view. -/
structure Calm (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' k₀ k₁ g : Fin w.1.n) (R : ℝ) (s T : ℕ) : Prop
    extends Steady r α c e b b' l l' k₀ k₁ g R s T where
  snd : ∀ t, s ≤ t → t ≤ T → ∀ p, p = l ∨ p = l' → r.Looks t p → Snd w.1.col (plc r α c t) p

/-- What a calm stretch keeps: the leaders are not above `R` and aim near their bases, and `g` goes up only within `1/4` of `R`. -/
structure Lies (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop where
  ll : ((plc r α c t l).2 ≤ R ∧ (tgt r α c t l).2 ≤ R) ∧ |(tgt r α c t l).1 - b| < 1 / 3
  lr : ((plc r α c t l').2 ≤ R ∧ (tgt r α c t l').2 ≤ R) ∧ |(tgt r α c t l').1 - b'| < 1 / 3
  fg : (tgt r α c t g).2 ≤ (plc r α c t g).2 ∨ (|(plc r α c t g).2 - R| ≤ 1 / 4 ∧ |(tgt r α c t g).2 - R| ≤ 1 / 4)

/-- `g` is not above its row, or its leader is on its ray, place and target, off `(b, R)`; with `v = false` the place may still be `(b, R)`. -/
def Way (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l g : Fin w.1.n) (R : ℝ) (v : Prop) (t : ℕ) : Prop :=
  (plc r α c t g).2 ≤ rowOf w.1.col R g ∨ ∃ u u' : ℝ, 0 ≤ u ∧ (v → 0 < u) ∧ u ≤ 1 ∧ 0 < u' ∧ u' ≤ 1 ∧
    plc r α c t l = partWay (b, R) (sg e w.1.col b R g) u ∧ tgt r α c t l = partWay (b, R) (sg e w.1.col b R g) u'

namespace Calm

variable {p : Fin w.1.n} {v : Prop} (C : Calm r α c e b b' l l' k₀ k₁ g R s T) (O : Opn r α c e b b' l l' T)

include C O

theorem team (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e := team_in O.duo (C.inl t h1 h2) (C.inr t h1 h2)

theorem gi (t : ℕ) : Inner w.1.n (plc r α c t g).1 := (of_half O.duo.n5 (O.duo.cells t) C.hg).1

omit C in
theorem leads (t : ℕ) (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) : Leads (plc r α c t) β p := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact O.duo.lead t
  · exact O.duo.lead' t

/-- One look of a leader. -/
theorem look (h1 : s ≤ t) (h2 : t ≤ T) (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (low : (plc r α c t p).2 ≤ R) (hl : r.Looks t p) :
    Service.InOrder w.1.col (plc r α c t) (plc r α c t) R ∧ ∃ f, Half e β f ∧ ∃ u u' : ℝ, 0 ≤ u ∧ 0 ≤ u' ∧ u ≤ 1 ∧ u' ≤ 1 ∧
      plc r α c t p = partWay (β, R) (sg e w.1.col β R f) u ∧ tgt r α c (t + 1) p = partWay (β, R) (sg e w.1.col β R f) u' ∧
      (0 < u ∨ 0 < u' → ∀ g, Half e β g → away e β g < away e β f → (plc r α c t g).2 = rowOf w.1.col R g) ∧ (u' < u → (plc r α c t f).2 = rowOf w.1.col R f) ∧
      (tgt r α c (t + 1) p).2 ≤ R ∧ |(tgt r α c (t + 1) p).1 - β| < 1 / 3 := by
  have D := O.duo
  have tm := C.team O h1 h2
  have hL := leads O t hp
  have hS := C.snd t h1 h2 p (hp.imp And.right And.right) hl
  have I := good_service tm hL low (D.lead t).1 (C.f0 t).foll (C.f1 t).foll (C.o0 t) (C.o1 t) C.ne (C.r0 t h1 h2) (C.r1 t h1 h2) (C.gi O t).foll (C.f0 t).foll (C.apart t h1 h2) hS
  obtain ⟨f, hf, u, u', u0, u0', e1, e2, -, u1, u1', -, n, q⟩ := good_ray D.n5 (D.cells t) tm hL I (C.f0 t).foll (C.r0 t h1 h2) (D.look hl).2.2
  obtain ⟨i1, i2, -⟩ := of_half D.n5 (D.cells t) hf
  have w1 := (tm.way_facts (col := w.1.col) (Ξ := R) hL.1 i1.foll i2 u0' u1')
  rw [sg_eq D.n5 (D.cells t) hf.1] at w1
  exact ⟨I, f, hf, u, u', u0, u0', u1, u1', e1, e2, n, q, by rw [e2]; exact w1.2.2.1, by rw [e2]; exact w1.1⟩

theorem lead_next (h1 : s ≤ t) (h2 : t ≤ T) (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (L : ((plc r α c t p).2 ≤ R ∧ (tgt r α c t p).2 ≤ R) ∧ |(tgt r α c t p).1 - β| < 1 / 3) :
    ((plc r α c (t + 1) p).2 ≤ R ∧ (tgt r α c (t + 1) p).2 ≤ R) ∧ |(tgt r α c (t + 1) p).1 - β| < 1 / 3 := by
  rcases O.duo.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2]; exact ⟨⟨mix_le b0 b1 L.1.1 L.1.2, L.1.2⟩, L.2⟩
  · obtain ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, q1, q2⟩ := C.look O h1 h2 hp L.1.1 hl
    rw [e2]; exact ⟨⟨L.1.1, q1⟩, q2⟩

theorem next (h1 : s ≤ t) (h2 : t ≤ T) (L : Lies r α c b b' l l' g R t) : Lies r α c b b' l l' g R (t + 1) := by
  have D := O.duo
  refine ⟨C.lead_next O h1 h2 (.inl ⟨rfl, rfl⟩) L.ll, C.lead_next O h1 h2 (.inr ⟨rfl, rfl⟩) L.lr, ?_⟩
  rcases D.one t g with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2]
    exact fall_mix b0 b1 L.fg
  · rw [e2]; exact C.fall O h1 h2 (C.gi O t) hl

theorem keeps (L : Lies r α c b b' l l' g R s) (h1 : s ≤ t) (h2 : t ≤ T) : Lies r α c b b' l l' g R t := by
  induction t, h1 using Nat.le_induction with
  | base => exact L
  | succ q hq ih => exact C.next O hq (by omega) (ih (by omega))

omit C in
/-- `g` does not come up from its row. -/
theorem served_next (L : Lies r α c b b' l l' g R t) (h : (plc r α c t g).2 ≤ rowOf w.1.col R g) : (plc r α c (t + 1) g).2 ≤ rowOf w.1.col R g := by
  rcases O.duo.one t g with ⟨γ, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
  · rw [e1]
    refine mix_le b0 b1 h ?_
    rcases L.fg with h' | ⟨h', -⟩
    · exact h'.trans h
    · linarith [(abs_le.1 h').1, rowOf_le w.1.col R g]
  · rw [e2]; exact h

/-- **After a look of `l`** the follower `g` is not above its row, or `l` goes along the ray of `g`. -/
theorem lead_out (h1 : s ≤ t) (h2 : t ≤ T) (L : Lies r α c b b' l l' g R t) (hl : r.Looks t l) : (plc r α c t g).2 ≤ rowOf w.1.col R g ∨
    ∃ u u' : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 < u' ∧ u' ≤ 1 ∧ plc r α c t l = partWay (b, R) (sg e w.1.col b R g) u ∧ tgt r α c (t + 1) l = partWay (b, R) (sg e w.1.col b R g) u' := by
  have D := O.duo
  have tm := C.team O h1 h2
  obtain ⟨I, f, hf, u, u', u0, u0', u1, u1', e1, e2, n, q, -, -⟩ := C.look O h1 h2 (.inl ⟨rfl, rfl⟩) L.ll.1.1 hl
  by_cases hr : (plc r α c t g).2 ≤ rowOf w.1.col R g
  · exact .inl hr
  right
  have hn : (plc r α c t g).2 ≠ rowOf w.1.col R g := fun h => hr h.le
  have key : 0 < u ∨ 0 < u' := by
    by_contra hno
    rw [not_or, not_lt, not_lt] at hno
    have z0 : ∀ S : ℝ × ℝ, partWay (b, R) S 0 = (b, R) := fun S => by unfold partWay; simp
    rw [le_antisymm hno.1 u0, z0] at e1
    rw [le_antisymm hno.2 u0', z0] at e2
    exact leaves tm I (D.lead t) e1 (C.f0 t).foll (C.r0 t h1 h2) (C.gi O t).foll (of_half D.n5 (D.cells t) C.hg).2.1 hn D.step_pos (D.look hl).2.2 (e2.trans e1.symm)
  have hfg : f = g := by
    rcases lt_trichotomy (away e b f) (away e b g) with h | h | h
    · exact absurd h (C.first f hf)
    · exact SevenRowGroups.dist_inj D.n5 D.even (D.lead t).1 h
    · exact absurd (n key g C.hg h) hn
  rw [hfg] at e1 e2 q
  refine ⟨u, u', u0, u1, ?_, u1', e1, e2⟩
  by_contra h
  have h0 := le_antisymm (not_lt.1 h) u0'
  exact hn (q (by rw [h0]; exact key.resolve_right h))

theorem way_next (h1 : s ≤ t) (h2 : t ≤ T) (L : Lies r α c b b' l l' g R t) (P : Way r α c b e l g R v t) : Way r α c b e l g R v (t + 1) := by
  have D := O.duo
  rcases P with h | ⟨u, u', u0, up, u1, u0', u1', e1, e2⟩
  · exact .inl (served_next O L h)
  rcases D.one t l with ⟨γ, b0, b1, f1, f2⟩ | ⟨hl, -, f2, -⟩
  · refine .inr ⟨u + γ * (u' - u), u', ?_, fun hv => ?_, mix_le b0 b1 u1 u1', u0', u1', ?_, by rw [f2, e2]⟩
    · nlinarith [mul_nonneg b0 u0'.le, mul_nonneg (sub_nonneg.2 b1) u0]
    · rcases b1.eq_or_lt with rfl | b1
      · linarith
      · nlinarith [mul_nonneg b0 u0'.le, mul_pos (sub_pos.2 b1) (up hv)]
    · rw [f1, e1, e2]; unfold partWay
      exact Prod.ext (by simp only; ring) (by simp only; ring)
  · rcases C.lead_out O h1 h2 L hl with h | ⟨q, q', q0, q1, q0', q1', g1, g2⟩
    · exact .inl (by rw [f2]; exact h)
    · refine .inr ⟨q, q', q0, fun hv => ?_, q1, q0', q1', by rw [f2]; exact g1, g2⟩
      rw [(ray_one D.n5 D.even (D.lead t).1 C.hg C.hg (up hv) q0 (g1.symm.trans e1)).2]
      exact up hv

theorem way_keeps {t₀ : ℕ} (L : Lies r α c b b' l l' g R s) (h0 : s ≤ t₀) (P : Way r α c b e l g R v t₀) (h1 : t₀ ≤ t) (h2 : t ≤ T) : Way r α c b e l g R v t := by
  induction t, h1 using Nat.le_induction with
  | base => exact P
  | succ q hq ih => exact C.way_next O (by omega) (by omega) (C.keeps O L (by omega) (by omega)) (ih (by omega))

/-- **No last signal** once `l` has left `(b, R)` for `g`, or `g` is served. -/
theorem no_last (h1 : s ≤ t) (h2 : t ≤ T) (P : Way r α c b e l g R True t) (i : Fin w.1.n) : ¬ SevenSeenService.LastSignal r α c t i := by
  rintro ⟨hi, ⟨hl, hne⟩, home⟩
  have D := O.duo
  have tm := C.team O h1 h2
  have hT := (D.look hl).2.2
  by_cases hig : i = g
  swap
  · exact hne (others_stay tm D.even (C.f0 t).foll (C.f1 t).foll C.ne (C.r0 t h1 h2) (C.r1 t h1 h2) C.ck (C.apart t h1 h2) (C.gi O t).foll hi hig hT home)
  rw [hig] at hT hne
  rcases last_look tm D.even (D.lead t).1 (C.f0 t).foll (C.f1 t).foll (C.o0 t) (C.o1 t) C.n0 C.n1 C.ne (C.r0 t h1 h2) (C.r1 t h1 h2) C.ck C.two (C.apart t h1 h2) (C.gi O t).foll hT home with h | ⟨h, -⟩
  · exact hne h
  rcases P with h' | ⟨u, -, u0, up, u1, -, -, e1, -⟩
  · linarith [(abs_le.1 h).1, rowOf_le w.1.col R g]
  · obtain ⟨i1, i2, -⟩ := of_half D.n5 (D.cells t) C.hg
    have w1 := (tm.way_facts (col := w.1.col) (Ξ := R) (D.lead t).1 i1.foll i2 u0 u1).2.2.2.2.2.1
    rw [sg_eq D.n5 (D.cells t) C.hg.1] at w1
    have h3 := home b l (D.lead t)
    rw [e1] at h3
    exact (up trivial).ne' (w1 h3)

/-- **A calm stretch of 27 epochs is not open**: after two looks of `l` no last signal is obeyed any more, so all is a service (`SevenSeenService.Busy`), and 25 epochs of a service
end in a clean state. -/
theorem ends (n6 : 6 ≤ w.1.n) (L : Lies r α c b b' l l' g R s) (hE : r.EpochsBetween (25 + 1 + 1) s T) : False := by
  have D := O.duo
  obtain ⟨u₁, E₁, u₂, E₂, hE⟩ := hE
  obtain ⟨v₁, a1, a2, hl1⟩ := SevenSeenService.Sys.look_in E₁ l
  obtain ⟨v₂, a3, a4, hl2⟩ := SevenSeenService.Sys.look_in E₂ l
  have a5 := epochs_le hE
  have P1 : Way r α c b e l g R False (v₁ + 1) := by
    have e2 := (D.look hl1).2.1
    rcases C.lead_out O a1 (by omega) (C.keeps O L a1 (by omega)) hl1 with h | ⟨u, u', q0, q1, q0', q1', g1, g2⟩
    · exact .inl (by rw [e2]; exact h)
    · exact .inr ⟨u, u', q0, False.elim, q1, q0', q1', by rw [e2]; exact g1, g2⟩
  have P2 : Way r α c b e l g R True v₂ := by
    rcases C.way_keeps O L (by omega) P1 (by omega : v₁ + 1 ≤ v₂) (by omega) with h | ⟨u, u', -, -, -, q0', q1', -, g2⟩
    · exact .inl h
    · exact .inr ⟨u', u', q0'.le, fun _ => q0', q1', q0', q1', (D.look hl2).1.symm.trans g2, g2⟩
  have B : SevenSeenService.Busy r α c e b b' l l' v₂ T := by
    refine ⟨D, n6, fun t h1 h2 β p hp => ?_, fun t h1 h2 => ⟨O.no_wait h2, no_home_in D (C.inl t (by omega) h2) (C.inr t (by omega) h2)⟩, fun t h1 h2 β p hp hl => ?_,
      fun t h1 h2 i => C.no_last O (by omega) h2.le (C.way_keeps O L (by omega) P2 h1 h2.le) i⟩
    · have hq := (C.team O (by omega : s ≤ t) h2).lead_near hp
      have L' := C.keeps O L (by omega : s ≤ t) h2
      have out : ∀ {β v : ℝ}, β ≠ 0 → offs β v ≤ 0 → ¬ Outside β v := fun {β v} h0 h3 h4 => by
        unfold Outside at h4
        unfold offs at h3
        rw [ite_eq_right h0] at h3 h4
        linarith
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨hq, L'.ll.2⟩, out D.b0 (C.inl t (by omega) h2)⟩
      · exact ⟨⟨hq, L'.lr.2⟩, out D.b0' (C.inr t (by omega) h2)⟩
    · have no := no_final (C.team O (by omega : s ≤ t) h2.le) hp (C.gi O t).foll (C.f0 t).foll (C.apart t (by omega) h2.le)
      refine ⟨?_, no⟩
      obtain ⟨a, ha, -, Ξ, hI | hF⟩ := C.snd t (by omega) h2.le p ((D.third hp).imp And.right And.right) hl
      · exact ⟨a, Ξ, hI⟩
      · exact absurd ⟨a, ha, Ξ, hF⟩ no
  obtain ⟨t, h1, h2⟩ := B.clean le_rfl (epochs_earlier (by omega : v₂ ≤ u₂) hE)
  exact O.opn t h1 (.inl h2)

/-- After one epoch of a calm stretch in which no leader is above `R`, all of `Lies` holds. -/
theorem lies {u : ℕ} (F' : Falls r α c b' e l' R s) (F : Falls r α c b e l R s) (n6 : 6 ≤ w.1.n) (E : r.Epoch s u) (hu : u ≤ T) : Lies r α c b b' l l' g R u := by
  have su := E.1
  have G' : ∀ t, s ≤ t → t ≤ T → Falls r α c b' e l' R t := fun t h1 h2 => F'.keeps (C.held' O) O n6 h1 h2
  have G : ∀ t, s ≤ t → t ≤ T → Falls r α c b e l R t := fun t h1 h2 => F.keeps (C.held O) O.symm n6 h1 h2
  have key : ∀ {β : ℝ} {p : Fin w.1.n}, (β = b ∧ p = l) ∨ (β = b' ∧ p = l') → (∀ t, s ≤ t → t ≤ T → (plc r α c t p).2 ≤ R ∧ (tgt r α c t p).2 ≤ R) →
      |(tgt r α c u p).1 - β| < 1 / 3 := by
    intro β p hp low
    obtain ⟨v, v1, v2, hl⟩ := SevenSeenService.Sys.look_in E p
    have : ∀ t, v + 1 ≤ t → t ≤ u → |(tgt r α c t p).1 - β| < 1 / 3 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        intro _
        obtain ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, -, q2⟩ := C.look O v1 (by omega) hp (low v v1 (by omega)).1 hl
        exact q2
      | succ q hq ih => exact fun h => (C.lead_next O (by omega) (by omega) hp ⟨low q (by omega) (by omega), ih (by omega)⟩).2
    exact this u v2 le_rfl
  exact ⟨⟨(G u su hu).low, key (.inl ⟨rfl, rfl⟩) fun t h1 h2 => (G t h1 h2).low⟩, ⟨(G' u su hu).low, key (.inr ⟨rfl, rfl⟩) fun t h1 h2 => (G' t h1 h2).low⟩, (G u su hu).foll g C.hg⟩

end Calm

/-! ## Bad looks are few, so a calm stretch comes -/

theorem opn_mono {T' : ℕ} (O : Opn r α c e b b' l l' T) (h : T' ≤ T) : Opn r α c e b b' l l' T' := ⟨O.duo, O.frame, fun t ht => O.opn t (ht.trans h)⟩

/-- **In every 28 epochs of a steady stretch a leader has a bad look.** -/
theorem Steady.bad_in (C : Steady r α c e b b' l l' k₀ k₁ g R s T) (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (F' : Falls r α c b' e l' R s) (F : Falls r α c b e l R s)
    (hE : r.EpochsBetween (25 + 1 + 1 + 1) s T) : ∃ q p, s ≤ q ∧ q ≤ T ∧ (p = l ∨ p = l') ∧ BadAt r α c p q := by
  by_contra hno
  have C' : Calm r α c e b b' l l' k₀ k₁ g R s T := ⟨C, fun t h1 h2 p hp hl => by_contra fun hb => hno ⟨t, p, h1, h2, hp, hl, hb⟩⟩
  obtain ⟨u, E, hE⟩ := hE
  have uT := epochs_le hE
  have L := C'.lies O F' F n6 E uT
  have C'' : Calm r α c e b b' l l' k₀ k₁ g R u T := ⟨C.mono E.1 le_rfl, fun t h1 h2 => C'.snd t (E.1.trans h1) h2⟩
  exact C''.ends O n6 L hE

/-- `m` good looks of `p` from `s` to `t`, each followed by a bad look before the next one and before the end. -/
def Chain (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p : Fin w.1.n) (s m t : ℕ) : Prop :=
  ∃ u : ℕ → ℕ, (∀ i < m, s ≤ u i ∧ u i ≤ t ∧ GoodAt r α c p (u i)) ∧ (∀ i, i + 1 < m → ∃ q, u i ≤ q ∧ q < u (i + 1) ∧ BadAt r α c p q) ∧
    ∀ i, i + 1 = m → ∃ q, u i ≤ q ∧ q ≤ t ∧ BadAt r α c p q

theorem Chain.mono {p : Fin w.1.n} {m : ℕ} (H : Chain r α c p s m t) (h : t ≤ t') : Chain r α c p s m t' := by
  obtain ⟨u, h1, h2, h3⟩ := H
  refine ⟨u, fun i hi => ⟨(h1 i hi).1, (h1 i hi).2.1.trans h, (h1 i hi).2.2⟩, h2, fun i hi => ?_⟩
  obtain ⟨q, q1, q2, q3⟩ := h3 i hi
  exact ⟨q, q1, q2.trans h, q3⟩

theorem Chain.snoc {p : Fin w.1.n} {m v q : ℕ} (H : Chain r α c p s m t) (h0 : s ≤ t) (h1 : t ≤ v) (hG : GoodAt r α c p v) (h2 : v ≤ q) (h3 : q ≤ t') (hB : BadAt r α c p q) :
    Chain r α c p s (m + 1) t' := by
  obtain ⟨u, a1, a2, a3⟩ := H
  refine ⟨fun i => if i < m then u i else v, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · by_cases h : i < m
    · simp only [h, ite_true]
      obtain ⟨c1, c2, c3⟩ := a1 i h
      exact ⟨c1, by omega, c3⟩
    · simp only [h, ite_false]
      exact ⟨by omega, by omega, hG⟩
  · have h : i < m := by omega
    by_cases h' : i + 1 < m
    · simp only [h, h', ite_true]; exact a2 i h'
    · simp only [h, h', ite_true, ite_false]
      obtain ⟨q', c1, c2, c3⟩ := a3 i (by omega)
      refine ⟨q', c1, lt_of_le_of_ne (c2.trans h1) fun h4 => ?_, c3⟩
      rw [h4] at c3
      exact c3.2 hG.2
  · have h : ¬ i < m := by omega
    simp only [h, ite_false]
    exact ⟨q, h2, h3, hB⟩

theorem chain_lt {m : ℕ} (H : Chain r α c l' s m T) (F : Falls r α c b' e l' R s) (W : Held r α c b b' β l l' k₀ k₁ R s T) (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) :
    2 * m < w.1.n := by
  obtain ⟨u, h1, h2, -⟩ := H
  cases m with
  | zero => omega
  | succ m => exact returns_lt F W O n6 (fun i hi => h1 i (by omega)) fun i hi => h2 i (by omega)

/-- **The band**: all followers are between `V` and `V + κ + 1`, and all robots are within `Q` of `V`. -/
def Band (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (V Q : ℝ) (s T : ℕ) : Prop :=
  ∀ t, s ≤ t → t ≤ T → (∀ f, Fol e f → V ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ V + (palette w.1.col).card + 1) ∧ ∀ i, |(plc r α c t i).2 - V| ≤ Q

/-- In `2 N + 3` epochs of a steady stretch in a band each leader has a good look. -/
theorem Steady.good_in {V Q : ℝ} {N : ℕ} {p : Fin w.1.n} (C : Steady r α c e b b' l l' k₀ k₁ g R s T) (O : Opn r α c e b b' l l' T) (hB : Band r α c e V Q s T)
    (hN : 2 * Q + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + (N + 2) + 1) s T) (hp : Leads (plc r α c s) β p) :
    ∃ t, s ≤ t ∧ t < T ∧ GoodAt r α c p t := by
  have D := O.duo
  have Dv : SevenCalls.Even r α c e := ⟨D.pos, D.adm, D.n5, D.two, D.even, D.stay⟩
  rcases SevenRowsReach.look_or_over Dv O.frame ⟨g, C.hg.1⟩ (fun t h1 h2 => (hB t h1 h2).1) (fun t h1 h2 => (hB t h1 h2).2) hN hE hp with ⟨t, h1, h⟩ | ⟨t, h1, h2, h⟩ | ⟨t, h1, h2, h3, h4⟩
  · exact (O.opn t h1 h).elim
  · exact (no_home_in D (C.inl t h1 h2) (C.inr t h1 h2) h).elim
  · exact ⟨t, h1, h2, h3, h4⟩

/-- **A steady stretch in a band ends in time.**  While no leader is outside, `k₀` and `k₁` are on `R` and `g` does not fit to a final phase with them, a run is open for less than
`n (2 N + 31)` epochs: every `2 N + 31` epochs one of the leaders has a good and then a bad look, and each leader has fewer than `n / 2` such pairs. -/
theorem Steady.ends {V Q : ℝ} {N : ℕ} (C : Steady r α c e b b' l l' k₀ k₁ g R s T) (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (F' : Falls r α c b' e l' R s)
    (F : Falls r α c b e l R s) (hB : Band r α c e V Q s T) (hN : 2 * Q + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (w.1.n * ((N + (N + 2) + 1) + (25 + 1 + 1 + 1))) s T) : False := by
  have key : ∀ k t, r.EpochsBetween (k * ((N + (N + 2) + 1) + (25 + 1 + 1 + 1))) s t → t ≤ T → ∃ m m', m + m' = k ∧ Chain r α c l s m t ∧ Chain r α c l' s m' t := by
    intro k
    induction k with
    | zero =>
      intro t _ _
      exact ⟨0, 0, rfl, ⟨fun _ => s, fun i hi => by omega, fun i hi => by omega, fun i hi => by omega⟩, ⟨fun _ => s, fun i hi => by omega, fun i hi => by omega, fun i hi => by omega⟩⟩
    | succ k ih =>
      intro t hE ht
      rw [Nat.succ_mul] at hE
      obtain ⟨u, E₁, hE⟩ := epochs_add _ hE
      obtain ⟨u', E₂, E₃⟩ := epochs_add _ hE
      have l1 := epochs_le E₁
      have l2 := epochs_le E₂
      have l3 := epochs_le E₃
      obtain ⟨m, m', hm, H, H'⟩ := ih u E₁ (by omega)
      have O₂ := opn_mono O (by omega : u' ≤ T)
      have O₃ := opn_mono O ht
      have C₂ := C.mono l1 (by omega : u' ≤ T)
      have C₃ := C.mono (by omega : s ≤ u') ht
      have B₂ : Band r α c e V Q u u' := fun t h1 h2 => hB t (by omega) (by omega)
      obtain ⟨q, p, q1, q2, hp, hbad⟩ := C₃.bad_in O₃ n6 (F'.keeps (C.held' O) O n6 (by omega) (by omega)) (F.keeps (C.held O) O.symm n6 (by omega) (by omega)) E₃
      rcases hp with hp | hp
      · rw [hp] at hbad
        obtain ⟨v, v1, v2, hG⟩ := C₂.good_in O₂ B₂ hN E₂ (O.duo.lead u)
        exact ⟨m + 1, m', by omega, H.snoc l1 v1 hG (by omega) q2 hbad, H'.mono (by omega)⟩
      · rw [hp] at hbad
        obtain ⟨v, v1, v2, hG⟩ := C₂.good_in O₂ B₂ hN E₂ (O.duo.lead' u)
        exact ⟨m, m' + 1, by omega, H.mono (by omega), H'.snoc l1 v1 hG (by omega) q2 hbad⟩
  obtain ⟨m, m', hm, H, H'⟩ := key _ T hE le_rfl
  have a1 := chain_lt H F (C.held O) O.symm n6
  have a2 := chain_lt H' F' (C.held' O) O n6
  omega

/-- **The first time a leader is outside** its target is outside too: it got there by a move, and a move does not change the target. -/
theorem first_outside {β : ℝ} {p : Fin w.1.n} (D : Duo r α c e b b' l l') (hb : β ≠ 0) (h0 : offs β (plc r α c s p).1 ≤ 0) (h1 : s ≤ t) (h : 0 < offs β (plc r α c t p).1) :
    ∃ v, s ≤ v ∧ v ≤ t ∧ 0 < offs β (plc r α c v p).1 ∧ 0 < offs β (tgt r α c v p).1 := by
  induction t, h1 using Nat.le_induction with
  | base => exact absurd h (not_lt.2 h0)
  | succ q hq ih =>
    by_cases hp : 0 < offs β (plc r α c q p).1
    · obtain ⟨v, v1, v2, v3⟩ := ih hp
      exact ⟨v, v1, by omega, v3⟩
    · refine ⟨q + 1, by omega, le_rfl, h, ?_⟩
      rcases D.one q p with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, -, e2, -⟩
      · have e3 : offs β (plc r α c (q + 1) p).1 = offs β (plc r α c q p).1 + γ * (offs β (tgt r α c q p).1 - offs β (plc r α c q p).1) := by
          rw [e1]; exact SevenReturns.offs_mix hb _ _ _
        rw [e2]
        by_contra hn
        rw [e3] at h
        have := mix_le b0 b1 (not_lt.1 hp) (not_lt.1 hn)
        linarith
      · rw [e2] at h
        exact absurd h hp

/-- **A leader that goes outside while `g` is below the level ends the start**: `k₀` rests on `R`, `g` is below `R`, place and target, so a height parts them (`SevenLastSent.parted_ends`). -/
theorem no_outside {H : ℝ} {N : ℕ} {u : ℕ} (O : Opn r α c e b b' l l' T) (hH : SevenLooseBreak.Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hk : ∀ t, Inner w.1.n (plc r α c t k₀).1) (hg : ∀ t, Inner w.1.n (plc r α c t g).1) (h0 : offs b' (plc r α c s l').1 ≤ 0)
    (r0 : ∀ t, s ≤ t → t ≤ u → (plc r α c t k₀).2 = R ∧ (tgt r α c t k₀).2 = R) (lo : ∀ t, s ≤ t → t ≤ u → (plc r α c t g).2 < R ∧ (tgt r α c t g).2 < R)
    (hE : r.EpochsBetween (N + 2) u T) : ∀ t, s ≤ t → t ≤ u → offs b' (plc r α c t l').1 ≤ 0 := by
  intro t h1 h2
  by_contra hn
  obtain ⟨v, v1, v2, v3⟩ := first_outside O.duo O.duo.b0' h0 h1 (not_le.1 hn)
  obtain ⟨g1, g2⟩ := lo v v1 (v2.trans h2)
  obtain ⟨q, q1, q2⟩ := exists_between (max_lt g1 g2)
  obtain ⟨k1, k2⟩ := r0 v v1 (v2.trans h2)
  exact SevenLastSent.parted_ends O hH hN v3 (hg v) (hk v) ⟨(le_max_left _ _).trans_lt q1, (le_max_right _ _).trans_lt q1⟩ ⟨by rw [k1]; exact q2, by rw [k2]; exact q2⟩
    (epochs_earlier (v2.trans h2) hE)

/-- **From `Sent` on, a steady stretch ends in time**: if up to `T'` no leader is outside, `k₀` and `k₁` are on `R`, `g` is at most `1/4` off `R` or within `1/4` of its row, and the band
holds, then the run is not open for `n (2 N' + 31)` epochs. -/
theorem steady_of_sent_ends {a : Fin w.1.m} {H V Q : ℝ} {N N' J T' : ℕ} {x₀ : Fin w.1.n → ℝ × ℝ} {Z : ℝ × ℝ} {z : Fin w.1.n} (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ z) (hT : T' ≤ T)
    (inl : ∀ t, s ≤ t → t ≤ T' → offs b (plc r α c t l).1 ≤ 0) (inr : ∀ t, s ≤ t → t ≤ T' → offs b' (plc r α c t l').1 ≤ 0)
    (r0 : ∀ t, s ≤ t → t ≤ T' → (plc r α c t k₀).2 = R ∧ (plc r α c t k₁).2 = R)
    (hg : ∀ t, s ≤ t → t ≤ T' → |(plc r α c t g).2 - R| ≤ 1 / 4 ∨ |gap w.1.col (plc r α c t) R g| ≤ 1 / 4) (hB : Band r α c e V Q s T')
    (hN : 2 * Q + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N' * (δ / α)) (hE : r.EpochsBetween (w.1.n * ((N' + (N' + 2) + 1) + (25 + 1 + 1 + 1))) s T') : False := by
  have D := K.O.duo
  have n6 : 6 ≤ w.1.n := by have := K.n8; omega
  have c0 := K.one k₀ M.n0 (M.f0 0)
  have sT := epochs_le hE
  have C : Steady r α c e b b' l l' k₀ k₁ g R s T' :=
    { inl := inl
      inr := inr
      f0 := M.f0
      f1 := M.f1
      o0 := M.o0
      o1 := M.o1
      hg := half_of D.n5 (D.cells s) (team_in D (inl s le_rfl sT) (inr s le_rfl sT)) (M.fg s).foll (M.og s)
      n0 := M.n0
      n1 := M.n1
      ne := fun h => by have := M.lt 0; rw [h] at this; exact lt_irrefl _ this
      ck := (K.one k₁ M.n1 (M.f1 0)).trans c0.symm
      two := fun i => by rw [c0]; exact SevenLastLeft.only_two K i
      first := fun i hi lt => by
        obtain ⟨i1, i2, i3⟩ := of_half D.n5 (D.cells s) hi
        obtain ⟨-, -, g3⟩ := of_half D.n5 (D.cells s) (half_of D.n5 (D.cells s) (team_in D (inl s le_rfl sT) (inr s le_rfl sT)) (M.fg s).foll (M.og s))
        by_cases h : i = g
        · rw [h] at lt; exact lt_irrefl _ lt
        · have := M.close s i h i1 i2
          rw [i3, g3] at this; linarith
      r0 := fun t h1 h2 => (r0 t h1 h2).1
      r1 := fun t h1 h2 => (r0 t h1 h2).2
      apart := fun t h1 h2 => apart_of (by rw [c0]; exact K.ne) (r0 t h1 h2).1 (hg t h1 h2) }
  exact C.ends (opn_mono K.O hT) n6 (falls_of_sent I K M).1 (falls_of_sent I K M).2 hB hN hE

/-- **The same, from the state `Sent` on, without assuming no leader goes outside after `s`**: both leaders are not outside at `s` (`hl`, `hl'`).  Assumed up to `T'`: `k₀` rests on `R` and `k₁` is on `R`, `g` is below `R`, place and target, and at
most `1/4` below `R` or within `1/4` of its row, and the band; the leaders are not outside at the time `s`.  `N + 2` epochs more are left after `T'`. -/
theorem below_of_sent_ends {a : Fin w.1.m} {H V Q : ℝ} {N N' J T' : ℕ} {x₀ : Fin w.1.n → ℝ × ℝ} {Z : ℝ × ℝ} {z : Fin w.1.n} (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ z)
    (hl : offs b (plc r α c s l).1 ≤ 0) (hl' : offs b' (plc r α c s l').1 ≤ 0)
    (r0 : ∀ t, s ≤ t → t ≤ T' → (plc r α c t k₀).2 = R ∧ (tgt r α c t k₀).2 = R) (r1 : ∀ t, s ≤ t → t ≤ T' → (plc r α c t k₁).2 = R)
    (lo : ∀ t, s ≤ t → t ≤ T' → (plc r α c t g).2 < R ∧ (tgt r α c t g).2 < R)
    (hg : ∀ t, s ≤ t → t ≤ T' → |(plc r α c t g).2 - R| ≤ 1 / 4 ∨ |gap w.1.col (plc r α c t) R g| ≤ 1 / 4) (hB : Band r α c e V Q s T')
    (hN : 2 * Q + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N' * (δ / α)) (hE : r.EpochsBetween (w.1.n * ((N' + (N' + 2) + 1) + (25 + 1 + 1 + 1))) s T')
    (hE' : r.EpochsBetween (N + 2) T' T) : False :=
  steady_of_sent_ends I K M (epochs_le hE') (no_outside K.O.symm K.low.symm K.hN M.f0 M.fg hl r0 lo hE') (no_outside K.O K.low K.hN M.f0 M.fg hl' r0 lo hE')
    (fun t h1 h2 => ⟨(r0 t h1 h2).1, r1 t h1 h2⟩) hg hB hN hE

end SevenLastInside
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
