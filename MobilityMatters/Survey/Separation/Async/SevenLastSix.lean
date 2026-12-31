module

public import MobilityMatters.Survey.Separation.Async.SevenLastBadInside

@[expose] public section

/-!
# Even teams, `n = 6`: case C of the state `Held` is over in time, and case B up to the time when `g` leaves the row

Hub task 7645, after 7506 (`SevenLastMono.lean`) and 7545 (`SevenLastHeld.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of
[Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong,
and no survey row is booked.  **This does not close the task**: it settles its items (1), (2) and (3); item (4), the end of every start for `n = 6`, is OPEN.

The one-row start: all robots rest with the leaders at home; the follower `g` looks and takes the foreign colour `a` for its own; all other followers have the colour `a` and one height
`R`.  `SevenLastMono.over_or_held` leaves the state `Held`.  Case B: both leaders rest and `g` has a pending target.  Case C: the leader of the half of `g` has a pending target, and this
half has no two followers beside `g`, which needs `n = 6`.

## Item (1): where `8 ≤ n` is really used

Only one fact fails for `n = 6`: the half of `g` has ONE follower beside `g`, not two.

* `SevenLastHeld`: `Base8.pair`, for the half of `g` only.  Through it `under_ends` if `l'` leads this half, and so `lead_next`, `lead_event`, `onRow_next`, `off_next`, `begins_of_onRow` and
  `over_or_begins`.  And `nest_ex`: `Nest` asks for `k₀` and `k₁` beside `g`.  So every theorem with a hypothesis `Nest` says nothing for `n = 6`: `adrift_*`, `left_of_begins`, `left_ends`.
* `SevenLastLeft`, `SevenLastSent`, `SevenLastCaseOne`, `SevenLastInside`: the theorems with `Nest` (`astray_*`, `offRow_ends`, `sent_*` and those built on them).
* `SevenLastBadInside`: also `half_three` (three followers in a half), through it `Spot.others`, `Spot.lead`, `Spot.foll`, `Inv`, `Stretch` and `pair_lost`.
* Not real, `6 ≤ n` is enough: in `SevenLastHeld` `Base8.other`, `foll_next` and `cos (π / n) > 0` in `left_ends`; in `SevenLastLeft` the same cosine in `offRow_ends`, and
  `base_look_ends`; `Base8.pair` for the half WITHOUT `g` in the four later files.

This list was made by reading the proofs; it is not a theorem.  What is proved here for `6 ≤ n` confirms it for `foll_next`, `Base8.other` and the chain up to `left_of_begins`.

## Item (2): case C

`l'` leads the half of `g` and `k`; `u₁`, `u₂` are the followers of the other half, `u₁` nearer to its base.  The state `Bent` says: `k` rests on `R` in height, place and target; `g` stays
within `1/4` of `R`; `l'` is not inside, not above the home line, and its target is under this line; `u₁` and `u₂` never rise; and `u₂` is still on `R`, or `u₁` is so low that `k` cannot take
the colour of `g` for its own.  Every event keeps it (`Bent.next`):

* `k` and `g` never both fit to one level (`clash`), so no follower but these two reads a full pattern, and no leader reads a final phase.
* `k` stays: with the colour of `g` for its own it would need both `u₁` and `u₂` near `R + rank(g) - rank(a)`.  `g` moves only towards the exact height `R`.
* `u₂` gets its first new target only if `u₁` is on its row, or lower (`second_call`).  The other possible signal, for `u₁` still on the level, lies on another ray (`ray_not_sig`).
* `l'` has no good view once its place is under the home line, for a service would have its level at the place of `l'`, below `k` (`Bent.blind`).

One epoch puts the place of `l'` under the home line for ever.  Then `SevenLastMono.blind_beside` ends the start (`Bent.ends`).  The other leader may do what it likes.

## Item (3): case B up to `OffRow`

`under_ends6` is `SevenLastHeld.under_ends` for even `n ≥ 6`.  With it the chain of `SevenLastHeld` goes through with `6 ≤ n`.  The statements whose names end in `6` are generalisations of the
accepted ones of the same name; their proofs follow the accepted proofs, which could not be used as they stand because they take `Base8` or `Nest`.

## Status

Common to the statements over time: `Duo` (an admitted run of an even team and its two leaders), `Low`, `hN` and `hJ` (sizes of `H`, `N`, `J`), and a number of epochs that depends only on `J`, `N`
and `size δ w`.  `Opn`: the start is not over up to `T`, so a conclusion `False` means that the start is over by `T`.  `Base6` holds `Opn`, `6 ≤ n`, `Low`, `hN`, `hJ`, the colours of the leaders
among the followers, `x₀` with its team and cells, `g` a follower, and that `g` is the only follower whose colour is not `a`.

| Statement | Hypotheses | Status |
|---|---|---|
| `clash` | two colours; `k` on `R`, `g` within `1/4` of it; both within `1/4` of their rows under one level | PROVED here |
| `ray_not_sig` | `5 ≤ n`; two followers of one half, one nearer; ranks `1 ≤ j, k ≤ κ`; levels `Ξ ≤ R`; the proportionality equations `(sig n κ b Ξ (x u₂).1 k).1 - b = s * ((sig n κ b R (x u₁).1 j).1 - b)` and `(sig n κ b Ξ (x u₂).1 k).2 - R = s * ((sig n κ b R (x u₁).1 j).2 - R)` with `0 ≤ s` | PROVED here |
| `second_call` | `Team`, `n` even; no `WaitX`, no `HomeX`; `k`, `g` of two colours in or near `R` as in `clash`, `k` in the other half than `u₂`; the leader of this half on its base column, not above `R`; the half of `u₂` has the followers `u₁`, `u₂` only, `u₁` nearer and not above `R`; some leader not on its base column; a look of `u₂` | PROVED here |
| `halves_apart` | `Duo`; two followers, one in each half | PROVED here |
| `Bent.blind`, `Bent.no_home` | `Bent`, `Quad`, `Duo`; the place of `l'` is `Under` | PROVED here, one state |
| `Bent.look_k`, `Bent.look_g`, `Bent.look_u` | `Bent`, `Quad`, `Opn`, `t ≤ T`; a look of the follower | PROVED here, one look |
| `Bent.next` | `Bent`, `Quad`, `Opn`, `t ≤ T` | PROVED here, one event |
| `Bent.ends` | `Bent` at `s`; `Quad`, `Opn`, `Low`, `hN`, `hJ`; `J + N + 5` epochs | PROVED here, over time; **no hypothesis on the stretch** |
| `Base6.symm`, `.keep`, `.back`, `.beside`, `.other` | `Base6` | PROVED here |
| `quad_ex` | `Base6`, `n = 6`, `g` in the half of `b'` | PROVED here |
| `foll_next6` | `Base6`, `OnRow`, `t ≤ T` | PROVED here, one event |
| `under_ends6` | `Base6`; at `t`: the followers beside `g` rest on `R`; place and target of `g` within `1/4` of `R`; `l` not inside, place and target; `Rim`, `Below` and `Under` (target) for `l'`; `sunkEpochs` | PROVED here, over time; **no hypothesis on the stretch** |
| `case_c_ends` | the same, with `g` on `R`, `l'` on the home line with a pending target, not higher than its place and not further in | PROVED here, over time: **item (2)** |
| `lead_next6`, `lead_event6`, `onRow_next6`, `off_next6` | `Base6`, `OnRow`; not `Begins` at `t`; `sunkEpochs` after `t + 1`; a look of `l'` (`lead_next6`); `Off` (`off_next6`) | PROVED here, one event |
| `off_no_home6` | `Base6`, `OnRow`, `Off` | PROVED here, one state |
| `begins_of_onRow6` | `Base6`, `OnRow`, the target of `g` off `R`; epochs | PROVED here, over time |
| `over_or_begins6` | `Duo`, `6 ≤ n`, frame, `Low`, `hN`, `hJ`; the one-row start at `t` (all rest, leaders at home, `g` looks, `Views` with the foreign colour `a`, the others of colour `a` at one height); epochs | PROVED here, over time |
| `over_or_begins_of_restStep6` | `Duo`, `6 ≤ n`, frame, `Low`, `hN`, `hJ`; all rest, leaders at home, `LastStep` at `t`; epochs | PROVED here, over time |
| `nook_ex` | `Base6`; `g` in the half of `b` and next to a base | PROVED here |
| `left_of_begins6` | `Base6`, `Nook`, `Begins`; one epoch | PROVED here, over time |
| `over_or_left_of_restStep6` | the hypotheses of `over_or_begins_of_restStep6` | PROVED here, over time: **item (3)**; the start is over, or `OffRow` |
| `n = 6` after `OffRow`: `g` above the row, or below it, with its leader at the base, on the way to the signal point of `g`, or sent short of it | | OPEN; for `n ≥ 8` a part of this is proved in `SevenLastLeft` and the files after it, all with `Nest` |
| Item (4): `over_of_restStep` for `n = 6` without `TwoBeside`, or an admitted fair run from `Held` that is never over | | OPEN; neither is proved here |

Not treated at all: `n ≥ 8` after `OffRow` (task 7641), and odd teams (done elsewhere).

## Computation, not proof

Before the proof a program searched the states that follow case C, with `n = 6`, two colours and the literal rule, equality being tested modulo a prime.  It started from 108 classes of states
and saw 2.9 * 10^8 states in 679 s of processor time.  `k` never moved, `g`
never got a target more than `1/4` off `R`, the leader with the pending target never had a good view, and there was no homecoming after it moved; the last field of `Bent` was not tested.  But 96 of the 108 classes were cut off by the time limit, so it is evidence only, and nothing here uses it.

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

namespace SevenLastSix

open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenLooseHalt (inner_of)
open SevenLastFalls (Views look_read rk_close gap_eq)
open SevenReturns (offs_mix)
open SevenLooseBreak (Low Opn)
open SevenRowGroups (ne_zero offs_base)
open SevenHaltSix (Rim base_of_offs foll_ne)
open SevenOver (HomeX WaitX)
open SevenLoosePending (team_le)
open SevenLastMono (Pair pair_ex Under Below rest_or_under over_of_rowUnder home_look frozen_beside stay_or_home team_in home_in sunkEpochs falls_on lost_close views_row foreign_far
  over_of_quiet others_frozen drift_home service_of_good over_of_restGood)
open SevenLastHeld (OnRow Begins NextToBase OffRow Off band_look order_look ray_of_order)

/-! ## One view: a follower on `R` and one of another colour within `1/4` of it -/

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β R X v ρ : ℝ} {g k i l u₁ u₂ : Fin n} {z : ℝ × ℝ}

/-- **Two colours near one height fit to no pattern**: `k` on `R` and `g` within `1/4` of it cannot both be within `1/4` of their rows. -/
theorem clash (ne : col k ≠ col g) (kR : (x k).2 = R) (gR : |(x g).2 - R| ≤ 1 / 4) (hk : |gap col x X k| ≤ 1 / 4) (hg : |gap col x X g| ≤ 1 / 4) : False := by
  refine ne (rk_close (mem_palette col k) (mem_palette col g) (abs_lt.2 ?_))
  rw [gap_eq] at hk hg
  have h1 := abs_le.1 hk
  have h2 := abs_le.1 hg
  have h3 := abs_le.1 gR
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **The ray of a nearer follower is no signal for a farther one**, under a level that is not above the one of the ray. -/
theorem ray_not_sig (hn : 5 ≤ n) (hb : Base n b) (b1 : OnCol n (x u₁).1) (b2 : OnCol n (x u₂).1) (o1 : Own b (x u₁).1) (o2 : Own b (x u₂).1)
    (f1 : Foll n (x u₁).1) (f2 : Foll n (x u₂).1) (lt : |(x u₁).1 - b| < |(x u₂).1 - b|) {κ j k : ℕ} (j1 : 1 ≤ j) (j2 : j ≤ κ) (k1 : 1 ≤ k) (k2 : k ≤ κ) {s Ξ : ℝ}
    (hΞ : Ξ ≤ R) (h1 : (sig n κ b Ξ (x u₂).1 k).1 - b = s * ((sig n κ b R (x u₁).1 j).1 - b))
    (h2 : (sig n κ b Ξ (x u₂).1 k).2 - R = s * ((sig n κ b R (x u₁).1 j).2 - R)) (s0 : 0 ≤ s) : False := by
  obtain ⟨i₁, t₁, i1, i1', ht₁, e₁⟩ := col_offset hb b1 o1 f1
  obtain ⟨i₂, t₂, i2, i2', ht₂, e₂⟩ := col_offset hb b2 o2 f2
  have ab : ∀ {t : ℝ} {i : ℕ}, t = 1 ∨ t = -1 → |b + t * (i : ℝ) - b| = i := by
    intro t i ht
    rw [add_sub_cancel_left, abs_mul, Nat.abs_cast]
    rcases ht with rfl | rfl <;> norm_num
  rw [e₁, e₂, ab ht₁, ab ht₂] at lt
  have hlt : (i₁ : ℝ) + 1 ≤ i₂ := by exact_mod_cast lt
  rw [e₁, e₂, sig_eval n κ b _ _ i1 ht₁, sig_eval n κ b _ _ i2 ht₂] at h1 h2
  simp only at h1 h2
  obtain ⟨p1, q1⟩ := theta_mem i1 i1' j1 j2
  obtain ⟨p2, q2⟩ := theta_mem i2 i2' k1 k2
  have hκ : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have less : theta n κ i₁ j < theta n κ i₂ k := by
    unfold theta
    refine mul_lt_mul_of_pos_right ?_ (div_pos Real.pi_pos (mul_pos hn0 hκ))
    have a1 : (j : ℝ) ≤ κ := by exact_mod_cast j2
    have a2 : (1 : ℝ) ≤ k := by exact_mod_cast k1
    nlinarith
  generalize theta n κ i₁ j = A at *
  generalize theta n κ i₂ k = B at *
  have cA := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], q1⟩
  have cB := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], q2⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 less) (by linarith [Real.pi_pos])
  rw [Real.sin_sub] at hs
  have h3 : Real.cos B = s * Real.cos A := by
    have h1 : t₂ * Real.cos B = s * (t₁ * Real.cos A) := by linear_combination 3 * h1
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> nlinarith [mul_nonneg s0 cA.le]
  have h4 : Real.sin B ≤ s * Real.sin A := by nlinarith
  rw [h3] at hs
  linarith [mul_le_mul_of_nonneg_right h4 cA.le, mul_right_comm s (Real.cos A) (Real.sin A)]

/-- **The farther follower `u₂` of a half is called only when the nearer one is far below**: `k`, in the other half, is on `R`, the leader `p` of this other half is on its base
column and not above `R`, and `g` is within `1/4` of `R`.  Then `u₂` stays, or `u₁` is at most `1/3` above its row under `R`. -/
theorem second_call {b' : ℝ} {p : Fin n} (h : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hl : Leads x b l) (hp : Leads x b' p)
    (hbb : b ≠ b') (p0 : (x p).1 = b') (pR : (x p).2 ≤ R) (fk : Foll n (x k).1) (ok : Own b' (x k).1) (kR : (x k).2 = R) (fg : Foll n (x g).1)
    (gR : |(x g).2 - R| ≤ 1 / 4) (ne : col k ≠ col g) (f1 : Foll n (x u₁).1) (f2 : Foll n (x u₂).1) (o1 : Own b (x u₁).1) (o2 : Own b (x u₂).1)
    (lt : |(x u₁).1 - b| < |(x u₂).1 - b|) (two : ∀ f, Foll n (x f).1 → Own b (x f).1 → f = u₁ ∨ f = u₂) (nk : k ≠ u₂) (ng : g ≠ u₂) (r1 : (x u₁).2 ≤ R)
    (home : ¬ ∀ b l, Leads x b l → (x l).1 = b) (hT : Turn col x u₂ ρ z) : z = x u₂ ∨ (x u₁).2 ≤ R + 1 / 3 - (rk (palette col) (col u₁) + 1 / 2) := by
  have n12 : u₁ ≠ u₂ := fun h => by rw [h] at lt; exact lt_irrefl _ lt
  rcases SevenLastBadInside.gate h hW hH f2 hT with h0 | ⟨c, hc, hcol, X, hI⟩
  · exact .inl h0
  rcases SevenSeenService.foll_look h hW hH f2 hT with h0 | h0 | ⟨β, q, hq, oq, Ξ, j, j1, j2, hs, oth, hΞ, -, -⟩
  · exact .inl h0
  · exact absurd h0 home
  obtain rfl := own_unique hl.1 hq.1 (h.onCol f2) o2 oq
  obtain rfl := h.lead_one hq hl
  right
  generalize hv : (x u₂).2 = v at hI
  have ck := hcol k nk fk
  have cg := hcol g ng fg
  rcases hI with hI | hI
  swap
  · exfalso
    have h1 := (hI.1 _ (SevenLastBadInside.Shown.mem k) fk).1
    have h2 := (hI.1 _ (SevenLastBadInside.Shown.mem g) fg).1
    have e1 : ∀ f, c f = col f → off (palette col) X (((x f).1, (x f).2 - v), c f) = gap col x (X + v) f := fun f hf => by
      unfold off gap rowOf row; rw [hf]; ring
    rw [e1 k ck] at h1
    rw [e1 g cg] at h2
    exact clash ne kR gR h1 h2
  -- the level is `R`
  have lev : (x p).2 = X + v := by
    rcases hI.2.2 b' hp.1 _ (SevenLastBadInside.Shown.mem p) hp.2 with h1 | ⟨q', hq', hf', ho', ⟨s, -, -, e1, e2⟩, -⟩
    · have : (x p).2 - v = X := congrArg Prod.snd h1
      linarith
    · obtain ⟨f, rfl⟩ := SevenLastBadInside.Shown.ex hq'
      have h1 := SevenMixed.sig_off (Ξ := X) hp.1 (h.onCol hf') ho' hf' (rk_pos (hc f)) (rk_le _ _)
      have e1 : (x p).1 - b' = s * ((sigOf n (palette col) b' X (((x f).1, (x f).2 - v), c f)).1 - b') := e1
      have e2 : (x p).2 - v - X = s * ((sigOf n (palette col) b' X (((x f).1, (x f).2 - v), c f)).2 - X) := e2
      rw [p0, sub_self] at e1
      have s0 : s = 0 := (mul_eq_zero.1 e1.symm).resolve_right (sub_ne_zero.2 h1)
      rw [s0, zero_mul] at e2
      linarith
  have hX : X + v = R := by
    have r0 : (1 : ℝ) ≤ rk (palette col) (col k) := by exact_mod_cast rk_pos (mem_palette col k)
    rcases SevenLastBadInside.svc_foll ck fk hI with h1 | h1 | ⟨β, q', hq', oq', h1, -⟩
    · rw [← h1, kR]
    · unfold rowOf row at h1; linarith
    · exfalso
      obtain rfl := own_unique hq'.1 hp.1 (h.onCol fk) oq' ok
      obtain rfl := h.lead_one hq' hp
      exact SevenMixed.sig_off hp.1 (h.onCol fk) ok fk (rk_pos (mem_palette col k)) (rk_le _ _) ((congrArg Prod.fst h1).symm.trans p0)
  have sp := SevenRowGroups.sig_point (Ξ := Ξ) h.n5 ho hl.1 (h.onCol f2) o2 f2 j1 j2
  rw [← hs] at sp
  have b0 := ne_zero h.n5 ho hl.1
  have rr : rowOf col Ξ u₁ = Ξ - (rk (palette col) (col u₁) + 1 / 2) := rfl
  rcases hI.2.2 b hl.1 _ (SevenLastBadInside.Shown.mem q) hl.2 with h1 | ⟨q', hq', hf', ho', ⟨s, s0, s1, e1, e2⟩, hnear⟩
  · exfalso
    have : (x q).1 = b := congrArg Prod.fst h1
    rw [this, offs_base b0] at sp
    exact lt_irrefl _ sp.1
  obtain ⟨f, rfl⟩ := SevenLastBadInside.Shown.ex hq'
  have e1 : (x q).1 - b = s * ((sig n (palette col).card b X (x f).1 (rk (palette col) (c f))).1 - b) := e1
  have e2 : (x q).2 - v - X = s * ((sig n (palette col).card b X (x f).1 (rk (palette col) (c f))).2 - X) := e2
  have low : (x q).2 ≤ R := by
    have := (SevenRowGroups.sig_point (Ξ := X) h.n5 ho hl.1 (h.onCol hf') ho' hf' (rk_pos (hc f)) (rk_le _ _)).2.1
    nlinarith
  rcases oth u₁ f1 o1 n12 with h1 | h1
  swap
  · rw [h1, rr]; linarith [sp.2.2.1]
  rcases two f hf' ho' with rfl | rfl
  · exfalso
    have shift : ∀ Y, (sig n (palette col).card b Y (x f).1 (rk (palette col) (c f))).2 - Y = (sig n (palette col).card b X (x f).1 (rk (palette col) (c f))).2 - X :=
      fun Y => by unfold sig; ring
    refine ray_not_sig (R := R) h.n5 hl.1 (h.onCol f1) (h.onCol f2) o1 o2 f1 f2 lt (rk_pos (hc f)) (rk_le _ _) j1 j2 (h1 ▸ r1) (s := s) ?_ ?_ s0
    · rw [← hs, e1]; rfl
    · rw [← hs, shift R, ← e2]; linarith
  · have h2 : (x u₁).2 - v = X - ((rk (palette col) (c u₁) : ℝ) + 1 / 2) := hnear _ (SevenLastBadInside.Shown.mem u₁) f1 o1 lt
    rw [hcol u₁ n12 f1] at h2
    linarith

end view

/-! ## Case C: the state, and that every event keeps it -/

section bent

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k u₁ u₂ : Fin w.1.n}
  {s t T N J : ℕ} {H R : ℝ}

/-- **The four followers of a team of six**, columns and colours only: `g` and `k` are in the half of the base `b'`, `u₁` and `u₂` in the half of `b`, `u₁` nearer to it; `g` is the
only one whose colour is not that of `k`. -/
structure Quad (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (g k u₁ u₂ : Fin w.1.n) : Prop where
  fg : ∀ t, Inner w.1.n (plc r α c t g).1
  fk : ∀ t, Inner w.1.n (plc r α c t k).1
  f1 : ∀ t, Inner w.1.n (plc r α c t u₁).1
  f2 : ∀ t, Inner w.1.n (plc r α c t u₂).1
  og : ∀ t, Own b' (plc r α c t g).1
  ok : ∀ t, Own b' (plc r α c t k).1
  o1 : ∀ t, Own b (plc r α c t u₁).1
  o2 : ∀ t, Own b (plc r α c t u₂).1
  lt : ∀ t, |(plc r α c t u₁).1 - b| < |(plc r α c t u₂).1 - b|
  two : ∀ t f, Inner w.1.n (plc r α c t f).1 → Own b (plc r α c t f).1 → f = u₁ ∨ f = u₂
  ne : w.1.col k ≠ w.1.col g
  c1 : w.1.col u₁ = w.1.col k
  c2 : w.1.col u₂ = w.1.col k

/-- **The state of case C.**  `k` holds the height `R` and `g` is within `1/4` of it, places and targets; the leader `l'` of their half is on its base column or outside, not above the
home line to `R`, and has its target under this line.  The followers of the other half are not above `R` and do not rise; and the farther one rests on `R`, or the nearer one is
below every place at which `k` could take the colour of `g` for its own. -/
structure Bent (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' g k u₁ u₂ : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop where
  kp : (plc r α c t k).2 = R
  kt : (tgt r α c t k).2 = R
  gp : |(plc r α c t g).2 - R| ≤ 1 / 4
  gt : |(tgt r α c t g).2 - R| ≤ 1 / 4
  rim : Rim r α c b' l' t
  low : Below b' R (plc r α c t l')
  und : Under b' R (tgt r α c t l')
  p1 : (plc r α c t u₁).2 ≤ R
  d1 : (tgt r α c t u₁).2 ≤ (plc r α c t u₁).2
  p2 : (plc r α c t u₂).2 ≤ R
  d2 : (tgt r α c t u₂).2 ≤ (plc r α c t u₂).2
  ap : ((plc r α c t u₂).2 = R ∧ (tgt r α c t u₂).2 = R) ∨
    (plc r α c t u₁).2 < R + rk (palette w.1.col) (w.1.col g) - rk (palette w.1.col) (w.1.col k) - 1 / 2

theorem halves_apart (D : Duo r α c e b b' l l') (t : ℕ) {f f' : Fin w.1.n} (h : Inner w.1.n (plc r α c t f).1)
    (h' : Inner w.1.n (plc r α c t f').1) (o : Own b (plc r α c t f).1) (o' : Own b' (plc r α c t f').1) :
    f ≠ f' ∧ |(plc r α c t f).1 - b| < |(plc r α c t f').1 - b| ∧ |(plc r α c t f').1 - b'| < |(plc r α c t f).1 - b'| := by
  have on : ∀ {f}, Inner w.1.n (plc r α c t f).1 → OnCol w.1.n (plc r α c t f).1 := fun {f} hf => ⟨e f, (e f).isLt, Settle.inner_at D.n5 (D.cells t) hf⟩
  have hb := (D.lead t).1
  have hb' := (D.lead' t).1
  exact ⟨fun q => D.ne (own_unique hb hb' (on h) o (q ▸ o')), own_closer hb (on h) o fun q => D.ne (own_unique hb hb' (on h') q o'),
    own_closer hb' (on h') o' fun q => D.ne (own_unique hb hb' (on h) o q)⟩

/-- **Once the place of `l'` is under the home line, no leader has a good view.**  A service would have its level at the place of `l'`, below `k`; a final phase cannot hold `k` and `g`. -/
theorem Bent.blind {i : Fin w.1.n} {β : ℝ} (S : Bent r α c b' l' g k u₁ u₂ R t) (G : Quad r α c b b' g k u₁ u₂) (D : Duo r α c e b b' l l')
    (hU : Under b' R (plc r α c t l')) (hi : Leads (plc r α c t) β i) : ¬ Snd w.1.col (plc r α c t) i := by
  intro hS
  have z1 : offs b (plc r α c t l).1 ≤ 0 := not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 i hS
  have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' i hS) S.rim.1
  have tm := team_in D z1 z2.le
  have q0 := base_of_offs D.b0' z2
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col k) := by exact_mod_cast rk_pos (mem_palette w.1.col k)
  obtain ⟨a, ha, -, X, hX | hX⟩ := hS
  · have e1 : (plc r α c t l').2 = X := congrArg Prod.snd (SevenLastMono.service_home tm hi hX (D.lead' t) q0)
    have e2 : X < R := by
      rcases hU with h | ⟨h, -⟩
      · rw [z2, min_eq_left (by norm_num : (0 : ℝ) ≤ 2 / 5), e1] at h; linarith
      · rw [z2] at h; norm_num at h
    rcases SevenLastMono.service_good tm hi hX (G.fk t).foll fun b₁ q hq ho => by
        obtain rfl := own_unique hq.1 (D.lead' t).1 (tm.onCol (G.fk t).foll) ho (G.ok t)
        rw [tm.lead_one hq (D.lead' t)]; exact q0 with h | h
    · rw [S.kp] at h; linarith
    · rw [gap_eq, S.kp] at h; linarith
  · have near : ∀ {f}, Inner w.1.n (plc r α c t f).1 → |gap w.1.col (plc r α c t) X f| ≤ 1 / 4 := fun {f} hf => by
      have := SevenSeenInside.final_near hX hf (SevenLooseHalt.ne_of tm hf.foll hi)
      rwa [SevenSeenOver.lev_gap] at this
    exact clash G.ne S.kp S.gp (near (G.fk t)) (near (G.fg t))

/-- No homecoming then. -/
theorem Bent.no_home (S : Bent r α c b' l' g k u₁ u₂ R t) (G : Quad r α c b b' g k u₁ u₂) (D : Duo r α c e b b' l l') (hU : Under b' R (plc r α c t l')) :
    ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  have e1 := hH.1 k (G.fk t)
  obtain ⟨⟨-, k1⟩, k2⟩ := hH.2.1 b' l' (D.lead' t)
  rw [S.kp] at e1
  rcases hU with h | ⟨h, -⟩
  · rw [min_eq_left k1, k2, ← e1] at h; exact lt_irrefl _ h
  · linarith

/-- **A look of `k`**: it stays. -/
theorem Bent.look_k (S : Bent r α c b' l' g k u₁ u₂ R t) (G : Quad r α c b b' g k u₁ u₂) (O : Opn r α c e b b' l l' T) (ht : t ≤ T)
    (hT : Turn w.1.col (plc r α c t) k (δ / α) (tgt r α c (t + 1) k)) : (tgt r α c (t + 1) k).2 = R := by
  have D := O.duo
  have kg : k ≠ g := fun h => G.ne (by rw [h])
  rcases SevenLastMono.half_stay O ht S.rim.1 (G.fk t) (G.ok t) hT with h | ⟨z1, z2⟩
  · rw [h]; exact S.kp
  rcases look_read (team_in D z1.le z2.le) D.even (G.fk t).foll hT (home_in D z1 z2) with h | ⟨a, X, V, -⟩
  · rw [h]; exact S.kp
  exfalso
  have v0 := abs_le.1 V.own.1
  have vg := abs_le.1 (V.others g kg.symm (G.fg t).foll).1
  have v1 := abs_le.1 (V.others u₁ (halves_apart D t (G.f1 t) (G.fk t) (G.o1 t) (G.ok t)).1 (G.f1 t).foll).1
  have v2 := abs_le.1 (V.others u₂ (halves_apart D t (G.f2 t) (G.fk t) (G.o2 t) (G.ok t)).1 (G.f2 t).foll).1
  have gp := abs_le.1 S.gp
  rw [gap_eq] at vg v1 v2
  rw [G.c1] at v1
  rw [G.c2] at v2
  rw [S.kp] at v0
  unfold row at v0
  obtain rfl : a = w.1.col g := rk_close V.mem (mem_palette _ g) (abs_lt.2 ⟨by linarith [v0.1, v0.2, vg.1, vg.2, gp.1, gp.2], by linarith [v0.1, v0.2, vg.1, vg.2, gp.1, gp.2]⟩)
  rcases S.ap with ⟨h, -⟩ | h
  · rw [h] at v2
    exact G.ne (rk_close (mem_palette _ k) (mem_palette _ g) (abs_lt.2 ⟨by linarith [v0.1, v0.2, v2.1, v2.2], by linarith [v0.1, v0.2, v2.1, v2.2]⟩))
  · linarith [v0.1, v0.2, v1.1, v1.2]

/-- **A look of `g`**: its target stays within `1/4` of `R`. -/
theorem Bent.look_g (S : Bent r α c b' l' g k u₁ u₂ R t) (G : Quad r α c b b' g k u₁ u₂) (O : Opn r α c e b b' l l' T) (ht : t ≤ T)
    (hT : Turn w.1.col (plc r α c t) g (δ / α) (tgt r α c (t + 1) g)) : |(tgt r α c (t + 1) g).2 - R| ≤ 1 / 4 := by
  have D := O.duo
  have kg : k ≠ g := fun h => G.ne (by rw [h])
  rcases SevenLastMono.half_stay O ht S.rim.1 (G.fg t) (G.og t) hT with h | ⟨z1, z2⟩
  · rw [h]; exact S.gp
  have tm := team_in D z1.le z2.le
  rcases look_read tm D.even (G.fg t).foll hT (home_in D z1 z2) with h | ⟨a, X, V, β, s, b0, b1, hz, hs, -⟩
  · rw [h]; exact S.gp
  obtain ⟨g1, a1, -⟩ := halves_apart D t (G.f1 t) (G.fg t) (G.o1 t) (G.og t)
  obtain ⟨g2, a2, -⟩ := halves_apart D t (G.f2 t) (G.fg t) (G.o2 t) (G.og t)
  obtain ⟨-, a3, a3'⟩ := halves_apart D t (G.f2 t) (G.fk t) (G.o2 t) (G.ok t)
  have v0 := abs_le.1 V.own.1
  have vk := V.others k kg (G.fk t).foll
  have vk1 := abs_le.1 vk.1
  have gp := abs_le.1 S.gp
  rw [gap_eq, S.kp] at vk1
  obtain rfl : a = w.1.col k := by
    unfold row at v0
    exact rk_close V.mem (mem_palette _ k) (abs_lt.2 ⟨by linarith [v0.1, v0.2, vk1.1, vk1.2, gp.1, gp.2], by linarith [v0.1, v0.2, vk1.1, vk1.2, gp.1, gp.2]⟩)
  -- the row of `k` is exactly `R`
  have key : gap w.1.col (plc r α c t) X k = 0 := by
    by_contra h0
    obtain ⟨β₁, p, hp, -, hw, H1, -⟩ := vk.2 h0
    rcases SevenLastMono.two_bases D hp.1 with rfl | rfl
    · exact absurd (H1 u₂ g2 (G.f2 t).foll G.c2) (not_le.2 a3)
    have neg : gap w.1.col (plc r α c t) X k < 0 := by
      rcases hw with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd (G.ok t) h
    have neg2 : gap w.1.col (plc r α c t) X u₂ < 0 := by
      rw [gap_eq] at neg ⊢
      rw [S.kp] at neg
      rw [G.c2]; linarith [S.p2]
    obtain ⟨β₂, p', hp', -, -, H2, -⟩ := (V.others u₂ g2 (G.f2 t).foll).2 neg2.ne
    rcases SevenLastMono.two_bases D hp'.1 with rfl | rfl
    · exact absurd (H2 u₁ g1 (G.f1 t).foll (G.c1.trans G.c2.symm)) (not_le.2 (G.lt t))
    · exact absurd (H2 k kg (G.fk t).foll G.c2.symm) (not_le.2 a3')
  rw [gap_eq, S.kp] at key
  have s1 := abs_le.1 hs
  have e1 : (tgt r α c (t + 1) g).2 - R = ((plc r α c t g).2 - R) + β * (s - ((plc r α c t g).2 - R)) := by
    rw [hz]; unfold row; linear_combination (-β) * key
  rw [e1]
  exact abs_le.2 ⟨by nlinarith [gp.1, s1.1], by nlinarith [gp.2, s1.2]⟩

/-- **A look of a follower of the other half**: its target is not higher than its place; and if this follower is the farther one and gets a new target, the nearer one is at most `1/3`
above its row under `R`. -/
theorem Bent.look_u {i : Fin w.1.n} (S : Bent r α c b' l' g k u₁ u₂ R t) (G : Quad r α c b b' g k u₁ u₂) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hi : i = u₁ ∨ i = u₂)
    (hT : Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i)) :
    tgt r α c (t + 1) i = plc r α c t i ∨ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧
      (i = u₂ → (plc r α c t u₁).2 ≤ R + 1 / 3 - (rk (palette w.1.col) (w.1.col k) + 1 / 2)) := by
  have D := O.duo
  have fi : Inner w.1.n (plc r α c t i).1 := by rcases hi with rfl | rfl; exacts [G.f1 t, G.f2 t]
  have oi : Own b (plc r α c t i).1 := by rcases hi with rfl | rfl; exacts [G.o1 t, G.o2 t]
  by_cases z1 : 0 < offs b (plc r α c t l).1
  · exact .inl (SevenLastMono.out_stay O ht fi hT (D.lead t) z1)
  by_cases z2 : 0 < offs b' (plc r α c t l').1
  · exact .inl (SevenLastMono.out_stay O ht fi hT (D.lead' t) z2)
  rw [not_lt] at z1 z2
  have z2 := le_antisymm z2 S.rim.1
  have tm := team_in D z1 z2.le
  have hH := SevenLastMono.no_home_in D z1 z2.le
  have ik := (halves_apart D t fi (G.fk t) oi (G.ok t)).1
  have ig := (halves_apart D t fi (G.fg t) oi (G.og t)).1
  by_cases home : ∀ b l, Leads (plc r α c t) b l → (plc r α c t l).1 = b
  · rcases look_read tm D.even fi.foll hT home with h | ⟨a, X, V, -⟩
    · exact .inl h
    · exact (clash G.ne S.kp S.gp (V.others k ik.symm (G.fk t).foll).1 (V.others g ig.symm (G.fg t).foll).1).elim
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH fi.foll hT with h | h | ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩
  · exact .inl h
  · exact absurd h home
  by_cases h2 : i = u₂
  swap
  · exact .inr ⟨h, fun q => absurd q h2⟩
  subst h2
  have low : (plc r α c t l').2 ≤ R := by
    have := S.low
    unfold Below at this
    rwa [z2, min_eq_left (by norm_num : (0 : ℝ) ≤ 2 / 5), zero_div, add_zero] at this
  rcases second_call (k := k) (g := g) (u₁ := u₁) tm D.even (O.no_wait ht) hH (D.lead t) (D.lead' t) D.ne (base_of_offs D.b0' z2) low (G.fk t).foll (G.ok t) S.kp
      (G.fg t).foll S.gp G.ne (G.f1 t).foll fi.foll (G.o1 t) oi (G.lt t) (fun f hf ho => G.two t f (inner_of tm hf) ho) ik.symm ig.symm S.p1 home hT with h3 | h3
  · exact .inl h3
  · rw [G.c1] at h3
    exact .inr ⟨h, fun _ => h3⟩

/-- **The state of case C is kept by every event of an open run.** -/
theorem Bent.next (S : Bent r α c b' l' g k u₁ u₂ R t) (G : Quad r α c b b' g k u₁ u₂) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) :
    Bent r α c b' l' g k u₁ u₂ R (t + 1) := by
  have D := O.duo
  have mix : ∀ {i β}, plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β →
      (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := fun h => by rw [h]; rfl
  have hk : (plc r α c (t + 1) k).2 = R ∧ (tgt r α c (t + 1) k).2 = R := by
    rcases D.one t k with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · rw [mix e1, e2, S.kp, S.kt]; exact ⟨by ring, rfl⟩
    · exact ⟨by rw [e2]; exact S.kp, S.look_k G O ht hT⟩
  have hg : |(plc r α c (t + 1) g).2 - R| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) g).2 - R| ≤ 1 / 4 := by
    rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · rw [mix e1, e2]
      have p := abs_le.1 S.gp
      have q := abs_le.1 S.gt
      exact ⟨abs_le.2 ⟨by nlinarith [p.1, q.1], by nlinarith [p.2, q.2]⟩, S.gt⟩
    · exact ⟨by rw [e2]; exact S.gp, S.look_g G O ht hT⟩
  have down : ∀ {i}, i = u₁ ∨ i = u₂ → (tgt r α c t i).2 ≤ (plc r α c t i).2 →
      (plc r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c (t + 1) i).2 := by
    intro i hi hd
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · rw [mix e1, e2]; constructor <;> nlinarith
    · rw [e2]
      refine ⟨le_rfl, ?_⟩
      rcases S.look_u G O ht hi hT with h | ⟨h, -⟩
      · rw [h]
      · exact h
  obtain ⟨m1, m2⟩ := down (.inl rfl) S.d1
  obtain ⟨m3, m4⟩ := down (.inr rfl) S.d2
  have hl : Rim r α c b' l' (t + 1) ∧ Below b' R (plc r α c (t + 1) l') ∧ Under b' R (tgt r α c (t + 1) l') := by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e2, -⟩
    · exact ⟨SevenLastMono.rim_move D S.rim b0 b1 e1 e2, by rw [e1]; exact S.low.mix D.b0' S.und.below b0 b1, by rw [e2]; exact S.und⟩
    have hU : Under b' R (plc r α c t l') := by rw [← e0]; exact S.und
    have hS := S.blind G D hU (D.lead' t)
    have hH := S.no_home G D hU
    obtain ⟨k1, k2⟩ := D.bad_mono hl ⟨hH, hS⟩
    refine ⟨SevenLastMono.rim_quiet D S.rim ⟨hH, hS⟩, by rw [e2]; exact S.low, ?_⟩
    rcases hU with h | ⟨h, h'⟩
    · refine .inl (k2.trans_lt (h.trans_le ?_))
      have : min (offs b' (plc r α c t l').1) (2 / 5) ≤ min (offs b' (tgt r α c (t + 1) l').1) (2 / 5) := le_min (by rw [min_comm]; exact k1) (min_le_right _ _)
      linarith
    · obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, e3, e4, -⟩ := O.bad_look ht hl hH hS
      have w1 := hW k (G.fk t)
      rw [S.kp] at w1
      have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
      rcases hA with ⟨k, -⟩ | ⟨k, -⟩ | ⟨g1, g2, g3⟩ | ⟨-, g1, g2, g3⟩
      · exact absurd k h.ne'
      · linarith
      · have : 2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1 := by rw [min_eq_left h.le] at k1; exact k1
        refine .inl ?_
        rw [min_eq_right this]; linarith
      · rw [g2, sub_self, mul_zero, add_zero] at e3
        exact .inr ⟨by rw [e3]; exact h, k2.trans h'⟩
  refine ⟨hk.1, hk.2, hg.1, hg.2, hl.1, hl.2.1, hl.2.2, m1.trans S.p1, m2, m3.trans S.p2, m4, ?_⟩
  rcases S.ap with ⟨h1, h2⟩ | h
  swap
  · exact .inr (m1.trans_lt h)
  rcases D.one t u₂ with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
  · exact .inl ⟨by rw [mix e1, h1, h2]; ring, by rw [e2]; exact h2⟩
  · rcases S.look_u G O ht (.inr rfl) hT with h | ⟨-, h⟩
    · exact .inl ⟨by rw [e2]; exact h1, by rw [h]; exact h1⟩
    · have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
      exact .inr (m1.trans_lt (by linarith [h rfl]))

/-- **Case C is over in time**: from the state `Bent` an open run has less than `J + N + 5` epochs. -/
theorem Bent.ends (S : Bent r α c b' l' g k u₁ u₂ R s) (G : Quad r α c b b' g k u₁ u₂) (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) s T) : False := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have huT := epochs_le hE
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
  have bent : ∀ t, s ≤ t → t ≤ T → Bent r α c b' l' g k u₁ u₂ R t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => (ih (by omega)).next G O (by omega)
  have und : ∀ t, v ≤ t → t ≤ T → Under b' R (plc r α c t l') := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => by rw [v3]; exact S.und
    | succ t ht ih =>
      intro h
      rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
      · rw [e1]; exact (ih (by omega)).mix D.b0' (bent t (by omega) (by omega)).und b0 b1
      · rw [e2]; exact ih (by omega)
  refine SevenLastMono.blind_beside (g := k) (y := R) O hB hR (N := N) (by linarith) (G.fk 0) J u (bent u (by omega) (by omega)).rim
    (fun τ m1 m2 => (bent τ (by omega) m2).no_home G D (und τ (by omega) m2)) (fun τ m1 m2 _ => (bent τ (by omega) m2).blind G D (und τ (by omega) m2) (D.lead' τ))
    (fun τ m1 m2 => ⟨(bent τ (by omega) m2).kp, (bent τ (by omega) m2).kt⟩) ?_ hE
  have h5 := (bent u (by omega) (by omega)).und.below
  unfold Below at h5
  have h6 := min_le_right (offs b' (tgt r α c u l').1) (2 / 5)
  linarith [hH.1]

end bent

/-! ## Case B: from a last step at rest to the time when `g` leaves the row, for even `n ≥ 6` -/

section late

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k₀ : Fin w.1.n}
  {s t T N J : ℕ} {H R : ℝ} {x₀ : Fin w.1.n → ℝ × ℝ} {a : Fin w.1.m}

/-- What is fixed in the whole stretch, as `SevenLastHeld.Base8`, but with `6 ≤ n`. -/
structure Base6 (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g : Fin w.1.n) (a : Fin w.1.m) (H : ℝ) (N J : ℕ)
    (x₀ : Fin w.1.n → ℝ × ℝ) (T : ℕ) : Prop where
  O : Opn r α c e b b' l l' T
  n6 : 6 ≤ w.1.n
  low : Low r α c H l l'
  hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)
  hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α)
  hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p
  tm : Team x₀ w.1.col e
  cells : Settle.Cells x₀ e
  hg : Inner w.1.n (plc r α c 0 g).1
  mem : a ∈ palette w.1.col
  ne : a ≠ w.1.col g
  one : ∀ i, i ≠ g → Inner w.1.n (plc r α c 0 i).1 → w.1.col i = a

theorem Base6.symm (K : Base6 r α c e b b' l l' g a H N J x₀ T) : Base6 r α c e b' b l' l g a H N J x₀ T :=
  ⟨K.O.symm, K.n6, K.low.symm, K.hN, K.hJ, fun p hp => K.hP p hp.symm, K.tm, K.cells, K.hg, K.mem, K.ne, K.one⟩

/-- The columns of the followers never change. -/
theorem Base6.keep (K : Base6 r α c e b b' l l' g a H N J x₀ T) {f : Fin w.1.n} (hf : Inner w.1.n (x₀ f).1) (t : ℕ) :
    Inner w.1.n (plc r α c t f).1 ∧ (plc r α c t f).1 = (x₀ f).1 :=
  have D := K.O.duo
  have h := Settle.same_inner D.n5 K.cells (D.cells t) hf
  ⟨h, (Settle.inner_at D.n5 (D.cells t) h).trans (Settle.inner_at D.n5 K.cells hf).symm⟩

theorem Base6.back (K : Base6 r α c e b b' l l' g a H N J x₀ T) {f : Fin w.1.n} (hf : Inner w.1.n (plc r α c t f).1) : Inner w.1.n (x₀ f).1 :=
  Settle.same_inner K.O.duo.n5 (K.O.duo.cells t) K.cells hf

/-- **In each half there is a follower other than `g`.** -/
theorem Base6.beside (K : Base6 r α c e b b' l l' g a H N J x₀ T) {β : ℝ} (hβ : Base w.1.n β) :
    ∃ u, u ≠ g ∧ Inner w.1.n (x₀ u).1 ∧ Own β (x₀ u).1 := by
  have n6 := K.n6
  obtain ⟨i, i1, i2, i3⟩ := SevenLastMono.half_at (i := 1) K.tm K.cells K.O.duo.even hβ le_rfl (by omega)
  obtain ⟨j, j1, j2, j3⟩ := SevenLastMono.half_at (i := 2) K.tm K.cells K.O.duo.even hβ (by omega) (by omega)
  by_cases hi : i = g
  · refine ⟨j, ?_, j1, j2⟩
    rintro rfl; rw [hi, j3] at i3; norm_num at i3
  · exact ⟨i, hi, i1, i2⟩

/-- A follower other than `g`. -/
theorem Base6.other (K : Base6 r α c e b b' l l' g a H N J x₀ T) (t : ℕ) : ∃ k, k ≠ g ∧ Inner w.1.n (plc r α c t k).1 := by
  obtain ⟨i, i1, i2, -⟩ := K.beside (K.O.duo.lead 0).1
  exact ⟨i, i1, (K.keep i2 t).1⟩

/-- **For six robots the four followers are `Quad`**, if `g` is in the half of the base `b'`. -/
theorem quad_ex (K : Base6 r α c e b b' l l' g a H N J x₀ T) (h6 : w.1.n = 6) (og : Own b' (x₀ g).1) :
    ∃ k u₁ u₂, Quad r α c b b' g k u₁ u₂ ∧ k ≠ g ∧ u₁ ≠ g ∧ u₂ ≠ g := by
  have D := K.O.duo
  have hb := (D.lead 0).1
  have hb' := (D.lead' 0).1
  have on : ∀ {f}, Inner w.1.n (x₀ f).1 → OnCol w.1.n (x₀ f).1 := fun {f} hf => ⟨e f, (e f).isLt, Settle.inner_at D.n5 K.cells hf⟩
  have hg := K.back K.hg
  obtain ⟨k, k1, k2, k3⟩ := K.beside hb'
  obtain ⟨u₁, i1, i2, i3⟩ := SevenLastMono.half_at (i := 1) K.tm K.cells D.even hb le_rfl (by omega)
  obtain ⟨u₂, j1, j2, j3⟩ := SevenLastMono.half_at (i := 2) K.tm K.cells D.even hb (by omega) (by omega)
  have alien : ∀ {f}, Inner w.1.n (x₀ f).1 → Own b (x₀ f).1 → f ≠ g := fun hf ho q => D.ne (own_unique hb hb' (on hf) ho (q ▸ og))
  have cl : ∀ {f}, Inner w.1.n (x₀ f).1 → f ≠ g → w.1.col f = a := fun hf hne => K.one _ hne (K.keep hf 0).1
  refine ⟨k, u₁, u₂, ⟨fun t => (K.keep hg t).1, fun t => (K.keep k2 t).1, fun t => (K.keep i1 t).1, fun t => (K.keep j1 t).1, fun t => by rw [(K.keep hg t).2]; exact og,
    fun t => by rw [(K.keep k2 t).2]; exact k3, fun t => by rw [(K.keep i1 t).2]; exact i2, fun t => by rw [(K.keep j1 t).2]; exact j2,
    fun t => by rw [(K.keep i1 t).2, (K.keep j1 t).2, i3, j3]; norm_num, fun t f hf ho => ?_, by rw [cl k2 k1]; exact K.ne, by rw [cl i1 (alien i1 i2), cl k2 k1],
    by rw [cl j1 (alien j1 j2), cl k2 k1]⟩, k1, alien i1 i2, alien j1 j2⟩
  have hf' := K.back hf
  rw [(K.keep hf' t).2] at ho
  obtain ⟨i, q, q1, q2, hq, hd⟩ := col_offset hb (on hf') ho hf'.foll
  have hd : |(x₀ f).1 - b| = i := by
    rw [hd, add_sub_cancel_left, abs_mul, Nat.abs_cast]
    rcases hq with rfl | rfl <;> norm_num
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
  · exact .inl (K.tm.foll_inj hf'.foll i1.foll (dist_one D.even hb (on hf') (on i1) (hd.trans i3.symm)))
  · exact .inr (K.tm.foll_inj hf'.foll j1.foll (dist_one D.even hb (on hf') (on j1) (hd.trans j3.symm)))

/-- **The followers in one event**, for even `n ≥ 6`: the others rest at `R`, and `g` stays within `1/4` of `R`.  (`SevenLastHeld.foll_next` is the case `8 ≤ n`.) -/
theorem foll_next6 (K : Base6 r α c e b b' l l' g a H N J x₀ T) (ht : t ≤ T) (S : OnRow r α c b b' l l' g R t) :
    (∀ i, i ≠ g → Inner w.1.n (plc r α c (t + 1) i).1 → (plc r α c (t + 1) i).2 = R ∧ tgt r α c (t + 1) i = plc r α c (t + 1) i) ∧
      |(plc r α c (t + 1) g).2 - R| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) g).2 - R| ≤ 1 / 4 := by
  have D := K.O.duo
  have n6 := K.n6
  have look : ∀ {i}, Inner w.1.n (plc r α c t i).1 → Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) →
      tgt r α c (t + 1) i = plc r α c t i ∨ offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
    intro i hi hT
    rcases S.p.1.1.eq_or_lt with z1 | z1
    · rcases S.p'.1.1.eq_or_lt with z2 | z2
      · exact .inr ⟨z1.symm, z2.symm⟩
      · exact .inl (SevenLastMono.out_stay K.O ht hi hT (D.lead' t) z2)
    · exact .inl (SevenLastMono.out_stay K.O ht hi hT (D.lead t) z1)
  have one : ∀ j, j ≠ g → Foll w.1.n (plc r α c t j).1 → Inner w.1.n (plc r α c t j).1 → w.1.col j = a := fun j hj _ hj' => K.one j hj (D.inner 0 hj')
  refine ⟨fun i hig hi => ?_, ?_⟩
  · have hi' := D.inner t hi
    obtain ⟨i1, i2⟩ := S.others i hig hi'
    rcases D.one t i with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · have e3 : plc r α c (t + 1) i = plc r α c t i := by
        rw [e1, i2]; refine Prod.ext ?_ ?_
        · show _ + β * (_ - _) = _; ring
        · show _ + β * (_ - _) = _; ring
      rw [e2, e3]; exact ⟨i1, i2⟩
    · rw [e2]
      refine ⟨i1, ?_⟩
      rcases look hi' hT with h | ⟨z1, z2⟩
      · exact h
      have tm := team_in D z1.le z2.le
      have hR : row (R + rk (palette w.1.col) a + 1 / 2) (rk (palette w.1.col) a) = R := by unfold row; ring
      have h0 : ∀ j, j ≠ g → Foll w.1.n (plc r α c t j).1 → gap w.1.col (plc r α c t) (R + rk (palette w.1.col) a + 1 / 2) j = 0 := fun j hj hj' => by
        rw [gap_eq, one j hj hj' (inner_of tm hj'), (S.others j hj (inner_of tm hj')).1]; ring
      exact frozen_beside (Ξ := R + rk (palette w.1.col) a + 1 / 2) tm (by omega) D.even hi'.foll hig (D.inner t K.hg).foll hT (home_in D z1 z2) K.mem K.ne.symm
        (by rw [hR]; exact S.gp) (fun j hj hj' => one j hj hj' (inner_of tm hj')) (fun j hj hj' => by rw [h0 j hj hj', abs_zero]; norm_num)
        fun j hj hj' h => absurd (h0 j hj hj') h
  · rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · rw [e1, e2]
      refine ⟨?_, S.gt⟩
      show |(plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) - R| ≤ 1 / 4
      have p := abs_le.1 S.gp
      have q := abs_le.1 S.gt
      exact abs_le.2 ⟨by nlinarith [p.1, q.1], by nlinarith [p.2, q.2]⟩
    · rw [e2]
      refine ⟨S.gp, ?_⟩
      rcases look (D.inner t K.hg) hT with h | ⟨z1, z2⟩
      · rw [h]; exact S.gp
      have tm := team_in D z1.le z2.le
      exact band_look tm (by omega) D.even (D.inner t K.hg).foll hT (home_in D z1 z2) K.mem (fun j hj hj' => one j hj hj' (inner_of tm hj'))
        (fun j hj hj' => (S.others j hj (inner_of tm hj')).1) S.gp

/-- **A leader with its target under the home line ends the start, for even `n ≥ 6`**, whatever the other leader does on its side of its base column.  If the half of `l'` has two followers
beside `g`, this is `SevenLastMono.over_of_sunk`; if not, `n = 6` and `g` is in the half of `l'`, and this is case C (`Bent.ends`). -/
theorem under_ends6 (K : Base6 r α c e b b' l l' g a H N J x₀ T) (row : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = R ∧ tgt r α c t i = plc r α c t i)
    (gp : |(plc r α c t g).2 - R| ≤ 1 / 4) (gt : |(tgt r α c t g).2 - R| ≤ 1 / 4)
    (p1 : 0 ≤ offs b (plc r α c t l).1) (p2 : 0 ≤ offs b (tgt r α c t l).1) (R₂ : Rim r α c b' l' t) (low : Below b' R (plc r α c t l')) (und : Under b' R (tgt r α c t l'))
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) : False := by
  have D := K.O.duo
  have n6 := K.n6
  by_cases hp : Pair x₀ g b'
  · obtain ⟨k₁, k₀, n1, n0, i1, i0, o1, o0, lt⟩ := hp
    obtain ⟨u, un, iu, ou⟩ := K.beside (D.lead t).1
    have cl : ∀ {f}, Inner w.1.n (x₀ f).1 → f ≠ g → w.1.col f = a := fun hf hne => K.one _ hne (K.keep hf 0).1
    have on : ∀ {f}, Inner w.1.n (x₀ f).1 → OnCol w.1.n (x₀ f).1 := fun {f} hf => ⟨e f, (e f).isLt, Settle.inner_at D.n5 K.cells hf⟩
    obtain ⟨j0, c0⟩ := K.keep i0 t
    obtain ⟨j1, c1⟩ := K.keep i1 t
    obtain ⟨ju, cu⟩ := K.keep iu t
    obtain ⟨p0, t0⟩ := row k₀ n0 j0
    obtain ⟨q1, t1⟩ := row k₁ n1 j1
    obtain ⟨u', h1, h2⟩ := SevenLastMono.over_of_sunk (R := R) D n6 K.O.frame K.low K.hN K.hJ K.hP (k₀ := k₀) (k₁ := k₁) (u := u)
      ⟨j0.foll, j1.foll, ju.foll, (cl i1 n1).trans (cl i0 n0).symm, (cl iu un).trans (cl i0 n0).symm, by rw [c0, c1]; exact lt,
        by rw [c0, cu]; exact own_closer (D.lead t).1 (on iu) ou fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (on i0) h o0), by rw [c0]; exact o0, by rw [c1]; exact o1⟩ j0 j1 ju
      ⟨p0, by rw [t0]; exact p0, by rw [q1, sub_self, abs_zero]; norm_num, by rw [t1, q1, sub_self, abs_zero]; norm_num, R₂, low, und, fun h => by
        rcases h with h | h
        · exact absurd p1 (not_le.2 h)
        · exact absurd p2 (not_le.2 h)⟩ hE
    exact K.O.opn u' h1 h2
  have og : Own b' (x₀ g).1 := by
    by_contra h
    exact hp (pair_ex K.tm K.cells D.even n6 (D.lead' t).1 (.inl h))
  have h6 : w.1.n = 6 := by
    by_contra h
    refine hp (pair_ex K.tm K.cells D.even n6 (D.lead' t).1 (.inr ?_))
    have := D.even
    rw [Nat.not_odd_iff_even] at this
    obtain ⟨q, hq⟩ := this
    omega
  obtain ⟨k, u₁, u₂, G, k1, k2, k3⟩ := quad_ex K h6 og
  obtain ⟨a1, a2⟩ := row k k1 (G.fk t)
  obtain ⟨b1, b2⟩ := row u₁ k2 (G.f1 t)
  obtain ⟨c1, c2⟩ := row u₂ k3 (G.f2 t)
  exact Bent.ends ⟨a1, by rw [a2]; exact a1, gp, gt, R₂, low, und, b1.le, by rw [b2], c1.le, by rw [c2], .inl ⟨c1, by rw [c2]; exact c1⟩⟩ G K.O K.low K.hN K.hJ
    (epochs_fewer hE (by unfold sunkEpochs; omega))

/-- **Case C of `SevenLastMono.Held` is over in time**, for even `n ≥ 6`: the leader `l'` rests nowhere, that is, it has a pending target.  The followers beside `g` rest on `R`, `g` is on `R` with
its target at most `1/4` away, `l'` is on the home line, and `l` is on its base column or outside.  `R₂` and `fall` say what the history of the one-row start gives (`SevenLastMono.falls_on`):
the target of `l'` is not higher than its place and not further in.  `Held` does not record this, nor the bound `gt`; `over_or_begins6` proves both. -/
theorem case_c_ends (K : Base6 r α c e b b' l l' g a H N J x₀ T) (row : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = R ∧ tgt r α c t i = plc r α c t i)
    (gR : (plc r α c t g).2 = R) (gt : |(tgt r α c t g).2 - R| ≤ 1 / 4) (p1 : 0 ≤ offs b (plc r α c t l).1) (p2 : 0 ≤ offs b (tgt r α c t l).1)
    (line : offs b' (plc r α c t l').1 ≤ 2 / 5 ∧ (plc r α c t l').2 = R + offs b' (plc r α c t l').1 / 4) (R₂ : Rim r α c b' l' t)
    (fall : (tgt r α c t l').2 ≤ (plc r α c t l').2 ∧ min (2 / 5) (offs b' (plc r α c t l').1) ≤ offs b' (tgt r α c t l').1) (pend : tgt r α c t l' ≠ plc r α c t l')
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) : False :=
  under_ends6 K row (by rw [gR, sub_self, abs_zero]; norm_num) gt p1 p2 R₂ (by unfold Below; rw [min_eq_left line.1, line.2])
    ((rest_or_under K.O.duo.b0' line.1 line.2 fall).resolve_left pend) hE

/-- **One look of a leader on the home line**, for even `n ≥ 6`: it goes on along the line, and if this is no homecoming, it stays, `2/5` outside, and `g` is not below `R`.  In every
other case the start is over in time, or a service begins while `g` has an old target.  (`SevenLastHeld.lead_next` is the case `8 ≤ n`.) -/
theorem lead_next6 (K : Base6 r α c e b b' l l' g a H N J x₀ T) (S : OnRow r α c b b' l l' g R t) (hl : r.Looks t l') (hno : ¬ Begins r α c g R t)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) :
    SevenMixed.Line b' R (tgt r α c (t + 1) l') ∧ offs b' (tgt r α c (t + 1) l').1 ≤ offs b' (plc r α c t l').1 ∧
      ((¬ ∃ H, HomeX (plc r α c t) H) → tgt r α c (t + 1) l' = plc r α c t l' ∧ offs b' (plc r α c t l').1 = 2 / 5 ∧ R ≤ (plc r α c t g).2) := by
  have O := K.O
  have D := O.duo
  have n6 := K.n6
  have hT := epochs_le hE
  obtain ⟨e0, e1, hTu⟩ := D.look hl
  obtain ⟨k, hkg, hk⟩ := K.other t
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · refine ⟨?_, ?_, fun h => absurd hH h⟩ <;> obtain ⟨H₁, hH₁⟩ := hH <;> obtain ⟨H', hH', β, b0, b1, hz⟩ := home_look D.n5 (D.lead' t) hH₁ hTu <;>
      obtain rfl : H' = R := (hH'.1 k hk).symm.trans (S.others k hkg hk).1
    · rw [hz]; exact S.p'.mix D.b0' (SevenMixed.Line.base b' H') b0 b1
    · rw [hz]
      show offs b' (_ + β * (b' - _)) ≤ _
      rw [offs_mix D.b0', offs_base D.b0']
      nlinarith [S.p'.1.1]
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · exfalso
    have z1 : offs b (plc r α c t l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 l' hS) S.p.1.1
    have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' l' hS) S.p'.1.1
    have tm := team_in D z1.le z2.le
    have home := home_in D z1 z2
    have r1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos K.mem
    have r2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    have gp := abs_le.1 S.gp
    have hR : row (R + rk (palette w.1.col) a + 1 / 2) (rk (palette w.1.col) a) = R := by unfold row; ring
    have calm : ∀ j, j ≠ g → Foll w.1.n (plc r α c t j).1 →
        SevenLastFalls.Calm w.1.col (plc r α c t) g j (gap w.1.col (plc r α c t) (R + rk (palette w.1.col) a + 1 / 2) j) := fun j hj hj' => by
      have hj' := inner_of tm hj'
      have : gap w.1.col (plc r α c t) (R + rk (palette w.1.col) a + 1 / 2) j = 0 := by
        rw [gap_eq, K.one j hj (D.inner 0 hj'), (S.others j hj hj').1]; ring
      rw [this]; exact ⟨by rw [abs_zero]; norm_num, fun h => absurd rfl h⟩
    have far : 3 / 4 ≤ |gap w.1.col (plc r α c t) (R + rk (palette w.1.col) a + 1 / 2) g| := by
      rw [gap_eq]
      rcases Nat.lt_trichotomy (rk (palette w.1.col) (w.1.col g)) (rk (palette w.1.col) a) with h | h | h
      · have : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
      · exact absurd (rk_eq_of_mem K.mem (mem_palette _ _) h.symm) K.ne
      · have : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    have hgf := (D.inner t K.hg).foll
    obtain ⟨-, -, -, h2, h3⟩ := SevenLastMono.service_of_good tm (by omega) D.even home calm hgf far (by linarith) (fun j hj hj' => K.one j hj (D.inner 0 (inner_of tm hj')))
      (D.lead' t) hS
    rw [hR] at h2 h3
    have gR : (plc r α c t g).2 = R := h2.resolve_right fun h => by rw [gap_eq] at h; linarith
    have rest : ∀ β p, Leads (plc r α c t) β p → tgt r α c t p = plc r α c t p := fun β p hp => by
      have key : ∀ {β p}, β ≠ 0 → SevenMixed.Line β R (plc r α c t p) → SevenMixed.Line β R (tgt r α c t p) → offs β (tgt r α c t p).1 ≤ offs β (plc r α c t p).1 →
          offs β (plc r α c t p).1 = 0 → tgt r α c t p = plc r α c t p := fun hβ h1 h2 h3 h4 => by
        have h5 := le_antisymm (h3.trans h4.le) h2.1.1
        exact Prod.ext (SevenReturns.offs_inj hβ (h5.trans h4.symm)) (by rw [h1.2, h2.2, h4, h5])
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact key D.b0 S.p S.y S.o z1
      · exact key D.b0' S.p' S.y' S.o' z2
    by_cases hgr : tgt r α c t g = plc r α c t g
    · refine O.opn t (by omega) (SevenLastMono.over_of_restGood D (by omega) (funext fun i => ?_) home calm hgf far (D.lead' t) hS)
      by_cases hi : Inner w.1.n (plc r α c t i).1
      · by_cases hig : i = g
        · rw [hig]; exact hgr
        · exact (S.others i hig hi).2
      · unfold Inner at hi
        push Not at hi
        obtain ⟨β, h4, h5⟩ := hi
        exact rest β i ⟨h4, h5⟩
    · exact hno ⟨S.others, ⟨gR, S.gt, hgr⟩, fun β p hp => ⟨h3 β p hp, rest β p hp⟩, b', l', D.lead' t, hl, hS⟩
  -- a bad look
  have same : tgt r α c (t + 1) l' = plc r α c t l' := by
    obtain ⟨k1, k2⟩ := D.bad_mono hl ⟨hH, hS⟩
    refine (rest_or_under D.b0' S.p'.1.2 S.p'.2 ⟨k2, k1⟩).resolve_right fun hU => ?_
    obtain ⟨hF, gp1, gt1⟩ := foll_next6 K (by omega) S
    have hne : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (h ▸ (D.lead' t).2))
    have e3 : tgt r α c (t + 1) l = tgt r α c t l := by
      rcases D.one t l with ⟨-, -, -, -, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (SevenNoSink.looks_same h hl) hne
    refine under_ends6 (R := R) K hF gp1 gt1 (by rw [e1]; exact S.p.1.1) (by rw [e3]; exact S.y.1.1) ⟨by rw [e1]; exact S.p'.1.1, ?_, fun h => ?_⟩ ?_ hU hE
    · exact (le_min (by norm_num) S.p'.1.1).trans k1
    · rw [e1] at h; exact (lt_min (by norm_num) h).trans_le k1
    · rw [e1]; unfold Below; rw [min_eq_left S.p'.1.2, S.p'.2]
  rw [same]
  refine ⟨S.p', le_rfl, fun _ => ⟨rfl, ?_⟩⟩
  obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, e3, e4, hd⟩ := O.bad_look (by omega) hl hH hS
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have w1 := hW k hk
  have w2 := hW g (D.inner t K.hg)
  rw [(S.others k hkg hk).1] at w1
  have hy := S.p'
  unfold SevenMixed.Line at hy
  rw [same] at e3 e4 hd
  have hβ : β = 1 := by
    refine hd.resolve_right fun h => ?_
    have := pow_pos D.step_pos 2
    rw [sub_self, sub_self] at h
    have h0 : (0 : ℝ) ^ 2 + 0 ^ 2 = 0 := by norm_num
    linarith
  subst hβ
  rcases hA with ⟨k1, -, -, k4⟩ | ⟨k1, -, k3, -⟩ | ⟨k1, -, -⟩ | ⟨-, k2, -, k4⟩
  · exact ⟨k1, by rw [k1] at hy; linarith [hy.2]⟩
  · linarith
  · linarith [hy.1.1, hy.2]
  · linarith

/-- One event of a leader on the home line, for even `n ≥ 6`. -/
theorem lead_event6 (K : Base6 r α c e b b' l l' g a H N J x₀ T) (S : OnRow r α c b b' l l' g R t) (hno : ¬ Begins r α c g R t)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) :
    SevenMixed.Line b' R (plc r α c (t + 1) l') ∧ SevenMixed.Line b' R (tgt r α c (t + 1) l') ∧ offs b' (tgt r α c (t + 1) l').1 ≤ offs b' (plc r α c (t + 1) l').1 ∧
      offs b' (plc r α c (t + 1) l').1 ≤ offs b' (plc r α c t l').1 := by
  have D := K.O.duo
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    have := S.o'
    rw [e2, e3]
    exact ⟨by rw [e1]; exact S.p'.mix D.b0' S.y' b0 b1, S.y', by nlinarith, by nlinarith⟩
  · obtain ⟨h1, h2, -⟩ := lead_next6 K S hl hno hE
    rw [e2]; exact ⟨S.p', h1, h2, le_rfl⟩

/-- **One event keeps the state**, or a service begins; for even `n ≥ 6`. -/
theorem onRow_next6 (K : Base6 r α c e b b' l l' g a H N J x₀ T) (S : OnRow r α c b b' l l' g R t) (hno : ¬ Begins r α c g R t)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) : OnRow r α c b b' l l' g R (t + 1) := by
  have hT := epochs_le hE
  obtain ⟨h1, h2, h3⟩ := foll_next6 K (by omega) S
  obtain ⟨p1, p2, p3, -⟩ := lead_event6 K S hno hE
  obtain ⟨q1, q2, q3, -⟩ := lead_event6 K.symm S.symm hno hE
  exact ⟨h1, h2, h3, q1, q2, q3, p1, p2, p3⟩

/-- Nobody is called home in the state `SevenLastHeld.Off`, for even `n ≥ 6`. -/
theorem off_no_home6 (K : Base6 r α c e b b' l l' g a H N J x₀ T) (S : OnRow r α c b b' l l' g R t) (A : Off r α c b b' l l' g R t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  have D := K.O.duo
  rcases A with ⟨h1, -⟩ | ⟨z1, z2⟩
  · rintro ⟨H', hH⟩
    obtain ⟨k, hkg, hk⟩ := K.other t
    exact h1 ((hH.1 g (D.inner t K.hg)).trans ((hH.1 k hk).symm.trans (S.others k hkg hk).1))
  · exact SevenLastMono.no_home_in D z1.le z2.le

/-- One event keeps `SevenLastHeld.Off`, for even `n ≥ 6`. -/
theorem off_next6 (K : Base6 r α c e b b' l l' g a H N J x₀ T) (S : OnRow r α c b b' l l' g R t) (hno : ¬ Begins r α c g R t)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) (A : Off r α c b b' l l' g R t) : Off r α c b b' l l' g R (t + 1) := by
  have D := K.O.duo
  have hT := epochs_le hE
  have homes : offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 → Off r α c b b' l l' g R (t + 1) := fun ⟨z1, z2⟩ => by
    obtain ⟨p1, -, -, p4⟩ := lead_event6 K S hno hE
    obtain ⟨q1, -, -, q4⟩ := lead_event6 K.symm S.symm hno hE
    exact .inr ⟨le_antisymm (q4.trans z1.le) q1.1.1, le_antisymm (p4.trans z2.le) p1.1.1⟩
  rcases A with ⟨h1, h2⟩ | A
  swap
  · exact homes A
  rcases D.one t g with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hT'⟩
  · have e3 : plc r α c (t + 1) g = plc r α c t g := by
      rw [e1, h2]; refine Prod.ext ?_ ?_
      · show _ + β * (_ - _) = _; ring
      · show _ + β * (_ - _) = _; ring
    exact .inl ⟨by rw [e3]; exact h1, by rw [e2, e3]; exact h2⟩
  · by_cases z1 : 0 < offs b (plc r α c t l).1
    · exact .inl ⟨by rw [e2]; exact h1, by rw [e2]; exact SevenLastMono.out_stay K.O (by omega) (D.inner t K.hg) hT' (D.lead t) z1⟩
    by_cases z2 : 0 < offs b' (plc r α c t l').1
    · exact .inl ⟨by rw [e2]; exact h1, by rw [e2]; exact SevenLastMono.out_stay K.O (by omega) (D.inner t K.hg) hT' (D.lead' t) z2⟩
    exact homes ⟨le_antisymm (not_lt.1 z1) S.p.1.1, le_antisymm (not_lt.1 z2) S.p'.1.1⟩

/-- **If `g` has a target off the row, a service begins within three epochs**, in an open run, for even `n ≥ 6`.  (`SevenLastHeld.begins_of_onRow` is the case `8 ≤ n`.) -/
theorem begins_of_onRow6 (K : Base6 r α c e b b' l l' g a H N J x₀ T) (S : OnRow r α c b b' l l' g R s) (hgt : (tgt r α c s g).2 ≠ R)
    (hE : r.EpochsBetween (3 + sunkEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Begins r α c g R τ ∧ r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) τ T := by
  by_contra hno'
  push Not at hno'
  have O := K.O
  have D := O.duo
  obtain ⟨u₃, ⟨u₁, E₁, u₂, E₂, u₃', E₃, h₃⟩, hE⟩ := epochs_add 3 hE
  have h₃ : u₃' ≤ u₃ := h₃
  have hu := epochs_le hE
  have hno : ∀ τ, s ≤ τ → τ ≤ u₃ → ¬ Begins r α c g R τ := fun τ h1 h2 h3 => hno' τ h1 (h2.trans hu) h3 (epochs_earlier h2 hE)
  have E' : ∀ {t}, t < u₃ → r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T := fun h => epochs_earlier h hE
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E₁ g
  obtain ⟨v', v1', v2', v3', -⟩ := SevenLooseCut.next_look D E₂ l'
  obtain ⟨v'', v1'', v2'', v3'', -⟩ := SevenLooseCut.next_look D E₃ l
  have rows : ∀ t, s ≤ t → t ≤ u₃ → OnRow r α c b b' l l' g R t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => onRow_next6 K (ih (by omega)) (hno t ht (by omega)) (E' (by omega))
  have off : ∀ t, v ≤ t → t ≤ u₃ → Off r α c b b' l l' g R t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl ⟨by rw [v4]; exact hgt, by rw [v5, v4]⟩
    | succ t ht ih => exact fun h => off_next6 K (rows t (by omega) (by omega)) (hno t (by omega) (by omega)) (E' (by omega)) (ih (by omega))
  -- the first look of `l'` leaves it `2/5` outside, and there it stays
  obtain ⟨m1, m2, -⟩ := (lead_next6 K (rows v' (by omega) (by omega)) v3' (hno v' (by omega) (by omega)) (E' (by omega))).2.2
    (off_no_home6 K (rows v' (by omega) (by omega)) (off v' (by omega) (by omega)))
  have stay : ∀ t, v' + 1 ≤ t → t ≤ u₃ → offs b' (plc r α c t l').1 = 2 / 5 ∧ tgt r α c t l' = plc r α c t l' := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have := (D.look v3').2.1
      rw [this]; exact ⟨m2, m1⟩
    | succ t ht ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one t l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · have e3 : plc r α c (t + 1) l' = plc r α c t l' := by
          rw [e1, i2]; refine Prod.ext ?_ ?_
          · show _ + β * (_ - _) = _; ring
          · show _ + β * (_ - _) = _; ring
        rw [e2, e3]; exact ⟨i1, i2⟩
      · rw [e2]
        exact ⟨i1, ((lead_next6 K (rows t (by omega) (by omega)) hl (hno t (by omega) (by omega)) (E' (by omega))).2.2
          (off_no_home6 K (rows t (by omega) (by omega)) (off t (by omega) (by omega)))).1⟩
  have S₂ := rows v'' (by omega) (by omega)
  obtain ⟨-, k2, k3⟩ := (lead_next6 K.symm S₂.symm v3'' (hno v'' (by omega) (by omega)) (E' (by omega))).2.2 (off_no_home6 K S₂ (off v'' (by omega) (by omega)))
  have k4 := (stay v'' (by omega) (by omega)).1
  refine O.no_wait (t := v'') (by omega) ⟨R + 1 / 10, fun β p hp => ?_, fun f hf => ?_⟩
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨k2, by rw [S₂.p.2, k2]; norm_num⟩
    · exact ⟨k4, by rw [S₂.p'.2, k4]; norm_num⟩
  · by_cases hfg : f = g
    · rw [hfg]; linarith
    · rw [(S₂.others f hfg hf).1]; linarith

/-- **The one-row start for even `n ≥ 6`: a service begins while `g` has an old target off the row, or the start is over.**  All robots rest and the leaders are at home; `g` looks and
takes the foreign colour `a` for its own; the others have the colour `a` and one height.  (`SevenLastHeld.over_or_begins` is the case `8 ≤ n`; the leader of the half of `g` with a
pending target, case C, is ended here by `under_ends6`.) -/
theorem over_or_begins6 {a : Fin w.1.m} {X : ℝ} (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (hg : Inner w.1.n (plc r α c t g).1) (hl : r.Looks t g)
    (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g) (one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a)
    (lev : ∀ i j, i ≠ g → j ≠ g → Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → (plc r α c t i).2 = (plc r α c t j).2)
    (hE : r.EpochsBetween (J + N + 4 + (3 + sunkEpochs J N (SevenStartEnds.size δ w.1))) t T) :
    (∃ u ≤ T, Over r α c u) ∨ (Base6 r α c e b b' l l' g a H N J (plc r α c t) T ∧ NextToBase (plc r α c t) g ∧ ∃ τ, t ≤ τ ∧ τ ≤ T ∧
      Begins r α c g (row X (rk (palette w.1.col) a)) τ ∧ r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) τ T) := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hO, hB⟩ := hno
  push Not at hB
  obtain ⟨T₀, E₁, E₂⟩ := epochs_add _ hE
  have hT₀ := epochs_le E₂
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have row0 : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = row X (rk (palette w.1.col) a) := fun i hi hi' =>
    views_row V tm hn D.even (fun j hj hj' => one j hj (inner_of tm hj')) (fun j k hj hk hj' hk' => lev j k hj hk (inner_of tm hj') (inner_of tm hk')) hi hi'.foll
  generalize hRow : row X (rk (palette w.1.col) a) = R at row0 hB
  -- the followers have the colours of both leaders
  have hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p := by
    have two : ∀ {i j k : Fin w.1.n}, (∃ β, Leads (plc r α c t) β i) → (∃ β, Leads (plc r α c t) β j) → (∃ β, Leads (plc r α c t) β k) → j ≠ i → k = i ∨ k = j := by
      rintro i j k ⟨β₁, h1⟩ ⟨β₂, h2⟩ ⟨β₃, h3⟩ hne
      rcases D.third h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases D.third h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases D.third h3 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp_all
    intro p hp
    have hp' : ∃ β, Leads (plc r α c t) β p := by
      rcases hp with rfl | rfl
      · exact ⟨b, D.lead t⟩
      · exact ⟨b', D.lead' t⟩
    obtain ⟨j, j1, j2⟩ := tm.twice p
    rcases tm.foll_or j with hj | hj
    · exact ⟨j, D.inner 0 (inner_of tm hj), j2⟩
    obtain ⟨k, k1, k2⟩ := tm.twice g
    have hk : ∃ β, Leads (plc r α c t) β k := (tm.foll_or k).resolve_left fun h => ha ((one k k1 (inner_of tm h)).symm.trans k2)
    refine ⟨g, D.inner 0 hg, k2.symm.trans ?_⟩
    rcases two hp' hj hk j1 with rfl | rfl
    · rfl
    · exact j2
  have far : 3 / 4 ≤ |gap w.1.col (plc r α c t) X g| := foreign_far V ha
  have rk1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  have rk2 : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have rk3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  have rk4 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have c0 := abs_le.1 (lost_close V (.inl rfl))
  have hc0 := c0
  rw [gap_eq] at hc0
  refine hO ?_
  suffices h : ∃ u ≤ T₀, Over r α c u by
    obtain ⟨u, h1, h2⟩ := h
    exact ⟨u, h1.trans hT₀, h2⟩
  refine over_of_quiet (D₀ := (palette w.1.col).card) (Ξ := X) D hn hF hH hN (by linarith) (fun β p hp => ⟨hb β p hp, by rw [h0]; exact hb β p hp⟩) hg
    (fun i hi hi' => ⟨V.calm hi hi'.foll, by rw [h0]; exact V.calm hi hi'.foll⟩) (D.look hl).1 far (abs_le.2 ⟨by linarith [c0.1], by linarith [c0.2]⟩) (by linarith [hc0.2])
    ?_ E₁
  intro O τ h1 h2 S Q
  by_contra hQ
  have Sτ := S τ h1 le_rfl
  have frozen := others_frozen O hn tm hg V ha one (fun i _ _ => by rw [h0]) h2 S τ h1 le_rfl
  have back : ∀ {k}, Inner w.1.n (plc r α c τ k).1 → Inner w.1.n (plc r α c t k).1 := fun h => D.inner t h
  have rowτ : ∀ i, i ≠ g → Inner w.1.n (plc r α c τ i).1 → (plc r α c τ i).2 = R ∧ tgt r α c τ i = plc r α c τ i := fun i hi hi' => by
    obtain ⟨k1, k2⟩ := frozen i hi (back hi')
    rw [k2, k1]; exact ⟨row0 i hi (back hi'), rfl⟩
  have near := abs_le.1 (lost_close V Sτ.2)
  rw [gap_eq] at near
  -- the first time that is not quiet: all are on the home line
  have line : (plc r α c τ g).2 = R ∧ (∀ β p, Leads (plc r α c τ) β p →
      (0 ≤ offs β (plc r α c τ p).1 ∧ offs β (plc r α c τ p).1 ≤ 2 / 5) ∧ (plc r α c τ p).2 = R + offs β (plc r α c τ p).1 / 4) ∧
      (tgt r α c τ = plc r α c τ → Over r α c τ) := by
    by_cases hH' : ∃ H, HomeX (plc r α c τ) H
    · obtain ⟨H', hH'⟩ := hH'
      obtain ⟨k, -, kg, -, hk⟩ := SevenHaltSix.foll_ne tm hn D.even g g g
      obtain rfl : R = H' := (rowτ k kg (D.inner τ (inner_of tm hk))).1.symm.trans (hH'.1 k (D.inner τ (inner_of tm hk)))
      refine ⟨hH'.1 g (D.inner τ hg), hH'.2.1, fun h => ?_⟩
      exact D.homing_over hH' (fun i hi => by rw [h]; exact hH'.1 i hi) ⟨by rw [h]; exact hH'.2.1 b l (D.lead τ), by rw [h]⟩ (by rw [h])
    · obtain ⟨p, ⟨β, hp⟩, hS⟩ : ∃ p, (∃ β, Leads (plc r α c τ) β p) ∧ Snd w.1.col (plc r α c τ) p := by
        by_contra hno
        push Not at hno
        exact hQ ⟨hH', hno l ⟨b, D.lead τ⟩, hno l' ⟨b', D.lead' τ⟩⟩
      have z1 : offs b (plc r α c τ l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead τ) h D.b0 p hS) Sτ.1.rim.1
      have z2 : offs b' (plc r α c τ l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' τ) h D.b0' p hS) Sτ.1.rim'.1
      obtain ⟨tm', home, hgf, hK⟩ := drift_home D tm (D.inner 0 hg) Sτ.1 z1 z2
      obtain ⟨-, -, -, k2, k3⟩ := service_of_good tm' hn D.even home hK hgf (Sτ.2.far far) Sτ.1.low.1 (fun j hj hj' => one j hj (back (inner_of tm' hj'))) hp hS
      rw [hRow] at k2 k3
      refine ⟨k2.resolve_right fun k => ?_, fun β p hp => ?_, fun h => over_of_restGood D hn h home hK hgf (Sτ.2.far far) hp hS⟩
      · rw [gap_eq, ← hRow] at k
        unfold row at k
        linarith [near.1]
      · rw [k3 β p hp]
        show (0 ≤ offs β β ∧ offs β β ≤ 2 / 5) ∧ R = R + offs β β / 4
        rw [offs_base (ne_zero D.n5 D.even hp.1)]; norm_num
  obtain ⟨gR, line, atRest⟩ := line
  have O' : Opn r α c e b b' l l' T := ⟨D, hF, fun u h1 h2 => hO ⟨u, h1, h2⟩⟩
  have K : Base6 r α c e b b' l l' g a H N J (plc r α c t) T := ⟨O', hn, hH, hN, hJ, hP, tm, D.cells t, D.inner 0 hg, V.mem, ha,
    fun i hi hi' => one i hi (D.inner t hi')⟩
  have E₃ := epochs_earlier h2 E₂
  have E₄ := epochs_fewer E₃ (Nat.le_add_left _ _)
  have low : ∀ β p, Leads (plc r α c τ) β p → Below β R (plc r α c τ p) := fun β p hp => by
    unfold Below; rw [min_eq_left (line β p hp).1.2, (line β p hp).2]
  have near' := abs_le.1 (lost_close V Sτ.1.lost)
  have hrow : rowOf w.1.col X g = X - (rk (palette w.1.col) (w.1.col g) + 1 / 2) := rfl
  have hR' : R = X - (rk (palette w.1.col) a + 1 / 2) := hRow.symm
  have gt : |(tgt r α c τ g).2 - R| ≤ 1 / 4 := abs_le.2 ⟨by linarith [near'.1], by linarith [near'.2]⟩
  have gp : |(plc r α c τ g).2 - R| ≤ 1 / 4 := by rw [gR, sub_self, abs_zero]; norm_num
  have k' := line b' l' (D.lead' τ)
  have k := line b l (D.lead τ)
  have u' := (rest_or_under D.b0' k'.1.2 k'.2 (falls_on D (by rw [h0]) τ h1 Q)).resolve_right fun h =>
    under_ends6 K rowτ gp gt Sτ.1.rim.1 Sτ.1.rim.2.1 Sτ.1.rim' (low _ _ (D.lead' τ)) h E₄
  have u := (rest_or_under D.b0 k.1.2 k.2 (falls_on D.symm (by rw [h0]) τ h1 fun σ h3 h4 => ⟨(Q σ h3 h4).1, (Q σ h3 h4).2.2, (Q σ h3 h4).2.1⟩)).resolve_right fun h =>
    under_ends6 K.symm rowτ gp gt Sτ.1.rim'.1 Sτ.1.rim'.2.1 Sτ.1.rim (low _ _ (D.lead τ)) h E₄
  have hgr : (tgt r α c τ g).2 ≠ R := fun h => hO ⟨τ, h2.trans hT₀, atRest (funext fun i => by
    by_cases hi : Inner w.1.n (plc r α c τ i).1
    · by_cases hig : i = g
      · rw [hig]
        have hc' : Settle.Cells (tgt r α c τ) e := fun j => ((D.stay τ).2 j).2
        refine Prod.ext ?_ (h.trans gR.symm)
        rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells τ) hc' (D.inner τ hg)), Settle.inner_at D.n5 (D.cells τ) (D.inner τ hg)]
      · exact (rowτ i hig hi).2
    · unfold Inner at hi
      push Not at hi
      obtain ⟨β, h3, h4⟩ := hi
      rcases D.third ⟨h3, h4⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact u
      · exact u')⟩
  obtain ⟨τ', h3, h4, h5, h6⟩ := begins_of_onRow6 K (s := τ) (R := R) ⟨rowτ, by rw [gR, sub_self, abs_zero]; norm_num, gt, k, by rw [u]; exact k, by rw [u],
    k', by rw [u']; exact k', by rw [u']⟩ hgr E₃
  have close : NextToBase (plc r α c t) g := by
    by_contra hC
    refine hgr (SevenLastHeld.stays_on_row O' hn hg V one hRow h0 hC (h2.trans hT₀) (fun σ h7 h8 => ⟨(S σ h7 h8).1.rim, (S σ h7 h8).1.rim'⟩)
      (fun σ h7 h8 i hi hi' => ?_) τ h1 le_rfl).2
    rw [(others_frozen O hn tm hg V ha one (fun i _ _ => by rw [h0]) h2 S σ h7 h8 i hi hi').1]; exact row0 i hi hi'
  exact hB K close τ' (h1.trans h3) h4 h5 h6

/-- **A last step at rest for even `n ≥ 6`**: the start is over in time, or at some time a service begins while the follower that moved has an old target off the row.
(`SevenLastHeld.over_or_begins_of_restStep` is the case `8 ≤ n`.) -/
theorem over_or_begins_of_restStep6 (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (h : SevenLooseInner.LastStep r α c t)
    (hE : r.EpochsBetween (J + N + 8 + sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ g a R τ, Base6 r α c e b b' l l' g a H N J (plc r α c t) T ∧ NextToBase (plc r α c t) g ∧ t ≤ τ ∧ τ ≤ T ∧ Begins r α c g R τ ∧
      r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) τ T := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hO, hB⟩ := hno
  push Not at hB
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  refine hO (SevenLastMono.over_of_restStep_of D hn hF hH hN hJ h0 hb (fun g a X hc V ha => ?_) h (epochs_fewer hE (by unfold sunkEpochs; omega)))
  by_cases hU : SevenLastMono.Uneven r α c t g
  · exact SevenLastMono.over_of_uneven D hn hF hH hN hJ h0 hb hc V ha hU (epochs_fewer hE (by omega))
  unfold SevenLastMono.Uneven at hU
  push Not at hU
  -- one row: the others have one colour, the one that `g` reads, or `SevenLastMono.over_of_foreign_open` applies
  by_cases one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a
  swap
  · push Not at one
    obtain ⟨i, h1, h2, h3⟩ := one
    exact SevenLastMono.over_of_foreign_open D hn hF hH hN hJ (fun β p hp => ⟨hb β p hp, by rw [h0]; exact hb β p hp⟩) hc.1 hc.2.1 V ha
      (fun i hi hi' => by rw [h0]; exact V.calm hi hi'.foll) (.inl ⟨i, h1, h2, h3⟩) (epochs_fewer hE (by omega))
  exact (over_or_begins6 D hn hF hH hN hJ h0 hb hc.1 hc.2.1 V ha one (fun i j h1 h2 h3 h4 => (hU.1 i j h1 h2 h3 h4).2) (epochs_fewer hE (by omega))).resolve_right
    fun ⟨K, C, τ, h1, h2, h3, h4⟩ => hB g a _ τ K C h1 h2 h3 h4

/-- **The half of `g`**, columns only: `g` is closer to the base `b` than every other follower of the half, and `k₀` is another one. -/
structure Nook (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (g k₀ : Fin w.1.n) : Prop where
  fg : ∀ t, Inner w.1.n (plc r α c t g).1
  f0 : ∀ t, Inner w.1.n (plc r α c t k₀).1
  n0 : k₀ ≠ g
  og : ∀ t, Own b (plc r α c t g).1
  o0 : ∀ t, Own b (plc r α c t k₀).1
  close : ∀ t k, k ≠ g → Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → |(plc r α c t g).1 - b| < |(plc r α c t k).1 - b|

/-- There is such a half around a follower that is the closest one to a base. -/
theorem nook_ex (K : Base6 r α c e b b' l l' g a H N J x₀ T) (og : Own b (x₀ g).1) (C : NextToBase x₀ g) : ∃ k₀, Nook r α c b g k₀ := by
  have D := K.O.duo
  have hb := (D.lead 0).1
  have hb' := (D.lead' 0).1
  have on : ∀ {f}, Inner w.1.n (x₀ f).1 → OnCol w.1.n (x₀ f).1 := fun {f} hf => ⟨e f, (e f).isLt, Settle.inner_at D.n5 K.cells hf⟩
  have hg := K.back K.hg
  obtain ⟨k₀, n0, i0, o0⟩ := K.beside hb
  obtain ⟨u, nu, iu, ou⟩ := K.beside hb'
  refine ⟨k₀, fun t => (K.keep hg t).1, fun t => (K.keep i0 t).1, n0, fun t => by rw [(K.keep hg t).2]; exact og, fun t => by rw [(K.keep i0 t).2]; exact o0, fun t k hk hi ho => ?_⟩
  have hi' := K.back hi
  rw [(K.keep hi' t).2] at ho ⊢
  rw [(K.keep hg t).2]
  obtain ⟨β, hβ, hC⟩ := C
  rcases SevenLastMono.two_bases D hβ with rfl | rfl
  · exact lt_of_le_of_ne (hC k hk hi') fun h => hk (K.tm.foll_inj hi'.foll hg.foll (dist_one D.even hb (on hg) (on hi') h).symm)
  · exact absurd (hC u nu iu) (not_le.2 (own_closer hb' (on iu) ou fun h => D.ne (own_unique hb hb' (on hg) og h)))

/-- **From `Begins` the follower `g` leaves the row within one epoch, and until then the service is in order.**  (`SevenLastHeld.left_of_begins` with one other follower in the half of `g`
in the place of two.) -/
theorem left_of_begins6 (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k₀) (B : Begins r α c g R s) {v : ℕ} (E : r.Epoch s v) (hv : v ≤ T) :
    ∃ τ, s < τ ∧ τ ≤ v ∧ OffRow r α c b l g R τ := by
  have O := K.O
  have D := O.duo
  by_contra hno
  push Not at hno
  have lg : l ≠ g := fun h => M.fg 0 b (D.lead 0).1 (h ▸ (D.lead 0).2)
  -- a look of `g` in this service: no old target is left, and the state is clean
  have done : ∀ t, t ≤ T → (Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) g (plc r α c t g)) R) →
      r.Looks t g → False := by
    rintro t ht ⟨h1, h2⟩ hl
    rw [← (D.look hl).1, Function.update_eq_self] at h2
    exact O.3 t ht (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β p hp => h1.lead_near hp, R, h2⟩))
  -- the service without the target of `g`
  let P : ℕ → Prop := fun t => (Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) g (plc r α c t g)) R) ∧
    ((plc r α c t g).2 = R ∧ |(tgt r α c t g).2 - R| ≤ 1 / 4) ∧ ∀ k, k ≠ g → Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → (plc r α c t k).2 = R
  have half : ∀ {t}, P t → ∀ k, k ≠ g → Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → tgt r α c t k = plc r α c t k := by
    rintro t ⟨⟨h1, h2⟩, ⟨h3, -⟩, -⟩ k hk hi ho
    have := (ray_of_order h1 h2 (D.lead t) (M.fg t).foll (M.og t) h3 fun k hk hf ho => M.close t k hk (inner_of h1 hf) ho).2 k hk hi.foll ho
    rwa [Function.update_of_ne hk] at this
  have all : ∀ t, s ≤ t → t ≤ v → P t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨h1, ⟨h2, h3, -⟩, h4, -⟩ := B
      have z : offs b (plc r α c s l).1 = 0 ∧ offs b' (plc r α c s l').1 = 0 := by
        rw [(h4 b l (D.lead s)).1, (h4 b' l' (D.lead' s)).1]
        exact ⟨offs_base D.b0, offs_base D.b0'⟩
      have tm := team_in D z.1.le z.2.le
      have hy : Function.update (tgt r α c s) g (plc r α c s g) = plc r α c s := by
        funext i
        by_cases hi : i = g
        · rw [hi, Function.update_self]
        rw [Function.update_of_ne hi]
        rcases tm.foll_or i with hf | ⟨β, hf⟩
        · exact (h1 i hi (inner_of tm hf)).2
        · exact (h4 β i hf).2
      refine ⟨⟨tm, ?_⟩, ⟨h2, h3⟩, fun k hk hi _ => (h1 k hk hi).1⟩
      rw [hy]
      have two : ∃ f f', Foll w.1.n (plc r α c s f).1 ∧ Foll w.1.n (plc r α c s f').1 ∧ w.1.col f ≠ w.1.col f' :=
        ⟨k₀, g, (M.f0 s).foll, (M.fg s).foll, by rw [K.one _ M.n0 (M.f0 0)]; exact K.ne⟩
      refine ⟨.inl ⟨⟨two, fun f hf => ⟨rfl, .inl ⟨rfl, .inl ?_⟩⟩, fun β p hp => ?_⟩, fun β p hp => ?_⟩, fun β p hp _ _ => ?_⟩
      · by_cases hfg : f = g
        · rw [hfg]; exact h2
        · exact (h1 f hfg (inner_of tm hf)).1
      · obtain ⟨f, hf, hfo, -⟩ := tm.served_ne hp.1 p
        exact ⟨f, hf, hfo, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero]; exact (h4 β p hp).1, by rw [onWay_zero]; exact (h4 β p hp).1,
          fun hx => absurd hx (lt_irrefl _), fun hx => absurd hx (lt_irrefl _)⟩
      · rw [(h4 β p hp).1]; exact ⟨ordAt_base tm hp.1, ordAt_base tm hp.1⟩
      · rw [(h4 β p hp).1]; unfold row
        have : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
        show R - _ ≤ R
        linarith
    | succ t ht ih =>
      intro htv
      have Pt := ih (by omega)
      have hh := half Pt
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := Pt
      by_cases hL : ∃ i, r.Looks t i
      · obtain ⟨i, hi⟩ := hL
        obtain ⟨q1, q2, q3⟩ := D.look hi
        by_cases hig : i = g
        · rw [hig] at hi
          exact (done t (by omega) ⟨h1, h2⟩ hi).elim
        have oth : ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
          rcases D.one t j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
          · exact h
          · exact absurd (SevenNoSink.looks_same hj' hi) hj
        have hk := order_look h1 h2 q3 (by rw [Function.update_of_ne hig]; exact q1)
        have ey : Function.update (tgt r α c (t + 1)) g (plc r α c t g) = Function.update (Function.update (tgt r α c t) g (plc r α c t g)) i (tgt r α c (t + 1) i) := by
          funext j
          by_cases hj : j = g
          · rw [hj, Function.update_self, Function.update_of_ne (Ne.symm hig), Function.update_self]
          rw [Function.update_of_ne hj]
          by_cases hji : j = i
          · rw [hji, Function.update_self]
          · rw [Function.update_of_ne hji, Function.update_of_ne hj, oth j hji]
        refine ⟨⟨by rw [q2]; exact h1, ?_⟩, ⟨by rw [q2]; exact h3, by rw [oth g (Ne.symm hig)]; exact h4⟩, by rw [q2]; exact h5⟩
        rw [q2, ey]
        exact hk
      have mv : ∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i :=
        fun i => (D.one t i).resolve_right fun h => hL ⟨i, h.1⟩
      choose β b0 b1 e1 e2 using mv
      have kk : ∀ k, k ≠ g → Inner w.1.n (plc r α c (t + 1) k).1 → Own b (plc r α c (t + 1) k).1 →
          (plc r α c (t + 1) k).2 = R ∧ tgt r α c (t + 1) k = plc r α c (t + 1) k := by
        intro k hk hi ho
        have hi' := D.inner t hi
        rw [D.column (t + 1) hi'] at ho
        have h6 := hh k hk hi' ho
        have h7 : plc r α c (t + 1) k = plc r α c t k := by rw [e1, h6, mix_self]
        exact ⟨by rw [h7]; exact h5 k hk hi' ho, by rw [e2, h6, h7]⟩
      by_cases gR : (plc r α c (t + 1) g).2 = R
      · have eg : plc r α c (t + 1) g = plc r α c t g := Prod.ext (D.column (t + 1) (M.fg t)) (gR.trans h3.symm)
        have hk := Service.inOrder_stop h1 h2 (s := fun i => if i = g then 0 else β i) (fun i => by
          by_cases hi : i = g
          · simp [hi]
          · simp only [ite_eq_right hi]; exact ⟨b0 i, b1 i⟩)
        have ex : (fun j => partWay (plc r α c t j) (Function.update (tgt r α c t) g (plc r α c t g) j) ((fun i => if i = g then (0 : ℝ) else β i) j)) =
            plc r α c (t + 1) := by
          funext j
          by_cases hj : j = g
          · rw [hj, Function.update_self, mix_self, eg]
          · simp only [ite_eq_right hj]; rw [Function.update_of_ne hj, e1]
        have ey : Function.update (tgt r α c (t + 1)) g (plc r α c (t + 1) g) = Function.update (tgt r α c t) g (plc r α c t g) := by rw [eg, funext e2]
        rw [ex] at hk
        exact ⟨⟨hk.1, by rw [ey]; exact hk.2⟩, ⟨gR, by rw [e2]; exact h4⟩, fun k h6 h7 h8 => (kk k h6 h7 h8).1⟩
      · exfalso
        obtain ⟨s₁, s₂, z0, z1, z2, f1, f2⟩ := (ray_of_order h1 h2 (D.lead t) (M.fg t).foll (M.og t) h3 fun k hk hf ho => M.close t k hk (inner_of h1 hf) ho).1
        rw [Function.update_of_ne lg] at f2
        have sg : signalFor w.1.col (plc r α c (t + 1)) b R g = signalFor w.1.col (plc r α c t) b R g := by
          unfold signalFor; rw [D.column (t + 1) (M.fg t)]
        have eh : (plc r α c (t + 1) g).2 - R = β g * ((tgt r α c t g).2 - R) := by
          rw [e1]
          show (plc r α c t g).2 + β g * ((tgt r α c t g).2 - (plc r α c t g).2) - R = _
          rw [h3]; ring
        have hne : β g * ((tgt r α c t g).2 - R) ≠ 0 := by rw [← eh]; exact sub_ne_zero.2 gR
        obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 hne
        refine hno (t + 1) (by omega) htv ⟨⟨s₁ + β l * (s₂ - s₁), s₂, ?_, ?_, z2, by rw [e1, f1, f2, sg, mix_onWay], by rw [e2, f2, sg]⟩, kk, ?_, by rw [e2]; exact h4, ?_⟩
        · have := mul_nonneg (b0 l) (sub_nonneg.2 z1); linarith
        · nlinarith [mul_nonneg (sub_nonneg.2 (b1 l)) (sub_nonneg.2 z1)]
        · rw [eh, abs_mul, abs_of_nonneg (b0 g)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (b1 g)).trans h4
        · rw [e2, eh, mul_assoc]
          exact mul_pos (lt_of_le_of_ne (b0 g) (Ne.symm n1)) (mul_self_pos.2 n2)
  obtain ⟨q, q1, q2, q3, -⟩ := SevenLooseCut.next_look D E g
  exact done q (by omega) (all q q1 q2.le).1 q3

/-- **A last step at rest for even `n ≥ 6`, up to the time when `g` has left the row.**  The start is over in a number of epochs that depends on the parameters only, or at some time in
this stretch the follower `g`, the only one whose colour is not `a`, has just left the row `R` with its old target, during the service of the leader `p` of its half.  Nothing is
assumed on the colours or heights beside the follower that moves.  In particular case C of `SevenLastMono.Held` is over in time. -/
theorem over_or_left_of_restStep6 (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (h : SevenLooseInner.LastStep r α c t)
    (hE : r.EpochsBetween (J + N + 8 + sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ g a β p R τ, t < τ ∧ τ ≤ T ∧ a ≠ w.1.col g ∧ (∀ i, i ≠ g → Inner w.1.n (plc r α c τ i).1 → w.1.col i = a) ∧
      Leads (plc r α c τ) β p ∧ Own β (plc r α c τ g).1 ∧ OffRow r α c β p g R τ := by
  rcases over_or_begins_of_restStep6 D hn hF hH hN hJ h0 hb h hE with h | ⟨g, a, R, s, K, C, h1, -, B, E⟩
  · exact .inl h
  have one : ∀ τ i, i ≠ g → Inner w.1.n (plc r α c τ i).1 → w.1.col i = a := fun τ i hi hi' => K.one i hi (D.inner 0 hi')
  obtain ⟨v, E₁, E₂⟩ := epochs_fewer (a' := 0 + 1) E (by unfold sunkEpochs; omega)
  have hv := epochs_le E₂
  have ho : Own b (plc r α c t g).1 ∨ Own b' (plc r α c t g).1 := by
    have hh : b' = -b := by
      rcases (base_even D.even).1 (D.lead 0).1 with h1 | h1 <;> rcases (base_even D.even).1 (D.lead' 0).1 with h2 | h2 <;> first
        | exact absurd (h2.trans h1.symm) D.ne
        | exact absurd (h1.trans h2.symm) D.ne
        | linarith
    unfold Own
    rw [hh]
    rcases le_total 0 ((plc r α c t g).1 * b) with h | h
    · exact .inl h
    · exact .inr (by linarith)
  rcases ho with ho | ho
  · obtain ⟨k₀, M⟩ := nook_ex K ho C
    obtain ⟨τ, h2, h3, L⟩ := left_of_begins6 K M B E₁ hv
    exact .inr ⟨g, a, _, l, R, τ, h1.trans_lt h2, h3.trans hv, K.ne, one τ, D.lead τ, M.og τ, L⟩
  · obtain ⟨k₀, M⟩ := nook_ex K.symm ho C
    obtain ⟨τ, h2, h3, L⟩ := left_of_begins6 K.symm M B E₁ hv
    exact .inr ⟨g, a, _, l', R, τ, h1.trans_lt h2, h3.trans hv, K.ne, one τ, D.lead' τ, M.og τ, L⟩

end late

end SevenLastSix
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
