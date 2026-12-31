module

public import MobilityMatters.Survey.Separation.Async.SevenOddRank

/-!
# Seventh revision, seven robots, three colours: one far old target, every leader, all colour classes

`SevenOddRank.sunk_seven_rank` ends a run with one far old target and a leader of the last rank under two hypotheses on the colours.  Two cases were open.  (α): two followers have the colour of the leader, two have each other rank;
a view for a level at most `1/4` below `v` was not excluded.  (β): one follower has the colour of the leader, and `a` has the second rank and only two followers have the first, or `a` has the first rank and its target is not above
`v - 5/2`; a view for the level `v - 5/2` was not excluded.

**Results.**  From `Start (3/50)` **neither wrong view occurs**, and both hypotheses on the colours can be left out.

* `km_fp`: when the final phase can begin, the state is `SevenOddRank.Fp`, for all colours.  There every view is for the right level (`Fp.lev`, `Fp.pin`).
* `sunk_seven_mates`: `n = 7`, three colours, `Start (3/50)`, a leader of the last rank.  Within `time 7 (δ / α)` epochs the start is over or all robots rest near `v`.
* `sunk_seven_all`: the same for **every leader** (with `SevenOddSink.sunk_seven`).
* `after_entry`: of the hypotheses of `Start (3/50)`, the frame and the leader hold at every time after an `Entry`.

`time` is `SevenOddRank.time`: `time n ρ = 4 + 2 (n cap + 1) + 8 (n (n + 1) cap + 1)`, `ρ = δ / α`.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the
paper.  The states, the prices and the numbers of epochs are ours and are not in the paper.

## Why

*A wrong view needs two low targets.*  For (α) three followers before the last rank must be below their rows, so two besides `a`.  For (β) all followers of the first rank must be at `v - 5/2`, so one besides `a` has its target
there or below.

*Numbers of the signal points* (`form`).  A follower `i` columns from the middle that is called to the row of rank `k` sees the leader at the signal point `3 (i - 1) + k`.  A larger number is nearer to the middle and lower.

*A follower of an outermost column is never called to a row below its own* (`no_outer`).  The leader keeps its height on the way outwards.  So it comes from the level itself, or from a height not below the right signal point of a
follower on its side (`Hi`).  A call at `6 + k` then needs a right signal point with at least this number on this side.  That belongs to the same follower, so `k` is at most its rank.

*A follower of the first rank called to the last row costs more than `.06`* (`left`, `drop`).  The leader next serves, or calls another follower, at a signal point at least two numbers lower.  The level has then gone down by at
least `.0688`, more than the `3/50` that the good followers allow.

*At most one low target besides `a`* (`km_fp`).  Low targets come from paid calls (`SevenOddSink.Sk.gd`).  Outside the outermost columns each costs at least `.0319` (`SevenOddSink.wt_seven`), so two cost more than `.06`.  Hence two of
the four followers before the last rank rest exactly on their rows, and a follower of the first rank other than `a` stays above `v - 5/2`.  These are the conditions of `Fp`, and `SevenOddRank.fp_soon` ends the run.

`Km` is the invariant that is kept beside `SevenOddSink.Sk` until then.

## Status

`Fix`, `Going`, `Dear`: as in the header of `SevenOddSink`; `Dear` below is `Dear … (3/50) 4`.  `FewPaid`: as `Dear`, but only for sets of followers that contain the paid ones, for a margin `η ≤ .0681` in the place of `3/50`; `InnPaid`: two followers
outside the outermost columns, together with the paid ones, cost more than `η`.  (Both since task 7569, for `SevenOddPastPhase`.)  `Run`: `0 < δ`, admitted run, a frame at `s`, `l` leads at `s`.  `κ = 3`: three colours.  `Look`: no complete break, the robot is at its
target, all other targets stay, and one `Turn`.
`Start (3/50)`: the leader is at a place of a service under `v` (`Srv`), and it rests or goes outwards at its height; `a ≠ l` is not above its right row and its target is more than `3/50` below it; no target of a follower is above its
place or below the lowest row; every other follower has its target at most `3/50` below `v`, or rests on its right row, or is being served and has its target not below its right row.

| statement | status | hypotheses |
|---|---|---|
| `num_le`, `num_lt`, `sn_lt`, `cn_lt`, `sn_nn`, `cn_pos`, `sn_step`, `number_twelve`, `drop`, `same_side` | PROVED | numbers at most `9`, `M < N` for the two comparisons and `num_lt`; two positive products for `same_side` |
| `form` | PROVED | `Fix`, `n = 7`, `κ = 3`, `j ≠ l` |
| `Hi.le`, `hi_ray` | PROVED | a lower level; `Fix` and the leader on a ray, not on the middle column |
| `no_outer` | PROVED | `Fix`, `n = 7`, `κ = 3`, `j` in an outermost column, the leader on the signal point of `j` for `1 ≤ k ≤ 3`, `Hi`, the leader below the level |
| `left` | PROVED | `Fix`, `n = 7`, `κ = 3`; the leader was on the signal point of `q` for `k` under `V` and is on a ray of `i` under `Ξ`, `V - .0681 ≤ Ξ ≤ V`; `i ≠ q` or the right rank of `q`; the target of `q` not below the row of its call; `k ≤` its rank in an outermost column |
| `q_mid` | PROVED | `Sk`, the leader on the middle column |
| `km_move` | PROVED | `Sk`, `Km`, `Fix` before and after the move |
| `km_fo` | PROVED | `Sk`, `Km`, `Fix`, `n = 7`, `κ = 3`, the leader on a ray under `Ξ`, `v - η ≤ Ξ ≤ V`, `η ≤ .0681` |
| `InnPaid.mono`, `inn_seven` | PROVED | a larger set of paid followers; `Fix`, `n = 7`, `κ = 3`, `η = 3/50` |
| `km_foll`, `km_lead` | PROVED | `Sk`, `Km`, `Fix`, `FewPaid`, `η ≤ .0681`, `n = 7`, `κ = 3`, a *Look* (`0 < ρ` for followers) |
| `one_level` | PROVED | two states `Sk` of the same places, `FewPaid` for both, `n = 7`, `Fin4` for one of them |
| `km_fp` (item 1: no wrong view) | PROVED | `Sk`, `Km`, `Fix`, `InnPaid`, `κ = 3`, a leader of the last rank, `Fin4` |
| `km_step` | PROVED | `Going`, `FewPaid`, `η ≤ .0681`, `n = 7`, `κ = 3`, `Sk` and `Km` at `t`, no complete break, not `Fin4` |
| `sk_mates_of` | PROVED | as `sk_mates`, with `FewPaid`, `InnPaid` and `η ≤ .0681` for `Dear` |
| `sk_mates` | PROVED | `Going`, `Dear`, `n = 7`, `κ = 3`, a leader of the last rank, `Sk` and `Km` at `s`, not over and not at rest near `v`; then fewer than `time n (δ / α)` epochs |
| `km_of` | PROVED | `Fix`, `κ = 3`, `Sk` at `s` for the level `v`, and from `Start (3/50)` the place of the leader, its height and the targets of the others |
| `sunk_seven_mates` (item 3, (α) and (β)) | PROVED | `Run`, `n = 7`, `κ = 3`, `Start (3/50)`, the leader has the last rank; `time 7 (δ / α)` epochs |
| `sunk_seven_all` (item 3) | PROVED | `Run`, `n = 7`, `κ = 3`, `Start (3/50)`; `time 7 (δ / α)` epochs |
| `after_entry` (item 4, part) | PROVED | `0 < δ`, admitted run, `n = 7`, `κ = 3`, an `Entry` at `s₀`, `l` leads at `s₀`, `s₀ ≤ s`, **and the places and targets of `Start (3/50)` at `s`** |
| item (2): a final phase that survives one wrong level | NOT NEEDED | the wrong views do not occur from `Start (3/50)` |
| item (4), the rest: that a run after an `Entry` comes to the places and targets of `Start (3/50)` | NOT PROVED | |
| targets of others between `3/50` and `1/10` below `v`, or a second far target | OPEN, no attempt | |
| `SevenOddDrain.LooseDrain`, `SevenOddFresh.LooseMany`, `LooseLeft` | OPEN | |

## Search (evidence, not a proof)

A C++ port of the rules (long double, tolerance `1e-11`, random choices, no fairness, least move not enforced) was started in states of `Start (3/50)` with a leader of the last rank and the follower classes (2,2,2), (2,3,1) and
(3,2,1); about 4 CPU-minutes, 4.06 million starts.  In 2,013 runs a follower got a wrong call.  In 7,223 runs the leader came home with all followers on their rows and `a` on its way; besides `a`, no follower had a low target then in
7,222 of them, and one had in 1.  No follower of an outermost column had one, and no lower level was seen afterwards.

The states that #7521 recorded after an entry were compared with the hypotheses in `SevenOddSink`: all 67 satisfy `Start (3/50)`, so `sunk_seven_all` applies to all of them, also to the 10 that `SevenOddRank` left open.

Limits.  "All robots rest" is said of one moment.  Two colours, other `n` and even teams are not treated.  Import closure: 136 modules of this library with this file.
-/

@[expose] public section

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

namespace SevenOddMates

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv same_col col_at own_mid)
open SevenSpanMid (rr row_eq rr_one Mv Gd LastSig)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix Dn lead_see way_ray gd_two)
open SevenOddBottom (two_of mate)
open SevenOddSink (Sk Fin4 Dear Rd Af Rl wt wt_seven serve stays inside Fit bd_brk)
open SevenOddRank (Cm Fp Wi few)

/-! ## The signal points of seven robots with three colours -/

section points

/-- A third of the sine of `N π / 21`: how far the signal point with the number `N` is below the level. -/
def sn (N : ℕ) : ℝ := Real.sin (N * (Real.pi / 21)) / 3

/-- A third of the cosine of `N π / 21`: how far this point is from the middle column. -/
def cn (N : ℕ) : ℝ := Real.cos (N * (Real.pi / 21)) / 3

variable {M N : ℕ}

theorem num_le (hN : N ≤ 9) : 0 ≤ (N : ℝ) * (Real.pi / 21) ∧ (N : ℝ) * (Real.pi / 21) < Real.pi / 2 := by
  have h : (N : ℝ) ≤ 9 := by exact_mod_cast hN
  have := Real.pi_pos
  constructor
  · positivity
  · nlinarith

theorem num_lt (h : M < N) : (M : ℝ) * (Real.pi / 21) < N * (Real.pi / 21) := by
  have h : (M : ℝ) < N := by exact_mod_cast h
  have := Real.pi_pos
  exact mul_lt_mul_of_pos_right h (by positivity)

theorem sn_lt (h : M < N) (hN : N ≤ 9) : sn M < sn N := by
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [(num_le (h.le.trans hN)).1, Real.pi_pos]) (num_le hN).2.le (num_lt h)
  unfold sn; linarith

theorem cn_lt (h : M < N) (hN : N ≤ 9) : cn N < cn M := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (num_le (h.le.trans hN)).1 (by linarith [(num_le hN).2, Real.pi_pos]) (num_lt h)
  unfold cn; linarith

theorem sn_nn (hN : N ≤ 9) : 0 ≤ sn N := by
  have := Real.sin_nonneg_of_nonneg_of_le_pi (num_le hN).1 (by linarith [(num_le hN).2, Real.pi_pos])
  unfold sn; linarith

theorem cn_pos (hN : N ≤ 9) : 0 < cn N ∧ cn N ≤ 1 / 3 := by
  have := Real.cos_pos_of_mem_Ioo ⟨by linarith [(num_le hN).1, Real.pi_pos], (num_le hN).2⟩
  have := Real.cos_le_one ((N : ℝ) * (Real.pi / 21))
  unfold cn; constructor <;> linarith

theorem sn_step (N : ℕ) : sn (N + 1) - sn N = 2 * Real.sin (Real.pi / 42) * Real.sin ((20 - 2 * N) * (Real.pi / 42)) / 3 := by
  unfold sn
  rw [← sub_div, Real.sin_sub_sin, ← Real.sin_pi_div_two_sub]
  push_cast
  congr 2
  · congr 2; ring
  · congr 1; ring

/-- One more number, with `τ = π / 42`. -/
theorem number_twelve : 0.0369 ≤ 2 * Real.sin (Real.pi / 42) * Real.sin (12 * (Real.pi / 42)) / 3 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d2
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Real.pi / 42 := ⟨_, rfl⟩
  rw [← hτ]
  have t1 : 0.07479 ≤ τ := by rw [hτ]; norm_num at *; linarith
  have t2 : τ ≤ 0.075 := by rw [hτ]; norm_num at *; linarith
  have q3 : τ ^ 3 ≤ 0.075 ^ 3 := pow_le_pow_left₀ (by norm_num at *; linarith) t2 3
  have b1 := Real.sin_gt_sub_cube (x := τ) (by norm_num at *; linarith)
  have b12 := Real.sin_gt_sub_cube (x := 12 * τ) (by norm_num at *; linarith)
  rw [show (12 * τ) ^ 3 = 1728 * τ ^ 3 by ring] at b12
  have s1 : 0.07468 ≤ Real.sin τ := by norm_num at *; linarith
  have s12 : 0.7425 ≤ Real.sin (12 * τ) := by norm_num at *; linarith
  have := mul_le_mul s1 s12 (by norm_num) (by norm_num at *; linarith)
  norm_num at *
  linarith

/-- **Two steps cost more than `.0681`**, in the two inner columns. -/
theorem drop : sn 4 + 0.0688 ≤ sn 6 ∧ sn 1 + 0.0688 ≤ sn 3 := by
  obtain ⟨-, n2, -⟩ := SevenOddSink.numbers
  have n3 := number_twelve
  have p := Real.pi_pos
  have s0 : 0 ≤ Real.sin (Real.pi / 42) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have m1 : Real.sin (12 * (Real.pi / 42)) ≤ Real.sin (16 * (Real.pi / 42)) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have m2 : Real.sin (12 * (Real.pi / 42)) ≤ Real.sin (18 * (Real.pi / 42)) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have a1 := sn_step 4
  have a2 := sn_step 5
  have a3 := sn_step 1
  have a4 := sn_step 2
  norm_num at a1 a2 a3 a4 n2 n3 ⊢
  have := mul_le_mul_of_nonneg_left m1 s0
  have := mul_le_mul_of_nonneg_left m2 s0
  constructor <;> linarith

theorem same_side {a b c : ℝ} (h1 : 0 < a * b) (h2 : 0 < a * c) : 0 < b * c := by
  have ha : a ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact lt_irrefl _ h1
  have h : 0 < a ^ 2 * (b * c) := by have := mul_pos h1 h2; nlinarith
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a q p : Fin n} {v V Ξ t : ℝ} {k k' : ℕ} {S : ℝ × ℝ}

/-- `j` is in one of the two outermost columns. -/
def Oc (e : Fin n ≃ Fin n) (j : Fin n) : Prop := (e j : ℕ) = 0 ∨ (e j : ℕ) = 6

/-- **The signal points of the follower `j`**, `i` columns from the middle: the numbers are `3 (i - 1) + k`. -/
theorem form (h7 : n = 7) (c3 : (palette col).card = 3) (C : Fix col x y e l) (hj : j ≠ l) : ∃ (i : ℕ) (s : ℝ), (1 ≤ i ∧ i ≤ 3) ∧ (s = 1 ∨ s = -1) ∧ (x j).1 = s * i ∧
    (Oc e j ↔ i = 3) ∧ ∀ Ξ k, sig n (palette col).card 0 Ξ (x j).1 k = (s * cn (3 * (i - 1) + k), Ξ - sn (3 * (i - 1) + k)) := by
  obtain ⟨i, s, hi, hin, hs, e1⟩ := col_offset ((base_odd C.ho).2 rfl) (C.onc hj) (own_mid _) (C.fol hj)
  rw [zero_add] at e1
  have hi3 : i ≤ 3 := by omega
  have i1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have ea : |(x j).1 - 0| = i := by rw [sub_zero, e1]; rcases hs with rfl | rfl <;> simp
  have es : Real.sign ((x j).1 - 0) = s := by
    rw [sub_zero, e1]
    rcases hs with rfl | rfl
    · exact Real.sign_of_pos (by linarith)
    · exact Real.sign_of_neg (by linarith)
  refine ⟨i, s, ⟨hi, hi3⟩, hs, e1, ?_, fun Ξ k => ?_⟩
  · have e2 := col_at C.hc (C.inn hj)
    have hh : half n = 3 := by unfold half; rw [h7]; norm_num
    rw [hh, e1] at e2
    unfold Oc
    constructor
    · rintro (h | h) <;> rw [h] at e2 <;> rcases hs with rfl | rfl <;> push_cast at e2
      · linarith
      · have : (i : ℝ) = 3 := by linarith
        exact_mod_cast this
      · have : (i : ℝ) = 3 := by linarith
        exact_mod_cast this
      · linarith
    · intro h
      rw [h] at e2
      rcases hs with rfl | rfl
      · right
        have : ((e j : ℕ) : ℝ) = 6 := by push_cast at e2; linarith
        exact_mod_cast this
      · left
        have : ((e j : ℕ) : ℝ) = 0 := by push_cast at e2; linarith
        exact_mod_cast this
  · have hN : ang n (palette col).card 0 (x j).1 k = ((3 * (i - 1) + k : ℕ) : ℝ) * (Real.pi / 21) := by
      unfold ang
      rw [ea, c3, h7]
      push_cast [Nat.cast_sub hi]
      ring
    unfold sig sn cn
    rw [es, hN, zero_add]

/-- **Where a height comes from**: the leader is not below the level, or not below the right signal point of a follower on its side. -/
def Hi (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) : Prop :=
  V ≤ (x l).2 ∨ ∃ p, p ≠ l ∧ 0 < (x l).1 * (signalFor col x 0 V p).1 ∧ (signalFor col x 0 V p).2 ≤ (x l).2

theorem Hi.le (h : Hi col x l V) (hΞ : Ξ ≤ V) : Hi col x l Ξ := by
  rcases h with h | ⟨p, hp, h1, h2⟩
  · exact .inl (hΞ.trans h)
  · refine .inr ⟨p, hp, h1, ?_⟩
    unfold signalFor sig at h2 ⊢
    simp only at h2 ⊢; linarith

theorem hi_ray (C : Fix col x y e l) (hp : p ≠ l) (t0 : 0 ≤ t) (t1 : t ≤ 1) (h : x l = onWay 0 V (signalFor col x 0 V p) t) (h0 : (x l).1 ≠ 0) : Hi col x l V := by
  obtain ⟨-, c2, -, -, -⟩ := C.facts (p := signalFor col x 0 V p) (Ξ := V) hp (rk_pos (mem_palette col p)) (rk_le _ _) rfl
  have e1 : (x l).1 = t * (signalFor col x 0 V p).1 := by rw [h]; unfold onWay; simp only; ring
  have e2 : (x l).2 = V + t * ((signalFor col x 0 V p).2 - V) := by rw [h]; rfl
  refine .inr ⟨p, hp, ?_, by rw [e2]; nlinarith⟩
  rw [e1] at h0 ⊢
  have ht := lt_of_le_of_ne t0 (left_ne_zero_of_mul h0).symm
  have := sq_pos_of_ne_zero (right_ne_zero_of_mul h0)
  have := mul_pos ht this
  nlinarith

/-- **A follower of an outermost column is not called to a row below its own**: the leader would have come from a signal point with a larger number on this side, and that belongs to the same follower. -/
theorem no_outer (h7 : n = 7) (c3 : (palette col).card = 3) (C : Fix col x y e l) (hj : j ≠ l) (ho : Oc e j) (k1 : 1 ≤ k) (k2 : k ≤ 3) (hs : x l = sig n (palette col).card 0 Ξ (x j).1 k)
    (hH : Hi col x l Ξ) (hlt : (x l).2 < Ξ) : k ≤ rr col j := by
  obtain ⟨p, hp, h1, h2⟩ := hH.resolve_left (not_le.2 hlt)
  obtain ⟨i, s, -, hs1, e1, hi, f1⟩ := form h7 c3 C hj
  obtain ⟨i', s', ⟨g1, g2⟩, hs2, e2, -, f2⟩ := form h7 c3 C hp
  have hi := hi.1 ho
  subst hi
  have r2 : rr col p ≤ 3 := (rk_le _ _).trans c3.le
  have er : signalFor col x 0 Ξ p = sig n (palette col).card 0 Ξ (x p).1 (rr col p) := rfl
  rw [er, f2, hs, f1] at h1 h2
  simp only at h1 h2
  have hN : 3 * (3 - 1) + k ≤ 3 * (i' - 1) + rr col p := by
    by_contra h
    linarith [sn_lt (not_le.1 h) (by omega)]
  obtain rfl : i' = 3 := by omega
  have c1 := (cn_pos (N := 3 * (3 - 1) + k) (by omega)).1
  have c2 := (cn_pos (N := 3 * (3 - 1) + rr col p) (by omega)).1
  have hss : s = s' := by
    have := mul_pos c1 c2
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> first | rfl | (exfalso; nlinarith)
  have : p = j := same_col C.hc (C.inn hp) (C.inn hj) (by rw [e1, e2, hss])
  rw [this] at hN; omega

/-- **What the last called follower `q` keeps** when another one is called, or a service is seen, under a level that is at most `.0681` lower. -/
theorem left (h7 : n = 7) (c3 : (palette col).card = 3) (C : Fix col x y e l) (hq : q ≠ l) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ 3) (k1' : 1 ≤ k') (k2' : k' ≤ 3)
    (hS : S = sig n (palette col).card 0 V (x q).1 k) (hR : Rl S (x l)) (t0 : 0 ≤ t) (t1 : t ≤ 1) (ht : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x i).1 k') t)
    (hΞ : Ξ ≤ V) (h6 : V - 681 / 10000 ≤ Ξ) (hne : i ≠ q ∨ k' = rr col q) {z : ℝ} (hz : V - k - 1 / 2 ≤ z) (ho : Oc e q → k ≤ rr col q) :
    (Oc e q → Ξ - rr col q - 1 / 2 ≤ z) ∧ (rr col q = 1 → Ξ - 5 / 2 < z) := by
  refine ⟨fun h => ?_, fun r1 => ?_⟩
  · have : (k : ℝ) ≤ rr col q := by exact_mod_cast ho h
    linarith
  by_cases hk : k = 1
  · rw [hk] at hz; push_cast at hz; linarith
  have hlt : Ξ < V := lt_of_le_of_ne hΞ fun h => by
    rw [h] at ht
    obtain ⟨-, a1, a2, -⟩ := stays C hq hi k1 (k2.trans c3.ge) k1' (k2'.trans c3.ge) hS hR t0 t1 ht
    rcases hne with h' | h'
    · exact h' a1
    · omega
  by_cases hk2 : k = 2
  · rw [hk2] at hz; push_cast at hz; linarith
  obtain rfl : k = 3 := by omega
  exfalso
  obtain ⟨u, s, ⟨u1, u2⟩, hs1, e1, hu, f1⟩ := form h7 c3 C hq
  obtain ⟨u', s', ⟨u1', u2'⟩, hs2, e2, -, f2⟩ := form h7 c3 C hi
  have hu3 : u ≠ 3 := fun h => by have := ho (hu.2 h); omega
  rw [f2] at ht
  rw [f1] at hS
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * (u' - 1) + k' := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 3 * (u - 1) + 3 := ⟨_, rfl⟩
  rw [← hM] at ht
  rw [← hN] at hS
  obtain ⟨cM, cM'⟩ := cn_pos (N := M) (by omega)
  obtain ⟨cN, -⟩ := cn_pos (N := N) (by omega)
  have sM := sn_nn (N := M) (by omega)
  have x1 : (x l).1 = t * (s' * cn M) := by rw [ht]; unfold onWay; simp only; ring
  have x2 : (x l).2 = Ξ - t * sn M := by rw [ht]; unfold onWay; simp only; ring
  have as : ∀ {s : ℝ}, s = 1 ∨ s = -1 → |s| = 1 := fun h => by rcases h with rfl | rfl <;> simp
  have x3 : |(x l).1| = t * cn M := by rw [x1, abs_mul, abs_mul, as hs2, abs_of_nonneg t0, abs_of_pos cM, one_mul]
  obtain ⟨r1', r2'⟩ := hR
  obtain ⟨r3, r4⟩ := r2' (by rw [x3]; nlinarith)
  rw [x3, hS] at r3
  rw [hS, x2] at r4
  rw [hS, x1] at r1'
  simp only at r1' r3 r4
  rw [abs_mul, as hs1, one_mul, abs_of_pos cN] at r3
  have hss : s = s' := by
    have := mul_pos cN cM
    have := mul_nonneg t0 this.le
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> first | rfl | (exfalso; nlinarith)
  have tM : t * cn M ≤ cn M := by nlinarith
  have hMN : M ≤ N := by
    by_contra h
    linarith [cn_lt (not_le.1 h) (by omega)]
  have h1 : M ≠ N := fun h => by
    rw [h] at r3 r4
    have : 1 ≤ t := by by_contra h'; nlinarith [not_le.1 h']
    have : t = 1 := le_antisymm t1 this
    rw [this] at r4; linarith
  have h2 : M + 1 ≠ N := fun h => by
    have hu' : u' = u := by omega
    have hiq : i = q := same_col C.hc (C.inn hi) (C.inn hq) (by rw [e1, e2, hss, hu'])
    have := hne.resolve_left fun h => h hiq
    omega
  have tS : t * sn M ≤ sn M := by nlinarith
  obtain ⟨d1, d2⟩ := drop
  have hN' : N = 6 ∨ N = 3 := by omega
  rcases hN' with hN' | hN' <;> rw [hN'] at r4 h1 h2 hMN
  · have : sn M ≤ sn 4 := by
      rcases (by omega : M < 4 ∨ M = 4) with h | h
      · exact (sn_lt h (by norm_num)).le
      · rw [h]
    norm_num at d1; linarith
  · have : sn M ≤ sn 1 := by
      rcases (by omega : M < 1 ∨ M = 1) with h | h
      · exact (sn_lt h (by norm_num)).le
      · rw [h]
    norm_num at d2; linarith

end points

/-! ## What the calls leave behind -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a q g : Fin n} {z : ℝ × ℝ} {v η V V' ρ Ξ : ℝ} {P P' : Finset (Fin n)} {k : ℕ}

/-- **What `SevenOddSink.Sk` does not say.**  `md`: on the middle column the leader is at the level.  `hi`: near this column it is not below the right signal point of a follower on its side (`Hi`).
`ca`: the target of the last called follower `q` is not below the row of its call, and a follower of an outermost column was not called to a row below its own.  `fo`: for all others but `a`, a follower of
an outermost column has its target not below its right row, and a follower of the first rank has it above `V - 5/2`. -/
structure Km (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (V : ℝ) (a q : Fin n) : Prop where
  md : (x l).1 = 0 → (x l).2 = V ∧ ((y l).1 = 0 → (y l).2 = V)
  hi : (x l).1 ≠ 0 → |(x l).1| < 2 / 5 → Hi col x l V
  ca : q ≠ l → ∃ k S, (1 ≤ k ∧ k ≤ 3) ∧ S = sig n (palette col).card 0 V (x q).1 k ∧ Rl S (x l) ∧ V - k - 1 / 2 ≤ (y q).2 ∧ (Oc e q → k ≤ rr col q)
  fo : ∀ j, j ≠ l → j ≠ a → j ≠ q → (Oc e j → V - rr col j - 1 / 2 ≤ (y j).2) ∧ (rr col j = 1 → V - 5 / 2 < (y j).2)

variable (I : Sk col x y e l v η V a P q) (K : Km col x y e l V a q) (C : Fix col x y e l) (D : SevenOddSink.FewPaid n (palette col).card e l η P)
include I

theorem q_mid (h0 : (x l).1 = 0) : q = l := by
  rcases I.ld with ⟨h, -⟩ | ⟨-, _, _, -, -, -, hR, -⟩
  · exact h
  · have := hR.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)

include K C

/-- **A move.** -/
theorem km_move (C' : Fix col x' y e l) (H : Mv x y x') : Km col x' y e l V a q := by
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have f1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have f2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  have sg : ∀ {p}, p ≠ l → signalFor col x' 0 V p = signalFor col x 0 V p := fun hp => by unfold signalFor; rw [C.same C' hp]
  have out : Out (x l) (y l) (fun _ : Fin n => False) x → (|(x l).1| < 2 / 5 → (y l).2 = (x l).2) →
      0 < (x l).1 * (x' l).1 ∧ (|(x' l).1| < 2 / 5 → |(x l).1| < 2 / 5 ∧ |(x l).1| ≤ |(x' l).1| ∧ (x' l).2 = (x l).2) := fun h1 h2 => by
    have hw := (h1.way b0 b1).1
    rw [← hβ] at hw
    refine ⟨?_, fun h => ⟨(hw h).1, (hw h).2.1, by rw [f2, h2 (hw h).1]; ring⟩⟩
    have hs := h1.side
    have h0 : (x l).1 ≠ 0 := fun h => by rw [h, zero_mul] at hs; exact lt_irrefl _ hs
    have h3 := sq_pos_of_ne_zero h0
    have e1 : (x l).1 * (x' l).1 = (1 - β) * (x l).1 ^ 2 + β * ((x l).1 * (y l).1) := by rw [f1]; ring
    rw [e1]
    rcases b1.lt_or_eq with hb | hb
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hb) h3) (mul_nonneg b0 hs.le)
    · rw [hb]; linarith
  have hiO : 0 < (x l).1 * (x' l).1 ∧ (|(x' l).1| < 2 / 5 → |(x l).1| < 2 / 5 ∧ |(x l).1| ≤ |(x' l).1| ∧ (x' l).2 = (x l).2) → |(x' l).1| < 2 / 5 → Hi col x' l V := fun ⟨o1, o2⟩ h => by
    obtain ⟨o3, -, o4⟩ := o2 h
    have h0 : (x l).1 ≠ 0 := fun h => by rw [h, zero_mul] at o1; exact lt_irrefl _ o1
    rcases K.hi h0 o3 with h | ⟨p, hp, h1, h2⟩
    · exact .inl (by rw [o4]; exact h)
    · exact .inr ⟨p, hp, by rw [sg hp]; exact same_side o1 h1, by rw [sg hp, o4]; exact h2⟩
  have nz : 0 < (x l).1 * (x' l).1 → (x' l).1 ≠ 0 := fun h h' => by rw [h', mul_zero] at h; exact lt_irrefl _ h
  rcases I.ld with ⟨hql, ⟨h0, h1, h2⟩ | ⟨p, hp, t, t', t0, t1, t0', t1', c1, c2, -⟩ | ⟨h0, h1, h2⟩⟩ | ⟨hq, _, _, -, -, -, -, h1, h2, -⟩
  · have o := out h1 h2
    exact ⟨fun h => absurd h (nz o.1), fun _ h => hiO o h, fun h => absurd hql h, K.fo⟩
  · have s0 : 0 ≤ t + β * (t' - t) := by nlinarith [mul_nonneg b0 t0', mul_nonneg (sub_nonneg.2 b1) t0]
    have s1 : t + β * (t' - t) ≤ 1 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 t1)]
    have c3 : x' l = onWay 0 V (signalFor col x' 0 V p) (t + β * (t' - t)) := by rw [sg hp, hβ, ← way_ray, ← c1, ← c2]
    have c4 := (C.facts (p := signalFor col x 0 V p) (Ξ := V) hp (rk_pos (mem_palette col p)) (rk_le _ _) rfl).2.2.2.1
    have mid : ∀ {P : ℝ × ℝ} {u : ℝ}, P = onWay 0 V (signalFor col x 0 V p) u → P.1 = 0 → P.2 = V := fun {P u} h h' => by
      have e1 : P.1 = u * (signalFor col x 0 V p).1 := by rw [h]; unfold onWay; simp only; ring
      rw [e1] at h'
      rw [h, (mul_eq_zero.1 h').resolve_right c4, onWay_zero]
    exact ⟨fun h => ⟨mid (by rw [← sg hp]; exact c3) h, mid c2⟩, fun h _ => hi_ray C' hp s0 s1 c3 h, fun h => absurd hql h, K.fo⟩
  · obtain ⟨m1, m2⟩ := K.md h0
    have hz : (x' l).1 ≠ 0 ∨ (y l).1 ≠ 0 → (x' l).2 = V := fun h => by
      have : (y l).2 = (x l).2 := h2.resolve_left fun h3 => by
        rcases h with h | h
        · exact h (by rw [f1, h0, h3]; ring)
        · exact h h3
      rw [f2, this, m1]; ring
    refine ⟨fun _ => ⟨?_, m2⟩, fun h _ => .inl (hz (.inl h)).ge, fun h => absurd hql h, K.fo⟩
    by_cases h3 : (y l).1 = 0
    · rw [f2, m1, m2 h3]; ring
    · exact hz (.inr h3)
  · have o := out h1 h2
    refine ⟨fun h => absurd h (nz o.1), fun _ h => hiO o h, fun h => ?_, K.fo⟩
    obtain ⟨k, S, hk, hS, hR, h3, h4⟩ := K.ca h
    refine ⟨k, S, hk, by rw [C.same C' h]; exact hS, ⟨?_, fun h' => ?_⟩, h3, h4⟩
    · have hR1 := hR.1
      rw [mul_comm] at hR1
      exact same_side hR1 o.1
    · obtain ⟨g1, g2, g3⟩ := o.2 h'
      obtain ⟨g4, g5⟩ := hR.2 g1
      exact ⟨g4.trans g2, g3.trans g5⟩

/-- **Two followers outside the outermost columns, together with the followers in `P`, cost more than `η`.** -/
def InnPaid (n κ : ℕ) (e : Fin n ≃ Fin n) (l : Fin n) (η : ℝ) (P : Finset (Fin n)) : Prop :=
  ∀ Q : Finset (Fin n), P ⊆ Q → (∀ j ∈ Q, j ≠ l) → ∀ f ∈ Q, ∀ g ∈ Q, f ≠ g → ¬ Oc e f → ¬ Oc e g → η < ∑ j ∈ Q, wt n κ e j

omit I K C in
theorem InnPaid.mono {κ : ℕ} (H : InnPaid n κ e l η P) (h : P ⊆ P') : InnPaid n κ e l η P' := fun Q hQ => H Q (h.trans hQ)

omit I K in
/-- For `η = 3/50` this holds for any `P`. -/
theorem inn_seven (h7 : n = 7) (c3 : (palette col).card = 3) (P : Finset (Fin n)) : InnPaid n (palette col).card e l (3 / 50) P := fun Q _ hQ f hf g hg hfg f1 g1 => by
  have h1 := (wt_seven h7 c3 C (hQ f hf)).2.resolve_left f1
  have h2 := (wt_seven h7 c3 C (hQ g hg)).2.resolve_left g1
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (s := {f, g}) (t := Q) (f := wt n (palette col).card e)
    (fun j hj => by rcases Finset.mem_insert.1 hj with rfl | h; exacts [hf, (Finset.mem_singleton.1 h) ▸ hg]) fun j hj _ => (SevenOddSink.wt_pos C (hQ j hj)).le
  rw [Finset.sum_pair hfg] at h3
  norm_num at h1 h2 ⊢
  linarith

omit I K C in
/-- What one *Look* gives: the final phase can begin, or both states stay, for some level. -/
def Go2 (col : Fin n → Fin m) (x y' : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (v η V : ℝ) (a : Fin n) (P : Finset (Fin n)) : Prop :=
  Fin4 col x l a V ∨ ∃ V' P' q', Sk col x y' e l v η V' a P' q' ∧ P ⊆ P' ∧ Km col x y' e l V' a q'

/-- The followers that are not called, under a new level. -/
theorem km_fo (h7 : n = 7) (c3 : (palette col).card = 3) (hη : η ≤ 681 / 10000) (hr : v - η ≤ Ξ ∧ Ξ ≤ V) {t : ℝ} (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ 3) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (ht : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x i).1 k) t) (hj : j ≠ l) (hja : j ≠ a) (hne : i ≠ j ∨ k = rr col j) :
    (Oc e j → Ξ - rr col j - 1 / 2 ≤ (y j).2) ∧ (rr col j = 1 → Ξ - 5 / 2 < (y j).2) := by
  by_cases h : j = q
  · subst h
    obtain ⟨k₀, S, ⟨a1, a2⟩, hS, hR, h3, h4⟩ := K.ca hj
    exact left h7 c3 C hj hi a1 a2 k1 k2 hS hR t0 t1 ht hr.2 (by linarith [I.lv.2, hr.1, hη]) hne h3 h4
  · obtain ⟨h1, h2⟩ := K.fo j hj hja h
    exact ⟨fun h => by linarith [h1 h, hr.2], fun h => by linarith [h2 h, hr.2]⟩

include D

/-- **A follower looks.** -/
theorem km_foll (h7 : n = 7) (c3 : (palette col).card = 3) (hη : η ≤ 681 / 10000) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j)
    (hρ : 0 < ρ) (hT : Turn col x i ρ (y' i)) : Go2 col x y' e l v η V a P := by
  have hyl := hy l hi.symm
  by_cases hz : y' i = x i
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    rw [this]; exact .inr ⟨V, P, q, I, Finset.Subset.rfl, K⟩
  by_cases h0 : (x l).1 = 0
  · have hL : Look col x i (y' i) := by
      obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
      exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
    obtain ⟨M, k, hL⟩ := (SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    rcases I.last C D h0 hi hyi hz hL with h | ⟨h1, h2⟩
    · exact .inl h
    refine .inr ⟨V, P, q, I.keep hi hy C h1 (h2.imp_right fun ⟨b1, b2, b3, b4⟩ => ⟨b1, b2, b3, b4, h0⟩), Finset.Subset.rfl, ⟨by rw [hyl]; exact K.md, K.hi, fun h => absurd (q_mid I h0) h, fun j j1 j2 j3 => ?_⟩⟩
    by_cases hji : j = i
    swap
    · rw [hy j hji]; exact K.fo j j1 j2 j3
    rcases h2 with ⟨h, -⟩ | ⟨-, -, h, -⟩
    · exact absurd (hji.trans h) j2
    · rw [hji]
      exact ⟨fun _ => h.le, fun h' => by rw [h'] at h; push_cast at h; linarith⟩
  obtain ⟨Ξ, k, k1, k2, hs, hG, hxi, z1, z2, -, hr, hin, han⟩ := I.call C D hW h0 hi hρ hT hz
  obtain ⟨c1, c2, c3', c4, c5⟩ := C.facts hi k1 k2 hs
  have hs1 : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x i).1 k) 1 := by rw [onWay_one]; exact hs
  have hlt5 : |(x l).1| < 2 / 5 := by linarith
  have k3 := k2.trans c3.le
  have hH := (K.hi c4 hlt5).le hr.2
  have mk : ∀ q', (q' = l ∧ i = a) ∨ q' = i → Km col x y' e l Ξ a q' := fun q' hq' => by
    refine ⟨fun h => absurd h c4, fun _ _ => hH, fun h => ?_, fun j j1 j2 j3 => ?_⟩
    · obtain rfl := hq'.resolve_left fun h' => h h'.1
      exact ⟨k, x l, ⟨k1, k3⟩, hs, Rl.self c4, z1, fun ho => no_outer h7 c3 C hi ho k1 k3 hs hH c2⟩
    · have hji : j ≠ i := hq'.elim (fun h h' => j2 (h'.trans h.2)) fun h h' => j3 (h'.trans h.symm)
      rw [hy j hji]
      exact km_fo I K C h7 c3 hη hr hi k1 k3 zero_le_one le_rfl hs1 j1 j2 (.inl hji.symm)
  right
  -- the leader is on its way outwards
  have hO : (Out (x l) (y l) (fun _ : Fin n => False) x ∧ (y l).2 = (x l).2) := by
    rcases I.ld with ⟨-, ⟨-, h1, h2⟩ | ⟨p, hp, t, t', t0, t1, t0', t1', b1, b2, b3⟩ | ⟨h, -⟩⟩ | ⟨-, _, _, -, -, -, -, h1, h2, -⟩
    · exact ⟨h1, h2 hlt5⟩
    · have r0 := (C.ray hp t0 t1 b1).1
      have hΞ : Ξ = V := by
        by_contra h
        have := inside c1 c2 (lt_of_le_of_ne hr.2 h)
        rw [r0] at this; nlinarith
      rw [hΞ] at c1 hs z1
      rw [c1] at r0
      have ht : t = 1 := by nlinarith
      have hx : x l = signalFor col x 0 V p := by rw [b1, ht, onWay_one]
      obtain ⟨rfl, rfl⟩ := C.dec hi hp k1 k2 (rk_pos (mem_palette col p)) (rk_le _ _) hs hx
      rcases b3 ht with h | h
      · have : y l = x l := by rw [b1, b2, h, ht]
        rw [this]; exact ⟨Out.self c4, rfl⟩
      · rw [hyi] at h
        change V - ((rr col i : ℕ) : ℝ) - 1 / 2 ≤ _ at z1
        linarith
    · exact absurd h c4
    · exact ⟨h1, h2 hlt5⟩
  have hAf : i ≠ a → Af col x y' l Ξ i := fun hia => ⟨k, x l, k1, k2, hs, Rl.self c4, by rw [hyl]; exact hO.1, fun _ => by rw [hyl]; exact hO.2, fun h => by rw [← h]; exact z1⟩
  have hRd : Rd col x y' l Ξ := .inl ⟨c4, by rw [hyl]; exact hO.1, fun _ => by rw [hyl]; exact hO.2⟩
  -- the followers that are paid
  obtain ⟨Q, hsub, b1, b2, hcov⟩ : ∃ Q : Finset (Fin n), P ⊆ Q ∧ (∀ j ∈ Q, j ≠ l) ∧ ∑ j ∈ Q, wt n (palette col).card e j ≤ v - Ξ ∧ ∀ j, j ≠ l → j ≠ i → j ∉ Q → j ≠ q ∧ j ∉ P := by
    rcases I.ld with ⟨hql, -⟩ | ⟨⟨hql, hqa⟩, hA⟩
    · exact ⟨P, Finset.Subset.rfl, I.pl, by linarith [I.pay, hr.2], fun j j1 _ j4 => ⟨by rw [hql]; exact j1, j4⟩⟩
    rcases hr.2.lt_or_eq with hlt | heq
    · obtain ⟨b1, b2⟩ := I.bill C hql hA hi k1 k2 zero_le_one le_rfl hs1 hlt
      refine ⟨insert q P, Finset.subset_insert _ _, b1, b2, fun j _ _ j4 => ?_⟩
      rw [Finset.mem_insert, not_or] at j4; exact j4
    · obtain ⟨k', p, k1', k2', hp, hR, -⟩ := hA
      rw [heq] at hs1
      obtain ⟨-, hiq, -, -⟩ := stays C hql hi k1' k2' k1 k2 hp hR zero_le_one le_rfl hs1
      exact ⟨P, Finset.Subset.rfl, I.pl, by rw [heq]; exact I.pay, fun j _ j3 j4 => ⟨by rw [← hiq]; exact j3, j4⟩⟩
  by_cases hia : i = a
  · exact ⟨Ξ, Q, l, I.called C hi hyi hy k1 k2 hs hG hxi z1 z2 hr hin han hO.2 b1 b2
      (fun j j1 j2 _ j4 => ⟨fun h => j2 (h.trans hia), hcov j j1 (fun h => j2 (h.trans hia)) j4⟩) (.inl ⟨rfl, hRd⟩), hsub, mk l (.inl ⟨rfl, hia⟩)⟩
  · exact ⟨Ξ, Q, i, I.called C hi hyi hy k1 k2 hs hG hxi z1 z2 hr hin han hO.2 b1 b2 (fun j j1 _ j3 j4 => ⟨j3, hcov j j1 j3 j4⟩) (.inr ⟨⟨hi, hia⟩, hAf hia⟩), hsub, mk i (.inr rfl)⟩

/-- **The leader looks.** -/
theorem km_lead (h7 : n = 7) (c3 : (palette col).card = 3) (hη : η ≤ 681 / 10000) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j)
    (hT : Turn col x l ρ (y' l)) : Go2 col x y' e l v η V a P := by
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact .inr ⟨V, P, q, I, Finset.Subset.rfl, K⟩
  have hv := I.lv
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, H, h1, h2, h3⟩ | B | ⟨hS, hSd⟩
  · exact (I.no_home C D hW h1 h2 h3).elim
  · have lev : |(x l).1| < 2 / 5 → (y' l).2 = (x l).2 := fun hx => by
      refine le_antisymm B.le (not_lt.1 fun h => ?_)
      linarith [B.dn hx h a I.bd.al, I.xa, rr_one col a, (I.hh hx).1]
    refine .inr ⟨V, P, q, ⟨I.e0, I.e1, bd_brk I.bd C hW hyl hy hT B, I.lv, fun j hj => by rw [hy j hj]; exact I.fo j hj, ⟨I.xl.1, B.le.trans I.xl.1⟩,
      fun hx => by rw [lev hx]; exact ⟨(I.hh hx).1, (I.hh hx).1⟩, I.xa, fun j j1 j2 => by rw [hy j j1]; exact I.mv j j1 j2, fun j j1 j2 j3 j4 => ?_, I.pl, I.pay, ?_⟩,
      Finset.Subset.rfl, ⟨fun h0 => ⟨(K.md h0).1, fun _ => (lev (by rw [h0, abs_zero]; norm_num)).trans (K.md h0).1⟩, K.hi, fun h => by rw [hy q h]; exact K.ca h, fun j j1 => by rw [hy j j1]; exact K.fo j j1⟩⟩
    · have := I.gd j j1 j2 j3 j4
      unfold Fit Dn at this ⊢
      rw [hy j j1]; exact this
    · rcases I.ld with ⟨h, -⟩ | ⟨h, k, p, k1, k2, hp, hR, -, -, hq⟩
      · refine .inl ⟨h, ?_⟩
        by_cases h0 : (x l).1 = 0
        · exact .inr (.inr ⟨h0, B.le, B.mid h0⟩)
        · exact .inl ⟨h0, (B.out h0).mono fun j hj => hj.elim, lev⟩
      · have h0 : (x l).1 ≠ 0 := fun h => by have := hR.1; rw [h, mul_zero] at this; exact lt_irrefl _ this
        exact .inr ⟨h, k, p, k1, k2, hp, hR, (B.out h0).mono fun j hj => hj.elim, lev, by rw [hy q h.1]; exact hq⟩
  by_cases h0 : (x l).1 = 0
  swap
  · obtain ⟨Ξ, p, hp, hG, t, t', t0, t1, t0', t1', b1, b2, b3⟩ := serve C h0 hS hSd hz
    obtain ⟨⟨Q, h, hs⟩, -⟩ := I.served C D hy hG hp t0 t1 t0' t1' b1 b2 b3
    obtain ⟨-, r1, r2, r3⟩ := C.ray hp t0 t1 b1
    obtain ⟨hr, -, -⟩ := I.level (i := l) D (fun j hj _ => hG j hj) (by linarith) r2 (by linarith)
    refine .inr ⟨Ξ, Q, l, h, hs, ⟨fun h => absurd h h0, fun h1 h2 => (K.hi h1 h2).le hr.2, fun h => absurd rfl h, fun j j1 j2 _ => ?_⟩⟩
    rw [hy j j1]
    refine km_fo I K C h7 c3 hη hr hp (rk_pos (mem_palette col p)) ((rk_le _ _).trans c3.le) t0 t1 b1 j1 j2 ?_
    by_cases hpj : p = j
    · exact .inr (by rw [hpj])
    · exact .inl hpj
  rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS with ⟨M, hP⟩ | hG
  · exact .inl (I.pat_fin C D h0 hP)
  obtain ⟨-, hSd⟩ := hSd.resolve_left hz
  rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ, hG', β, b0, b1, h⟩
  · exact .inl (I.pat_fin C D h0 hP)
  obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := gd_two (hG p hp) (hG p' hp') (hG' p hp) (hG' p' hp') hne
  rcases h with ⟨-, -, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · have hx : x l = onWay 0 (x l).2 (signalFor col x 0 (x l).2 f) 0 := by rw [onWay_zero]; exact Prod.ext h0 rfl
    obtain ⟨⟨Q, h, hs⟩, -⟩ := I.served C D hy hG hf le_rfl zero_le_one b0 b1 hx h3 fun h => absurd h zero_ne_one
    have ql := q_mid I h0
    have hV := (K.md h0).1
    refine .inr ⟨_, Q, l, h, hs, ⟨fun _ => ⟨rfl, fun h4 => ?_⟩, fun h => absurd h0 h, fun h => absurd rfl h, fun j j1 j2 j3 => ?_⟩⟩
    · have c4 := (C.facts (p := signalFor col x 0 (x l).2 f) (Ξ := (x l).2) hf (rk_pos (mem_palette col f)) (rk_le _ _) rfl).2.2.2.1
      have e1 : (y' l).1 = β * (signalFor col x 0 (x l).2 f).1 := by rw [h3]; unfold onWay; simp only; ring
      rw [h4] at e1
      rw [h3, (mul_eq_zero.1 e1.symm).resolve_right c4, onWay_zero]
    · rw [hy j j1, hV]; exact K.fo j j1 j2 (by rw [ql]; exact j3)
  · exact absurd h0 h1
  · refine absurd ?_ hz
    have : ((0 : ℝ), (x l).2) = x l := Prod.ext h0.symm rfl
    rw [h1, this]; exact mix_self _ _

omit K C in
/-- **The level is one** when the final phase can begin. -/
theorem one_level (h7 : n = 7) (J : Sk col x y e l v η V' a P' g) (D' : SevenOddSink.FewPaid n (palette col).card e l η P') (hF : Fin4 col x l a V') : V = V' := by
  have c1 := few I D
  have c2 := few J D'
  obtain ⟨f, hf⟩ : ∃ f, f ∉ insert l (insert a (P ∪ P')) := by
    by_contra h
    push Not at h
    have h1 := Finset.card_le_card (fun g _ => h g : (Finset.univ : Finset (Fin n)) ⊆ _)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_insert_le l (insert a (P ∪ P'))
    have h3 := Finset.card_insert_le a (P ∪ P')
    have h4 := Finset.card_union_le P P'
    omega
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hf
  obtain ⟨f1, f2, f3, f4⟩ := hf
  have rf := rr_one col f
  have hx := hF.2.1 f f1
  have hv := J.lv
  have he := J.e1
  rcases I.gd f f1 f2 (by rw [q_mid I hF.1]; exact f1) f3 with ⟨h, -⟩ | ⟨-, h⟩
  · linarith
  rcases J.gd f f1 f2 (by rw [q_mid J hF.1]; exact f1) f4 with ⟨h', -⟩ | ⟨-, h'⟩
  · linarith
  rw [row_eq] at h h'
  linarith

omit D in
/-- **The final phase begins, a leader of the last rank, seven robots, any colours**: the state is `Fp`.  At most one follower besides `a` has a target below its right row: two of them would have
cost more than `η` (`H2`). -/
theorem km_fp (c3 : (palette col).card = 3) (rl : rr col l = 3) (H2 : InnPaid n (palette col).card e l η P) (hF : Fin4 col x l a V) : ∃ B p, Fp col x y l V B p := by
  have kk : ((palette col).card : ℝ) = 3 := by rw [c3]; norm_num
  have h0 := hF.1
  obtain ⟨h1, h3⟩ := I.hh (by rw [h0, abs_zero]; norm_num)
  obtain ⟨m1, m2⟩ := I.fin_lead C h0
  obtain ⟨d1, d2⟩ := K.md h0
  have hv := I.lv
  have he := I.e1
  have ql := q_mid I h0
  have fo := fun j hj => I.fo j hj
  rw [kk] at fo
  have rlc : rr col l = (palette col).card := rl.trans c3.symm
  have le3 : ∀ j, rr col j ≤ 3 := fun j => (rk_le _ _).trans c3.le
  -- a target that is not below the right row: at rest on it
  have rest : ∀ j, j ≠ l → j ≠ a → V - rr col j - 1 / 2 ≤ (y j).2 → y j = x j ∧ (x j).2 = V - rr col j - 1 / 2 := fun j j1 j2 h => by
    have g1 := I.fin_y hF j1
    have g2 := hF.2.1 j j1
    have g3 : (y j).2 ≤ (x j).2 := (I.mv j j1 j2).elim id fun h => by linarith [h.1]
    exact ⟨Prod.ext (C.yx j1) (by linarith), by linarith⟩
  set L := P.filter fun j => j ≠ a ∧ (y j).2 < V - rr col j - 1 / 2 with hL
  have low : ∀ j, j ≠ l → j ≠ a → j ∉ L → V - rr col j - 1 / 2 ≤ (y j).2 := fun j j1 j2 j3 => by
    by_contra h
    by_cases hP : j ∈ P
    · exact j3 (Finset.mem_filter.2 ⟨hP, j2, not_le.1 h⟩)
    · rcases I.gd j j1 j2 (by rw [ql]; exact j1) hP with ⟨h', -⟩ | ⟨h4, h5⟩
      · linarith [hF.2.1 j j1, rr_one col j]
      · rw [row_eq] at h5; rw [h4, h5] at h; exact h le_rfl
  have cL : L.card ≤ 1 := by
    by_contra h
    obtain ⟨f, hf, g, hg, hfg⟩ := Finset.one_lt_card.1 (not_le.1 h)
    have inn : ∀ {j}, j ∈ L → j ∈ P ∧ ¬ Oc e j := fun {j} hj => by
      obtain ⟨hP, j2, j3⟩ := Finset.mem_filter.1 hj
      exact ⟨hP, fun ho => by linarith [(K.fo j (I.pl j hP) j2 (by rw [ql]; exact I.pl j hP)).1 ho]⟩
    linarith [H2 P Finset.Subset.rfl I.pl f (inn hf).1 g (inn hg).1 hfg (inn hf).2 (inn hg).2, I.pay]
  have cB : (insert a L).card ≤ 2 := (Finset.card_insert_le _ _).trans (by omega)
  obtain ⟨g₁, g₂, g3, ⟨g4, g5⟩, g6, g7⟩ := two_of C rlc (k := 1) le_rfl (by rw [c3]; norm_num)
  obtain ⟨h₁, h₂, e3, ⟨e4, e5⟩, e6, e7⟩ := two_of C rlc (k := 2) (by norm_num) (by rw [c3]; norm_num)
  obtain ⟨p, ⟨p1, p2⟩, p3⟩ : ∃ p, (p ≠ l ∧ rr col p = 1) ∧ p ≠ a := by
    by_cases h : g₁ = a
    · exact ⟨g₂, ⟨g6, g7⟩, fun h' => g3 (h.trans h'.symm)⟩
    · exact ⟨g₁, ⟨g4, g5⟩, h⟩
  have py := (K.fo p p1 p3 (by rw [ql]; exact p1)).2 p2
  have px : V - 5 / 2 < (x p).2 := by
    rcases I.mv p p1 p3 with h | ⟨h, -⟩
    · linarith
    · linarith [hF.2.1 p p1]
  have cm : Cm col x y l V := by
    refine ⟨c3.ge, rlc, fun j hj => ⟨by linarith [(fo j hj).1.1], hF.2.1 j hj⟩, fun j hj => ⟨by linarith [(fo j hj).2.1], I.fin_y hF hj⟩, ⟨by linarith, I.xl.1⟩, ⟨by linarith, I.xl.2⟩,
      fun _ => m2.imp_right fun h => .inl ⟨h, by linarith⟩, .inl (.inr ⟨h0, .inr m1⟩)⟩
  refine ⟨(insert a L).filter fun j => rr col j < (palette col).card, p, cm, fun j hj => ?_, fun i => ?_, ⟨⟨p1, by omega⟩, by linarith, by linarith⟩, fun j j1 j2 j3 => ?_, fun _ => .inr (.inr (.inl h3)), fun _ => .inl m1,
    fun _ j j1 j2 => ?_, fun _ => ?_⟩
  · obtain ⟨h, h'⟩ := Finset.mem_filter.1 hj
    exact ⟨(Finset.mem_insert.1 h).elim (fun h => by rw [h]; exact I.bd.al) fun h => I.pl j (Finset.mem_filter.1 h).1, h'⟩
  · have n1 : ∀ {i j : Fin n}, rr col i ≠ rr col j → i ≠ j := fun h h' => h (by rw [h'])
    have c4 : ({g₁, g₂, h₁, h₂} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using e3
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨n1 (by omega), n1 (by omega)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨g3, n1 (by omega), n1 (by omega)⟩
    obtain ⟨f, f1, f2⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := insert i (insert a L)) (t := {g₁, g₂, h₁, h₂})
      (lt_of_le_of_lt (Finset.card_insert_le _ _) (by omega))
    rw [Finset.mem_insert, not_or] at f2
    have : f ≠ l ∧ rr col f < (palette col).card := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at f1
      rcases f1 with rfl | rfl | rfl | rfl
      · exact ⟨g4, by omega⟩
      · exact ⟨g6, by omega⟩
      · exact ⟨e4, by omega⟩
      · exact ⟨e6, by omega⟩
    exact ⟨f, this.1, fun h => f2.2 (Finset.mem_filter.1 h).1, f2.1, this.2⟩
  · have h : ¬ j ∈ insert a L := fun h => j2 (Finset.mem_filter.2 ⟨h, j3⟩)
    rw [Finset.mem_insert, not_or] at h
    exact rest j j1 h.1 (low j j1 h.1 h.2)
  · have j3 : ((rr col j : ℕ) : ℝ) = (palette col).card := by exact_mod_cast j2
    linarith [I.fin_y hF j1, (fo j j1).1.1]
  · rcases I.ld with ⟨-, ⟨h, -⟩ | ⟨p, hp, t, t', t0, t1, t0', t1', b1, b2, -⟩ | ⟨-, -, h⟩⟩ | ⟨h, -⟩
    · exact absurd h0 h
    · exact .inl ⟨p, hp, t, t', t0, t1, t0', t1', b1, b2⟩
    · exact .inr (.inl ⟨d1, h.elim d2 fun h => h.trans d1⟩)
    · exact absurd ql h.1

end states

/-! ## Runs -/

section runs

open SevenOddHeld (event Going)
open SevenOddEnter (Soon NearRow near_of_close rests_of_units)
open SevenOddSink (SkAt no_end sk_of dear_seven two_of_three)
open SevenOddRank (fp_soon time)
open SevenOddSeveral (going_of)
open SevenOddEnter (Entry)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c v η V : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l a q : Fin w.1.n} {s T t : ℕ} {P : Finset (Fin w.1.n)}

/-- The state at time `t` is `Km`. -/
abbrev KmAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (V : ℝ) (a q : Fin w.1.n) (t : ℕ) : Prop :=
  Km w.1.col (plc r α c t) (tgt r α c t) e l V a q

/-- **One event** keeps `Sk` and `Km` until the final phase can begin. -/
theorem km_step (G : Going r α c v e l (fun j => j ≠ l) s T) (hη : η ≤ 681 / 10000) (D : SevenOddSink.FewPaid w.1.n (palette w.1.col).card e l η P) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3) (ht : s ≤ t)
    (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h) (I : SkAt r α c e l v η V a P q t) (K : KmAt r α c e l V a q t) (hF : ¬ Fin4 w.1.col (plc r α c t) l a V) :
    ∃ V' P' q', SkAt r α c e l v η V' a P' q' (t + 1) ∧ P ⊆ P' ∧ KmAt r α c e l V' a q' (t + 1) := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · unfold SkAt KmAt
    rw [h1] at C' ⊢
    exact ⟨V, P, q, I.move C C' h3, Finset.Subset.rfl, km_move I K C C' h3⟩
  unfold SkAt KmAt
  rw [h3]
  by_cases hi : i = l
  · subst hi; exact (km_lead I K C D h7 c3 hη hW h1 h4 hT).resolve_left hF
  · exact (km_foll I K C D h7 c3 hη hW hi h1 h4 hρ hT).resolve_left hF

/-- **From the states `Sk` and `Km`, seven robots, three colours, a leader of the last rank.** -/
theorem sk_mates_of (hno : ¬ Soon r α c (v * α) s T) (G : Going r α c v e l (fun j => j ≠ l) s T) (hη : η ≤ 681 / 10000)
    (D : SevenOddSink.FewPaid w.1.n (palette w.1.col).card e l η P) (H2 : InnPaid w.1.n (palette w.1.col).card e l η P) (h7 : w.1.n = 7)
    (c3 : (palette w.1.col).card = 3) (rl : rr w.1.col l = 3) (I : SkAt r α c e l v η V a P q s) (K : KmAt r α c e l V a q s)
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : False := by
  have hα := (G.stay s le_rfl).1
  obtain ⟨u, e1, e2⟩ := epochs_add _ hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have he0 := I.e0
  have he1 := I.e1
  have H : ∀ {t V P q}, s ≤ t → t ≤ T → SkAt r α c e l v η V a P q t → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h :=
    fun h1 h3 J => SevenOddSeveral.goes_of (G.fix h1) hα ⟨by linarith, by linarith⟩ hno h1 h3 J.bd
  by_cases hF : ∃ t, s ≤ t ∧ t ≤ u ∧ ∃ V P' q, SkAt r α c e l v η V a P' q t ∧ P ⊆ P' ∧ Fin4 w.1.col (plc r α c t) l a V
  swap
  · have G' : Going r α c v e l (fun j => j ≠ l) s u := ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, G.crew, fun t t1 t2 B => G.goes t t1 (by omega) B⟩
    exact no_end G' D I (fun h1 h3 J => H h1 (by omega) J) (fun {t V P q} h1 h3 hs J h => hF ⟨t, h1, h3, V, P, q, J, hs, h⟩) e1
  -- the first such time
  obtain ⟨t1, t2, V', P', q', J', hs', hFt⟩ := Nat.find_spec hF
  have hmin := fun {p : ℕ} (h : p < Nat.find hF) => Nat.find_min hF h
  generalize Nat.find hF = t at t1 t2 J' hFt hmin
  have km : ∀ p, s ≤ p → p ≤ t → ∃ V P' q, SkAt r α c e l v η V a P' q p ∧ P ⊆ P' ∧ KmAt r α c e l V a q p := fun p p1 => by
    induction p, p1 using Nat.le_induction with
    | base => exact fun _ => ⟨V, P, q, I, Finset.Subset.rfl, K⟩
    | succ p p1 ih =>
      intro p2
      obtain ⟨V₁, P₁, q₁, J₁, hs, K₁⟩ := ih (by omega)
      obtain ⟨V₂, P₂, q₂, J₂, hs₂, K₂⟩ := km_step G hη (D.mono hs) h7 c3 p1 (H p1 (by omega) J₁).2 J₁ K₁
        fun h => hmin (p := p) (by omega) ⟨p1, by omega, V₁, P₁, q₁, J₁, hs, h⟩
      exact ⟨V₂, P₂, q₂, J₂, hs.trans hs₂, K₂⟩
  obtain ⟨V₁, P₁, q₁, J, hs, K₁⟩ := km t t1 le_rfl
  obtain rfl := one_level J (D.mono hs) h7 J' (D.mono hs') hFt
  have C := G.fix t1
  have hv := J.lv
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have G' : Going r α c V₁ e l (fun j => j ≠ l) t T := by
    refine ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun p hp => G.stay p (by omega), C.hl, G.crew, fun p p1 p2 B => ?_⟩
    have hN : NearRow r α (v * α) p := near_of_close (c := c) hα fun i => by
      change |(plc r α c p i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c p i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
      by_cases hi : i = l
      · rw [hi]
        exact ⟨abs_le.2 ⟨by linarith [B.xl.1], by linarith [B.xl.2]⟩, abs_le.2 ⟨by linarith [B.yl.1], by linarith [B.yl.2]⟩⟩
      · obtain ⟨b1, b2, b3⟩ := B.fo i hi
        exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    exact ⟨fun h => hno ⟨p, by omega, p2, .inr (rests_of_units (c := c) G.odd hα h), hN⟩,
      fun h => hno ⟨p, by omega, p2, .inl (.inr (.inl (B.settled (G.fix (by omega)) h))), hN⟩⟩
  obtain ⟨B, p, hB⟩ := km_fp J K₁ C c3 rl (H2.mono hs) hFt
  obtain ⟨p', p1, p2, h⟩ := fp_soon (q := l) (g₁ := l) (g₂ := l) G' ⟨hv.2, by linarith⟩ (.inl hB) (epochs_earlier t2 e2)
  exact hno ⟨p', by omega, p2, h⟩

/-- The same for `η = 3/50`, where nothing is asked of the paid followers. -/
theorem sk_mates (hno : ¬ Soon r α c (v * α) s T) (G : Going r α c v e l (fun j => j ≠ l) s T) (D : Dear w.1.n (palette w.1.col).card e l (3 / 50) 4) (h7 : w.1.n = 7)
    (c3 : (palette w.1.col).card = 3) (rl : rr w.1.col l = 3) (I : SkAt r α c e l v (3 / 50) V a P q s) (K : KmAt r α c e l V a q s)
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : False :=
  sk_mates_of hno G (by norm_num) (D.few _) (inn_seven (G.fix le_rfl) h7 c3 _) h7 c3 rl I K hE

/-- **`Km` at the start**, at the level `v`. -/
theorem km_of (C : Fix w.1.col (plc r α c s) (tgt r α c s) e l) (c3 : (palette w.1.col).card = 3) (I : SkAt r α c e l v (3 / 50) v a P q s) (hSr : Srv w.1.col (plc r α c s) l v)
    (hyl : (tgt r α c s l).2 = (plc r α c s l).2)
    (hot : ∀ j, j ≠ l → j ≠ a → v - 3 / 50 ≤ (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) v j ∨
      (plc r α c s l = signalFor w.1.col (plc r α c s) 0 v j ∧ rowOf w.1.col v j ≤ (tgt r α c s j).2)) : KmAt r α c e l v a q s := by
  obtain ⟨g, hg, ⟨t, t0, t1, ht⟩, -, -⟩ := hSr
  have up : ∀ j, j ≠ l → j ≠ a → v - rr w.1.col j - 1 / 2 ≤ (tgt r α c s j).2 := fun j j1 j2 => by
    have := rr_one w.1.col j
    rcases hot j j1 j2 with h | ⟨h1, h⟩ | ⟨-, h⟩
    · linarith
    · rw [h1, h, row_eq]
    · rw [row_eq] at h; exact h
  refine ⟨fun h0 => ?_, fun h0 _ => hi_ray C hg t0 t1 ht h0, fun hq => ?_, fun j j1 j2 _ => ⟨fun _ => up j j1 j2, fun h => ?_⟩⟩
  · have c4 := (C.facts (p := signalFor w.1.col (plc r α c s) 0 v g) (Ξ := v) hg (rk_pos (mem_palette w.1.col g)) (rk_le _ _) rfl).2.2.2.1
    have e1 : (plc r α c s l).1 = t * (signalFor w.1.col (plc r α c s) 0 v g).1 := by rw [ht]; unfold onWay; simp only; ring
    rw [h0] at e1
    have : (plc r α c s l).2 = v := by rw [ht, (mul_eq_zero.1 e1.symm).resolve_right c4, onWay_zero]
    exact ⟨this, fun _ => hyl.trans this⟩
  · rcases I.ld with ⟨h, -⟩ | ⟨⟨-, hqa⟩, k, S, k1, k2, hS, hR, -⟩
    · exact absurd h hq
    obtain ⟨-, a1, a2, -⟩ := stays C hq hg k1 k2 (rk_pos (mem_palette w.1.col g)) (rk_le _ _) hS hR t0 t1 ht
    have hk : k = rr w.1.col q := by rw [← a2, a1]
    exact ⟨k, S, ⟨k1, k2.trans c3.le⟩, hS, hR, by rw [hk]; exact up q hq hqa, fun _ => hk.le⟩
  · have := up j j1 j2
    rw [h] at this; push_cast at this; linarith

/-- **Seven robots, three colours, a leader of the last rank, one far old target**, with **no hypothesis on the colours**.  The places and targets are as in `SevenOddSink.sunk_seven`: the leader is at a
place of a service under `v`, it rests or goes outwards at its height; the target of `a` is more than `3/50` below its right row, and every other follower has its target at most `3/50` below `v`, or
rests on its right row, or is being served.  Then within `time 7 (δ / α)` epochs the start is over or all robots rest, near the level. -/
theorem sunk_seven_mates (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (k3 : 3 ≤ (palette w.1.col).card) (hL : rr w.1.col l = (palette w.1.col).card)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hyl : (tgt r α c s l).2 = (plc r α c s l).2 ∧ 0 ≤ (plc r α c s l).1 * (tgt r α c s l).1 ∧ |(plc r α c s l).1| ≤ |(tgt r α c s l).1|)
    (hal : a ≠ l) (hx : (plc r α c s a).2 ≤ rowOf w.1.col v a) (hya : (tgt r α c s a).2 < rowOf w.1.col v a - 3 / 50)
    (hlo : ∀ j, j ≠ l → row v (palette w.1.col).card ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2)
    (hot : ∀ j, j ≠ l → j ≠ a → v - 3 / 50 ≤ (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) v j ∨
      (plc r α c s l = signalFor w.1.col (plc r α c s) 0 v j ∧ rowOf w.1.col v j ≤ (tgt r α c s j).2))
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : Soon r α c (v * α) s T := by
  have c3 : (palette w.1.col).card = 3 := by have := two_colours_le w; omega
  by_contra hno
  obtain ⟨e, G⟩ := going_of hδ hr (by rw [h7]; decide) (by omega) (two_of_three k3) hFr hl hno
  have C := G.fix le_rfl
  obtain ⟨q, I⟩ := sk_of C (by norm_num) (by norm_num) hSr hyl hal hx hya hlo hot
  exact sk_mates hno G (dear_seven h7 c3 C) h7 c3 (hL.trans c3) I (km_of C c3 I hSr hyl.1 hot) hE

/-- **Seven robots, three colours, every leader, one far old target**: `sunk_seven` and `sunk_seven_mates` together, with no hypothesis on the colours. -/
theorem sunk_seven_all (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (k3 : 3 ≤ (palette w.1.col).card)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hyl : (tgt r α c s l).2 = (plc r α c s l).2 ∧ 0 ≤ (plc r α c s l).1 * (tgt r α c s l).1 ∧ |(plc r α c s l).1| ≤ |(tgt r α c s l).1|)
    (hal : a ≠ l) (hx : (plc r α c s a).2 ≤ rowOf w.1.col v a) (hya : (tgt r α c s a).2 < rowOf w.1.col v a - 3 / 50)
    (hlo : ∀ j, j ≠ l → row v (palette w.1.col).card ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2)
    (hot : ∀ j, j ≠ l → j ≠ a → v - 3 / 50 ≤ (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) v j ∨
      (plc r α c s l = signalFor w.1.col (plc r α c s) 0 v j ∧ rowOf w.1.col v j ≤ (tgt r α c s j).2))
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : Soon r α c (v * α) s T := by
  by_cases hL : rr w.1.col l < (palette w.1.col).card
  · refine SevenOddSink.sunk_seven hδ hr h7 k3 hL hFr hl hSr hyl hal hx hya hlo hot (epochs_fewer hE ?_)
    unfold SevenOddSink.time time SevenOddRank.top
    have : 4 ≤ SevenOddShort.cap (δ / α) := by unfold SevenOddShort.cap; omega
    rw [h7]; omega
  · exact sunk_seven_mates hδ hr h7 k3 (le_antisymm (rk_le _ _) (not_lt.1 hL)) hFr hl hSr hyl hal hx hya hlo hot hE

/-- **Which hypotheses hold after an `Entry`** (item 4, part): the frame and the leader, at every later time `s`.  So only the places and targets at the time `s` are left as hypotheses: the place of a
service, the one far target, and the targets of all others at most `3/50` below the level. -/
theorem after_entry {s₀ : ℕ} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (k3 : 3 ≤ (palette w.1.col).card)
    (hEn : Entry r α c s₀) (hl : Leads (plc r α c s₀) 0 l) (hs : s₀ ≤ s) (hSr : Srv w.1.col (plc r α c s) l v)
    (hyl : (tgt r α c s l).2 = (plc r α c s l).2 ∧ 0 ≤ (plc r α c s l).1 * (tgt r α c s l).1 ∧ |(plc r α c s l).1| ≤ |(tgt r α c s l).1|)
    (hal : a ≠ l) (hx : (plc r α c s a).2 ≤ rowOf w.1.col v a) (hya : (tgt r α c s a).2 < rowOf w.1.col v a - 3 / 50)
    (hlo : ∀ j, j ≠ l → row v (palette w.1.col).card ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2)
    (hot : ∀ j, j ≠ l → j ≠ a → v - 3 / 50 ≤ (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) v j ∨
      (plc r α c s l = signalFor w.1.col (plc r α c s) 0 v j ∧ rowOf w.1.col v j ≤ (tgt r α c s j).2))
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : Soon r α c (v * α) s T := by
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, hce⟩ := SevenRowRest.cells_run hδ hr hn (two_of_three k3) hEn.framed
  exact sunk_seven_all hδ hr h7 k3 (p2_frame δ hδ w r hr hn (two_of_three k3) α c s₀ hEn.framed s hs) (Settle.same_lead hn (hce s₀ le_rfl) (hce s hs) hl) hSr hyl hal hx hya hlo hot hE

end runs

end SevenOddMates
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
