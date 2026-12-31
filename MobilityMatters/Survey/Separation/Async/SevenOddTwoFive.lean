module

public import MobilityMatters.Survey.Separation.Async.SevenOddTwoNine

/-!
# Seventh revision, five robots, two colours: every run after an `Entry` ends in time

Hub task 7607, after task 7604 (`SevenOddTwoNine.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last signals p. 188).
**The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  The states and the numbers are ours.  No survey row is booked.

**Results.**  Two colours, a leader `l` of any rank, every team, every admitted run.  "The run ends" means `SevenOddEnter.Soon`: at some moment the start is over (`Over`) or all robots rest, near some height.

* `five_two`: **the statement of `SevenOddLeft.LooseTwo` for `n = 5`**, with the constant `2412` and without its last four hypotheses.
* `five_seven_nine`: **the same with one constant for `n = 5`, `7` and `9`** (`3924`, the maximum of the constants of `five_two` and `SevenOddTwoNine.two_nine_seven`).

So the first `LastPhase` is not the end of what is known for `n = 5`: the row "OPEN" for `n = 5` in the docstring of `SevenOddTwoNine.lean` is settled here.

**What this does not say.**  `LooseTwo` is **not proved**: it asks for one constant for all odd `n ≥ 5`, and odd `n ≥ 11` is open.  Nothing is said here about more than two colours.  A run that ends has come to `Over` or to rest once; what follows is not said here.  The constants are not sharp.

## The argument

`SevenOddStopped.stopped_last` and `stopped_account` hold for `n = 5`.  At the first `LastPhase` the leader is on the middle column, and at most one follower `c` is paid; it is next to the middle column.  There is a level `V` in `[ρ - 1/10, ρ]`, `ρ` the row.  A target at `ρ - 1/10` or higher is *old*.

1. *Not `StopTwo`.*  The state is `StopLevel`, and `SevenOddLevel.level_from` leads to a state `LevEnd`, or the run ends before.
2. *`StopTwo`* or `LevEnd`: the pattern followers that are not paid rest on their rows for `V` (`stopped_low`).  With seven robots there are three of them, and they fix the level of the pattern, so `c` is not above its row.  With five there can be two.  But then:
   * if **all followers but one rest on their rows**, the states of `SevenOddStopped` apply to that one, which can be `c` (`stopped_state`, `StopLow`, `StopUp`, `SevenOddHeld.In`);
   * else the follower `i` that is missing in the pattern has an old target and `c` is below `V - 5/4`.  This is `FiveHigh`.  **It is a `LastPhase` in which nobody can read a pattern**: with an old follower the level of a pattern is at least `V + 9/10`, with a follower on its row for `V` at most `V - 1/4`.
3. *After `FiveHigh`.*  `a` and `b` are the followers that rest on their rows.  Only a call by a leader off the middle column gives a new target.  It is a call at `V`, since `a` or `b` shows the level.
   * A wrong call of `i` or `c`, or a call of `i` from a point that the leader is leaving: the leader never comes back (`StopGone`).
   * The right call of `c`: `FiveHigh` again.  The right call of `i` by a leader at rest: `FiveCalled`, until `i` reaches its row; then nobody is above its row (`StopLow`).
   * The call of `a` or `b` for the last rank, if it has the first: `FiveWrong`.  Here only one follower still rests on its row.  The leader stays on the signal point or goes outwards, at the same height as long as it is near.  A signal point of the other one at this height
     would belong to a level above `V` or more than `1/10` below it (`five_apart`), and `i` is on neither.  So only the same call can come again, and no good view.
4. *The count.*  Each new target of a follower in these states is lower, by the least step `d` or down to a row of `V` (`FiveDrop`).  So there are at most `⌊11 / d⌋ + 8` of them (`fiveSum`).  In two epochs without one, first the followers stop, then the leader looks, and all rest.

## Status

`Fix`: as in `SevenOddHeld`.  `Quiet`: no complete break (`WaitAt`) in the places.  `Look g`: robot `g` rests, looks and gets the target `y' g`, the other targets stay.  `Event`: one move or one *Look* (`Ev`).  `Call`: `FiveCall`, with the level `V`.
`Run`: `0 < δ`, an admitted run, `n = 5`, two different colours, `palette` of size `2`, an `Entry` at `s`.  `Going`: `SevenOddHeld.Going` from `s` to `T`, and not `Soon` in this time; it only negates the conclusion of `five_fin`, where it is proved.

| statement | status | hypotheses |
|---|---|---|
| `five_dist` | PROVED | `Fix`, `n = 5`, a follower |
| `five_apart` | PROVED | `n = 5`, the two columns named (one and two from the middle), a rank `1` or `2`, equal heights |
| `five_call` | PROVED | `Fix`, two colours, `0 < d`, the leader off the middle column, `Quiet`, a new target of a follower by a *Look* |
| `FiveCall.drop`, `five_same` | PROVED | `Call`, `Look`; for `five_same` the target of the look is the place |
| `five_gone` | PROVED | `Fix`, two colours, `Ldr`, `StopBnd`, `Call` of `g`, two others on their rows, the call wrong or the leader not at rest and `g` above its row |
| `FiveBase.swap`, `.move`, `.lead`, `.put` | PROVED | `FiveBase`; for `.swap` `a` rests on its row; for `.move` `Fix` before and after, a move; for `.lead` `StopBnd` for the new target; for `.put` a `Call` of another one than `b` |
| `FiveHigh.swap`, `.move`, `.level`, `.no_pat`, `.mid`, `.wrong`, `.foll`, `.lead` | PROVED | `FiveHigh`; `Fix`, two colours, `Quiet`, `Look`, `n = 5`, `0 < d` where they are named; `.mid`: the leader on the middle column; **alternative** for `.foll`: `StopExit` |
| `five_called_move` | PROVED | `StopCalled`, `Fix` before and after, a move, the leader not above `V` |
| `FiveCalled.move`, `.foll`, `.lead` | PROVED | `FiveCalled`, `Fix`, two colours; a move, or `Quiet` and `Look` (`0 < d` for `.foll`); **alternative** for `.move`: `StopLow` |
| `FiveWrong.point`, `.deep`, `.not_b`, `.move`, `.foll`, `.lead` | PROVED | `FiveWrong`, `Fix`, two colours; `n = 5`, `0 < d`, `Quiet`, `Look` where they are named; for `.not_b` `i` good for the level of the signal |
| `FiveSt.step` | PROVED | `FiveSt`, `Fix` before and after, two colours, `n = 5`, `0 < d`, `Quiet`, an `Event`; **alternative**: `StopExit` |
| `FiveSt.pin` | PROVED | `FiveSt` |
| `five_left_*`, `five_sum_*`, `FiveDrop.sum` | PROVED | `0 < d`; the heights, `StopBnd` or `FiveDrop` as named; `n = 5` for `five_sum_lt` |
| `five_state_end` | PROVED | `Going`, `n = 5`, two colours, `FiveSt`, `fiveSum` below `N`, `2 * N + (2 + time)` epochs |
| `five_fin` | PROVED | `Run`, `Fix`, `LevEnd` at `t ≥ s`, `fiveTail` epochs |
| `five_dropped` | PROVED | `Run`, `l` leads at `s`, `t₀ ≥ s` with `Dropped`, since `t₀` and before `t` not over and not in the final phase, `fiveTime` epochs |
| `five_held` | PROVED | `Run`, `Held` at `t₁`, `fiveTime` epochs |
| `five_time_le` | PROVED | `0 < δ`, `0 < α`, `n = 5`, the size of the start |
| `five_two` | PROVED | `Run`, `Held` at `t₁`, `2412 * epochs` epochs |
| `five_seven_nine` | PROVED | as `five_two` with `5 ≤ n ≤ 9` odd, and the constant of the statement |
| `SevenOddLeft.LooseTwo` for odd `n ≥ 11` | OPEN | |

**A search came first**; no theorem uses it.  States of the kinds 1 and 2 were planted for `n = 5` with all colourings 2 + 3 and run by the literal rules with random asynchronous events: about 3 million runs against an adversary that delays the end, at most 4 epochs, and about 16 million without it, at most 2.
All of them ended.  The search was random, not exhaustive.  The code is `ownscratch/lane7/t7607/fair.cpp` and `five.cpp`.

**Adapted, not reused.**  `FiveHigh.lead` follows `SevenOddStopped.StopUp.lead`, `five_called_move` the proof for `StopCalled` in `StopUp.move`, and `five_dropped` the proof of `stopped_last_ends`; those are stated for other states.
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

namespace SevenOddTwoFive

open SevenSpan (plc tgt)
open SevenSpanOdd (Out)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd)
open SevenMixed (Turn)
open SevenOddHeld (Fix Brk Dn rad lead_see rad_ge rad_eq out_step lev gd_two)
open SevenOddAfterLast (ray_keeps)
open SevenOddEnter (Entry Soon Held)
open SevenRowRest (Dropped)
open SevenOddReach (call_of sig_level)
open SevenOddLeftLast (Ev look_of persist Ldr dn_move brk_flat ev_at idle_at rest_all later not_soon)
open SevenOddWrongCalls (LastPhase nearer)
open SevenQuiet (looks_in)
open SevenOddStopped
open SevenOddLevel (LevCore LevEnd level_from level_held)

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a b c g p q : Fin n} {z : ℝ × ℝ} {V Ξ d : ℝ} {k : ℕ}

/-! ## Five robots: the columns and the signals -/

/-- A follower of five robots is one or two columns from the middle. -/
theorem five_dist (C : Fix col x y e l) (h5 : n = 5) (hj : j ≠ l) : |(x j).1| = 1 ∨ |(x j).1| = 2 := by
  obtain ⟨u, u1, u2, -, u4⟩ := SevenOddFinal.dist C hj
  rw [u4]
  have : u = 1 ∨ u = 2 := by omega
  rcases this with rfl | rfl
  · left; norm_num
  · right; norm_num

/-- **The signal of `a` for the last rank and the signals of `b`**, for five robots, if one of them is next to the middle column and the other is not: from the same height they are seen under levels that differ by more than `1/10`, or the one of `b` is higher. -/
theorem five_apart (h5 : n = 5) {u v : ℝ} (h : (|u| = 1 ∧ |v| = 2) ∨ (|u| = 2 ∧ |v| = 1)) (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : (sig n 2 0 V u 2).2 = (sig n 2 0 Ξ v k).2) : V < Ξ ∨ Ξ < V - 1 / 10 := by
  have hs : V - Real.sin (ang n 2 0 u 2) / 3 = Ξ - Real.sin (ang n 2 0 v k) / 3 := hs
  obtain ⟨t1, t2⟩ := stop_tau (n := n) (by omega) (by omega)
  have p1 := Real.pi_gt_d4
  have t3 : (0.3141 : ℝ) ≤ Real.pi / ((n : ℝ) * (2 : ℕ)) := by
    rw [h5, le_div_iff₀ (by norm_num)]; push_cast; linarith
  unfold ang at hs
  rw [sub_zero, sub_zero] at hs
  generalize Real.pi / ((n : ℝ) * (2 : ℕ)) = t at *
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast k2
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hs
  · left
    rw [show ((1 : ℝ) - 1) * ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) = 2 by push_cast; ring, show ((2 : ℝ) - 1) * ((2 : ℕ) : ℝ) + (k : ℝ) = 2 + k by push_cast; ring] at hs
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := 2 * t) (y := (2 + (k : ℝ)) * t) (by nlinarith) (by nlinarith) (by nlinarith)
    linarith
  · right
    rw [show ((2 : ℝ) - 1) * ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) = 4 by push_cast; ring, show ((1 : ℝ) - 1) * ((2 : ℕ) : ℝ) + (k : ℝ) = k by push_cast; ring] at hs
    have s1 : Real.sin ((k : ℝ) * t) ≤ Real.sin (2 * t) := Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by linarith) (by nlinarith)
    have s2 : Real.sin (4 * t) - Real.sin (2 * t) = 2 * Real.sin t * Real.cos (3 * t) := by
      rw [Real.sin_sub_sin]; congr 2 <;> ring_nf
    have s3 := Real.sin_gt_sub_cube (x := t) (by linarith)
    have s4 := Real.one_sub_sq_div_two_le_cos (x := 3 * t)
    have s5 : 0.305 ≤ Real.sin t := by
      have : t ^ 3 ≤ 0.0311 := by
        calc t ^ 3 ≤ 0.3142 ^ 3 := pow_le_pow_left₀ (by linarith) t2 3
          _ ≤ 0.0311 := by norm_num
      linarith
    have s6 : 0.555 ≤ Real.cos (3 * t) := by nlinarith
    have := mul_le_mul s5 s6 (by norm_num) (by linarith)
    linarith

/-- **One call**, with everything that is known of it: the signal point of `g` for the rank `k` under `Ξ`; the others are on `Ξ` or on their rows, those nearer to the middle on their rows; the target of `g` falls to the row of the call, or by `d` or more. -/
structure FiveCall (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l g : Fin n) (d : ℝ) (z : ℝ × ℝ) (Ξ : ℝ) (k : ℕ) : Prop where
  k1 : 1 ≤ k
  k2 : k ≤ 2
  at_ : x l = sig n (palette col).card 0 Ξ (x g).1 k
  good : ∀ j, j ≠ l → j ≠ g → Gd col x Ξ j
  near : ∀ j, j ≠ l → |(x j).1| < |(x g).1| → (x j).2 = rowOf col Ξ j
  top : (x g).2 ≤ Ξ
  low : row Ξ k ≤ z.2
  lt : z.2 < (x g).2
  how : z.2 = row Ξ k ∨ z.2 ≤ (x g).2 - d

theorem five_call (C : Fix col x y e l) (c2 : (palette col).card = 2) (hd : 0 < d) (h0 : (x l).1 ≠ 0) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hg : g ≠ l) (hT : Turn col x g d (y' g)) (hz : y' g ≠ x g) :
    ∃ Ξ k, FiveCall col x l g d (y' g) Ξ k := by
  obtain ⟨Ξ, k, K⟩ := call_of C hd (fun h => h0 h.1) hW hg hT hz
  obtain ⟨Ξ', k', k1, k2, hs, hG, hN, -, r2, -, r4, -⟩ := nearer C hW h0 hg (look_of hT) hz
  obtain ⟨-, rfl⟩ := C.dec hg hg K.k1 K.k2 k1 k2 K.at_ hs
  obtain rfl : Ξ = Ξ' := sig_level (K.at_.symm.trans hs)
  exact ⟨Ξ, k, k1, k2.trans c2.le, hs, hG, hN, r2, r4, K.lt, K.how⟩

/-! ## The states with a paid follower and an old target -/

/-- **What the three states below have in common**, five robots: the followers are `i`, `c`, `a` and `b`; `i` is not above the level `V`, `c` is low and next to the middle column, and `b` rests on its row. -/
structure FiveBase (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) (i c a b : Fin n) : Prop where
  bd : StopBnd x y l V
  il : i ≠ l
  cl : c ≠ l
  al : a ≠ l
  bl : b ≠ l
  ic : i ≠ c
  ia : i ≠ a
  ib : i ≠ b
  ca : c ≠ a
  cb : c ≠ b
  ab : a ≠ b
  all : ∀ j, j ≠ l → j = i ∨ j = c ∨ j = a ∨ j = b
  dc : |(x c).1| = 1
  hb : Dn col x y V b
  yc : V - 5 / 2 ≤ (y c).2 ∧ (y c).2 ≤ (x c).2 ∧ (x c).2 ≤ V - 5 / 4
  yi : (y i).2 ≤ (x i).2 ∧ (x i).2 ≤ V

/-- **`i` has an old target** and has not been called; `a` and `b` rest on their rows.  This is a `LastPhase` in which nobody can read a pattern. -/
structure FiveHigh (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) (i c a b : Fin n) : Prop extends FiveBase col x y l V i c a b where
  ld : Ldr col x y l V
  ha : Dn col x y V a
  hi : V - 1 / 10 ≤ (y i).2

/-- **`i` has been called for its right rank** and is still above its row; the leader has not come home since. -/
structure FiveCalled (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) (i c a b : Fin n) : Prop extends FiveBase col x y l V i c a b where
  ld : Ldr col x y l V
  ha : Dn col x y V a
  hx : rowOf col V i < (x i).2
  ri : rowOf col V i ≤ (y i).2
  rc : (x c).2 ≤ rowOf col V c
  ca' : StopCalled col x y l V i

/-- **`a` of the first rank has been called for the last rank** while `i` has an old target.  The leader is still on this signal point or goes outwards; next to the middle it keeps the height of this point. -/
structure FiveWrong (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) (i c a b : Fin n) : Prop extends FiveBase col x y l V i c a b where
  hi : V - 1 / 10 ≤ (y i).2
  ra : rr col a = 1
  ya : V - 5 / 2 ≤ (y a).2 ∧ (y a).2 ≤ (x a).2 ∧ (x a).2 ≤ V - 3 / 2
  db : (|(x a).1| = 1 ∧ |(x b).1| = 2) ∨ (|(x a).1| = 2 ∧ |(x b).1| = 1)
  o0 : (x l).1 ≠ 0
  ou : Out (x l) (y l) (fun _ : Fin n => False) x
  dx : 1 / 9 ≤ rad V (x l)
  ca' : rad V (x l) = 1 / 9 → x l = sig n (palette col).card 0 V (x a).1 2
  fl : |(x l).1| < 2 / 5 → (x l).2 = (sig n (palette col).card 0 V (x a).1 2).2 ∧ (y l).2 = (sig n (palette col).card 0 V (x a).1 2).2

/-- **One of the three states.** -/
def FiveSt (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) : Prop :=
  ∃ i c a b, FiveHigh col x y l V i c a b ∨ FiveCalled col x y l V i c a b ∨ FiveWrong col x y l V i c a b

/-- **A follower got a new target by a call under `V`**: it falls to the row of a rank, or by `d` or more. -/
def FiveDrop (y y' : Fin n → ℝ × ℝ) (l : Fin n) (V d : ℝ) : Prop :=
  ∃ g, g ≠ l ∧ (∀ j, j ≠ g → y' j = y j) ∧ (y' g).2 < (y g).2 ∧ ((∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ (y' g).2 = row V k) ∨ (y' g).2 ≤ (y g).2 - d)

theorem FiveCall.drop (K : FiveCall col x l g d (y' g) V k) (hg : g ≠ l) (hyg : y g = x g) (hy : ∀ j, j ≠ g → y' j = y j) : FiveDrop y y' l V d :=
  ⟨g, hg, hy, by rw [hyg]; exact K.lt, by rw [hyg]; exact K.how.imp_left fun h => ⟨k, K.k1, K.k2, h⟩⟩

theorem five_same (hyg : y g = x g) (hy : ∀ j, j ≠ g → y' j = y j) (hz : y' g = x g) : y' = y := funext fun j => by
  by_cases hj : j = g
  · rw [hj, hz, hyg]
  · exact hy j hj

/-- The leader has left for ever with the call of `g`: a wrong one, or one from a point that it was leaving. -/
theorem five_gone (C : Fix col x y e l) (c2 : (palette col).card = 2) (L : Ldr col x y l V) (B : StopBnd x y l V) (K : FiveCall col x l g d (y' g) V k) (hg : g ≠ l) (hy : ∀ j, j ≠ g → y' j = y j)
    (hp : p ≠ l) (hq : q ≠ l) (pg : p ≠ g) (qg : q ≠ g) (pq : p ≠ q) (dp : Dn col x y V p) (dq : Dn col x y V q) (hr : k ≠ rr col g ∨ (y l ≠ x l ∧ rowOf col V g < (y g).2)) : StopGone col x y' l V g p q := by
  have k2 : k ≤ (palette col).card := K.k2.trans c2.ge
  obtain ⟨f1, -, -, f4, -⟩ := C.facts hg K.k1 k2 K.at_
  have hyl := hy l hg.symm
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast K.k2
  have h1 := K.low
  unfold row at h1
  exact ⟨B.put hg hy ⟨by linarith, K.lt.le.trans K.top⟩, hg, hp, hq, pg, qg, pq, ⟨by rw [hy p pg]; exact dp.1, dp.2⟩, ⟨by rw [hy q qg]; exact dq.1, dq.2⟩, by rw [hyl]; exact L.dp, f4, by rw [hyl]; exact L.ring C hg K.k1 k2 K.at_ hr, f1.ge,
    fun _ => ⟨k, K.k1, k2, K.at_, fun h => hr.resolve_right fun h' => h'.1 (hyl.symm.trans h)⟩⟩

namespace FiveBase

variable (F : FiveBase col x y l V i c a b)
include F

theorem swap (ha : Dn col x y V a) : FiveBase col x y l V i c b a :=
  ⟨F.bd, F.il, F.cl, F.bl, F.al, F.ic, F.ib, F.ia, F.cb, F.ca, F.ab.symm, fun j hj => by have := F.all j hj; tauto, F.dc, ha, F.yc, F.yi⟩

/-- A move keeps it. -/
theorem move (C : Fix col x y e l) (C' : Fix col x' y e l) (H : Mv x y x') : FiveBase col x' y l V i c a b :=
  ⟨F.bd.move H, F.il, F.cl, F.al, F.bl, F.ic, F.ia, F.ib, F.ca, F.cb, F.ab, F.all, by rw [C.same C' F.cl]; exact F.dc, dn_move F.hb H,
    ⟨F.yc.1, H.ge F.yc.2.1 le_rfl, H.le F.yc.2.2 (F.yc.2.1.trans F.yc.2.2)⟩, H.ge F.yi.1 le_rfl, H.le F.yi.2 (F.yi.1.trans F.yi.2)⟩

/-- A new target of the leader keeps it, if it is within the bounds. -/
theorem lead (B : StopBnd x y' l V) (hy : ∀ j, j ≠ l → y' j = y j) : FiveBase col x y' l V i c a b :=
  ⟨B, F.il, F.cl, F.al, F.bl, F.ic, F.ia, F.ib, F.ca, F.cb, F.ab, F.all, F.dc, by unfold Dn; rw [hy b F.bl]; exact F.hb, by rw [hy c F.cl]; exact F.yc, by rw [hy i F.il]; exact F.yi⟩

/-- A call of another follower than `b` keeps it. -/
theorem put (K : FiveCall col x l g d (y' g) V k) (hg : g ≠ l) (hgb : g ≠ b) (hy : ∀ j, j ≠ g → y' j = y j) : FiveBase col x y' l V i c a b := by
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast K.k2
  have h1 := K.low
  unfold row at h1
  refine ⟨F.bd.put hg hy ⟨by linarith, K.lt.le.trans K.top⟩, F.il, F.cl, F.al, F.bl, F.ic, F.ia, F.ib, F.ca, F.cb, F.ab, F.all, F.dc, by unfold Dn; rw [hy b hgb.symm]; exact F.hb, ?_, ?_⟩
  · by_cases h : c = g
    · rw [h]; exact ⟨by linarith, K.lt.le, by rw [← h]; exact F.yc.2.2⟩
    · rw [hy c h]; exact F.yc
  · by_cases h : i = g
    · rw [h]; exact ⟨K.lt.le, K.top⟩
    · rw [hy i h]; exact F.yi

end FiveBase

/-! ## `i` has an old target -/

namespace FiveHigh

variable (F : FiveHigh col x y l V i c a b) (C : Fix col x y e l) (c2 : (palette col).card = 2)
include F

theorem swap : FiveHigh col x y l V i c b a := ⟨F.toFiveBase.swap F.ha, F.ld, F.hb, F.hi⟩

theorem move (C' : Fix col x' y e l) (C : Fix col x y e l) (H : Mv x y x') : FiveHigh col x' y l V i c a b :=
  ⟨F.toFiveBase.move C C' H, F.ld.move C C' H, dn_move F.ha H, F.hi⟩

/-- The level of a call or of a good view. -/
theorem level (hG : ∀ j, j ≠ l → j ≠ g → Gd col x Ξ j) (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 ≤ Ξ) (h3 : |(x l).1| < 2 / 5) : Ξ = V := by
  by_cases h : a = g
  · exact lev (.inr F.hb.2) (hG b F.bl fun h' => F.ab (h.trans h'.symm)) h1 h2 F.bd.xl.2 fun _ => (F.ld.dp h3).1
  · exact lev (.inr F.ha.2) (hG a F.al h) h1 h2 F.bd.xl.2 fun _ => (F.ld.dp h3).1

/-- **No pattern has `i` and a follower on its row.** -/
theorem no_pat {M : ℝ} {A : Fin n → Prop} (hP : Pat col x A M) (h1 : A i) (h2 : A a ∨ A b) : False := by
  have a1 := (hP.1 i h1).2
  have r1 := rr_one col i
  have h3 := F.hi
  have h4 := F.yi.1
  rcases h2 with h2 | h2
  · have a2 := (hP.1 a h2).1
    have h5 := F.ha.2
    rw [row_eq] at h5; linarith
  · have a2 := (hP.1 b h2).1
    have h5 := F.hb.2
    rw [row_eq] at h5; linarith

include C

/-- **While the leader is on the middle column no follower gets a new target.** -/
theorem mid (h0 : (x l).1 = 0) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hg : g ≠ l) (hT : Turn col x g d z) : z = x g := by
  rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hg hW (look_of hT) with h | ⟨M, k, L⟩
  · exact h
  exfalso
  by_cases hgi : g = i
  · subst hgi
    have a1 := (L.pat.1 a ⟨F.al, F.ia.symm⟩).1
    have a2 := F.ha.2
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast L.k1
    rw [row_eq] at a2
    linarith [L.own.2, F.hi, F.yi.1]
  · refine F.no_pat L.pat ⟨F.il, Ne.symm hgi⟩ ?_
    by_cases h : a = g
    · exact .inr ⟨F.bl, fun h' => F.ab (h.trans h'.symm)⟩
    · exact .inl ⟨F.al, h⟩

include c2

/-- **`a` is called**: for the last rank, and it has the first. -/
theorem wrong (K : FiveCall col x l a d (y' a) V k) (h5 : n = 5) (hy : ∀ j, j ≠ a → y' j = y j) : FiveWrong col x y' l V i c a b := by
  have k2 : k ≤ (palette col).card := K.k2.trans c2.ge
  have h1 := K.low
  have h2 := K.lt
  have ra := rr_one col a
  have da := F.ha.2
  rw [row_eq] at da
  unfold row at h1
  have hlt : ((rr col a : ℕ) : ℝ) < k := by linarith
  have hlt : rr col a < k := by exact_mod_cast hlt
  have r1 : 1 ≤ rr col a := rk_pos (mem_palette col a)
  have hk := K.k2
  obtain rfl : k = 2 := by omega
  have ra' : rr col a = 1 := by omega
  rw [ra'] at da
  push_cast at da h1
  have hyl := hy l F.al.symm
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts F.al K.k1 k2 K.at_
  -- `i` is on the level, so it is not nearer to the middle than `a`
  have hin : |(x a).1| ≤ |(x i).1| := by
    by_contra h
    have := K.near i F.il (not_le.1 h)
    rw [row_eq] at this
    linarith [F.hi, F.yi.1, rr_one col i]
  have db : (|(x a).1| = 1 ∧ |(x b).1| = 2) ∨ (|(x a).1| = 2 ∧ |(x b).1| = 1) := by
    have hc := F.dc
    rcases five_dist C h5 F.al with h | h <;> rcases five_dist C h5 F.bl with h' | h'
    · exact (SevenOddSink.three_far C F.cl F.al F.bl F.ca F.cb F.ab (hc.trans h.symm) (hc.trans h'.symm)).elim
    · exact .inl ⟨h, h'⟩
    · exact .inr ⟨h, h'⟩
    · have : |(x i).1| = 2 := (five_dist C h5 F.il).resolve_left fun h'' => by rw [h, h''] at hin; norm_num at hin
      exact (SevenOddSink.three_far C F.al F.bl F.il F.ab F.ia.symm F.ib.symm (h.trans h'.symm) (h.trans this.symm)).elim
  have out : Out (x l) (y l) (fun _ : Fin n => False) x ∧ (y l).2 = (x l).2 := by
    rcases F.ld.rd with ⟨-, o1, o2⟩ | ⟨p, hp, t, t', t0, t1, -, -, c1, -, -⟩ | ⟨o1, -⟩
    · exact ⟨o1, o2 (by linarith)⟩
    · exfalso
      have r1 := (C.ray hp t0 t1 c1).1
      rw [f1] at r1
      have ht : t = 1 := by nlinarith
      rw [ht, onWay_one] at c1
      have := (C.dec F.al hp K.k1 k2 (rk_pos (mem_palette col p)) (rk_le _ _) K.at_ c1)
      obtain ⟨rfl, h⟩ := this
      have h : 2 = rr col a := h
      omega
    · exact absurd o1 f4
  refine ⟨F.toFiveBase.put K F.al F.ab hy, by rw [hy i F.ia]; exact F.hi, ra', ⟨by linarith, h2.le, by linarith⟩, db, f4, by rw [hyl]; exact out.1, f1.ge, fun _ => K.at_, fun _ => ?_⟩
  rw [hyl, out.2, ← K.at_]; exact ⟨rfl, rfl⟩

/-- **A follower looks.** -/
theorem foll (h5 : n = 5) (hd : 0 < d) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hg : g ≠ l) (hyg : y g = x g) (hy : ∀ j, j ≠ g → y' j = y j) (hT : Turn col x g d (y' g)) :
    y' = y ∨ StopExit col x y' l V ∨ (FiveSt col x y' l V ∧ FiveDrop y y' l V d) := by
  by_cases hz : y' g = x g
  · exact .inl (five_same hyg hy hz)
  right
  by_cases h0 : (x l).1 = 0
  · exact absurd (F.mid C h0 hW hg hT) hz
  obtain ⟨Ξ, k, K⟩ := five_call C c2 hd h0 hW hg hT hz
  have k2 : k ≤ (palette col).card := K.k2.trans c2.ge
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hg K.k1 k2 K.at_
  obtain rfl : Ξ = V := F.level K.good f3.le f2.le (by linarith)
  have dr := K.drop hg hyg hy
  have hyl := hy l hg.symm
  rcases F.all g hg with rfl | rfl | rfl | rfl
  · have hx : rowOf col Ξ g < (y g).2 := by rw [row_eq]; linarith [F.hi, rr_one col g]
    by_cases hc : k = rr col g ∧ y l = x l
    · refine .inr ⟨⟨g, c, a, b, .inr (.inl ⟨F.toFiveBase.put K hg F.ib hy, F.ld.put C hg hy (.inr (by rw [hyg]; exact K.lt.le)), ⟨by rw [hy a F.ia.symm]; exact F.ha.1, F.ha.2⟩, by rw [← hyg]; exact hx, ?_, ?_, f4, ?_, f1.ge, fun _ => ?_⟩)⟩, dr⟩
      · have := K.low; rw [hc.1] at this; exact this
      · exact ((K.good c F.cl F.ic.symm).resolve_left fun h => by linarith [F.yc.2.2]).le
      · rw [hyl, hc.2]; exact Out.self f4
      · rw [K.at_, hc.1]; rfl
    · refine .inl (.inr ⟨g, a, b, five_gone C c2 F.ld F.bd K hg hy F.al F.bl F.ia.symm F.ib.symm F.ab F.ha F.hb ?_⟩)
      by_cases h : k = rr col g
      · exact .inr ⟨fun h' => hc ⟨h, h'⟩, hx⟩
      · exact .inl h
  · by_cases hc : k = rr col g
    · exact .inr ⟨⟨i, g, a, b, .inl ⟨F.toFiveBase.put K hg F.cb hy, F.ld.put C hg hy (.inr (by rw [hyg]; exact K.lt.le)), ⟨by rw [hy a F.ca.symm]; exact F.ha.1, F.ha.2⟩, by rw [hy i F.ic]; exact F.hi⟩⟩, dr⟩
    · exact .inl (.inr ⟨g, a, b, five_gone C c2 F.ld F.bd K hg hy F.al F.bl F.ca.symm F.cb.symm F.ab F.ha F.hb (.inl hc)⟩)
  · exact .inr ⟨⟨i, c, g, b, .inr (.inr (F.wrong C c2 K h5 hy))⟩, dr⟩
  · exact .inr ⟨⟨i, c, g, a, .inr (.inr (F.swap.wrong C c2 K h5 hy))⟩, dr⟩

/-- **The leader looks.** -/
theorem lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l d (y' l)) : FiveHigh col x y' l V i c a b := by
  have mk : StopBnd x y' l V → Ldr col x y' l V → FiveHigh col x y' l V i c a b := fun B L => ⟨F.toFiveBase.lead B hy, L, by unfold Dn; rw [hy a F.al]; exact F.ha, by rw [hy i F.il]; exact F.hi⟩
  by_cases hz : y' l = x l
  · rw [five_same hyl hy hz]; exact F
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, H, h1, h2, h3⟩ | K | ⟨hS, hSd⟩
  · exact (C.no_home hW F.al (.inr F.ha.2) F.bd.xl.2 (fun _ hlt => (F.ld.dp hlt).1) h0 h1 h2 h3).elim
  · obtain ⟨B, L, -⟩ := stop_break C c2 F.bd F.ld hW hyl hy hT K F.al F.ha
    exact mk B L
  by_cases h0 : (x l).1 = 0
  swap
  · obtain ⟨B, L, -⟩ := stop_serve C F.bd F.ld hy h0 hS hSd hz F.al F.ha fun j hj _ => by
      rcases F.all j hj with rfl | rfl | rfl | rfl
      exacts [F.yi.1, F.yc.2.1, F.ha.1 ▸ le_rfl, F.hb.1 ▸ le_rfl]
    exact mk B L
  have nP : ∀ M, ¬ Pat col x (fun j => j ≠ l) M := fun M hP => F.no_pat hP F.il (.inl F.al)
  obtain ⟨m1, -⟩ := F.ld.md h0
  have hG := (SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS).resolve_left fun ⟨M, hP⟩ => nP M hP
  rw [m1] at hG
  obtain ⟨-, hSd⟩ := hSd.resolve_left hz
  obtain ⟨Ξ, hG', β, b0, b1, h⟩ := hSd.resolve_left fun ⟨M, hP, _⟩ => nP M hP
  obtain ⟨p₁, p₂, h1, h2, hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := gd_two (hG p₁ h1) (hG p₂ h2) (hG' p₁ h1) (hG' p₂ h2) hne
  rcases h with ⟨-, -, q, hq, h3⟩ | ⟨h1, -⟩ | ⟨-, h3⟩
  · obtain ⟨-, c1, d2, -⟩ := C.ray hq b0 b1 h3
    have c4 := (C.facts (p := signalFor col x 0 Ξ q) (Ξ := Ξ) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl).2.2.2.1
    have q2 : (y' l).1 = β * (signalFor col x 0 Ξ q).1 := by rw [h3]; unfold onWay; simp only; ring
    refine mk (F.bd.near hy (by linarith) ⟨by linarith, d2⟩ (by rw [h0, zero_mul])) ⟨.inr (.inl ⟨q, hq, 0, β, le_rfl, zero_le_one, b0, b1, by rw [onWay_zero]; exact Prod.ext h0 m1, h3, fun h => absurd h zero_ne_one⟩),
      fun _ => ⟨by linarith, c1⟩, fun _ => ⟨m1, fun h => ?_⟩, F.ld.hi⟩
    rw [h3, (mul_eq_zero.1 (q2.symm.trans h)).resolve_right c4, onWay_zero]
  · exact absurd h0 h1
  · refine absurd ?_ hz
    have : ((0 : ℝ), Ξ) = x l := Prod.ext h0.symm m1.symm
    rw [h3, this]; exact mix_self _ _

end FiveHigh

/-! ## `i` has been called for its right rank -/

/-- `StopCalled` after a move. -/
theorem five_called_move (S : StopCalled col x y l V i) (C : Fix col x y e l) (C' : Fix col x' y e l) (hi : i ≠ l) (hv : (x l).2 ≤ V) (H : Mv x y x') : StopCalled col x' y l V i := by
  obtain ⟨-, ou, dx, ca⟩ := S
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have hs := out_step (x := x) ou b0 b1
  have hm := ou.move b0 b1
  rw [← hβ] at hs hm
  have hr := rad_ge hs hv
  refine ⟨fun h' => ?_, hm.mono fun j hj => hj.elim, ?_, fun h' => ?_⟩
  · have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
  · rcases hr with hr | hr
    · exact dx.trans hr
    · linarith
  · have h1 : rad V (x l) = 1 / 9 := by
      rcases hr with hr | hr
      · exact le_antisymm (hr.trans h'.le) dx
      · linarith
    have h3 := ca h1
    have hx := rad_eq hs (C.facts (p := x l) (Ξ := V) hi (rk_pos (mem_palette col i)) (rk_le _ _) h3).2.1 h1 h'.le
    rw [hx, h3]; unfold signalFor; rw [C.same C' hi]

namespace FiveCalled

variable (F : FiveCalled col x y l V i c a b) (C : Fix col x y e l) (c2 : (palette col).card = 2)
include F C c2

/-- **A move**: `i` stays above its row, or nobody is above its row any more. -/
theorem move (C' : Fix col x' y e l) (H : Mv x y x') : FiveCalled col x' y l V i c a b ∨ ∃ g, StopLow col x' y l V g := by
  have B := F.toFiveBase.move C C' H
  have L := F.ld.move C C' H
  have S := five_called_move F.ca' C C' F.il F.bd.xl.2 H
  have rc : (x' c).2 ≤ rowOf col V c := H.le F.rc (F.yc.2.1.trans F.rc)
  have ha := dn_move F.ha H
  by_cases h : rowOf col V i < (x' i).2
  · exact .inl ⟨B, L, ha, h, F.ri, rc, S⟩
  right
  have hx : (x' i).2 = rowOf col V i := le_antisymm (not_lt.1 h) (H.ge F.hx.le F.ri)
  have hi : Dn col x' y V i := ⟨Prod.ext (C'.yx F.il) (le_antisymm B.yi.1 (by rw [hx]; exact F.ri)), hx⟩
  have sd : (x' l).1 = 0 → (y l).2 = V := fun h0 => absurd h0 S.1
  have rest : ∀ j, j ≠ l → j ≠ c → Dn col x' y V j := fun j j1 j2 => by
    rcases B.all j j1 with rfl | rfl | rfl | rfl
    exacts [hi, absurd rfl j2, ha, B.hb]
  rcases SevenOddFresh.two_or c2 c with r | r
  · rw [row_eq, r] at rc; push_cast at rc
    exact ⟨c, B.bd, L, F.cl, r, ⟨F.yc.1, B.yc.2.1, by linarith⟩, rest, sd⟩
  · refine stop_rows C' c2 B.bd L (fun j j1 => ?_) sd
    by_cases hj : j = c
    · rw [hj]
      have e1 : rowOf col V c = V - 5 / 2 := by rw [row_eq, r]; push_cast; ring
      have h1 := B.yc
      have hx : (x' c).2 = rowOf col V c := le_antisymm rc (by rw [e1]; linarith)
      exact ⟨Prod.ext (C'.yx F.cl) (le_antisymm h1.2.1 (by rw [hx, e1]; exact h1.1)), hx⟩
    · exact rest j j1 hj

/-- **A follower looks**: only the call of `i` can be repeated. -/
theorem foll (hd : 0 < d) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hg : g ≠ l) (hyg : y g = x g) (hy : ∀ j, j ≠ g → y' j = y j) (hT : Turn col x g d (y' g)) :
    y' = y ∨ (FiveCalled col x y' l V i c a b ∧ FiveDrop y y' l V d) := by
  by_cases hz : y' g = x g
  · exact .inl (five_same hyg hy hz)
  right
  obtain ⟨o0, ou, dx, ca⟩ := F.ca'
  obtain ⟨Ξ, k, K⟩ := five_call C c2 hd o0 hW hg hT hz
  have k2 : k ≤ (palette col).card := K.k2.trans c2.ge
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hg K.k1 k2 K.at_
  obtain rfl : Ξ = V := by
    by_cases h : a = g
    · exact lev (.inr F.hb.2) (K.good b F.bl fun h' => F.ab (h.trans h'.symm)) f3.le f2.le F.bd.xl.2 fun _ => (F.ld.dp (by linarith)).1
    · exact lev (.inr F.ha.2) (K.good a F.al h) f3.le f2.le F.bd.xl.2 fun _ => (F.ld.dp (by linarith)).1
  have h3 := ca f1
  obtain ⟨rfl, hk⟩ := C.dec hg F.il K.k1 k2 (rk_pos (mem_palette col i)) (rk_le _ _) K.at_ h3
  have hyl := hy l hg.symm
  refine ⟨⟨F.toFiveBase.put K hg F.ib hy, F.ld.put C hg hy (.inr (by rw [hyg]; exact K.lt.le)), ⟨by rw [hy a F.ia.symm]; exact F.ha.1, F.ha.2⟩, F.hx, ?_, F.rc, o0, by rw [hyl]; exact ou, dx, ca⟩, K.drop hg hyg hy⟩
  have := K.low; rw [hk] at this; exact this

/-- **The leader looks.** -/
theorem lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l d (y' l)) : FiveCalled col x y' l V i c a b := by
  by_cases hz : y' l = x l
  · rw [five_same hyl hy hz]; exact F
  obtain ⟨o0, ou, dx, ca⟩ := F.ca'
  have mk : StopBnd x y' l V → Ldr col x y' l V → Out (x l) (y' l) (fun _ : Fin n => False) x → FiveCalled col x y' l V i c a b := fun B L O =>
    ⟨F.toFiveBase.lead B hy, L, by unfold Dn; rw [hy a F.al]; exact F.ha, F.hx, by rw [hy i F.il]; exact F.ri, F.rc, o0, O, dx, ca⟩
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, H, h1, h2, h3⟩ | K | ⟨hS, hSd⟩
  · exact (C.no_home hW F.al (.inr F.ha.2) F.bd.xl.2 (fun _ hlt => (F.ld.dp hlt).1) h0 h1 h2 h3).elim
  · obtain ⟨B, L, o1, -⟩ := stop_break C c2 F.bd F.ld hW hyl hy hT K F.al F.ha
    exact mk B L (o1 o0)
  obtain ⟨B, L, hG, q, t, hq, t0, t1, c1⟩ := stop_serve C F.bd F.ld hy o0 hS hSd hz F.al F.ha fun j hj _ => by
    rcases F.all j hj with rfl | rfl | rfl | rfl
    exacts [F.yi.1, F.yc.2.1, F.ha.1 ▸ le_rfl, F.hb.1 ▸ le_rfl]
  refine mk B L ?_
  have r1 := (C.ray hq t0 t1 c1).1
  have ht : t = 1 := by
    rw [r1] at dx
    nlinarith
  have hs := ca (by rw [r1, ht]; norm_num)
  exact ray_keeps C o0 hW hS hT hG F.il zero_lt_one le_rfl (by rw [onWay_one]; exact hs) F.hx.ne'

end FiveCalled

/-! ## `a` has been called for the last rank -/

namespace FiveWrong

variable (F : FiveWrong col x y l V i c a b) (C : Fix col x y e l) (c2 : (palette col).card = 2)
include F C c2

/-- The signal point of the wrong call. -/
theorem point : V - 1 / 3 < (sig n (palette col).card 0 V (x a).1 2).2 ∧ (sig n (palette col).card 0 V (x a).1 2).2 < V := by
  obtain ⟨-, f2, f3, -, -⟩ := C.facts (p := sig n (palette col).card 0 V (x a).1 2) (Ξ := V) F.al (by norm_num) c2.ge rfl
  exact ⟨f3, f2⟩

theorem deep (h : |(x l).1| < 2 / 5) : V - 1 / 3 ≤ (x l).2 := by rw [(F.fl h).1]; exact (F.point C c2).1.le

/-- **`b` cannot be seen on a signal point** for a level on which `i` is good: this would cost more than `1/10`. -/
theorem not_b (h5 : n = 5) (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : x l = sig n (palette col).card 0 Ξ (x b).1 k) (hG : Gd col x Ξ i) : False := by
  obtain ⟨-, f2, f3, -, f5⟩ := C.facts F.bl k1 (k2.trans c2.ge) hs
  have e1 := (F.fl (by linarith)).1
  have h1 := (F.point C c2).2
  rw [← e1] at h1
  have hΞ : (x i).2 = Ξ := hG.resolve_right fun h => by
    rw [row_eq] at h
    linarith [F.hi, F.yi.1, rr_one col i]
  rw [hs, c2] at e1
  rcases five_apart h5 F.db k1 k2 e1.symm with h | h <;> linarith [F.hi, F.yi.1, F.yi.2]

theorem move (C' : Fix col x' y e l) (H : Mv x y x') : FiveWrong col x' y l V i c a b := by
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have hs := out_step (x := x) F.ou b0 b1
  have hm := F.ou.move b0 b1
  have hw := (F.ou.way b0 b1).1
  rw [← hβ] at hs hm hw
  have hr := rad_ge hs F.bd.xl.2
  have ea := C.same C' F.al
  refine ⟨F.toFiveBase.move C C' H, F.hi, F.ra, ⟨F.ya.1, H.ge F.ya.2.1 le_rfl, H.le F.ya.2.2 (F.ya.2.1.trans F.ya.2.2)⟩, by rw [ea, C.same C' F.bl]; exact F.db, fun h' => ?_, hm.mono fun j hj => hj.elim, ?_, fun h' => ?_, fun h => ?_⟩
  · have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
  · rcases hr with hr | hr
    · exact F.dx.trans hr
    · linarith
  · have h1 : rad V (x l) = 1 / 9 := by
      rcases hr with hr | hr
      · exact le_antisymm (hr.trans h'.le) F.dx
      · linarith
    have h3 := F.ca' h1
    rw [rad_eq hs (C.facts F.al (by norm_num) c2.ge h3).2.1 h1 h'.le, ea]; exact h3
  · obtain ⟨e1, e2⟩ := F.fl (hw h).1
    rw [ea]
    exact ⟨le_antisymm (H.le e1.le e2.le) (H.ge e1.ge e2.ge), e2⟩

/-- **A follower looks**: only the call of `a` can be repeated. -/
theorem foll (h5 : n = 5) (hd : 0 < d) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hg : g ≠ l) (hyg : y g = x g) (hy : ∀ j, j ≠ g → y' j = y j) (hT : Turn col x g d (y' g)) :
    y' = y ∨ (FiveWrong col x y' l V i c a b ∧ FiveDrop y y' l V d) := by
  by_cases hz : y' g = x g
  · exact .inl (five_same hyg hy hz)
  right
  obtain ⟨Ξ, k, K⟩ := five_call C c2 hd F.o0 hW hg hT hz
  have k2 : k ≤ (palette col).card := K.k2.trans c2.ge
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hg K.k1 k2 K.at_
  by_cases hgb : g = b
  · subst hgb
    exact (F.not_b C c2 h5 K.k1 K.k2 K.at_ (K.good i F.il F.ib)).elim
  obtain rfl : Ξ = V := lev (.inr F.hb.2) (K.good b F.bl (Ne.symm hgb)) f3.le f2.le F.bd.xl.2 fun _ => F.deep C c2 (by linarith)
  obtain ⟨rfl, rfl⟩ := C.dec hg F.al K.k1 k2 (by norm_num) c2.ge K.at_ (F.ca' f1)
  have hyl := hy l hg.symm
  have h1 := K.low
  unfold row at h1
  push_cast at h1
  exact ⟨⟨F.toFiveBase.put K hg hgb hy, by rw [hy i F.ia]; exact F.hi, F.ra, ⟨by linarith, K.lt.le, F.ya.2.2⟩, F.db, F.o0, by rw [hyl]; exact F.ou, F.dx, F.ca', by rw [hyl]; exact F.fl⟩, K.drop hg hyg hy⟩

/-- **The leader looks**: its view is not good. -/
theorem lead (h5 : n = 5) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l d (y' l)) : FiveWrong col x y' l V i c a b := by
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, H, h1, h2, h3⟩ | K | ⟨hSnd, -⟩
  · exact (C.no_home hW F.bl (.inr F.hb.2) F.bd.xl.2 (fun _ hlt => F.deep C c2 hlt) h0 h1 h2 h3).elim
  · refine ⟨F.toFiveBase.lead (F.bd.brk C c2 F.bl F.hb hW hyl hy hT K) hy, by rw [hy i F.il]; exact F.hi, F.ra, by rw [hy a F.al]; exact F.ya, F.db, F.o0, (K.out F.o0).mono fun j hj => hj.elim, F.dx, F.ca', fun h => ?_⟩
    rw [brk_flat K F.bl F.hb h (F.deep C c2 h)]; exact ⟨(F.fl h).1, (F.fl h).1⟩
  exfalso
  obtain ⟨-, Ξ, q, hq, ⟨t, t0, t1, ht⟩, -, hf⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl F.o0 hSnd
  obtain ⟨r1, r2, r3, r4⟩ := C.ray hq t0 t1 ht
  rcases or_assoc.2 (hf b F.bl) with hb | ⟨-, -, hb⟩
  · obtain rfl : Ξ = V := lev (.inr F.hb.2) hb r2 r3 F.bd.xl.2 fun _ => F.deep C c2 (by linarith)
    have dx := F.dx
    have ht1 : t = 1 := by rw [r1] at dx; nlinarith
    have h3 := F.ca' (by rw [r1, ht1]; norm_num)
    rw [ht1, onWay_one] at ht
    obtain ⟨rfl, hk⟩ := C.dec F.al hq (by norm_num) c2.ge (rk_pos (mem_palette col q)) (rk_le _ _) h3 ht
    have hk : 2 = rr col a := hk
    have := F.ra
    omega
  · have kb : 1 ≤ rr col b := rk_pos (mem_palette col b)
    have kb' : rr col b ≤ (palette col).card := rk_le _ _
    refine F.not_b C c2 h5 kb (kb'.trans c2.le) hb ?_
    rcases or_assoc.2 (hf i F.il) with h | ⟨-, -, h⟩
    · exact h
    · exact absurd (C.dec F.il F.bl (rk_pos (mem_palette col i)) (rk_le _ _) kb kb' h hb).1 F.ib

end FiveWrong

/-! ## One event -/

/-- **One event in one of the three states**: a way out (`StopExit`), or one of the states again, and then no follower gets a new target or one target falls (`FiveDrop`). -/
theorem FiveSt.step (S : FiveSt col x y l V) (C : Fix col x y e l) (C' : Fix col x' y' e l) (c2 : (palette col).card = 2) (h5 : n = 5) (hd : 0 < d) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (H : Ev col x y x' y' d) :
    StopExit col x' y' l V ∨ (FiveSt col x' y' l V ∧ ((∀ j, j ≠ l → y' j = y j) ∨ FiveDrop y y' l V d)) := by
  obtain ⟨i, c, a, b, S⟩ := S
  rcases H with ⟨rfl, H⟩ | ⟨g, hyg, rfl, hy, hT⟩
  · rcases S with F | F | F
    · exact .inr ⟨⟨i, c, a, b, .inl (F.move C' C H)⟩, .inl fun _ _ => rfl⟩
    · rcases F.move C c2 C' H with F' | X
      · exact .inr ⟨⟨i, c, a, b, .inr (.inl F')⟩, .inl fun _ _ => rfl⟩
      · exact .inl (.inl X)
    · exact .inr ⟨⟨i, c, a, b, .inr (.inr (F.move C c2 C' H))⟩, .inl fun _ _ => rfl⟩
  by_cases hg : g = l
  · subst hg
    refine .inr ⟨⟨i, c, a, b, ?_⟩, .inl hy⟩
    exact S.imp (fun F => F.lead C c2 hW hyg hy hT) (Or.imp (fun F => F.lead C c2 hW hyg hy hT) fun F => F.lead C c2 h5 hW hyg hy hT)
  have still : y' = y → StopExit col x' y' l V ∨ (FiveSt col x' y' l V ∧ ((∀ j, j ≠ l → y' j = y j) ∨ FiveDrop y y' l V d)) := fun h => by
    rw [h]; exact .inr ⟨⟨i, c, a, b, S⟩, .inl fun _ _ => rfl⟩
  rcases S with F | F | F
  · rcases F.foll C c2 h5 hd hW hg hyg hy hT with h | h | ⟨h, h'⟩
    exacts [still h, .inl h, .inr ⟨h, .inr h'⟩]
  · rcases F.foll C c2 hd hW hg hyg hy hT with h | ⟨h, h'⟩
    exacts [still h, .inr ⟨⟨i, c, a, b, .inr (.inl h)⟩, .inr h'⟩]
  · rcases F.foll C c2 h5 hd hW hg hyg hy hT with h | ⟨h, h'⟩
    exacts [still h, .inr ⟨⟨i, c, a, b, .inr (.inr h)⟩, .inr h'⟩]

theorem FiveSt.pin (S : FiveSt col x y l V) : StopBnd x y l V ∧ ∃ p, p ≠ l ∧ Dn col x y V p := by
  obtain ⟨i, c, a, b, F | F | F⟩ := S <;> exact ⟨F.bd, b, F.bl, F.hb⟩

end state

/-! ## How often a target can fall -/

/-- The fall that is left to a target at `v`, in steps of `d`, and the rows of the ranks that are still below it. -/
def fiveLeft (V d v : ℝ) : ℝ := (v - (V - 11 / 4)) / d + ((if row V 1 < v then 1 else 0) + if row V 2 < v then 1 else 0)

theorem five_left_mono {V d u v : ℝ} (hd : 0 < d) (h : u ≤ v) : fiveLeft V d u ≤ fiveLeft V d v := by
  unfold fiveLeft
  have := div_le_div_of_nonneg_right (sub_le_sub_right h (V - 11 / 4)) hd.le
  have k : ∀ a : ℝ, (if a < u then (1 : ℝ) else 0) ≤ if a < v then 1 else 0 := fun a => by
    by_cases h1 : a < u
    · rw [ite_eq_left h1, ite_eq_left (h1.trans_le h)]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num
  linarith [k (row V 1), k (row V 2)]

/-- **A drop costs one.** -/
theorem five_left_drop {V d u v : ℝ} (hd : 0 < d) (h : u < v) (hw : (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ u = row V k) ∨ u ≤ v - d) : fiveLeft V d u + 1 ≤ fiveLeft V d v := by
  have k : ∀ a : ℝ, (if a < u then (1 : ℝ) else 0) ≤ if a < v then 1 else 0 := fun a => by
    by_cases h1 : a < u
    · rw [ite_eq_left h1, ite_eq_left (h1.trans h)]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num
  have k1 := k (row V 1)
  have k2 := k (row V 2)
  unfold fiveLeft
  rcases hw with ⟨j, j1, j2, e⟩ | hw
  · have := div_le_div_of_nonneg_right (sub_le_sub_right h.le (V - 11 / 4)) hd.le
    have hj : j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl
    · have z : (if row V 1 < u then (1 : ℝ) else 0) = 0 := ite_eq_right (by rw [e]; exact lt_irrefl _)
      have o : (if row V 1 < v then (1 : ℝ) else 0) = 1 := ite_eq_left (by rw [← e]; exact h)
      linarith
    · have z : (if row V 2 < u then (1 : ℝ) else 0) = 0 := ite_eq_right (by rw [e]; exact lt_irrefl _)
      have o : (if row V 2 < v then (1 : ℝ) else 0) = 1 := ite_eq_left (by rw [← e]; exact h)
      linarith
  · have : (u - (V - 11 / 4)) / d + 1 ≤ (v - (V - 11 / 4)) / d := by
      rw [← sub_nonneg, show (v - (V - 11 / 4)) / d - ((u - (V - 11 / 4)) / d + 1) = (v - d - u) / d by field_simp; ring]
      exact div_nonneg (by linarith) hd.le
    linarith

theorem five_left_nonneg {V d v : ℝ} (hd : 0 < d) (h : V - 11 / 4 ≤ v) : 0 ≤ fiveLeft V d v := by
  unfold fiveLeft
  have : 0 ≤ (v - (V - 11 / 4)) / d := div_nonneg (by linarith) hd.le
  split_ifs <;> linarith

theorem five_left_le {V d v : ℝ} (hd : 0 < d) (h : v ≤ V) : fiveLeft V d v ≤ 11 / 4 / d + 2 := by
  unfold fiveLeft
  have : (v - (V - 11 / 4)) / d ≤ 11 / 4 / d := div_le_div_of_nonneg_right (by linarith) hd.le
  split_ifs <;> linarith

/-- The sum over the followers. -/
def fiveSum {n : ℕ} (y : Fin n → ℝ × ℝ) (l : Fin n) (V d : ℝ) : ℝ := ∑ j ∈ Finset.univ.erase l, fiveLeft V d (y j).2

section sum

variable {n : ℕ} {x y y' : Fin n → ℝ × ℝ} {l : Fin n} {V d : ℝ}

theorem five_sum_nonneg (hd : 0 < d) (B : StopBnd x y l V) : 0 ≤ fiveSum y l V d :=
  Finset.sum_nonneg fun j hj => five_left_nonneg hd (B.fy j (Finset.ne_of_mem_erase hj)).1

theorem five_sum_lt (h5 : n = 5) (hd : 0 < d) (B : StopBnd x y l V) : fiveSum y l V d < ((⌊11 / d⌋₊ + 9 : ℕ) : ℝ) := by
  have h1 : fiveSum y l V d ≤ ∑ _j ∈ Finset.univ.erase l, (11 / 4 / d + 2) := Finset.sum_le_sum fun j hj => five_left_le hd (B.fy j (Finset.ne_of_mem_erase hj)).2
  have h2 : (Finset.univ.erase l).card = 4 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  rw [Finset.sum_const, h2, nsmul_eq_mul] at h1
  have h3 := Nat.lt_floor_add_one (11 / d)
  push_cast at h1 ⊢
  have : (4 : ℝ) * (11 / 4 / d + 2) = 11 / d + 8 := by ring
  linarith

theorem five_sum_same (h : ∀ j, j ≠ l → y' j = y j) : fiveSum y' l V d = fiveSum y l V d :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)]

theorem FiveDrop.sum (hd : 0 < d) (D : FiveDrop y y' l V d) : fiveSum y' l V d + 1 ≤ fiveSum y l V d := by
  obtain ⟨g, hg, hy, h1, h2⟩ := D
  have hm : g ∈ Finset.univ.erase l := Finset.mem_erase.2 ⟨hg, Finset.mem_univ _⟩
  unfold fiveSum
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ (fun j => fiveLeft V d (y j).2) hm]
  have h3 := five_left_drop hd h1 h2
  have h4 : ∑ j ∈ (Finset.univ.erase l).erase g, fiveLeft V d (y' j).2 = ∑ j ∈ (Finset.univ.erase l).erase g, fiveLeft V d (y j).2 :=
    Finset.sum_congr rfl fun j hj => by rw [hy j (Finset.ne_of_mem_erase hj)]
  linarith

end sum

/-! ## The run -/

/-- The number of epochs from `SevenOddLevel.LevEnd` to the end, for five robots and the least step `d` in grid units. -/
def fiveTail (n : ℕ) (d : ℝ) : ℕ := 2 * (⌊11 / d⌋₊ + 9) + (7 + (2 + SevenOddEqual.time n d))

/-- The number of epochs from the first `Dropped` to the end, for five robots. -/
def fiveTime (n : ℕ) (d : ℝ) : ℕ := SevenOddReach.steps n d + (5 * (⌊5 / min d 1⌋₊ + 1) + (1 + (SevenOddReach.steps n d + fiveTail n d)))

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ V : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l : Fin w.1.n} {s t t₀ t₁ T : ℕ}

section go

variable (hno : ∀ Y, ¬ Soon r α c Y s T) (G : SevenOddHeld.Going r α c V e l (fun j => j ≠ l) s T)
include hno G

/-- **From one of the three states the run ends**: at most `N` targets fall, in any two epochs one of them does or there is a way out, or all robots rest. -/
theorem five_state_end (h5 : w.1.n = 5) (c2 : (palette w.1.col).card = 2) (N : ℕ) : ∀ u, s ≤ u → FiveSt w.1.col (plc r α c u) (tgt r α c u) l V → fiveSum (tgt r α c u) l V (δ / α) < N →
    r.EpochsBetween (2 * N + (2 + SevenOddEqual.time w.1.n (δ / α))) u T → False := by
  have hd : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  induction N with
  | zero => exact fun u _ S h _ => absurd (five_sum_nonneg hd S.pin.1) (not_le.2 (by exact_mod_cast h))
  | succ N ih =>
    intro u hu S hN hE
    rw [show 2 * (N + 1) + (2 + SevenOddEqual.time w.1.n (δ / α)) = 1 + (1 + (2 * N + (2 + SevenOddEqual.time w.1.n (δ / α)))) by ring] at hE
    obtain ⟨u1, e1, hE⟩ := epochs_add 1 hE
    obtain ⟨u2, e2, eX⟩ := epochs_add 1 hE
    have l1 := epochs_le e1
    have l2 := epochs_le e2
    have l3 := epochs_le eX
    have Q : ∀ {t}, s ≤ t → t ≤ T → FiveSt w.1.col (plc r α c t) (tgt r α c t) l V → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun h1 h2 S => by
      obtain ⟨B, p, p1, p2⟩ := S.pin
      exact stop_quiet (hno _) G c2 ⟨le_rfl, by linarith⟩ h1 h2 B p1 p2
    have all := persist (p := u) (T := u2) (P := fun t => FiveSt w.1.col (plc r α c t) (tgt r α c t) l V ∧ ∀ j, j ≠ l → tgt r α c t j = tgt r α c u j) ⟨S, fun _ _ => rfl⟩ fun t t1 t2 ⟨S, hy⟩ => by
      rcases S.step (G.fix (hu.trans t1)) (G.fix (by omega)) c2 h5 hd (Q (by omega) (by omega) S).2 (ev_at G (by omega)) with X | ⟨S', h | D⟩
      · exact (stop_exit_end (fun Y => not_soon (hno Y) (by omega)) (later G (by omega)) G.n5 c2 X (epochs_fewer (epochs_earlier t2 eX) (by omega))).elim
      · exact ⟨S', fun j hj => (h j hj).trans (hy j hj)⟩
      · refine (ih (t + 1) (by omega) S' ?_ (epochs_earlier t2 eX)).elim
        have h1 := D.sum hd
        rw [five_sum_same hy] at h1
        push_cast at hN
        linarith
    -- no target falls: all followers rest after one epoch, and then the leader looks
    have F1 : ∀ j, j ≠ l → ∀ t, u1 ≤ t → t ≤ u2 → tgt r α c t j = plc r α c t j := fun j hj t t1 t2 => by
      obtain ⟨p, p1, p2, p3⟩ := looks_in e1 j
      refine persist (T := u2) (P := fun t => tgt r α c t j = plc r α c t j) (idle_at G (hu.trans p1) p3) (fun t h1 h2 h => ?_) t (by omega) t2
      have e3 := ((all t (by omega) h2.le).2 j hj).trans ((all (t + 1) (by omega) h2).2 j hj).symm
      rw [← e3, h]
      rcases ev_at G (show s ≤ t by omega) with ⟨-, H⟩ | ⟨g, -, hx, -⟩
      · obtain ⟨β, -, -, hβ⟩ := H j
        rw [hβ, h]; exact (mix_self _ _).symm
      · rw [hx]
    obtain ⟨p, g1, g2, g3⟩ := looks_in e2 l
    exact rest_all (Q (by omega) (by omega) (all p (by omega) g2.le).1).1 (fun j hj => F1 j hj p g1 g2.le) (idle_at G (by omega) g3)

end go

/-- **From `LevEnd` the run ends** within `fiveTail` epochs: five robots, two colours, any team.  Either all followers but one rest on their rows, and the states of `SevenOddStopped` apply, or the missing one has an old target while a paid one is low: `FiveHigh`. -/
theorem five_fin (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h5 : w.1.n = 5) (c2 : (palette w.1.col).card = 2) (hEn : Entry r α c s) (hs : s ≤ t) (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l)
    (F : LevEnd w.1.col (plc r α c t) (tgt r α c t) e l ρ) (hE : r.EpochsBetween (fiveTail w.1.n (δ / α)) t T) : ∃ Y, Soon r α c Y t T := by
  obtain ⟨⟨V, P, q, k, S, I, D, Y⟩, h0, g, M, hP, T2⟩ := F
  obtain ⟨ql, hrow⟩ := stopped_low T2 I S C c2 h0 hP
  by_contra hN
  push Not at hN
  have hn := C.hn
  have h9 : w.1.n ≤ 9 := by omega
  have hFr := p2_frame δ hδ _ r hr hn C.h2 α c s hEn.framed t hs
  have hcr := SevenOddPending.crew_all hn C.h2 w.2.2.2 l
  obtain ⟨e₁, G⟩ := SevenOddLeft.going_of hδ hr C.ho hn C.h2 hFr C.hl hcr (hN (V * α))
  -- all followers but `i` rest on their rows
  have one : ∀ i, (∀ j, j ≠ l → j ≠ i → Dn w.1.col (plc r α c t) (tgt r α c t) V j) → False := fun i hd => by
    have key := stopped_state ql (fun j j1 j2 _ => hd j j1 j2) (fun j j1 j2 => (hd j j1 j2).2.le) I S D Y C c2 h9 h0
    rcases key with ⟨a, X⟩ | U | X
    · exact stop_low_end hN G hn c2 X (epochs_fewer hE (by unfold fiveTail; omega))
    · exact stop_up_end hN G (.inr ⟨hn, hd⟩) c2 U (epochs_fewer hE (by unfold fiveTail; omega))
    · exact hN (V * α) (SevenOddLeft.calm hδ hr C.ho hn C.h2 hFr C.hl hcr X (epochs_fewer hE (by unfold fiveTail; omega)))
  rcases I.one C c2 h9 with h | ⟨p, p1, hp, h⟩
  · exact one g fun j j1 j2 => hrow j j1 j2 (by rw [h]; simp)
  have low : ∀ j, j ≠ l → j ≠ g → j ≠ p → Dn w.1.col (plc r α c t) (tgt r α c t) V j := fun j j1 j2 j3 => hrow j j1 j2 (by rw [h, Finset.mem_singleton]; exact j3)
  by_cases hpg : p = g
  · exact one g fun j j1 j2 => low j j1 j2 (by rw [hpg]; exact j2)
  by_cases hgl : g = l
  · exact one p fun j j1 j2 => low j j1 (by rw [hgl]; exact j1) j2
  rcases I.gd g hgl (by rw [ql]; exact hgl) (by rw [h, Finset.mem_singleton]; exact Ne.symm hpg) with hold | hd
  swap
  · refine one p fun j j1 j2 => ?_
    by_cases hj : j = g
    · rw [hj]; exact hd
    · exact low j j1 hj j2
  obtain ⟨a, b, ab, ⟨a1, a2, a3⟩, b1, b2, b3⟩ := stop_pair hn l g p
  have da := low a a1 a2 a3
  obtain ⟨-, -, -, B, L⟩ := stopped_base ql a1 (by rw [h, Finset.mem_singleton]; exact a3) da I D C h0
  have hρ := I.top C
  have hM : M ≤ V - 1 / 4 := by
    have h1 := (hP.1 a ⟨a1, a2⟩).1
    have h2 := da.2
    rw [row_eq] at h2; linarith
  have fp := I.fo p p1
  have fg := I.fo g hgl
  have all : ∀ j, j ≠ l → j = g ∨ j = p ∨ j = a ∨ j = b := fun j hj => by
    by_contra hc
    push Not at hc
    obtain ⟨c1, c3, c4, c5⟩ := hc
    have h1 : ({l, g, p, a, b, j} : Finset (Fin w.1.n)).card = 6 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm c5)] <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exacts [⟨ab, Ne.symm c4⟩, ⟨Ne.symm a3, Ne.symm b3, Ne.symm c3⟩, ⟨Ne.symm hpg, Ne.symm a2, Ne.symm b2, Ne.symm c1⟩, ⟨Ne.symm hgl, Ne.symm p1, Ne.symm a1, Ne.symm b1, Ne.symm hj⟩]
    have h2 := Finset.card_le_univ ({l, g, p, a, b, j} : Finset (Fin w.1.n))
    rw [h1, Fintype.card_fin] at h2
    omega
  have X : FiveSt w.1.col (plc r α c t) (tgt r α c t) l V := ⟨g, p, a, b, .inl ⟨⟨B, hgl, p1, a1, b1, Ne.symm hpg, Ne.symm a2, Ne.symm b2, Ne.symm a3, Ne.symm b3, ab, all, (stop_near_iff C p1).1 hp, low b b1 b2 b3,
    ⟨fp.1, fp.2.1, by linarith [(hP.1 p ⟨p1, hpg⟩).2, rr_one w.1.col p]⟩, fg.2⟩, L, da, by linarith⟩⟩
  exact five_state_end hN G h5 c2 _ t le_rfl X (five_sum_lt h5 (div_pos hδ hEn.framed.1) B) (epochs_fewer hE (by unfold fiveTail; omega))

/-- **From any time after `Dropped` the run ends**: five robots, two colours, any team.  Before `t` the run was not over and not in the final phase. -/
theorem five_dropped (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h5 : w.1.n = 5) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hE : r.EpochsBetween (fiveTime w.1.n (δ / α)) t T) : ∃ Y, Soon r α c Y t T := by
  have ho : Odd w.1.n := by rw [h5]; decide
  have hn : 5 ≤ w.1.n := h5.ge
  have h9 : w.1.n ≤ 9 := by omega
  obtain ⟨T₁, e1, e2⟩ := epochs_add _ hE
  have l2 := epochs_le e2
  rcases stopped_last hδ hr ho hn h2 c2 hEn hl hs hD ht hno e1 with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h4, hL, -⟩
  · exact ⟨_, u, u1, u2.trans l2, h⟩
  have hu := ht.trans u1
  have hE' := epochs_earlier u2 e2
  suffices h : ∃ Y, Soon r α c Y u T by
    obtain ⟨Y, u', g1, g2, h⟩ := h
    exact ⟨Y, u', u1.trans g1, g2, h⟩
  obtain ⟨e, H⟩ := stopped_account hδ hr ho hn h9 h2 c2 hEn hl hs hD
  obtain ⟨C, h | ⟨S, V, P, q, k, I, D, Y⟩⟩ := H u hu
  · obtain ⟨u', g1, g2, h⟩ := h
    exact absurd h (not_or.2 (h4 u' g1 g2))
  obtain ⟨h0, i, M, hP⟩ := hL
  by_cases T2 : StopTwo w.1.col (tgt r α c u) l i ρ
  · exact five_fin hδ hr h5 c2 hEn (hs.trans hu) C ⟨⟨V, P, q, k, S, I, D, Y⟩, h0, i, M, hP, T2⟩ (epochs_fewer hE' (by omega))
  · exact level_from (K := fiveTail w.1.n (δ / α)) (by unfold fiveTail; omega) (fun e' u' hu' C' F hE => five_fin hδ hr h5 c2 hEn (hs.trans (hu.trans hu')) C' F hE) hδ hr ho hn h9 h2 c2 hEn hl hs hD hu h4
      (stopped_level T2 I C h0) hE'

/-- **From `Held` the run ends**, for any team of five robots with two colours. -/
theorem five_held (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h5 : w.1.n = 5) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hH : Held r α c ρ s t₁ l) (hE : r.EpochsBetween (fiveTime w.1.n (δ / α)) t₁ T) : ∃ Y, Soon r α c Y s T := by
  obtain ⟨t₀, h1, h3, hD, -⟩ := hH.drop
  obtain ⟨Y, u, u1, u2, h⟩ := five_dropped hδ hr h5 h2 c2 hEn hH.lead h1 hD le_rfl (fun u g1 g2 => absurd g1 (not_le.2 g2)) (epochs_earlier h3 hE)
  exact ⟨Y, u, h1.trans u1, u2, h⟩

/-- The number of epochs in the size of the start. -/
theorem five_time_le (hδ : 0 < δ) (hα : 0 < α) (h5 : w.1.n = 5) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) : fiveTime w.1.n (δ / α) ≤ 2412 * epochs δ w.1 := by
  have hd : 0 < δ / α := div_pos hδ hα
  have h1 := SevenOddCount.steps_le (w := w) hδ hα h5.ge hsp
  have h2 := SevenOddEqual.time_le (w := w) hδ hα h5.ge hsp
  rw [h5] at h1 h2 ⊢
  unfold fiveTime fiveTail
  generalize δ / α = d at *
  have h4 : SevenOddReach.steps 5 d = 27 * (⌊16 / d⌋₊ + 1) := by unfold SevenOddReach.steps; norm_num
  have a1 : ⌊5 / min d 1⌋₊ ≤ ⌊16 / d⌋₊ + 5 := by
    rcases le_total d 1 with h | h
    · rw [min_eq_left h]
      exact (Nat.floor_le_floor (div_le_div_of_nonneg_right (by norm_num) hd.le)).trans (Nat.le_add_right _ _)
    · rw [min_eq_right h, div_one, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]; exact Nat.le_add_left _ _
  have a2 : ⌊11 / d⌋₊ ≤ ⌊16 / d⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right (by norm_num) hd.le)
  omega

end run

/-- **`SevenOddLeft.LooseTwo` for five robots**, for every team and a leader of any rank, without its last four hypotheses. -/
theorem five_two : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = 5 → (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card = 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T :=
  ⟨2412, fun _ hδ _ h5 h2 c2 _ hr _ _ _ _ _ _ hEn hH _ hT => five_held hδ hr h5 h2 c2 hEn hH (epochs_fewer hT (five_time_le hδ hEn.framed.1 h5 hEn.size))⟩

/-- **`SevenOddLeft.LooseTwo` for five, seven and nine robots with one constant**, for every team and a leader of any rank, without its last four hypotheses. -/
theorem five_seven_nine : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → w.1.n ≤ 9 → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card = 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T := by
  obtain ⟨K₁, h⟩ := five_two
  obtain ⟨K₂, h'⟩ := SevenOddTwoNine.two_nine_seven
  refine ⟨max K₁ K₂, fun δ hδ w h5 h9 ho h2 c2 r hr α c ρ s t₁ l hEn hH T hT => ?_⟩
  by_cases h7 : 7 ≤ w.1.n
  · exact h' δ hδ w h7 h9 ho h2 c2 r hr α c ρ s t₁ l hEn hH T (epochs_fewer hT (Nat.mul_le_mul_right _ (le_max_right _ _)))
  · have : w.1.n = 5 := by obtain ⟨a, ha⟩ := ho; omega
    exact h δ hδ w this h2 c2 r hr α c ρ s t₁ l hEn hH T (epochs_fewer hT (Nat.mul_le_mul_right _ (le_max_left _ _)))

end SevenOddTwoFive

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
