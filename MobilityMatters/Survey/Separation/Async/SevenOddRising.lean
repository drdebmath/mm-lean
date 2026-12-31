module

public import MobilityMatters.Survey.Separation.Async.SevenOddPended

/-!
# Seventh revision, seven robots, two colours: a signal for `f` while other followers rise

`SevenOddPended.raised_signal` is a run after an `Entry` in which the waiting follower `f` *Looks* at a signal for the wrong rank while robot `2`, the only one of its colour (`Alone`), has a target above its place.  `SevenOddSignal.signal_ends` and
`SevenOddPended.low_ends` exclude this by point 3 of `Signal`.  This file says what follows, **with no hypothesis on followers that rise**.

**Results.**

* `rising_signal`: after an `Entry`, a signal for `f` under a level `v`, right or wrong, with `f` on `v` or lower.  **It is enough that one other follower rests on `v`, if `Side` (below) holds too.**  All others can have pending targets, below or above their places.  Within
  **five epochs** the start is over or all robots rest, or `f` is served (`RisingServed`), and then the signal was for its right rank.  So a signal for a wrong rank always ends the run.  Points 3 and 4 of `Signal` are not needed, and of point 2 only a half.
* `rising_raised`: the run of `raised_signal` satisfies the hypotheses of `rising_signal`; from its signal on, the start is over or all robots rest within five epochs, and five epochs do pass.
* `rising_rows`: the same if nobody rests on `v` but two followers rest on their rows, and the leader does not go down.
* `rising_none_rests`: **that some other follower rests at the signal does not follow from an `Entry`.**  There is an admitted run in which `f` *Looks* at a signal for the wrong rank under `0` while **all** other followers are on `0` with pending
  targets.  Later, with a move pending at every time between, the leader rests on the signal point of `f` for its **right** rank under a lower level `Z`.  So without a follower at rest the leader need not leave: the two states of the proof (`RisingShown`,
  `RisingOut`) do not cover the way on.

**What this does not say.**  With no other follower at rest on `v` the end of the run is **open** (except `rising_rows`): `rising_none_rests` refutes a hypothesis and a way of proof, not a bound on the epochs.  "All robots rest" is said of one moment.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the paper; rule W is ours.
The runs, the statements, the states and the numbers here are ours and are not in the paper.

## Why

*A follower that rises is on `v`.*  After an `Entry` a follower with a target above its place is at most `1/2` lower than the row of the entry (`SevenOddWait.Pre.up`).  At the signal it is good for `v`, so it is not on its row but on `v`, and it goes up from there.

*The run of `raised_signal` by hand.*  `f` obeys the wrong call and gets the target `v - 5/2`; robot `2` goes up to `0`.  The leader rests on the signal point of `f` for the rank `2`.  This point is on no ray to a right signal point under `v`, and robot `0`
rests on `v`, so no other level fits: whatever `f` and robot `2` do, the view of the leader is not good.  It breaks and leaves the circle of the signals for ever.  Nobody is called any more, `f` and robot `2` stop, and all robots rest.

*One follower on `v` fixes the level* (`RisingPin.srv`).  A lower level does not fit it.  A higher level `Ξ` fits only if this follower is the one that is called, and then the leader is on the circle of radius `1/3` about `(0, Ξ)`.  But below `v` this circle
is inside that of `v`, and the leader is never inside that of `v`.

## The run of `rising_none_rests`

It is the start of the run of `SevenOddEntry` (steps 1 to 3 there; colours `hue`, numbers `C`, `D`, `Z`, `W` from there), with the *Look* made visible.  The leader passes `-2/5`, and all followers but `f = 2` get targets by rule W.  The leader is stopped at `(-C 2, 0)`, goes
straight down and is stopped at the signal point of `f` for the rank `2` under `0`.  `f` *Looks* and obeys.  `f` passes its row under `Z = D 1 - D 2`, the leader goes sideways to the signal point of `f` for the rank `1` under `Z`, and the others come to `Z`.

## Status

`Run`, `Near f` and `Open` are as in `SevenOddSignal`.  `Run`: `0 < δ`, admitted run, `n = 7`, two colours or more, `palette` of size `2`, an `Entry` at `s`, `l` leads the middle column at `s`, `f ≠ l`, `f` not `Alone`.  `Near f`: from `s` to `t` `f` is at
most `1/10` lower than at `s`.  `Open`: the start is not `Over` from `s` to `t`.  `At` is: at `t` `f` *Looks*, `f` is on `v` or lower, the leader is on the signal point of `f` for the rank `k` (`1` or `2`) under `v`, and all other followers are good for `v`.
`Side` is: the leader rests, or `f` is on `v`, or some follower with a partner of its colour is on `v`.  `Fix` is the hypothesis on places of `SevenOddHeld`.  `Frame` is: `0 < δ`, admitted run, odd `n ≥ 5`, two colours or more, a frame at `s`, `l` leads.

| statement | status | hypotheses |
|---|---|---|
| `RisingBase.move`, `.settled`, `.close`, `.follow`, `.brk` | PROVED | `RisingBase`; `Fix` for `.settled`; for `.follow` a target not above the place; for `.brk` a break and a follower not above `v` |
| `RisingPin.srv` | PROVED | `RisingPin`, `Fix`, the leader not above `v` and not inside the circle; if `a` is on its row and the leader nearer than `2/5`, the leader at most `1/3` under `v` |
| `RisingShown.move`, `.foll_look`, `.lead_look`; `RisingOut.move`, `.foll_look`, `.lead_look` | PROVED | the state, `Fix`, one event; for a *Look* no complete break |
| `rising_ends` | PROVED | `Frame`, `RisingShown` or `RisingOut` at `s`, five epochs; **alternative in the conclusion**: `RisingServed`, only for the right rank |
| `rising_state` | PROVED | `Run`, `Near f`, `Open`, `At`, `RisingPin`; `a` on `v` or the leader does not go down; `Side` (if `a` is on its row, one of the last two cases of `Side`) |
| `rising_signal` | PROVED | `Run`, `Near f`, `Open`, `At`, `Side`, one follower `a`, not `l` or `f`, rests on `v`, five epochs from `t`; the alternative of `rising_ends` |
| `rising_rows` | PROVED | `Run`, `Near f`, `Open`, `At`, two followers, not `l` or `f`, rest on their rows for `v`, the target of the leader is not lower than its place, `f` or a follower with a partner is on `v`, five epochs; the same alternative |
| `rising_raised` | PROVED | `n = 7`, the colours `tint`, spacing `1`, `0 < δ ≤ 1/100`, `-1/10 ≤ p ≤ v ≤ -3/40` |
| `rising_flat_open` | PROVED | `Fix`, all followers on one height, the target of the leader nearer than `2/5`; the leader at least `1/3` out on this height, or two followers pending |
| `rising_none_rests`: "some other follower rests at a signal after an `Entry`" is **REFUTED** | PROVED | `n = 7`, the colours `hue`, spacing `1`, `0 < δ ≤ 1/100` |
| point 4 of `Signal` after an `Entry` | OPEN; not needed in `rising_signal` | |
| the end of the run if no other follower rests on `v` | OPEN except `rising_rows` | |
| `SevenOddLeft.LooseTwo` | OPEN, not attempted | |

**No search was run for this file.**  The statements are proved for every run, and the two runs are proved step by step.

## Open

1. No other follower rests on `v` at the signal, and not two on their rows.  After one epoch all but `f` have stopped, but the leader can by then serve under a lower level, as in `rising_none_rests`.
2. Two followers rest on their rows, nobody on `v`, and the leader goes down.  We do not know if this occurs; it is what is left of point 4.
3. `Side` fails: `f` is lower than `v`, the leader is on its way, and only a robot `Alone` is on `v`.  We do not know if this occurs.  In `raised_signal` the leader rests.
4. After `RisingServed` with other pending targets, also above their places.

The states follow `Shown` and `Ex` of `SevenOddSignal` and `SevenOddHeld`, whose lemmas are tied to bounds (`SevenOddHeld.Base`) under which nobody rises; so the lemmas on one event are proved again here for the weaker bounds.

Import closure: 150 files of `MobilityMatters`, this one included.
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

namespace SevenOddRising

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Srv Out)
open SevenSpanMid (rr row_eq rr_one Gd Mv)
open SevenMixed (Turn)
open SevenOddHeld (Fix Brk rad rad_eq rad_ge out_step lev gd_two lead_see event)

section grid

variable {n m k : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l f i j a b : Fin n} {z : ℝ × ℝ} {Ξ ρ v : ℝ}

/-- **Bounds, with followers that rise.**  As `SevenOddHeld.Base`, but a follower on `v` or higher can have a target above its place, up to `v + 1`; the lowest height is `v - κ - 1` for `κ` colours. -/
structure RisingBase (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop where
  lo : ∀ j, j ≠ l → v - (palette col).card - 1 ≤ (x j).2 ∧ v - (palette col).card - 1 ≤ (y j).2
  hi : ∀ j, j ≠ l → (x j).2 ≤ v + 1 ∧ (y j).2 ≤ v + 1
  up : ∀ j, j ≠ l → (y j).2 ≤ (x j).2 ∨ v ≤ (x j).2
  xl : v - 3 * (palette col).card - 3 ≤ (x l).2 ∧ (x l).2 ≤ v
  yl : v - 3 * (palette col).card - 3 ≤ (y l).2 ∧ (y l).2 ≤ v
  sd : 0 ≤ (x l).1 * (y l).1
  fa : 2 / 5 ≤ |(x l).1| → 2 / 5 ≤ |(y l).1|
  bk : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 → |(y l).1| < 2 / 5 ∨ ((y l).2 = (x l).2 ∧ ∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 1 / 10) ∨
    (|(y l).1| = 2 / 5 ∧ (y l).2 = (x l).2 ∧ (x l).2 ≤ v - (palette col).card - 1)

/-- **What fixes the level**: the follower `a`, not `l` or `f`, rests on `v`; or `a` and `b` rest on their rows for `v`. -/
def RisingPin (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (f a b : Fin n) : Prop :=
  a ≠ l ∧ a ≠ f ∧ y a = x a ∧ ((x a).2 = v ∨ ((x a).2 = rowOf col v a ∧ b ≠ l ∧ b ≠ f ∧ a ≠ b ∧ y b = x b ∧ (x b).2 = rowOf col v b))

/-- **The leader rests on the signal point of `f`** for the rank `k`, right or wrong, under `v`.  All other followers can have pending targets, also above their places; only `a` (or `a` and `b`) must rest. -/
structure RisingShown (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (f a b : Fin n) (k : ℕ) : Prop where
  ba : RisingBase col x y l v
  fl : f ≠ l
  pn : RisingPin col x y l v f a b
  rest : y l = x l
  k1 : 1 ≤ k
  k2 : k ≤ (palette col).card
  sg : x l = sig n (palette col).card 0 v (x f).1 k
  tg : row v k ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ v

/-- **The leader leaves the circle of the signals for ever**, after a signal for `f`. -/
structure RisingOut (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (f a b : Fin n) : Prop where
  ba : RisingBase col x y l v
  fl : f ≠ l
  pn : RisingPin col x y l v f a b
  o0 : (x l).1 ≠ 0
  ou : Out (x l) (y l) (fun _ : Fin n => False) x
  dx : 1 / 9 ≤ rad v (x l)
  dy : 1 / 9 < rad v (y l)
  ca : rad v (x l) = 1 / 9 → ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 v (x f).1 k
  dp : (x a).2 = rowOf col v a → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2

/-- **`f` is served**, as `SevenOddSignal.Answered`, but with the bounds `RisingBase`: a follower that is still on `v` can have a target above its place. -/
structure RisingServed (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (f : Fin n) : Prop where
  ba : RisingBase col x y l v
  srv : Srv col x l v
  good : ∀ j, j ≠ l → Gd col x v j
  rowf : (x f).2 = rowOf col v f
  stop : y f = x f
  rest : y l = x l
  sg : x l = signalFor col x 0 v f

/-! ### Bounds -/

theorem RisingBase.move (B : RisingBase col x y l v) (h : Mv x y x') : RisingBase col x' y l v := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have hle : |(x' l).1| ≤ |(x l).1| + β * (|(y l).1| - |(x l).1|) := by rw [e1]; exact SevenOddHeld.abs_mix b0 b1
  refine ⟨fun j hj => ⟨h.ge (B.lo j hj).1 (B.lo j hj).2, (B.lo j hj).2⟩, fun j hj => ⟨h.le (B.hi j hj).1 (B.hi j hj).2, (B.hi j hj).2⟩, fun j hj => ?_,
    ⟨h.ge B.xl.1 B.yl.1, h.le B.xl.2 B.yl.2⟩, B.yl, ?_, fun hx => ?_, fun hx => ?_⟩
  · rcases le_total (y j).2 (x j).2 with h' | h'
    · exact .inl (h.ge h' le_rfl)
    · rcases B.up j hj with h1 | h1
      · exact .inl (h.ge h1 le_rfl)
      · exact .inr (h.ge h1 (h1.trans h'))
  · rw [e1]
    nlinarith [mul_nonneg (sub_nonneg.2 b1) B.sd, mul_nonneg b0 (sq_nonneg (y l).1)]
  · by_contra hy
    rw [not_le] at hy
    have : |(x l).1| < 2 / 5 := not_le.1 fun h' => absurd (B.fa h') (not_le.2 hy)
    rcases b1.lt_or_eq with hb | hb
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 hy.le), mul_pos (sub_pos.2 hb) (sub_pos.2 this)]
    · rw [hb] at hle; linarith
  · have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
      by_contra hno
      push Not at hno
      obtain ⟨n1, n2⟩ := hno
      have hx := hx.resolve_right (not_le.2 n2)
      have p1 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at n1; linarith
      have p2 : (y l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at n2; linarith
      have hs : 0 < (x l).1 * (y l).1 := lt_of_le_of_ne B.sd (mul_ne_zero p1 p2).symm
      rw [e1, (SevenSpanOdd.mix_abs hs b0 b1).1] at hx
      rcases b0.eq_or_lt with h' | h'
      · rw [← h'] at hx; linarith
      · nlinarith
    have heq : (y l).2 = (x l).2 → (y l).2 = (x' l).2 := fun h' => by
      rw [hβ]; show _ = (x l).2 + β * ((y l).2 - (x l).2); rw [h']; ring
    rcases B.bk hx' with h1 | ⟨h1, j, hj, h3⟩ | ⟨h1, h3, h4⟩
    · exact .inl h1
    · refine .inr (.inl ⟨heq h1, j, hj, ?_⟩)
      rw [← heq h1, h1]
      exact lt_of_le_of_lt (h.le le_rfl ((B.up j hj).resolve_right fun h' => by linarith [B.xl.2])) h3
    · exact .inr (.inr ⟨h1, heq h3, by rw [← heq h3, h3]; exact h4⟩)

/-- **A complete break is settled.** -/
theorem RisingBase.settled (B : RisingBase col x y l v) (C : Fix col x y e l) (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [SevenSpanOdd.offs_mid] at h1
  have key : |(y l).1| = 2 / 5 ∧ (x l).2 ≤ v - (palette col).card - 1 := by
    rcases B.bk (.inl h1.le) with h' | ⟨-, j, hj, h'⟩ | ⟨h', -, h''⟩
    · exact absurd (B.fa h1.ge) (not_le.2 h')
    · have := h3 j (C.inn hj); linarith
    · exact ⟨h', h''⟩
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [SevenSpanOdd.offs_mid]; exact h1, by rw [SevenSpanOdd.offs_mid]; exact key.1⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  have := (B.lo f ((SevenSpanOdd.foll_iff C.ho C.hn C.hc C.hl).1 hf)).2
  linarith [key.2]

/-- All places and targets are near the level. -/
theorem RisingBase.close (B : RisingBase col x y l v) : SevenRow.Close (palette col).card x y v := fun i => by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rw [abs_le, abs_le]
  by_cases hi : i = l
  · rw [hi]
    obtain ⟨a1, a2⟩ := B.xl
    obtain ⟨b1, b2⟩ := B.yl
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨a1, a2⟩ := B.lo i hi
    obtain ⟨b1, b2⟩ := B.hi i hi
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A follower gets a new target, not above its place. -/
theorem RisingBase.follow (B : RisingBase col x y l v) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (h1 : v - (palette col).card - 1 ≤ (y' i).2)
    (h2 : (y' i).2 ≤ (x i).2) : RisingBase col x y' l v := by
  have hl := hy l hi.symm
  refine ⟨fun j hj => ⟨(B.lo j hj).1, ?_⟩, fun j hj => ⟨(B.hi j hj).1, ?_⟩, fun j hj => ?_, B.xl, by rw [hl]; exact B.yl, by rw [hl]; exact B.sd, by rw [hl]; exact B.fa,
    by rw [hl]; exact B.bk⟩ <;> by_cases h : j = i
  · rw [h]; exact h1
  · rw [hy j h]; exact (B.lo j hj).2
  · rw [h]; exact h2.trans (B.hi i hi).1
  · rw [hy j h]; exact (B.hi j hj).2
  · rw [h]; exact .inl h2
  · rw [hy j h]; exact B.up j hj

/-- The leader breaks. -/
theorem RisingBase.brk (B : RisingBase col x y l v) (ha : a ≠ l) (hav : (x a).2 ≤ v) (hy : ∀ j, j ≠ l → y' j = y j) (K : Brk col x l (y' l)) : RisingBase col x y' l v := by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have hg := K.ge (v - (palette col).card - 1) (fun j hj => (B.lo j hj).1) (by linarith [B.xl.1])
  refine ⟨fun j hj => by rw [hy j hj]; exact B.lo j hj, fun j hj => by rw [hy j hj]; exact B.hi j hj, fun j hj => by rw [hy j hj]; exact B.up j hj, B.xl,
    ⟨by linarith, K.le.trans B.xl.2⟩, ?_, fun hx => ?_, fun hx => ?_⟩
  · by_cases h0 : (x l).1 = 0
    · rw [h0, zero_mul]
    · exact (K.out h0).side.le
  · exact (K.out fun h0 => by rw [h0, abs_zero] at hx; linarith).far hx
  · rcases K.bk hx with h | h | ⟨h1, h2, h3⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h1, h2, by linarith [h3 a ha]⟩)

/-! ### The level -/

theorem RisingPin.gd (P : RisingPin col x y l v f a b) : Gd col x v a := P.2.2.2.imp_right And.left

theorem RisingPin.le (P : RisingPin col x y l v f a b) : (x a).2 ≤ v := SevenOddPrice.gd_le P.gd

theorem RisingPin.move (P : RisingPin col x y l v f a b) (h : Mv x y x') : RisingPin col x' y l v f a b := by
  obtain ⟨h1, h2, h3, h4⟩ := P
  have ea := h.fix h3
  refine ⟨h1, h2, by rw [ea]; exact h3, ?_⟩
  rcases h4 with h4 | ⟨h4, b1, b2, b3, b4, b5⟩
  · exact .inl (by rw [ea]; exact h4)
  · have eb := h.fix b4
    exact .inr ⟨by rw [ea]; exact h4, b1, b2, b3, by rw [eb]; exact b4, by rw [eb]; exact b5⟩

theorem RisingPin.look (P : RisingPin col x y l v f a b) (hy : ∀ j, j ≠ l → j ≠ f → y' j = y j) : RisingPin col x y' l v f a b := by
  obtain ⟨h1, h2, h3, h4⟩ := P
  refine ⟨h1, h2, by rw [hy a h1 h2]; exact h3, h4.imp_right fun ⟨h4, b1, b2, b3, b4, b5⟩ => ⟨h4, b1, b2, b3, by rw [hy b b1 b2]; exact b4, b5⟩⟩

/-- **The level of a service is `v`, if the leader is not inside the circle of the signals for `v`.**  One resting follower on `v` is enough: it cannot be the one that is called, because the circle of a higher level is inside that of `v` below `v`. -/
theorem RisingPin.srv (P : RisingPin col x y l v f a b) (C : Fix col x y e l) (hv : (x l).2 ≤ v) (hd : 1 / 9 ≤ rad v (x l))
    (h4 : (x a).2 = rowOf col v a → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2) (hS : Srv col x l Ξ) :
    Ξ = v ∧ ∃ q, q ≠ l ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t := by
  obtain ⟨al, -, -, h | ⟨h, bl, -, ab, -, hb⟩⟩ := P
  swap
  · exact C.srv_lev al bl ab (.inr h) (.inr hb) hS hv fun _ => h4 h
  obtain ⟨q, hql, ⟨t, t0, t1, ht⟩, -, hf⟩ := hS
  obtain ⟨-, r1, r2, r3⟩ := C.ray hql t0 t1 ht
  have key : Ξ = v := by
    rcases or_assoc.2 (hf a al) with h' | ⟨-, h2, h3⟩
    · exact lev (.inl h) h' r1 r2 hv fun h' => h4 h' (by linarith)
    · exfalso
      obtain ⟨c1, c2, -⟩ := C.facts (p := x l) (Ξ := Ξ) al (rk_pos (mem_palette col a)) (rk_le _ _) h3
      rw [h] at h2
      unfold rad at c1 hd
      nlinarith [mul_pos (sub_pos.2 h2) (show 0 < Ξ + v - 2 * (x l).2 by linarith)]
  subst key
  exact ⟨rfl, q, hql, t, t0, t1, ht⟩

/-! ### The leader rests on the signal point -/

/-- A move keeps the state. -/
theorem RisingShown.move (S : RisingShown col x y l v f a b k) (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) :
    RisingShown col x' y l v f a b k ∧ ∀ j, y j = x j → y j = x' j := by
  refine ⟨⟨S.ba.move h, S.fl, S.pn.move h, by rw [h.fix S.rest]; exact S.rest, S.k1, S.k2, ?_, S.tg.1, h.ge S.tg.2.1 le_rfl, h.le S.tg.2.2 (S.tg.2.1.trans S.tg.2.2)⟩,
    fun j hj => by rw [h.fix hj]; exact hj⟩
  rw [h.fix S.rest, C.same C' S.fl]; exact S.sg

/-- **A follower looks**: only `f` can get a new target, not below the row of the signal. -/
theorem RisingShown.foll_look (S : RisingShown col x y l v f a b k) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) : RisingShown col x y' l v f a b k ∧ ∀ j, j ≠ f → y j = x j → y' j = x j := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := C.facts S.fl S.k1 S.k2 S.sg
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl s4 hi hW hL with h | ⟨Ξ, k', k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, h, hyi]
      · exact hy j hj
    rw [this]; exact ⟨S, fun _ _ h => h⟩
  obtain ⟨c1, c2, c3, -, -⟩ := C.facts hi k1 k2 k3
  obtain ⟨rfl, hkk⟩ := C.dec hi S.fl k1 k2 S.k1 S.k2 k3 S.sg
  subst hkk
  have hv : Ξ = v := lev S.pn.gd (hG a S.pn.1 S.pn.2.1) c3.le c2.le S.ba.xl.2 fun _ => s3.le
  subst hv
  have hk : (k' : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  exact ⟨⟨S.ba.follow hi hy (by unfold row at z2; linarith) z3, hi, S.pn.look fun j _ hj => hy j hj, by rw [hy l hi.symm]; exact S.rest, k1, k2, k3, z2, z3, r2⟩,
    fun j hj h => by rw [hy j hj]; exact h⟩

/-- **The leader looks**: it stays; or it leaves the circle of the signals for ever; or `f` is served, and `k` is its right rank. -/
theorem RisingShown.lead_look (S : RisingShown col x y l v f a b k) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) :
    y' = y ∨ RisingOut col x y' l v f a b ∨ (k = rr col f ∧ RisingServed col x y l v f) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := C.facts S.fl S.k1 S.k2 S.sg
  have al := S.pn.1
  by_cases hz : y' l = x l
  · refine .inl (funext fun j => ?_)
    by_cases hj : j = l
    · rw [hj, hz, S.rest]
    · exact hy j hj
  right
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, V, h1, h2, h3⟩ | K | ⟨hSnd, hSd⟩
  · exact (C.no_home hW al S.pn.gd S.ba.xl.2 (fun _ _ => c3.le) h0 h1 h2 h3).elim
  · left
    have hO : Out (x l) (y' l) (fun _ : Fin n => False) x := (K.out c4).mono fun _ h => h.elim
    refine ⟨S.ba.brk al S.pn.le hy K, S.fl, S.pn.look fun j hj _ => hy j hj, c4, hO, c1.ge, not_le.1 fun h => hz (rad_eq hO c2 c1 h),
      fun _ => ⟨k, S.k1, S.k2, S.sg⟩, fun hd _ => ⟨c3.le, ?_⟩⟩
    have : ¬ (y' l).2 < (x l).2 := fun h => by
      have h1 := K.dn (by linarith) h a al
      rw [row_eq] at hd
      linarith [rr_one col a]
    linarith [not_lt.1 this]
  · right
    obtain ⟨-, Ξ, hS⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl c4 hSnd
    obtain ⟨hv, q, hq, t, t0, t1, ht⟩ := S.pn.srv C S.ba.xl.2 c1.ge (fun _ _ => c3.le) hS
    subst hv
    obtain ⟨hgd, hSd⟩ := hSd.resolve_left hz
    have hg := hgd Ξ c4 hS
    have one : ∀ {t : ℝ}, 0 ≤ t → rad Ξ (x l) = t ^ 2 / 9 → t = 1 := fun {t} t0 h => by
      rw [c1] at h; nlinarith
    have e1 : t = 1 := one t0 (C.ray hq t0 t1 ht).1
    rw [e1, onWay_one] at ht
    obtain ⟨rfl, hk⟩ := C.dec S.fl hq S.k1 S.k2 (rk_pos (mem_palette col q)) (rk_le _ _) S.sg ht
    have hrow : (x f).2 = rowOf col Ξ f := by
      rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ', hG, β, b0, b1, h⟩
      · exact (SevenSpanMid.pat_good C.ho C.hn C.h2 C.tw C.hc C.hl hP hg).2 f S.fl
      obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
      obtain rfl := gd_two (hg p hp) (hg p' hp') (hG p hp) (hG p' hp') hne
      rcases h with ⟨h1, -⟩ | ⟨-, g, hg', s, s0, h1, h3⟩ | ⟨h1, -⟩
      · exact absurd h1 c4
      · exfalso
        have es : s = 1 := one s0.le (SevenOddPrice.ray_rad C hg' h1)
        rw [es, onWay_one] at h1
        refine hz ?_
        rw [h3, ← h1]
        unfold partWay; exact Prod.ext (by simp only; ring) (by simp only; ring)
      · exact h1 f S.fl c4 ht
    refine ⟨hk, S.ba, hS, hg, hrow, Prod.ext (C.yx S.fl) (le_antisymm S.tg.2.1 ?_), S.rest, ht⟩
    have := S.tg.1
    rw [hk] at this
    rw [hrow]; exact this

/-! ### The leader has left -/

/-- **A move keeps the state**; from outside the circle a robot at rest stays at rest. -/
theorem RisingOut.move (E : RisingOut col x y l v f a b) (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) :
    RisingOut col x' y l v f a b ∧ SevenOddHeld.Kept x y x' y l v := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have hs := out_step (x := x) E.ou b0 b1
  rw [← hβ] at hs
  have hm := E.ou.move b0 b1
  rw [← hβ] at hm
  have hr := rad_ge hs E.ba.xl.2
  refine ⟨⟨E.ba.move h, E.fl, E.pn.move h, fun h' => ?_, hm.mono fun _ h => h.elim, ?_, E.dy, fun h' => ?_, fun hd hlt => ?_⟩,
    fun h' => ⟨?_, fun j _ hj => by rw [h.fix hj]; exact hj⟩⟩
  · have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
  · rcases hr with hr | hr
    · exact E.dx.trans hr
    · linarith
  · have h1 : rad v (x l) = 1 / 9 := by
      rcases hr with hr | hr
      · exact le_antisymm (hr.trans h'.le) E.dx
      · linarith
    obtain ⟨k, k1, k2, k3⟩ := E.ca h1
    have hx := rad_eq hs (C.facts E.fl k1 k2 k3).2.1 h1 h'.le
    exact ⟨k, k1, k2, by rw [hx, C.same C' E.fl]; exact k3⟩
  · rw [h.fix E.pn.2.2.1] at hd
    obtain ⟨p1, p2⟩ := E.dp hd (by rw [hβ] at hlt; exact ((E.ou.way b0 b1).1 hlt).1)
    exact ⟨h.ge p1 p2, p2⟩
  · rcases hr with hr | hr
    · exact h'.trans_le hr
    · linarith

/-- **A follower looks.**  Only the call of `f` can be repeated, and only from the signal point. -/
theorem RisingOut.foll_look (E : RisingOut col x y l v f a b) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) : RisingOut col x y' l v f a b ∧ SevenOddHeld.Kept x y x y' l v := by
  have hyl : y' l = y l := hy l hi.symm
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl E.o0 hi hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, h, hyi]
      · exact hy j hj
    rw [this]; exact ⟨E, fun h => ⟨h, fun _ _ h => h⟩⟩
  obtain ⟨c1, c2, c3, -, c5⟩ := C.facts hi k1 k2 k3
  -- the level of the signal is `v`
  have hle : Ξ ≤ v ∨ v < Ξ := le_or_gt _ _
  obtain rfl : Ξ = v := by
    by_cases h : a = i
    swap
    · exact lev E.pn.gd (hG a E.pn.1 h) c3.le c2.le E.ba.xl.2 fun h => (E.dp h (by linarith)).1
    subst h
    obtain ⟨-, -, -, h | ⟨h, bl, -, ab, -, hb⟩⟩ := id E.pn
    · rcases hle with hle | hle
      · exact le_antisymm hle (h ▸ r2)
      · exfalso
        have hd := E.dx
        unfold rad at c1 hd
        nlinarith [mul_pos (sub_pos.2 hle) (show 0 < Ξ + v - 2 * (x l).2 by linarith [E.ba.xl.2])]
    · exact lev (.inr hb) (hG b bl ab.symm) c3.le c2.le E.ba.xl.2 fun _ => (E.dp h (by linarith)).1
  obtain ⟨k', k1', k2', k3'⟩ := E.ca c1
  obtain ⟨rfl, -⟩ := C.dec hi E.fl k1 k2 k1' k2' k3 k3'
  have hk : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  exact ⟨⟨E.ba.follow hi hy (by unfold row at z2; linarith) z3, E.fl, E.pn.look fun j _ hj => hy j hj, E.o0, by rw [hyl]; exact E.ou, E.dx, by rw [hyl]; exact E.dy, E.ca,
    by rw [hyl]; exact E.dp⟩, fun h => absurd c1 h.ne'⟩

/-- **The leader looks.**  It is outside the circle, so its view is not good. -/
theorem RisingOut.lead_look (E : RisingOut col x y l v f a b) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) : RisingOut col x y' l v f a b ∧ SevenOddHeld.Kept x y x y' l v := by
  have hd : 1 / 9 < rad v (x l) := by rw [← hyl]; exact E.dy
  have al := E.pn.1
  have dpa : (x a).2 = rowOf col v a → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 := fun h hlt => (E.dp h hlt).1
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, V, h1, h2, h3⟩ | K | ⟨hSnd, -⟩
  · exact (C.no_home hW al E.pn.gd E.ba.xl.2 dpa h0 h1 h2 h3).elim
  · have hO : Out (x l) (y' l) (fun _ : Fin n => False) x := (K.out E.o0).mono fun _ h => h.elim
    refine ⟨⟨E.ba.brk al E.pn.le hy K, E.fl, E.pn.look fun j hj _ => hy j hj, E.o0, hO, E.dx, ?_, E.ca, fun h hlt => ⟨dpa h hlt, ?_⟩⟩,
      fun h => ⟨h, fun j hj h => by rw [hy j hj]; exact h⟩⟩
    · rcases rad_ge hO E.ba.xl.2 with h | h <;> linarith
    · have : ¬ (y' l).2 < (x l).2 := fun h' => by
        have h1 := K.dn hlt h' a al
        have h3 := dpa h hlt
        rw [row_eq] at h
        linarith [rr_one col a, h3]
      linarith [not_lt.1 this, dpa h hlt]
  · exfalso
    obtain ⟨-, Ξ, hS⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl E.o0 hSnd
    obtain ⟨rfl, q, hq, t, t0, t1, ht⟩ := E.pn.srv C E.ba.xl.2 E.dx dpa hS
    have := (C.ray hq t0 t1 ht).1
    nlinarith

end grid

section runs

open SevenReturns (Stay)
open SevenQuiet (looks_in)
open SevenOddHeld (look_turn)
open SevenOddEnter (Entry entry_shape Soon rests_of_units near_of_close)
open SevenOddPrice (entry_fix)
open SevenOddCalm (Alone)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c v : ℝ} {l f g a b : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n} {k s t u T : ℕ}

/-- The state at time `t` is `RisingShown`. -/
abbrev RisingShownAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l f a b : Fin w.1.n) (k t : ℕ) : Prop :=
  RisingShown w.1.col (plc r α c t) (tgt r α c t) l v f a b k

/-- The state at time `t` is `RisingOut`. -/
abbrev RisingOutAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l f a b : Fin w.1.n) (t : ℕ) : Prop :=
  RisingOut w.1.col (plc r α c t) (tgt r α c t) l v f a b

/-- The state at time `t` is `RisingServed`. -/
abbrev RisingServedAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l f : Fin w.1.n) (t : ℕ) : Prop :=
  RisingServed w.1.col (plc r α c t) (tgt r α c t) l v f

/-- A run after the time `s` that is not over and never at rest up to the time `T`, as long as the bounds hold (`SevenOddHeld.Going` with `RisingBase`). -/
structure RisingRun (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (s T : ℕ) : Prop where
  pos : 0 < δ
  adm : EAdmitted (axesAt δ) w.1 r
  n5 : 5 ≤ w.1.n
  two : ∃ i j, w.1.col i ≠ w.1.col j
  stay : ∀ t ≥ s, Stay r α c e t
  fix : ∀ t ≥ s, Fix w.1.col (plc r α c t) (tgt r α c t) e l
  goes : ∀ t, s ≤ t → t ≤ T → RisingBase w.1.col (plc r α c t) (tgt r α c t) l v →
    tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h

theorem rising_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hno : ¬ Soon r α c (v * α) s T) : ∃ e, RisingRun r α c v e l s T := by
  obtain ⟨hα, e, he⟩ := id hFr
  have hst : Stay r α c e s := ⟨hα, he⟩
  have st : ∀ t ≥ s, Stay r α c e t := SevenReturns.stay_run hr hn h2 hst
  have C : ∀ t ≥ s, Fix w.1.col (plc r α c t) (tgt r α c t) e l := fun t ht =>
    ⟨ho, hn, h2, w.2.2.2, fun j => ((st t ht).2 j).1, fun j => ((st t ht).2 j).2, SevenReturns.lead_same hn hst (st t ht) hl⟩
  refine ⟨e, hδ, hr, hn, h2, st, C, fun t t1 t2 B => ?_⟩
  have hN := near_of_close (r := r) hα B.close
  exact ⟨fun h => hno ⟨t, t1, t2, .inr (rests_of_units (c := c) ho hα h), hN⟩, fun h => hno ⟨t, t1, t2, .inl (.inr (.inl (B.settled (C t t1) h))), hN⟩⟩

namespace RisingRun

variable (G : RisingRun r α c v e l s T)
include G

/-- **One event** while the leader rests on the signal point. -/
theorem shown_step (ht : s ≤ t) (hT : t ≤ T) (S : RisingShownAt r α c v l f a b k t) :
    (RisingShownAt r α c v l f a b k (t + 1) ∧ ∀ j, j ≠ f → tgt r α c t j = plc r α c t j → tgt r α c (t + 1) j = plc r α c (t + 1) j) ∨
      RisingOutAt r α c v l f a b (t + 1) ∨ (k = rr w.1.col f ∧ RisingServedAt r α c v l f t) := by
  have C := G.fix t ht
  have C' := G.fix (t + 1) (by omega)
  obtain ⟨-, hW⟩ := G.goes t ht hT S.ba
  unfold RisingShownAt RisingOutAt
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · rw [h1] at C' ⊢
    obtain ⟨h, h'⟩ := S.move C h3 C'
    exact .inl ⟨h, fun j _ => h' j⟩
  · rw [h3]
    by_cases hi : i = l
    · subst hi
      rcases S.lead_look C hW h4 hT with h | h | h
      · rw [h]; exact .inl ⟨S, fun _ _ h => h⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · obtain ⟨Q, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
      exact .inl (S.foll_look C hW hi h1 h4 ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩)

/-- **One event** after the leader has left. -/
theorem out_step (ht : s ≤ t) (hT : t ≤ T) (E : RisingOutAt r α c v l f a b t) :
    RisingOutAt r α c v l f a b (t + 1) ∧ SevenOddHeld.Kept (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) l v := by
  have C := G.fix t ht
  have C' := G.fix (t + 1) (by omega)
  obtain ⟨-, hW⟩ := G.goes t ht hT E.ba
  unfold RisingOutAt
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · rw [h1] at C' ⊢
    exact E.move C h3 C'
  · rw [h3]
    by_cases hi : i = l
    · subst hi; exact E.lead_look C hW h1 h4 hT
    · obtain ⟨Q, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
      exact E.foll_look C hW hi h1 h4 ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩

theorem out_run (ht : s ≤ t) (E : RisingOutAt r α c v l f a b t) (hu : t ≤ u) (hT : u ≤ T) : RisingOutAt r α c v l f a b u := by
  induction u, hu using Nat.le_induction with
  | base => exact E
  | succ u hu ih => exact (G.out_step (by omega) (by omega) (ih (by omega))).1

/-- From outside the circle, robots at rest stay at rest. -/
theorem far_run (ht : s ≤ t) (E : RisingOutAt r α c v l f a b t) (h : 1 / 9 < rad v (plc r α c t l)) (hu : t ≤ u) (hT : u ≤ T) :
    1 / 9 < rad v (plc r α c u l) ∧ ∀ j, j ≠ l → tgt r α c t j = plc r α c t j → tgt r α c u j = plc r α c u j := by
  induction u, hu using Nat.le_induction with
  | base => exact ⟨h, fun _ _ h => h⟩
  | succ u hu ih =>
    obtain ⟨h1, h3⟩ := ih (by omega)
    obtain ⟨h4, h5⟩ := (G.out_step (by omega) (by omega) (G.out_run ht E hu (by omega))).2 h1
    exact ⟨h4, fun j hj h => h5 j hj (h3 j hj h)⟩

theorem rest (ht : s ≤ t) {i : Fin w.1.n} (h : r.Looks t i) : tgt r α c t i = plc r α c t i := (look_turn G.pos G.adm G.n5 G.two (G.stay _ ht) h).1

/-- **After the leader has left, fewer than three epochs are left.** -/
theorem out_short (ht : s ≤ t) (E : RisingOutAt r α c v l f a b t) (hE : r.EpochsBetween 3 t T) : False := by
  obtain ⟨u1, e1, hE⟩ := epochs_add 1 (b := 2) hE
  obtain ⟨u2, e2, e3⟩ := epochs_add 1 (b := 1) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  obtain ⟨t1, x1, x2, x3⟩ := looks_in e1 l
  have E1 := G.out_run ht E x1 (by omega)
  have far1 : 1 / 9 < rad v (plc r α c t1 l) := by rw [← G.rest (by omega) x3]; exact E1.dy
  have h5 : ∀ i, i ≠ l → tgt r α c u2 i = plc r α c u2 i := fun i hi => by
    obtain ⟨t2, z1, z2, z3⟩ := looks_in e2 i
    have E2 := G.out_run (by omega) E1 (u := t2) (by omega) (by omega)
    exact (G.far_run (by omega) E2 (G.far_run (by omega) E1 far1 (by omega) (by omega)).1 z2.le (by omega)).2 i hi (G.rest (by omega) z3)
  obtain ⟨t3, z1, z2, z3⟩ := looks_in e3 l
  have E2 := G.out_run (by omega) E1 (u := u2) (by omega) (by omega)
  have E3 := G.out_run (by omega) E2 z1 (by omega)
  have f3 := (G.far_run (by omega) E2 (G.far_run (by omega) E1 far1 (by omega) (by omega)).1 z1 (by omega)).2
  refine (G.goes t3 (by omega) (by omega) E3.ba).1 (funext fun i => ?_)
  by_cases hi : i = l
  · rw [hi]; exact G.rest (by omega) z3
  · exact f3 i hi (h5 i hi)

end RisingRun

/-- **From a signal to `f`, right or wrong, while other followers rise, fall or rest, any odd `n ≥ 5` and any number of colours: within five epochs the start is over or all robots rest, or `f` is served**, and then the signal was for its right
rank. -/
theorem rising_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (H : RisingShownAt r α c v l f a b k s ∨ RisingOutAt r α c v l f a b s)
    (hE : r.EpochsBetween 5 s T) :
    Soon r α c (v * α) s T ∨ (k = rr w.1.col f ∧ ∃ t, s ≤ t ∧ t ≤ T ∧ RisingServedAt r α c v l f t ∧ tgt r α c t ≠ plc r α c t) := by
  by_contra hno
  push Not at hno
  obtain ⟨hno, hA⟩ := hno
  obtain ⟨e, G⟩ := rising_of hδ hr ho hn h2 hFr hl hno
  have hA : ∀ t, s ≤ t → t ≤ T → ¬ (k = rr w.1.col f ∧ RisingServedAt r α c v l f t) := fun t t1 t2 ⟨h1, h3⟩ =>
    (G.goes t t1 t2 h3.ba).1 (hA h1 t t1 t2 h3)
  obtain ⟨u1, e1, hE⟩ := epochs_add 1 (b := 4) hE
  obtain ⟨u2, e2, e3⟩ := epochs_add 1 (b := 3) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have step : ∀ t, s ≤ t → t ≤ T → RisingShownAt r α c v l f a b k t ∨ RisingOutAt r α c v l f a b t := fun t h1 h3 => by
    induction t, h1 using Nat.le_induction with
    | base => exact H
    | succ t h1 ih =>
      rcases ih (by omega) with h | h
      · rcases G.shown_step h1 (by omega) h with h | h | h
        · exact .inl h.1
        · exact .inr h
        · exact absurd h (hA t h1 (by omega))
      · exact .inr (G.out_step h1 (by omega) h).1
  -- a robot at rest stays at rest, except `f`
  have keep : ∀ {j t}, j ≠ f → s ≤ t → tgt r α c t j = plc r α c t j → ∀ u, t ≤ u → u ≤ T →
      tgt r α c u j = plc r α c u j ∨ RisingOutAt r α c v l f a b u := fun {j t} hj ht h u hu hT => by
    induction u, hu using Nat.le_induction with
    | base => exact .inl h
    | succ u hu ih =>
      rcases ih (by omega) with h | h
      · rcases step u (by omega) (by omega) with S | E
        · rcases G.shown_step (by omega) (by omega) S with h' | h' | h'
          · exact .inl (h'.2 j hj h)
          · exact .inr h'
          · exact absurd h' (hA u (by omega) (by omega))
        · exact .inr (G.out_step (by omega) (by omega) E).1
      · exact .inr (G.out_step (by omega) (by omega) h).1
  obtain ⟨d, d1, d2, d3⟩ := looks_in e2 f
  have hd : RisingOutAt r α c v l f a b d := by
    by_contra hx
    have hS := (step d (by omega) (by omega)).resolve_right hx
    refine (G.goes d (by omega) (by omega) hS.ba).1 (funext fun j => ?_)
    by_cases hj : j = f
    · rw [hj]; exact G.rest (by omega) d3
    · obtain ⟨t1, x1, x2, x3⟩ := looks_in e1 j
      exact (keep hj x1 (G.rest x1 x3) d (by omega) (by omega)).resolve_right hx
  exact G.out_short (by omega) (G.out_run (by omega) hd d2.le (by omega)) e3

/-- **After an entry, a signal for the waiting follower `f` gives the state `RisingShown`, or `RisingOut` if the leader is on its way outwards**, whatever the other followers do, if the level is fixed (`hH`). -/
theorem rising_state (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (st : s ≤ t)
    (hB : ∀ u, s ≤ u → u ≤ t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u) (hL : r.Looks t f)
    (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 k)
    (hgd : ∀ j, j ≠ l → j ≠ f → Gd w.1.col (plc r α c t) v j) (hx : (plc r α c t f).2 ≤ v)
    (hP : RisingPin w.1.col (plc r α c t) (tgt r α c t) l v f a b)
    (hH : (plc r α c t a).2 = v ∨ (plc r α c t l).2 ≤ (tgt r α c t l).2)
    (hw : (tgt r α c t l = plc r α c t l ∧ (plc r α c t a).2 = v) ∨ (plc r α c t f).2 = v ∨ ∃ g, g ≠ l ∧ ¬ Alone w.1.col l g ∧ (plc r α c t g).2 = v) :
    RisingShownAt r α c v l f a b k t ∨ RisingOutAt r α c v l f a b t := by
  have ho : Odd w.1.n := by rw [h7]; decide
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  have F := (C t st).2
  have hB' := fun u (u1 : s ≤ u) (u2 : u < t) => hB u u1 u2.le
  have hO' := fun u (u1 : s ≤ u) (u2 : u < t) => hO u u1 u2.le
  have P := SevenOddWait.pre_run hδ hr h7 h2 hκ hE hl hf st hB' fun u u1 u2 =>
    SevenOddWait.wait_high hδ hr h7 h2 hκ hE hl hf u1 (fun u' a1 a2 => hB u' a1 (by omega)) fun u' a1 a2 => hO u' a1 (by omega)
  have I := SevenOddCalm.inv_run hδ hr h7 h2 hκ hE hl hf st hB'
  have rf : tgt r α c t f = plc r α c t f := (look_turn hδ hr hn h2 (C t st).1 hL).1
  have hK : ((palette w.1.col).card : ℝ) = 2 := by rw [hκ]; norm_num
  have k2' : k ≤ (palette w.1.col).card := by rw [hκ]; exact k2
  obtain ⟨c1, c2, c3, c4, c5⟩ := F.facts hf k1 k2' hs
  have hR : v ≤ (plc r α c s f).2 := by
    rcases hw with ⟨-, h⟩ | h | ⟨g, g1, -, h⟩
    · rw [← h]; exact (I.top a hP.1).1
    · rw [← h]; exact (I.top f hf).1
    · rw [← h]; exact (I.top g g1).1
  have hR' : (plc r α c s f).2 - 1 / 10 ≤ v := by linarith [hB t st le_rfl]
  have xl : v - 3 * (palette w.1.col).card - 3 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ v := by rw [hK]; constructor <;> linarith
  -- a follower that rises is on `v`
  have up : ∀ j, j ≠ l → (tgt r α c t j).2 ≤ (plc r α c t j).2 ∨ v ≤ (plc r α c t j).2 := fun j hj => by
    by_cases h : j = f
    · rw [h, rf]; exact .inl le_rfl
    refine (P.up j hj).imp_right fun h' => ?_
    rcases hgd j hj h with h3 | h3
    · exact h3.ge
    · rw [row_eq] at h3; linarith [rr_one w.1.col j]
  have lo : ∀ j, j ≠ l → v - (palette w.1.col).card - 1 ≤ (plc r α c t j).2 ∧ v - (palette w.1.col).card - 1 ≤ (tgt r α c t j).2 := fun j hj => by
    have := P.floor j hj
    rw [hK]; constructor <;> linarith [this.1, this.2]
  have hi : ∀ j, j ≠ l → (plc r α c t j).2 ≤ v + 1 ∧ (tgt r α c t j).2 ≤ v + 1 := fun j hj => by
    have := I.top j hj
    constructor <;> linarith [this.1, this.2]
  by_cases rest : tgt r α c t l = plc r α c t l
  · left
    refine ⟨⟨lo, hi, up, xl, by rw [rest]; exact xl, by rw [rest]; exact mul_self_nonneg _, fun h => by rw [rest]; exact h, fun _ => .inl (by rw [rest]; linarith)⟩,
      hf, hP, rest, k1, k2', hs, ?_, by rw [rf], hx⟩
    have : (1 : ℝ) ≤ k := by exact_mod_cast k1
    rw [rf]; unfold row; linarith [hB t st le_rfl]
  right
  -- the leader goes outwards and not up
  obtain ⟨hO1, hO2⟩ : Out (plc r α c t l) (tgt r α c t l) (fun _ : Fin w.1.n => False) (plc r α c t) ∧ (tgt r α c t l).2 ≤ (plc r α c t l).2 := by
    rcases hw with ⟨h, -⟩ | h | ⟨g, g1, g2, h⟩
    · exact absurd h rest
    · exact ((SevenOddSignal.course_run hδ hr h7 h2 hκ hE hl hf ha st hB').signal F hf k1 k2' (by rw [h]; exact hs)).resolve_left rest
    · have esf : (plc r α c s g).2 = (plc r α c s f).2 := by
        show (r.posAt s g 1 - 0) / α = (r.posAt s f 1 - 0) / α
        rw [(entry_shape ho hn hE.framed hE.row hl).1 g f]
      have hG : ∀ u, s ≤ u → u < t → (plc r α c s g).2 ≤ (plc r α c u g).2 + 1 / 10 := fun u u1 u2 => by
        have h1 := SevenOddPended.not_up hδ hr h7 h2 hκ hE hl hf ha g1 g2 st hB' hO' u u1 u2.le
        rw [esf]; linarith
      exact ((SevenOddPended.road_run hδ hr h7 h2 hκ hE hl hf ha g1 g2 st hB' hG).signal F hf k1 k2' (by rw [h]; exact hs) (by rw [h]; linarith [hB t st le_rfl])).resolve_left rest
  have yl : v - 3 * (palette w.1.col).card - 3 ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ v := by
    have := P.deep.2
    rw [hK]; constructor <;> linarith
  have bk : |(tgt r α c t l).1| < 2 / 5 ∨ ((tgt r α c t l).2 = (plc r α c t l).2 ∧ ∃ j, j ≠ l ∧ (plc r α c t j).2 < (plc r α c t l).2 - 1 / 10) := by
    rcases P.stage with ⟨p1, -⟩ | ⟨⟨-, p1⟩, -, p3⟩ | ⟨p1, j, hj, p2, -⟩ | ⟨-, -, p1⟩ | ⟨p1, -⟩
    · linarith
    · rcases p1.lt_or_eq with h | h
      · exact .inl h
      · linarith [p3 h]
    · exact .inr ⟨p1, j, hj, p2⟩
    · linarith
    · linarith
  refine ⟨⟨lo, hi, up, xl, yl, hO1.side.le, fun h => by linarith, fun _ => bk.imp_right .inl⟩, hf, hP, c4, hO1, c1.ge, not_le.1 fun h => rest (rad_eq hO1 c2 c1 h),
    fun _ => ⟨k, k1, k2', hs⟩, fun h _ => ⟨c3.le, ?_⟩⟩
  rcases hH with h' | h'
  · rw [h', row_eq] at h; linarith [rr_one w.1.col a]
  · linarith

/-- **After an entry, a signal for `f` while other followers rise** (seven robots, two colours).  See the docstring of this file for the hypotheses. -/
theorem rising_signal (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (st : s ≤ t)
    (hB : ∀ u, s ≤ u → u ≤ t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u) (hL : r.Looks t f)
    (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 k)
    (hgd : ∀ j, j ≠ l → j ≠ f → Gd w.1.col (plc r α c t) v j) (hx : (plc r α c t f).2 ≤ v)
    (al : a ≠ l) (af : a ≠ f) (ra : tgt r α c t a = plc r α c t a) (hav : (plc r α c t a).2 = v)
    (hw : tgt r α c t l = plc r α c t l ∨ (plc r α c t f).2 = v ∨ ∃ g, g ≠ l ∧ ¬ Alone w.1.col l g ∧ (plc r α c t g).2 = v)
    (hT : r.EpochsBetween 5 t T) :
    Soon r α c (v * α) t T ∨ (k = rr w.1.col f ∧ ∃ t', t ≤ t' ∧ t' ≤ T ∧ RisingServedAt r α c v l f t' ∧ tgt r α c t' ≠ plc r α c t') := by
  have ho : Odd w.1.n := by rw [h7]; decide
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  exact rising_ends hδ hr ho hn h2 (C t st).1.framed (C t st).2.hl
    (rising_state (b := a) hδ hr h7 h2 hκ hE hl hf ha st hB hO hL k1 k2 hs hgd hx ⟨al, af, ra, .inl hav⟩ (.inl hav) (hw.imp_left fun h => ⟨h, hav⟩)) hT

/-- **The same with two followers at rest on their rows**, and nobody at rest on `v`, if the leader does not go down. -/
theorem rising_rows (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (st : s ≤ t)
    (hB : ∀ u, s ≤ u → u ≤ t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u) (hL : r.Looks t f)
    (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 k)
    (hgd : ∀ j, j ≠ l → j ≠ f → Gd w.1.col (plc r α c t) v j) (hx : (plc r α c t f).2 ≤ v)
    (al : a ≠ l) (bl : b ≠ l) (af : a ≠ f) (bf : b ≠ f) (ab : a ≠ b) (ra : tgt r α c t a = plc r α c t a) (rb : tgt r α c t b = plc r α c t b)
    (hda : (plc r α c t a).2 = rowOf w.1.col v a) (hdb : (plc r α c t b).2 = rowOf w.1.col v b) (hup : (plc r α c t l).2 ≤ (tgt r α c t l).2)
    (hw : (plc r α c t f).2 = v ∨ ∃ g, g ≠ l ∧ ¬ Alone w.1.col l g ∧ (plc r α c t g).2 = v) (hT : r.EpochsBetween 5 t T) :
    Soon r α c (v * α) t T ∨ (k = rr w.1.col f ∧ ∃ t', t ≤ t' ∧ t' ≤ T ∧ RisingServedAt r α c v l f t' ∧ tgt r α c t' ≠ plc r α c t') := by
  have ho : Odd w.1.n := by rw [h7]; decide
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  exact rising_ends hδ hr ho hn h2 (C t st).1.framed (C t st).2.hl
    (rising_state hδ hr h7 h2 hκ hE hl hf ha st hB hO hL k1 k2 hs hgd hx ⟨al, af, ra, .inr ⟨hda, bl, bf, ab, rb, hdb⟩⟩ (.inr hup) (.inr hw)) hT

end runs

/-! ## The run of `SevenOddPended.raised_signal` -/

section raised

open SevenOddEnter (Entry Soon)
open SevenOddLoose (Run World)
open SevenOddEntry (seven first first_inj)
open SevenOddPended (tint tint_twice tint_two raised_signal)
open SevenOddCalm (Alone)

variable {δ p v : ℝ}

/-- **The run of `raised_signal` satisfies the hypotheses of `rising_signal`, and ends.**  From the time `t` at which `f = 4` obeys the wrong signal while robot `2` has a target above its place, the start is over or all robots rest within five
epochs; and five epochs do pass. -/
theorem rising_raised (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) (hp : -(1 / 10) ≤ p) (hpv : p ≤ v) (hv : v ≤ -(3 / 40)) :
    ∃ r : Run seven tint_twice first_inj δ, EAdmitted (axesAt δ) (World seven tint_twice first_inj).1 r ∧ ∃ s t, s ≤ t ∧ Entry r 1 0 s ∧
      (∀ u, s ≤ u → u ≤ t → ¬ Over r 1 0 u) ∧ r.Looks t (4 : Fin 7) ∧ Alone tint 3 2 ∧ (plc r 1 0 t (4 : Fin 7)).2 = p ∧
      plc r 1 0 t (3 : Fin 7) = sig 7 (palette tint).card 0 v (plc r 1 0 t (4 : Fin 7)).1 2 ∧
      (plc r 1 0 t (2 : Fin 7)).2 < (tgt r 1 0 t (2 : Fin 7)).2 ∧
      (∃ T, r.EpochsBetween 5 t T) ∧ ∀ T, r.EpochsBetween 5 t T → Soon r 1 0 (v * 1) t T := by
  obtain ⟨r, hr, s, t, st, hE, -, hl, hB, hL, ha, ha2, hκ, hrk, hs, h4, hoth, hrest, h2⟩ := raised_signal h0 h1 hp hpv hv
  have e2 : (plc r 1 0 t (2 : Fin 7)).2 = v := hoth 2 (by decide) (by decide)
  refine ⟨r, hr, s, t, st, hE, fun u u1 u2 => (hB u u1 u2).1, hL, ha2, h4, hs, by rw [e2, h2]; linarith, epochs_exist hr.2.1 5 t, fun T hT => ?_⟩
  refine (rising_signal (w := World seven tint_twice first_inj) (l := (3 : Fin 7)) (f := (4 : Fin 7)) (a := (0 : Fin 7)) (k := 2) h0 hr rfl tint_two hκ hE hl (by decide) ha st
    (fun u u1 u2 => (hB u u1 u2).2) (fun u u1 u2 => (hB u u1 u2).1) hL (by norm_num) le_rfl hs (fun j j1 j2 => .inl (hoth j j1 j2)) (h4.trans_le hpv) (by decide) (by decide)
    (hrest 0 (by decide)) (hoth 0 (by decide) (by decide)) (.inl (hrest 3 (by decide))) hT).resolve_right fun h => ?_
  have h : 2 = rk (palette tint) (tint 4) := h.1
  omega

end raised

/-! ## A signal while no other follower rests -/

section none

open SevenSpanMid (nat_near two_ranks)
open SevenOddEnter (Entry)
open SevenOddHeld (Fix)
open SevenOddCalm (Alone)
open SevenColumnFirst (sight_ex obeys_any)
open SevenLossRun (Act toward_down goes_down move_full)
open SevenIdleLoss (look_act)
open SevenOddLoose (Go plane World Run Norm Ext vis Fr look_ext chain_ext dest_grid fair_run)
open SevenOddEntry (odd7 seven hue twice two_hues card_hue rk_hue seat st hts st_l st_f st_cells st_leads upd_st upd_lead C D Z W numbers sig_two seat_two hts_g near_two row_low rk_low
  all Ch mid_of falls side level level_f level_hts level_cells level_leads passing first first_inj first_no_frame olds olds_all old_bounds Runs Opened opened_ex)

/-- **A state with all followers on one height is not over**, if the leader is on the same height and at least `1/3` out, or if two followers have pending targets; and the target of the leader is nearer than `2/5` to the middle column. -/
theorem rising_flat_open {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c H : ℝ} {l : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n} {t : ℕ}
    (F : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hx : ∀ j, j ≠ l → (plc r α c t j).2 = H) (hy : |(tgt r α c t l).1| < 2 / 5)
    (hp : (1 / 3 ≤ |(plc r α c t l).1| ∧ (plc r α c t l).2 = H) ∨
      ∃ a b, a ≠ b ∧ (a ≠ l ∧ tgt r α c t a ≠ plc r α c t a) ∧ b ≠ l ∧ tgt r α c t b ≠ plc r α c t b) : ¬ Over r α c t := by
  rintro (hc | hs | hm)
  · obtain ⟨⟨-, hN, Ξ, hS | hF⟩, -⟩ := hc
    · have hN : |(plc r α c t l).1 - 0| < 1 / 3 := hN 0 l F.hl
      rw [sub_zero] at hN
      rcases hp with ⟨h, -⟩ | ⟨a, b, hab, ⟨al, ha⟩, bl, hb⟩
      · linarith
      have hS : Serve w.1.col (plc r α c t) (tgt r α c t) Ξ := hS
      have key : ∀ {j}, j ≠ l → tgt r α c t j ≠ plc r α c t j → plc r α c t l = signalFor w.1.col (plc r α c t) 0 Ξ j := fun {j} hj h => by
        rcases (hS.foll j (F.fol hj)).2 with ⟨h1, -⟩ | ⟨-, -, -, b, l', hl, -, h1, -⟩
        · exact absurd h1 h
        · obtain ⟨rfl, rfl⟩ := F.ld hl; exact h1
      exact hab (F.dec al bl (rk_pos (mem_palette w.1.col a)) (rk_le _ _) (rk_pos (mem_palette w.1.col b)) (rk_le _ _) (key al ha) (key bl hb)).1
    · have hF : Finish w.1.col (plc r α c t) (tgt r α c t) Ξ := hF
      obtain ⟨p, p', h, h', hne⟩ := two_ranks F.h2 F.tw l
      have g0 := abs_le.1 (hF.foll p (F.fol h)).2.1
      have g2 := abs_le.1 (hF.foll p' (F.fol h')).2.1
      unfold gap at g0 g2
      rw [row_eq] at g0 g2
      have g0 : -(1 / 4) ≤ (plc r α c t p).2 - (Ξ - rr w.1.col p - 1 / 2) ∧ (plc r α c t p).2 - (Ξ - rr w.1.col p - 1 / 2) ≤ 1 / 4 := g0
      have g2 : -(1 / 4) ≤ (plc r α c t p').2 - (Ξ - rr w.1.col p' - 1 / 2) ∧ (plc r α c t p').2 - (Ξ - rr w.1.col p' - 1 / 2) ≤ 1 / 4 := g2
      rw [hx p h] at g0
      rw [hx p' h'] at g2
      exact hne (nat_near (by linarith [g0.1, g0.2, g2.1, g2.2]) (by linarith [g0.1, g0.2, g2.1, g2.2]))
  · have hs : Settled (plc r α c t) (tgt r α c t) := hs
    have h1 := (hs 0 l F.hl).1.2
    rw [SevenRow.offs_mid] at h1
    linarith
  · have hm : Homing (plc r α c t) (tgt r α c t) := hm
    obtain ⟨V, hH, h2, -⟩ := hm
    obtain ⟨h1, h3, -⟩ := (SevenSpan.home_iff (SevenSpan.image_iff (plc r α c t))).1 hH
    rcases hp with ⟨h, h'⟩ | ⟨a, -, -, ⟨al, ha⟩, -⟩
    · obtain ⟨j, hj, -⟩ := F.tw l
      have h4 := (h3 0 l F.hl).2
      rw [SevenRow.offs_mid] at h4
      have h5 := h1 j (F.inn hj)
      rw [hx j hj] at h5
      linarith
    · have h5 := h1 a (F.inn al)
      have h6 := h2 a (F.inn al)
      exact ha (Prod.ext (F.yx al) (by linarith))

/-- All followers are on the row `0`, two of them have pending targets, and the target of the leader is nearer than `2/5` to the middle column. -/
def RisingFlat (p : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) : Prop :=
  ∃ L M k, p = (st L (hts 0 0 0), st M k) ∧ |L.1| ≤ 1 / 2 ∧ |M.1| < 2 / 5 ∧ k 0 ≠ 0 ∧ k 1 ≠ 0

variable {δ : ℝ}

/-- **REFUTATION of "at a signal for `f` some other follower rests", after an `Entry`** (`n = 7`, two colours), **and of the way on of `rising_ends` without such a follower.**  There is an admitted run from idle robots with an `Entry` at `s`, all
followers on the height `0` from `s` to `t` and no state over, in which `f = 2`, not `Alone`, *Looks* at `t` at the signal for the **wrong** rank `2` under `0`; the leader rests, all others are on `0`, and **every** other follower has a pending
target.  At a later time `t'`, with some move pending at every time between, `f` is on its row for the lower level `Z` and still has the target of the wrong call, the others are on `Z`, and the leader rests on the signal point of `f` for its
**right** rank under `Z`. -/
theorem rising_none_rests (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World seven twice first_inj).1 r ∧ ∃ s t t', s ≤ t ∧ t < t' ∧ Entry r 1 0 s ∧ Leads (plc r 1 0 s) 0 (3 : Fin 7) ∧
      (∀ u, s ≤ u → u ≤ t → ¬ Over r 1 0 u ∧ ∀ j : Fin 7, j ≠ 3 → (plc r 1 0 u j).2 = 0) ∧
      r.Looks t (2 : Fin 7) ∧ ¬ Alone hue 3 2 ∧ (palette hue).card = 2 ∧ rk (palette hue) (hue 2) = 1 ∧
      plc r 1 0 t (3 : Fin 7) = sig 7 (palette hue).card 0 0 (plc r 1 0 t (2 : Fin 7)).1 2 ∧ tgt r 1 0 t (3 : Fin 7) = plc r 1 0 t (3 : Fin 7) ∧
      (∀ j : Fin 7, j ≠ 3 → j ≠ 2 → tgt r 1 0 t j ≠ plc r 1 0 t j) ∧
      (∀ u, t ≤ u → u ≤ t' → tgt r 1 0 u ≠ plc r 1 0 u) ∧ Z < 0 ∧
      plc r 1 0 t' (3 : Fin 7) = signalFor hue (plc r 1 0 t') 0 Z (2 : Fin 7) ∧ tgt r 1 0 t' (3 : Fin 7) = plc r 1 0 t' (3 : Fin 7) ∧
      (plc r 1 0 t' (2 : Fin 7)).2 = rowOf hue Z 2 ∧ (tgt r 1 0 t' (2 : Fin 7)).2 = row 0 2 ∧ ∀ j : Fin 7, j ≠ 3 → j ≠ 2 → (plc r 1 0 t' j).2 = Z := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := numbers
  have hZ : Z = D 1 - D 2 := rfl
  have hW : W = Z - 1 / 100 := rfl
  have q0 := h0.le
  have aN : ∀ {t : ℝ}, 0 < t → |-t| = t := fun h => by rw [abs_neg, abs_of_pos h]
  have r2 : row 0 2 = 0 - 5 / 2 := by unfold row; push_cast; ring
  have a2 : |((-C 2, 0) : ℝ × ℝ).1| = C 2 := aN (by linarith)
  have c2 : |((-C 2, 0 - D 2) : ℝ × ℝ).1| = C 2 := aN (by linarith)
  have c1 : |((-C 1, 0 - D 2) : ℝ × ℝ).1| = C 1 := aN (by linarith)
  have zero : ∀ j, j ≠ 3 → hts 0 0 0 j = 0 := fun j hj => all (P := fun _ t => t = 0) rfl rfl (fun _ _ _ _ => rfl) j hj
  have neg : ∀ {a c}, c < 0 → ∀ j, j ≠ 3 → j ≠ 2 → hts a c W j < 0 := fun {a c} hc j h3 h2 =>
    all (a := a) (c := c) (g := W) (P := fun j t => j ≠ 2 → t < 0) (fun h => absurd rfl h) (fun _ => hc) (fun _ _ _ _ _ => by linarith) j h3 h2
  obtain ⟨r₁, N₂, N₃, N₄, g₁, O₁, m₁, F₁⟩ := opened_ex h0 h1
  have iN := O₁.le₁.trans O₁.le₂
  rw [level_hts, olds_all] at m₁
  have flat : ∀ {L M : ℝ × ℝ} {a : ℝ}, |L.1| = C 2 → |M.1| = C 2 → RisingFlat (st L (hts 0 0 0), st M (hts a Z W)) := fun {L M a} hL hM =>
    ⟨L, M, _, rfl, by rw [hL]; linarith, by rw [hM]; linarith, by show W ≠ 0; linarith, by show W ≠ 0; linarith⟩
  -- the leader goes down to the wrong signal point of robot 2
  have ch : Relation.ReflTransGen (Go hue δ RisingFlat) (st (-C 2, 0) (hts 0 0 0), st (-C 2, 0) (hts 0 Z W)) (st (-C 2, 0 - D 2) (hts 0 0 0), st (-C 2, 0 - D 2) (hts 0 Z W)) := by
    obtain ⟨Q, hQ⟩ := sight_ex (st (-C 2, 0) (hts 0 0 0)) hue 3 (st (-C 2, 0) (hts 0 0 0) 3).2
    have hs := goes_down (σ := 1) (f := 0) (g := 1) odd7 seven (st_cells (by rw [a2]; linarith)) (st_leads (by rw [a2]; linarith)) (by rw [st_l, a2]; linarith)
      (by rw [st_l]; show -C 2 ≠ 0; linarith) (by decide) (by decide) (by decide) (fun j hj => by rw [st_f hj, st_l]; exact zero j hj) hQ
    refine (Relation.ReflTransGen.single ⟨look_act (z := (-C 2, 0 - D 2)) rfl hQ hs upd_lead.symm ?_, flat a2 c2⟩).tail ⟨?_, flat c2 c2⟩
    · have := move_full (col := hue) (q := δ) (st (-C 2, 0) (hts 0 0 0)) (st (-C 2, 0 - D 2) (hts 0 Z W)) 3 (t := (-C 2, 0 - D 2)) rfl
      rwa [upd_lead] at this
    · have := toward_down (q := δ) (p := (-C 2, (0 : ℝ))) (D := 0 - 2 * ((palette hue).card : ℝ) - 2) (w := 0 - D 2) (by rw [card_hue]; norm_num)
        (by rw [card_hue]; push_cast; linarith) (by linarith) q0 (by linarith)
      rwa [show ((-C 2, (0 : ℝ)).1, (-C 2, (0 : ℝ)).2 + (0 - D 2)) = (-C 2, 0 - D 2) from Prod.ext rfl (by simp)] at this
  obtain ⟨r₂, N₅, g₂, E₂, m₂, d2⟩ := chain_ext odd7 two_hues h0 ch (flat a2 a2) g₁ iN F₁ m₁
  -- the *Look* of robot 2
  have hc := st_cells (h := hts 0 0 0) (by rw [c2]; linarith : |((-C 2, 0 - D 2) : ℝ × ℝ).1| ≤ 1 / 2)
  have hl := st_leads (h := hts 0 0 0) (by rw [c2]; linarith : |((-C 2, 0 - D 2) : ℝ × ℝ).1| ≤ 1 / 2)
  have e2 : st (-C 2, 0 - D 2) (hts 0 0 0) 2 = (seat 2, 0) := st_f (by decide)
  obtain ⟨Q, hQ⟩ := sight_ex (st (-C 2, 0 - D 2) (hts 0 0 0)) hue 2 (st (-C 2, 0 - D 2) (hts 0 0 0) 2).2
  have hg := obeys_any (σ := 1) (Ξ := 0) (k := 2) odd7 seven hc hl (f := 2) (by decide) ⟨by norm_num, by rw [card_hue]⟩
    (by rw [st_l, e2]; exact (sig_two 0 2).symm) (by rw [e2, r2]; exact ⟨by norm_num, le_rfl⟩)
    (fun j hj hj2 => by
      rw [st_f hj, e2]
      exact .inr ⟨zero j hj, by show ¬ |seat j| < |seat 2|; rw [seat_two, abs_neg, abs_one]; exact near_two j hj⟩)
    ⟨4, by decide, by decide, by rw [rk_low (.inr (.inl rfl))]; norm_num⟩ hQ
  have go := (dest_grid odd7 seven two_hues twice hc hQ hg).trans (congrArg (pt _) (sub_add_cancel (row 0 2) (st (-C 2, 0 - D 2) (hts 0 0 0) 2).2))
  have u2 : Function.update (st (-C 2, 0 - D 2) (hts 0 Z W)) 2 (seat 2, row 0 2) = st (-C 2, 0 - D 2) (hts (0 - 5 / 2) Z W) := by
    rw [r2]
    refine upd_st (by decide) rfl fun j h2 h3 => ?_
    by_cases h4 : j = 4
    · subst h4; rfl
    · rw [hts_g j h2 h3 h4, hts_g j h2 h3 h4]
  obtain ⟨r₃, N₆, g₃, E₃, m₃, t, t1, t2, tL, tv, -, tb, ta⟩ := look_ext (O := RisingFlat) odd7 g₂ m₂ (i := 2) (show st (-C 2, 0 - D 2) (hts 0 Z W) 2 = st (-C 2, 0 - D 2) (hts 0 0 0) 2 from rfl)
    (d := (seat 2, row 0 2)) (z := (seat 2, row 0 2)) go (β := 1) zero_le_one le_rfl (by show _ = partWay (seat 2, 0) _ 1; unfold partWay; exact Prod.ext (by simp) (by simp)) (.inl rfl) u2 d2 (flat c2 c2)
  -- robot 2 passes its row under `Z`; the leader goes sideways to the right signal point; the others come to `Z`
  have mid : ∀ {L M : ℝ × ℝ} {h : Fin 7 → ℝ}, |L.1| < 2 / 5 → 0 - 5 / 2 < h 2 → SevenOddEntry.Mid (st L h, st M (hts (0 - 5 / 2) Z W)) := fun hL h => mid_of (f := 2) hL (neg (by linarith)) (by decide) h
  have E3 : Ch δ (st (-C 2, 0 - D 2) (hts 0 0 0), st (-C 2, 0 - D 2) (hts (0 - 5 / 2) Z W)) (st (-C 2, 0 - D 2) (hts (Z - 3 / 2) 0 0), st (-C 2, 0 - D 2) (hts (0 - 5 / 2) Z W)) :=
    falls (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | (show W ≤ (0 : ℝ); linarith) | (show Z ≤ (0 : ℝ); linarith) | (show (0 : ℝ) - 5 / 2 ≤ Z - 3 / 2; linarith))
      (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact le_refl (0 : ℝ) | (show Z - 3 / 2 ≤ (0 : ℝ); linarith))
      (by rw [c2]; linarith) (neg (by linarith)) (by show (0 : ℝ) - 5 / 2 < Z - 3 / 2; linarith)
  have E4 : Ch δ (st (-C 2, 0 - D 2) (hts (Z - 3 / 2) 0 0), st (-C 2, 0 - D 2) (hts (0 - 5 / 2) Z W)) (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) 0 0), st (-C 1, 0 - D 2) (hts (0 - 5 / 2) Z W)) := by
    have := side (q := δ) (L := (-C 2, 0 - D 2)) (σ := -1) (s := C 2) (t := C 1) (v := 0 - D 2) (H := 0) (h := hts (Z - 3 / 2) 0 0) (k := hts (0 - 5 / 2) Z W) (.inr rfl)
      (by rw [neg_one_mul]) (by linarith) (by linarith) (by linarith) q0 (i := 0) (j := 1) (b := 2) (f := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl (by linarith) (by show Z - 3 / 2 ≠ 0; intro h; linarith) (by rw [row_low (.inl rfl)]; show Z - 3 / 2 ≠ 0 - 3 / 2; intro h; linarith)
      (by rw [rk_low (.inl rfl), sig_two]; intro h; have := congrArg Prod.fst h; simp only at this; linarith) (by show Z - 3 / 2 + 3 / 4 < 0 - D 2; linarith) (neg (by linarith))
      (by show (0 : ℝ) - 5 / 2 < Z - 3 / 2; linarith)
    rwa [neg_one_mul] at this
  have E5 : Ch δ (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) 0 0), st (-C 1, 0 - D 2) (hts (0 - 5 / 2) Z W)) (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) Z Z), st (-C 1, 0 - D 2) (hts (0 - 5 / 2) Z W)) :=
    falls (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact le_refl Z | (show W ≤ Z; linarith) | (show (0 : ℝ) - 5 / 2 ≤ Z - 3 / 2; linarith))
      (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact le_refl (Z - 3 / 2) | (show Z ≤ (0 : ℝ); linarith))
      (by rw [c1]; linarith) (neg (by linarith)) (by show (0 : ℝ) - 5 / 2 < Z - 3 / 2; linarith)
  have j2 := E₂.le
  have j3 := E₃.le
  have F₃ : Fr (r₃.state N₂) := by rw [E₃.old _ (iN.trans j2), E₂.old _ iN]; exact F₁
  obtain ⟨r₄, N₇, g₄, E₄, m₄, -⟩ := chain_ext odd7 two_hues h0 (E3.trans (E4.trans E5)) (mid (h := hts 0 0 0) (by rw [c2]; linarith) (by show (0 : ℝ) - 5 / 2 < 0; norm_num)) g₃ ((iN.trans j2).trans j3) F₃ m₃
  obtain ⟨r, hr, sr, ev⟩ := fair_run g₄ N₇
  have j4 := E₄.le
  have s3 : ∀ u ≤ N₆, r.state u = r₃.state u := fun u h => (sr u (h.trans j4)).trans (E₄.old u h)
  have s2 : ∀ u ≤ N₅, r.state u = r₂.state u := fun u h => (s3 u (h.trans j3)).trans (E₃.old u h)
  have s1 : ∀ u ≤ N₄, r.state u = r₁.state u := fun u h => (s2 u (h.trans j2)).trans (E₂.old u h)
  have O := O₁.congr s1
  obtain ⟨s, sN, hE, hρ, hl0, -⟩ := O.entry h0 hr
  have Vt : vis (r.state t) = (st (-C 2, 0 - D 2) (hts 0 0 0), st (-C 2, 0 - D 2) (hts 0 Z W)) := by rw [s3 t t2.le]; exact tv
  have V7 := m₄.vis odd7
  rw [← sr _ le_rfl] at V7
  obtain ⟨e, Fx⟩ := SevenOddPrice.entry_fix (w := World seven twice first_inj) hr odd7 seven two_hues hE hl0
  have p25 : |(-(2 / 5) : ℝ)| = 2 / 5 := passing
  -- no state before `t` is over
  have opened : ∀ u, s ≤ u → u ≤ t → ¬ Over r 1 0 u ∧ ∀ j : Fin 7, j ≠ 3 → (plc r 1 0 u j).2 = 0 := fun u u1 u2 => by
    have fromFlat : RisingFlat (vis (r.state u)) → ¬ Over r 1 0 u ∧ ∀ j : Fin 7, j ≠ 3 → (plc r 1 0 u j).2 = 0 := by
      rintro ⟨L, M, k, e', -, hM, k0, k1⟩
      have ex : plc r 1 0 u = st L (hts 0 0 0) := congrArg Prod.fst e'
      have ey : tgt r 1 0 u = st M k := congrArg Prod.snd e'
      have hx : ∀ j : Fin 7, j ≠ 3 → (plc r 1 0 u j).2 = 0 := fun j hj => by rw [ex, st_f hj]; exact zero j hj
      have pd : ∀ j : Fin 7, j ≠ 3 → k j ≠ 0 → tgt r 1 0 u j ≠ plc r 1 0 u j := fun j hj hk h => by
        rw [ex, ey, st_f hj, st_f hj, zero j hj] at h; exact hk (congrArg Prod.snd h)
      exact ⟨rising_flat_open (l := (3 : Fin 7)) (Fx u u1).2 hx (by rw [ey]; exact hM) (.inr ⟨(0 : Fin 7), (1 : Fin 7), by decide, ⟨by decide, pd 0 (by decide) k0⟩, by decide, pd 1 (by decide) k1⟩), hx⟩
    have fromLevel : (vis (r.state u)).1 = level (-(2 / 5)) → (vis (r.state u)).2 3 = (-C 2, 0) → ¬ Over r 1 0 u ∧ ∀ j : Fin 7, j ≠ 3 → (plc r 1 0 u j).2 = 0 := fun ex ey => by
      have ex : plc r 1 0 u = level (-(2 / 5)) := ex
      have ey : tgt r 1 0 u (3 : Fin 7) = (-C 2, 0) := ey
      have hx : ∀ j : Fin 7, j ≠ 3 → (plc r 1 0 u j).2 = 0 := fun j hj => by rw [ex, level_f _ hj]
      exact ⟨rising_flat_open (l := (3 : Fin 7)) (Fx u u1).2 hx (by rw [ey, a2]; linarith) (.inl ⟨by rw [ex]; show 1 / 3 ≤ |(-(2 / 5) : ℝ)|; rw [p25]; norm_num, by rw [ex]; rfl⟩), hx⟩
    rcases le_total u N₂ with h | h
    · rcases O.one u h with h' | h'
      · exact absurd (p2_frame δ h0 _ r hr seven two_hues 1 0 _ hE.framed u u1).isFrame fun hF => by
          have e' : r.posAt u = plane first := (SevenOddLoose.plane_shape odd7 (r.posAt u)).symm.trans (congrArg plane h')
          rw [e'] at hF; exact first_no_frame hF
      · exact fromLevel (by rw [h']) (by rw [h']; rfl)
    rcases le_total u N₃ with h' | h'
    · exact fromLevel (O.two u h h').1 (O.two u h h').2
    rcases le_total u N₄ with h2 | h2
    · rcases O.three u h' h2 with h3 | h3
      · exact fromLevel (by rw [h3]) (by rw [h3, olds_all]; rfl)
      · refine fromFlat ?_
        rw [h3, level_hts, olds_all]; exact flat a2 a2
    rcases le_total u N₅ with h3 | h3
    · refine fromFlat ?_
      rw [s2 u h3]; exact E₂.ok u h2 h3
    · refine fromFlat ?_
      rw [s3 u (u2.trans t2.le)]; exact E₃.ok u h3 (u2.trans t2.le)
  have i5 : N₂ ≤ N₅ := iN.trans j2
  refine ⟨r, hr, s, t, N₇, by omega, by omega, hE, hl0, opened, ⟨(ev t (by omega)).trans ((E₄.evs t t2).trans tL.1), by rw [s3 t t2.le]; exact tL.2⟩,
    fun h => h 4 (by decide) (by decide) rfl, card_hue, rk_low (.inl rfl), ?_, ?_, fun j j3 j2 h => ?_, fun u u1 u2 h => ?_, by linarith, ?_, ?_, ?_, ?_, fun j j3 j2 => ?_⟩
  · show (vis (r.state t)).1 3 = sig 7 _ 0 0 ((vis (r.state t)).1 2).1 2
    rw [Vt]; exact (sig_two 0 2).symm
  · show (vis (r.state t)).2 3 = (vis (r.state t)).1 3
    rw [Vt]; rfl
  · have h : (vis (r.state t)).2 j = (vis (r.state t)).1 j := h
    rw [Vt] at h
    simp only at h
    rw [st_f j3, st_f j3, zero j j3] at h
    exact (neg (a := 0) (c := Z) (by linarith) j j3 j2).ne (congrArg Prod.snd h)
  · have h : (vis (r.state u)).2 = (vis (r.state u)).1 := h
    rcases le_total u N₆ with h' | h'
    · obtain ⟨L, M, k, e', -, -, k0, -⟩ := E₃.ok u (t1.trans u1) h'
      rw [s3 u h', e'] at h
      exact k0 (congrArg Prod.snd (congrFun h 0))
    · obtain ⟨-, -, f, -, hf⟩ := E₄.ok u h' u2
      rw [sr u u2] at h
      exact hf (congrFun h f)
  · show (vis (r.state N₇)).1 3 = sig 7 _ 0 Z ((vis (r.state N₇)).1 2).1 (rk (palette hue) (hue 2))
    rw [V7, rk_low (.inl rfl)]
    refine Eq.trans ?_ (sig_two Z 1).symm
    exact Prod.ext rfl (by show 0 - D 2 = Z - D 1; rw [hZ]; ring)
  · show (vis (r.state N₇)).2 3 = (vis (r.state N₇)).1 3
    rw [V7]; rfl
  · show ((vis (r.state N₇)).1 2).2 = _
    rw [V7, row_low (.inl rfl)]; rfl
  · show ((vis (r.state N₇)).2 2).2 = _
    rw [V7, r2]; rfl
  · show ((vis (r.state N₇)).1 j).2 = _
    rw [V7]; show (st _ (hts (Z - 3 / 2) Z Z) j).2 = Z
    rw [st_f j3]
    by_cases h4 : j = 4
    · subst h4; rfl
    · exact hts_g j j2 j3 h4

end none

end SevenOddRising

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
