module

public import MobilityMatters.Survey.Separation.Opaque.FiveSeries
public import MobilityMatters.Survey.Separation.Opaque.FivePays

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: the run lemma for the widenings, and what a far robot must pay

Hub task #7186 (continues #7176 and #7167), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the
algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings belong to Lemma 3,
pp. 18-19).  **PARTIAL: the run lemma is proved; a linear bound over all series is neither proved nor refuted, no family was found,
and `Widenings5` is refuted for every `k` by #7859 (see the table).**  No survey row is booked.

| source | Lean name | status |
|---|---|---|
| the potential: on the true circle, or in the disc over `e` with `Φ ^ 2` times the width | `FiveFarHeld`, `fiveFarWidth` | DEFINED |
| the cost of a move; the moves without a cost | `FiveFarBill`, `FiveFarSlip` (with `FiveFarTopped`, `FiveFarBrief`) | DEFINED |
| the robot that hides `e` is in the wide disc | `fiveFar_hider` | PROVED, hypotheses: distinct robots, `Pair`, all robots below `FiveFarHeld`, the robot does not see `e` |
| one move | `fiveFar_move` | PROVED, hypotheses: distinct robots, `Pair`, all robots below `FiveFarHeld` with `Φ ≥ 0`, a bill `a ≥ 0`, the new place is not beyond the column of `e` |
| every move but a slip has a bill of at most `3` | `fiveFar_bill` | PROVED, hypotheses: `Chooser χ` (every one), distinct robots, signs `1` or `-1`, `Pair` |
| a widening needs `Φ > 1` | `fiveFar_need` | PROVED for every choice, hypotheses: `Run`, `Pair`, all robots below `FiveFarHeld` |
| **the run lemma** | `fiveFar_run` | PROVED for every choice, hypotheses: `Run`, `Pair` in all rounds from `t` to `T`, `e` keeps its place, `f` never goes inside, all robots below `FiveFarHeld` at `t`, every move below has a bill of at most `a r` in round `r` |
| what the next widening costs | `fiveFar_next` | PROVED, the same hypotheses, and `f` goes out in round `T` |
| the count with the bill `3` | `fiveFar_off` | PROVED, hypotheses: `Chooser χ`, those of `fiveFar_run` without the bills, no slip from `t` to `T` |
| the same without a `Shift` | `fiveFar_slip_shift`, `fiveFar_noShift` | PROVED, the hypotheses of `fiveFar_off` with "no `Shift`" for "no slip" |
| a linear bound on the widenings over all series, or a family against it | no name | OPEN here; whether the runs of `SixGoalEndsThree.sixGoalEndsThree_run` (#7859) are such a family has not been checked |
| the bound on the moves of the ends | `RevisedFive.Widenings5` | FALSE (`SixGoalEndsThree.sixGoalEndsThree_widenings`, #7859, `92a5cb2ad`: for every `k`, `¬ Widenings5 k`, no hypothesis; one constructed `Chooser χ` at `n = 6`, start depending on `K`); not used |
| the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `FlagBack5`, `Lifts5`, `Relays5`, `Answers5` | `FlagBack5` is FALSE (`FiveFlagFive.fiveFlagFive_not`); the others OPEN; not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The run lemma

Let `W` be the distance of the ends.  `FivePays` took `Ψ = sqrt (L / W)` with all robots below in the disc of the width `L`, and needed
`L ≥ W`.  This fails after a widening, and setting `L` back to `W` breaks the count: the robots go down onto the new circle, so `Ψ = 1`
again, and then a small landing outside is enough for the next widening.

The way out is not to charge for the true circle.  `FiveFarHeld` asks that each robot is **on the true circle or in the disc with
`Φ ^ 2 W`**, where `Φ < 1` is allowed.  The reason that this is kept (`fiveFar_move`): a robot `z` that does not see `e` has a robot `l`
in sight on its way to `e`.  If `z` is on the true circle, `l` is strictly inside, so it is not on the circle, and if `l` is on the circle,
`z` is outside and in the wide disc, and `l` with it (`fiveFar_hider`).  The pair whose circle `z` lands on is not lower than `l`, and a
short move leaves `z` further from the column of `e` than `l`.  So the level of the pair is paid by `l`, and only the way below this level is new: at most
`sqrt X` in the square root of the width, where `X` is the distance of the far robot of the pair to the column of `e`.  So
* onto the true circle: free;
* a short move onto the circle over a level pair with nobody in sight above it: `sqrt (X / W)`, half of what `fivePays_circ` gives;
* a short move down from inside, away from the column of `e`: `2 sqrt (X / W)` with the own column `X`;
* into the disc with `b ^ 2 W`: `b`, so `1` for a place in the true disc;
* a long move onto the circle over any level pair: `1 + 2 sqrt (X / W)`; the `1` is there because the pair may stand on the true circle.

A widening halves `Φ` and needs `Φ > 1`, so with the bills `a r`: `outs / 2 + Φ_T ≤ Φ_t + ∑ a r`.  Near landings are in the sum like far
ones, and no reset is needed.  The sum is over all moves that end off the true circle, inside or outside the disc, not over the landings outside only.

**Beyond rounds without a `Shift`.**  The task asked for rounds without a `Shift`.  But the landings outside that the searches found are short moves of
robots that see neither end, and each of these is a `Shift`.  So the lemma is for all moves with a bill; excluded are only the slips.  By reading the
rule (not proved in Lean) these are the short moves down (`sinkBy`) and the dives of a robot that sees neither end.
In `fiveFar_off` the bill is `3` for each round with a move off the true circle, which can be more than `out_le_strays` gives where that applies; the gain is in
`fiveFar_run` with the small bills.

## What a return costs (by hand, not proved)

If all moves are free or onto circles over level pairs, `k` widenings need `∑ sqrt (X / W) > (k + 1) / 2 - Φ_t`.  A short move changes the
distance of a robot to the column of `e` by at most a factor `4 / 3`, and a widening makes `W` at least four times longer.  So each later widening needs more such
landings, or a robot that a long move or a dive brought far from `e`.  A bound on their number, linear in `n` over all series, is what is missing.

## The search (scratch programs, 1500 bits, equality to 250 digits, **not exact arithmetic**; weak evidence, no proof)

`ownscratch/lane2/t7186`, about 13 CPU-minutes.
* `pair7186.py`, **the pair of #7176**: ends `(0, 0)`, `(1, 0)`, the pair `(0.1, -0.29)`, `(0.9, -0.29)`, a robot at `(0.5, -0.6)`, two robots on its ways to
  the ends, at `(0.4, -0.48)` and `(0.625, -0.45)`.  The robot moves by less than `1 / 30` to the side, so by hand it lands at a depth of at least `0.688`
  for **every** choice, outside the disc.  Then `f` goes out to `12.83`, all robots are in the new disc, and the largest `sqrt (L / W)` is `0.335`.
  After that each of the five robots below, active alone, sees both ends and goes down onto the new true circle.
* `far.py`, seeds `a1`, `b2`, `b3`: 603 starts of this kind (the pair of #7176 or a similar one) with 7 to 12 robots, 4861 runs, also from states after a landing outside or a widening,
  half of the free activations with one step of lookahead.  442 landings outside; **never one after a widening, never a second widening**.  Runs stop when `e` goes out or an
  end goes inside, so only one series is seen.  In 58040 rounds the potential was compared with all robots, and it was never too small.
* CONTROL: `chain.py` with `K = 4` gives again four landings outside of one blind robot, 31 robots.  `far.py` does not find such chains by itself, so it says little.

## What is left, as a flat list

1. A bound on the sum of the bills, linear in `n` over all series, or a family against it.
2. Slips: a short move down of a robot that sees neither end multiplies the width by up to `3 / 2` (`FivePays`).
3. Long moves over a pair that is not that of the ends, and dives: here the bill has a part that does not shrink with `W`.
4. The change from one series to the next, when `e` goes out: `Φ` is measured from `e`.
5. The first series, robots on the level of the ends, `Leaves5`, `Wides5`, `Quiet5`, `FlagBack5`, as in `FiveSeries`.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveFar

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5 dest5_kind)
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveSeries (series_bd)
open MobilityMatters.Survey.Separation.Opaque.FivePays (fivePays_circ)

noncomputable section

open Classical

/-! ## What a move costs -/

section Bills

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f j : Fin n} {χ : Choice}

/-- The distance of the ends. -/
def fiveFarWidth (o : ℝ) (p : Config n) (e f : Fin n) : ℝ := o * p e 0 - o * p f 0

/-- Robot `i` is on the true circle over the two ends, or in the disc over `e` with `Φ ^ 2` times the distance of the ends. -/
def FiveFarHeld (o : ℝ) (p : Config n) (e f : Fin n) (Φ : ℝ) (i : Fin n) : Prop :=
  Rim (p e) (p f) (p i) ∨ InD o (p e) (Φ ^ 2 * fiveFarWidth o p e f) (p i)

/-- `x` is on the circle over two level robots, and `j` sees nobody above their level. -/
def FiveFarTopped (p : Config n) (j A B : Fin n) (x : P) : Prop :=
  p A 1 = p B 1 ∧ p A 0 < p B 0 ∧ OnCirc (p A) (p B) x ∧ ∀ k, k ≠ j → SeesOpaque p j k → p k 1 ≤ p A 1

/-- From `p j` to `x` it is less than a third of the way to any other column. -/
def FiveFarBrief (p : Config n) (j : Fin n) (x : P) : Prop := ∀ r, p r 0 ≠ p j 0 → |x 0 - p j 0| < |p r 0 - p j 0| / 3

/-- **What the move of `j` to `x` costs**, in the square root of the width; `a ^ 2` times the distance `W` of the ends is a bound on columns. -/
inductive FiveFarBill (o : ℝ) (p : Config n) (e f j : Fin n) (x : P) (a : ℝ) : Prop
  /-- Onto the true circle: free. -/
  | free (h : Rim (p e) (p f) x)
  /-- A short move onto a circle over a level pair, with nobody in sight above it: the root of the far column. -/
  | pair (A B : Fin n) (h : FiveFarTopped p j A B x) (hs : FiveFarBrief p j x) (hA : o * p e 0 - o * p A 0 ≤ a ^ 2 * fiveFarWidth o p e f)
      (hB : o * p e 0 - o * p B 0 ≤ a ^ 2 * fiveFarWidth o p e f)
  /-- A short move down from inside, away from the column of `e`: twice the root of the own column. -/
  | sink (h : ¬ Rim (p e) (p f) (p j)) (h1 : o * p e 0 - o * p j 0 ≤ o * p e 0 - o * x 0)
      (h2 : 3 * (o * p e 0 - o * x 0) ≤ 4 * (o * p e 0 - o * p j 0)) (h3 : 3 * (p j 1 - x 1) ≤ o * p e 0 - o * p j 0)
      (h4 : x 1 ≤ p e 1) (ha : 4 * (o * p e 0 - o * p j 0) ≤ a ^ 2 * fiveFarWidth o p e f)
  /-- Into the disc with `b ^ 2` times the width: `b`. -/
  | inside (b : ℝ) (b0 : 0 ≤ b) (h : InD o (p e) (b ^ 2 * fiveFarWidth o p e f) x) (hb : b ≤ a)
  /-- Onto a circle over any level pair, also by a long move: `1` and twice the root of the far column. -/
  | far (A B : Fin n) (v : ℝ) (v0 : 0 ≤ v) (hl : p A 1 = p B 1) (hab : p A 0 < p B 0) (hx : OnCirc (p A) (p B) x)
      (hA : o * p e 0 - o * p A 0 ≤ v ^ 2 * fiveFarWidth o p e f) (hB : o * p e 0 - o * p B 0 ≤ v ^ 2 * fiveFarWidth o p e f) (ha : 1 + 2 * v ≤ a)

/-- A robot at the depth `D + m`, if `D` is in the disc of the width `s ^ 2` at its new column `X` and `m`, `X` are small. -/
theorem fiveFar_arith {D k X s w : ℝ} (hX : 0 ≤ X) (s0 : 0 ≤ s) (w0 : 0 ≤ w) (h1 : D ^ 2 ≤ X * s ^ 2)
    (h2 : k ^ 2 + X ^ 2 ≤ X * w ^ 2) : (D + k) ^ 2 ≤ X * ((s + w) ^ 2 - X) := by
  have h3 : D * k ≤ X * s * w := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hX s0) w0)
    have a := mul_le_mul h1 (show k ^ 2 ≤ X * w ^ 2 by nlinarith [sq_nonneg X]) (sq_nonneg k) (mul_nonneg hX (sq_nonneg s))
    calc (D * k) ^ 2 = D ^ 2 * k ^ 2 := by ring
      _ ≤ _ := a
      _ = _ := by ring
  nlinarith

theorem fiveFarWidth_pos (H : Pair o p e f) : 0 < fiveFarWidth o p e f := by unfold fiveFarWidth; linarith [H.lt]

/-- **The robot that hides `e` is in the wide disc**, also if it is itself on the true circle. -/
theorem fiveFar_hider (hp : Function.Injective p) (H : Pair o p e f) {Φ : ℝ} (hall : ∀ i, i ≠ e → i ≠ f → FiveFarHeld o p e f Φ i)
    (je : j ≠ e) (jf : j ≠ f) (hb : ¬ SeesOpaque p j e) :
    ∃ l, l ≠ j ∧ SeesOpaque p j l ∧ 0 < o * p e 0 - o * p l 0 ∧ o * p e 0 - o * p l 0 < o * p e 0 - o * p j 0 ∧
      InD o (p e) (Φ ^ 2 * fiveFarWidth o p e f) (p l) := by
  obtain ⟨l, lj, le, ⟨t, t0, t1, e0, e1⟩, hs⟩ := StageInside.nearest hp hb
  have hW := fiveFarWidth_pos H
  have s2 := (H.strict je jf).2
  have low := H.low j je jf
  have lf : l ≠ f := fun h => by
    rw [h, H.lev] at e1
    nlinarith
  obtain ⟨X, hX⟩ : ∃ X, X = o * p e 0 - o * p j 0 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = p j 1 - p e 1 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 - t := ⟨_, rfl⟩
  have x1 : o * p e 0 - o * p l 0 = θ * X := by rw [e0, hX, hθ]; ring
  have x2 : p l 1 - p e 1 = θ * D := by rw [e1, hD, hθ]; ring
  have X0 : 0 < X := by rw [hX]; linarith
  have θ0 : 0 < θ := by rw [hθ]; linarith
  have θ1 : θ < 1 := by rw [hθ]; linarith
  have rim : ∀ i, Rim (p e) (p f) (p i) →
      (p i 1 - p e 1) ^ 2 = (o * p e 0 - o * p i 0) * (fiveFarWidth o p e f - (o * p e 0 - o * p i 0)) := fun i h => by
    unfold Rim at h; unfold fiveFarWidth
    rw [h]; rcases H.ho with ho | ho <;> rw [ho] <;> ring
  refine ⟨l, lj, hs, by rw [x1]; positivity, by rw [x1, ← hX]; nlinarith, ?_⟩
  rcases hall l le lf with h | h
  swap
  · exact h
  have h1 := rim l h
  rw [x1, x2] at h1
  -- the depth of `j`, from that of `l`
  have h2 : θ * D ^ 2 = X * (fiveFarWidth o p e f - θ * X) := by
    have : θ * (θ * D ^ 2) = θ * (X * (fiveFarWidth o p e f - θ * X)) := by linarith
    exact mul_left_cancel₀ θ0.ne' this
  rcases hall j je jf with g | g
  · exfalso
    have g1 := rim j g
    rw [← hX, ← hD] at g1
    rw [g1] at h2
    have : X * ((1 - θ) * fiveFarWidth o p e f) = 0 := by linarith
    have := mul_pos X0 (mul_pos (sub_pos.2 θ1) hW)
    linarith
  · unfold InD at g ⊢
    rw [← hX, ← hD] at g
    rw [x1, x2, h1]
    have g1 : X * (fiveFarWidth o p e f - θ * X) ≤ X * (θ * (Φ ^ 2 * fiveFarWidth o p e f - X)) := by
      rw [← h2]; nlinarith
    have g2 := le_of_mul_le_mul_left g1 X0
    have g3 : 0 ≤ Φ ^ 2 * fiveFarWidth o p e f := by positivity
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith

theorem fiveFar_rim_inD (H : Pair o p e f) {x : P} (h : Rim (p e) (p f) x) : InD o (p e) (fiveFarWidth o p e f) x := by
  unfold Rim at h; unfold InD fiveFarWidth
  rw [h]; rcases H.ho with ho | ho <;> rw [ho] <;> exact le_of_eq (by ring)

/-- **One move**: a robot that pays `a` is afterwards on the true circle, or in the disc with `(Φ + a) ^ 2` times the width. -/
theorem fiveFar_move (hp : Function.Injective p) (H : Pair o p e f) {Φ a : ℝ} (Φ0 : 0 ≤ Φ) (a0 : 0 ≤ a)
    (hall : ∀ i, i ≠ e → i ≠ f → FiveFarHeld o p e f Φ i) (je : j ≠ e) (jf : j ≠ f) {x : P} (hx0 : 0 ≤ o * p e 0 - o * x 0)
    (h : FiveFarBill o p e f j x a) : Rim (p e) (p f) x ∨ InD o (p e) ((Φ + a) ^ 2 * fiveFarWidth o p e f) x := by
  have hW := fiveFarWidth_pos H
  obtain ⟨S, S0, hS⟩ : ∃ S : ℝ, 0 ≤ S ∧ S ^ 2 = fiveFarWidth o p e f := ⟨√(fiveFarWidth o p e f), Real.sqrt_nonneg _, Real.sq_sqrt hW.le⟩
  have eS : (Φ + a) ^ 2 * fiveFarWidth o p e f = (Φ * S + a * S) ^ 2 := by rw [← hS]; ring
  have sS : ∀ b : ℝ, b ^ 2 * fiveFarWidth o p e f = (b * S) ^ 2 := fun b => by rw [← hS]; ring
  cases h with
  | free h => exact Or.inl h
  | inside b b0 h hb =>
    exact Or.inr (h.mono hx0 (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b0 (by linarith) 2) hW.le))
  | sink h h1 h2 h3 h4 ha =>
    right
    have g := (hall j je jf).resolve_left h
    have d0 := H.low j je jf
    unfold InD at g ⊢
    rw [sS] at g ha
    rw [eS]
    obtain ⟨X, hX⟩ : ∃ X, X = o * p e 0 - o * p j 0 := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = o * p e 0 - o * x 0 := ⟨_, rfl⟩
    rw [← hX] at g h1 h2 h3 ha
    rw [← hY] at h1 h2 hx0 ⊢
    have X0 : 0 ≤ X := by linarith
    have k1 : (p e 1 - p j 1 + X / 3) ^ 2 ≤ Y * ((Φ * S + a * S) ^ 2 - Y) := by
      refine fiveFar_arith hx0 (mul_nonneg Φ0 S0) (mul_nonneg a0 S0) ?_ ?_
      · have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Φ * S))
        nlinarith [sq_nonneg X]
      · have a1 := mul_le_mul_of_nonneg_left ha hx0
        have a2 := mul_le_mul_of_nonneg_left h2 hx0
        have a3 := mul_le_mul_of_nonneg_left h1 X0
        nlinarith
    refine le_trans ?_ k1
    rw [show (x 1 - p e 1) ^ 2 = (p e 1 - x 1) ^ 2 by ring]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  | far A B v v0 hl hab hx hA hB ha =>
    right
    have hM : (1 : ℝ) ≤ max 1 Φ := le_max_left _ _
    have hM' : max 1 Φ ≤ 1 + Φ := max_le (by linarith) (by linarith)
    have := fivePays_circ (L := max 1 Φ ^ 2 * fiveFarWidth o p e f) (s := max 1 Φ * S) (w := v * S) H
      (by show fiveFarWidth o p e f ≤ _; exact le_mul_of_one_le_left hW.le (one_le_pow₀ hM)) (fun i ie jf => by
        have i0 : 0 ≤ o * p e 0 - o * p i 0 := by linarith [(H.strict ie jf).2]
        rcases hall i ie jf with h | h
        · exact (fiveFar_rim_inD H h).mono i0 (le_mul_of_one_le_left hW.le (one_le_pow₀ hM))
        · exact h.mono i0 (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Φ0 (le_max_right _ _) 2) hW.le))
      hl hab hx (sS _).le (by positivity) (by positivity) (by rw [← sS]; exact hA) (by rw [← sS]; exact hB)
    refine this.mono hx0 ?_
    rw [eS]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have := mul_le_mul_of_nonneg_right (show max 1 Φ + 2 * v ≤ Φ + a by linarith) S0
    linarith
  | pair A B h hs hA hB =>
    obtain ⟨hl, hab, hx, htop⟩ := h
    by_cases hb : SeesOpaque p j e
    · -- `j` sees `e`, so the pair is the pair of the ends
      left
      have t1 := htop e je.symm hb
      have who : ∀ i, p i 1 = p A 1 → i = e ∨ i = f := fun i hi => by
        by_contra hno
        obtain ⟨n1, n2⟩ := not_or.1 hno
        have := H.low i n1 n2
        linarith
      have hc := (onCirc_iff hab).1 hx
      unfold Rim
      rcases who A rfl with a1 | a1 <;> rcases who B hl.symm with b1 | b1 <;> rw [a1, b1] at hab hc
      · exact absurd hab (lt_irrefl _)
      · exact hc
      · rw [H.lev] at hc; rw [hc]; ring
      · exact absurd hab (lt_irrefl _)
    right
    obtain ⟨l, lj, hsl, l0, l1, l2⟩ := fiveFar_hider hp H hall je jf hb
    have low : p l 1 ≤ p A 1 := htop l lj hsl
    -- the new column is further from `e` than the hider
    have g1 : o * p e 0 - o * p l 0 ≤ o * p e 0 - o * x 0 := by
      have q := hs l fun h => by rw [h] at l1; exact lt_irrefl _ l1
      rcases H.ho with ho | ho <;> rw [ho] at l1 ⊢
      · rw [abs_of_pos (show 0 < p l 0 - p j 0 by linarith)] at q
        have := (abs_lt.1 q).2; linarith
      · rw [abs_of_neg (show p l 0 - p j 0 < 0 by linarith)] at q
        have := (abs_lt.1 q).1; linarith
    have hc := circ_dist (y := p e) H.ho hab hx
    rw [sS] at hA hB
    unfold InD at l2 ⊢
    rw [sS] at l2
    rw [eS]
    obtain ⟨a1, -, a3⟩ := series_bd H A
    obtain ⟨b1, -, -⟩ := series_bd H B
    have key : ∀ N F : ℝ, 0 ≤ N → N ≤ F → F ≤ (a * S) ^ 2 →
        (x 1 - p A 1) ^ 2 = (N - (o * p e 0 - o * x 0)) * ((o * p e 0 - o * x 0) - F) →
        (x 1 - p e 1) ^ 2 ≤ (o * p e 0 - o * x 0) * ((Φ * S + a * S) ^ 2 - (o * p e 0 - o * x 0)) := by
      intro N F N0 hNF hF hk
      obtain ⟨-, k2⟩ := arc_between hk hNF
      rw [show x 1 - p e 1 = p A 1 - p e 1 + (x 1 - p A 1) by ring]
      refine fiveFar_arith hx0 (mul_nonneg Φ0 S0) (mul_nonneg a0 S0) ?_ ?_
      · have k3 : (p A 1 - p e 1) ^ 2 ≤ (p l 1 - p e 1) ^ 2 := by
          rw [show (p A 1 - p e 1) ^ 2 = (p e 1 - p A 1) ^ 2 by ring, show (p l 1 - p e 1) ^ 2 = (p e 1 - p l 1) ^ 2 by ring]
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        have k4 := mul_le_mul_of_nonneg_right g1 (sq_nonneg (Φ * S))
        nlinarith [sq_nonneg (o * p e 0 - o * p l 0)]
      · rw [hk]
        have k5 := mul_le_mul_of_nonneg_left hF hx0
        have k6 := mul_nonneg N0 (sub_nonneg.2 k2)
        nlinarith
    rcases le_total (o * p e 0 - o * p A 0) (o * p e 0 - o * p B 0) with g | g
    · exact key _ _ a1 g hB hc
    · exact key _ _ b1 g hA (arc_swap hc)

/-! ## Which moves have a bill -/

/-- **A slip**: a short move of a robot that sees neither end, to a place that is on no circle over a level pair with nobody in sight above it. -/
def FiveFarSlip (p : Config n) (e f j : Fin n) (x : P) : Prop :=
  x ≠ p j ∧ ¬ SeesOpaque p j e ∧ ¬ SeesOpaque p j f ∧ FiveFarBrief p j x ∧ ¬ ∃ A B, FiveFarTopped p j A B x

/-- **Every move but a slip has a bill of at most `3`**, for every choice. -/
theorem fiveFar_bill (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) :
    step5 χ n m col τ s p j = p j ∨ FiveFarSlip p e f j (step5 χ n m col τ s p j) ∨ FiveFarBill o p e f j (step5 χ n m col τ s p j) 3 := by
  obtain ⟨n1, n2⟩ := mid_not_outer H je jf
  obtain ⟨s1, s2⟩ := H.strict je jf
  have hW := fiveFarWidth_pos H
  have hlow : step5 χ n m col τ s p j 1 ≤ p e 1 := by
    cases (round5 (col := col) hχ hp (σ := τ) hs).mid j n1 n2 with
    | stay h => rw [h]; exact (series_bd H j).2.2
    | short _ h2 _ =>
      rcases h2 with h2 | h2
      · exact h2.trans (series_bd H j).2.2
      · obtain ⟨c, -, h3⟩ := h2 1 (Or.inl rfl)
        exact h3.trans (series_bd H c).2.2
    | long a b _ _ _ _ _ h _ => exact h.le.trans (series_bd H a).2.2
  have hmid := pair_mid (m := m) (col := col) hχ hp H (τ := τ) hs je jf
  have K := kind_step (m := m) (col := col) hχ hp (τ := τ) hs j
  generalize step5 χ n m col τ s p j = x at K hlow hmid ⊢
  have bd : ∀ i, o * p e 0 - o * p i 0 ≤ fiveFarWidth o p e f := fun i => (series_bd H i).2.1
  cases K with
  | stay h => exact Or.inl h
  | left h h0 =>
    exfalso
    have a : p j 0 ≤ p e 0 := (h e je.symm).elim le_of_lt fun h => h.1.ge
    have b : p j 0 ≤ p f 0 := (h f jf.symm).elim le_of_lt fun h => h.1.ge
    rcases H.ho with ho | ho <;> rw [ho] at s1 s2 <;> linarith
  | right h h0 =>
    exfalso
    have a : p e 0 ≤ p j 0 := (h e je.symm).elim le_of_lt fun h => h.1.le
    have b : p f 0 ≤ p j 0 := (h f jf.symm).elim le_of_lt fun h => h.1.le
    rcases H.ho with ho | ho <;> rw [ho] at s1 s2 <;> linarith
  | long a b hl hab _ _ _ hx _ _ _ _ =>
    exact Or.inr (Or.inr (.far a b 1 zero_le_one hl hab hx (by linarith [bd a]) (by linarith [bd b]) (by norm_num)))
  | short h0 h1 _ _ _ _ h4 =>
    right
    by_cases hb : SeesOpaque p j e ∨ SeesOpaque p j f
    swap
    · obtain ⟨b1, b2⟩ := not_or.1 hb
      by_cases hT : ∃ A B, FiveFarTopped p j A B x
      · obtain ⟨A, B, hT⟩ := hT
        exact Or.inr (.pair A B hT h1 (by linarith [bd A]) (by linarith [bd B]))
      · exact Or.inl ⟨fun h => h0 (by rw [h]), b1, b2, h1, hT⟩
    right
    rcases hmid hb with h | ⟨-, -, hcap, -⟩
    · exact absurd (by rw [h]) h0
    obtain ⟨c1, c2, c3⟩ := short_cols H je jf h1
    refine .inside 3 (by norm_num) ?_ le_rfl
    rw [cap_sign H.ho] at hcap
    change _ ≤ fiveFarWidth o p e f at c2
    have hcap : (p j 1 - p e 1) ^ 2 ≤ (o * p e 0 - o * p j 0) * (fiveFarWidth o p e f - (o * p e 0 - o * p j 0)) := by
      unfold fiveFarWidth; linarith
    unfold InD
    have hXW := bd j
    obtain ⟨X, hX⟩ : ∃ X, X = o * p e 0 - o * p j 0 := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = o * p e 0 - o * x 0 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = p e 1 - p j 1 := ⟨_, rfl⟩
    obtain ⟨W, hW'⟩ : ∃ W, W = fiveFarWidth o p e f := ⟨_, rfl⟩
    have hD0 : 0 ≤ D := by rw [hD]; linarith [(series_bd H j).2.2]
    rw [← hX, ← hW', show (p j 1 - p e 1) ^ 2 = D ^ 2 by rw [hD]; ring] at hcap
    rw [← hX, ← hY] at c1
    rw [← hY, ← hW'] at c2 ⊢
    rw [← hX, ← hW'] at hXW
    rw [← hW'] at hW
    have X0 : 0 < X := by rw [hX]; linarith
    have Y0 : 0 < Y := by linarith
    have e3 : 2 * (X * W) ≤ 3 * (Y * W) := by nlinarith
    have e4 : Y * Y ≤ Y * W := mul_le_mul_of_nonneg_left c2 Y0.le
    have e5 : X * X ≤ X * W := mul_le_mul_of_nonneg_left hXW X0.le
    have sum : ∀ d k : ℝ, d ^ 2 ≤ D ^ 2 → k ^ 2 ≤ Y * W → (d + k) ^ 2 ≤ Y * (3 ^ 2 * W - Y) := fun d k h1 h2 => by
      nlinarith [sq_nonneg (d - k), sq_nonneg X]
    have key : ∀ δ : ℝ, 0 ≤ δ → 3 * δ ≤ X → p j 1 - δ ≤ x 1 → (x 1 - p e 1) ^ 2 ≤ Y * (3 ^ 2 * W - Y) := by
      intro δ d0 d1 d2
      refine le_trans ?_ (sum D δ le_rfl (by nlinarith))
      rw [show (x 1 - p e 1) ^ 2 = (p e 1 - x 1) ^ 2 by ring]
      exact pow_le_pow_left₀ (by linarith) (by rw [hD]; linarith) 2
    rcases h4 with h4 | h4 | ⟨A, B, q1, q0, q2, q3, q4⟩
    · exact key 0 le_rfl (by linarith) (by linarith)
    · have h6 := h4 e fun h => by rw [h] at s2; exact lt_irrefl _ s2
      rw [c3, ← hX] at h6
      exact key (X / 3) (by linarith) (by linarith) (by linarith)
    · have h7 := circ_dist (y := p e) H.ho (q2.trans q3) q4
      rw [← hY] at h7
      obtain ⟨a1, a2, a3⟩ := series_bd H A
      obtain ⟨b1, b2, -⟩ := series_bd H B
      change _ ≤ fiveFarWidth o p e f at a2 b2
      rw [← hW'] at a2 b2
      rw [show x 1 - p e 1 = p A 1 - p e 1 + (x 1 - p A 1) by ring]
      refine sum _ _ ?_ ?_
      · rw [show (p A 1 - p e 1) ^ 2 = (p e 1 - p A 1) ^ 2 by ring]
        exact pow_le_pow_left₀ (by linarith) (by rw [hD]; linarith) 2
      · have go : ∀ N F : ℝ, 0 ≤ N → N ≤ F → F ≤ W → (x 1 - p A 1) ^ 2 = (N - Y) * (Y - F) → (x 1 - p A 1) ^ 2 ≤ Y * W := by
          intro N F N0 hNF hF hk
          obtain ⟨-, k2⟩ := arc_between hk hNF
          rw [hk]
          nlinarith [mul_nonneg N0 (sub_nonneg.2 k2), mul_le_mul_of_nonneg_left hF Y0.le, sq_nonneg Y]
        rcases le_total (o * p e 0 - o * p A 0) (o * p e 0 - o * p B 0) with g | g
        · exact go _ _ a1 g b2 h7
        · exact go _ _ b1 g a2 (arc_swap h7)

end Bills

/-! ## The run lemma -/

section Series

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n}
  {t T : ℕ}

/-- **The next widening needs `Φ > 1`**: if `f` goes out, some robot is outside the true disc. -/
theorem fiveFar_need (hr : Run (step5 χ) col σ c) {r : ℕ} (H : Pair o (c r) e f) {Φ : ℝ} (Φ0 : 0 ≤ Φ)
    (hall : ∀ i, i ≠ e → i ≠ f → FiveFarHeld o (c r) e f Φ i) (hout : o * c (r + 1) f 0 < o * c r f 0) : 1 < Φ := by
  by_contra hno
  have hΦ : Φ ≤ 1 := not_lt.1 hno
  have hW := fiveFarWidth_pos H
  obtain ⟨s, hs, es⟩ := hr.step r
  have h3 : -o * c r f 0 < -o * step5 χ n m col (σ r) s (c r) f 0 := by rw [← es]; linarith
  obtain ⟨j, j1, j2, j3⟩ := out_outside (hr.inj r) (Pair.swap H) hs h3
  have h : InD o (c r e) (fiveFarWidth o (c r) e f) (c r j) := by
    rcases hall j j2 j1 with h | h
    · exact fiveFar_rim_inD H h
    · exact h.mono (by linarith [(H.strict j2 j1).2]) (mul_le_of_le_one_left hW.le (pow_le_one₀ Φ0 hΦ))
  have h := (inD_iff H.ho _ _ _).2 h
  refine j3 ?_
  unfold Cap at h ⊢
  rw [H.lev]; linarith

/-- **The run lemma, for every choice.**  From `t` to `T` the ends stay level and above all others, `e` keeps its place and `f` never goes inside.
At `t` each robot below is on the true circle or in the disc with `Φ ^ 2` times the width, and in round `r` each move below has a bill of at most
`a r`.  Then half the number of widenings and what is left of `Φ` are together at most `Φ` and the sum of the bills. -/
theorem fiveFar_run (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f)
    (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) (he : ∀ r, t ≤ r → r ≤ T → c r e = c t e)
    {Φ : ℝ} (Φ0 : 0 ≤ Φ) (h0 : ∀ j, j ≠ e → j ≠ f → FiveFarHeld o (c t) e f Φ j) (a : ℕ → ℝ) (a0 : ∀ r, 0 ≤ a r)
    (hb : ∀ r, t ≤ r → r < T → ∀ j, j ≠ e → j ≠ f → c (r + 1) j ≠ c r j → FiveFarBill o (c r) e f j (c (r + 1) j) (a r)) :
    ∃ Ψ, 0 ≤ Ψ ∧ (outs c f t T : ℝ) / 2 + Ψ ≤ Φ + ∑ r ∈ Finset.Ico t T, a r ∧
      ∀ j, j ≠ e → j ≠ f → FiveFarHeld o (c T) e f Ψ j := by
  induction T, htT using Nat.le_induction with
  | base => exact ⟨Φ, Φ0, by simp [outs], h0⟩
  | succ T h ih =>
    obtain ⟨Ψ, Ψ0, hΨ, hD⟩ := ih (fun r a b => H r a (by omega)) (fun r a b => hf r a (by omega)) (fun r a b => he r a (by omega))
      fun r a b => hb r a (by omega)
    have hP := H T h (by omega)
    have hP' := H (T + 1) (by omega) le_rfl
    have ee : c (T + 1) e = c T e := (he (T + 1) (by omega) le_rfl).trans (he T h (by omega)).symm
    have hfT := hf T h (by omega)
    have hW := fiveFarWidth_pos hP
    have aT := a0 T
    have pos : ∀ j, j ≠ e → j ≠ f → 0 ≤ o * c T e 0 - o * c (T + 1) j 0 := fun j a b => by
      have := (hP'.strict a b).2; rw [ee] at this; linarith
    have land : ∀ j, j ≠ e → j ≠ f →
        Rim (c T e) (c T f) (c (T + 1) j) ∨ InD o (c T e) ((Ψ + a T) ^ 2 * fiveFarWidth o (c T) e f) (c (T + 1) j) := fun j ja jb => by
      by_cases hj : c (T + 1) j = c T j
      · rw [hj]
        refine (hD j ja jb).imp id fun h => h.mono (by linarith [(hP.strict ja jb).2]) ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Ψ0 (by linarith) 2) hW.le
      · exact fiveFar_move (hr.inj T) hP Ψ0 aT hD ja jb (pos j ja jb) (hb T h (by omega) j ja jb hj)
    rw [outs_succ c f h, Finset.sum_Ico_succ_top h]
    by_cases hne : c (T + 1) f 0 = c T f 0
    · rw [ite_eq_right (not_not.2 hne)]
      have ef : c (T + 1) f = c T f := P_ext hne (by rw [hP'.lev, hP.lev, ee])
      refine ⟨Ψ + a T, by linarith, by push_cast; linarith, fun j ja jb => ?_⟩
      unfold FiveFarHeld fiveFarWidth
      rw [ee, ef]
      exact land j ja jb
    · rw [ite_eq_left hne]
      have hlt : o * c (T + 1) f 0 < o * c T f 0 := lt_of_le_of_ne hfT fun h => hne (by
        rcases hP.ho with h' | h' <;> rw [h'] at h <;> linarith)
      have hσ : f ∈ σ T := by
        by_contra hno
        exact hne (by rw [(run_rounds_idle hr T) f hno])
      have h1 := fiveFar_need hr hP Ψ0 hD hlt
      obtain ⟨s, hs, es⟩ := hr.step T
      have h4 : 4 * fiveFarWidth o (c T) e f ≤ fiveFarWidth o (c (T + 1)) e f := by
        have h2 := (pair_round (χ := χ) (col := col) (hr.inj T) (Pair.swap hP) hs hσ).2
        rw [← es] at h2
        have := h2 (by linarith)
        unfold fiveFarWidth; rw [ee]; linarith
      refine ⟨(Ψ + a T) / 2, by linarith, by push_cast; linarith, fun j ja jb => Or.inr ?_⟩
      rw [ee]
      have h5 : (Ψ + a T) ^ 2 * fiveFarWidth o (c T) e f ≤ ((Ψ + a T) / 2) ^ 2 * fiveFarWidth o (c (T + 1)) e f := by
        nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (Ψ + a T))]
      rcases land j ja jb with h6 | h6
      · exact ((fiveFar_rim_inD hP h6).mono (pos j ja jb) (le_mul_of_one_le_left hW.le (one_le_pow₀ (by linarith)))).mono
          (pos j ja jb) h5
      · exact h6.mono (pos j ja jb) h5

/-- **What a widening costs**: the bills before a round in which `f` goes out are together more than `1 - Φ`, and `1 / 2` more for each widening before it. -/
theorem fiveFar_next (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f)
    (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) (he : ∀ r, t ≤ r → r ≤ T → c r e = c t e)
    {Φ : ℝ} (Φ0 : 0 ≤ Φ) (h0 : ∀ j, j ≠ e → j ≠ f → FiveFarHeld o (c t) e f Φ j) (a : ℕ → ℝ) (a0 : ∀ r, 0 ≤ a r)
    (hb : ∀ r, t ≤ r → r < T → ∀ j, j ≠ e → j ≠ f → c (r + 1) j ≠ c r j → FiveFarBill o (c r) e f j (c (r + 1) j) (a r))
    (hout : o * c (T + 1) f 0 < o * c T f 0) : (outs c f t T : ℝ) / 2 + 1 < Φ + ∑ r ∈ Finset.Ico t T, a r := by
  obtain ⟨Ψ, Ψ0, h1, h2⟩ := fiveFar_run hr htT H hf he Φ0 h0 a a0 hb
  have := fiveFar_need hr (H T htT le_rfl) Ψ0 h2 hout
  linarith

/-- In round `r` a robot below moves to a place that is not on the true circle. -/
def FiveFarOff (c : ℕ → Config n) (e f : Fin n) (r : ℕ) : Prop :=
  ∃ j, j ≠ e ∧ j ≠ f ∧ c (r + 1) j ≠ c r j ∧ ¬ Rim (c r e) (c r f) (c (r + 1) j)

/-- **Without slips, moves onto the true circle pay for no widening**, for every choice: `f` goes out in at most `2 Φ` rounds and six for each round with
a move below that ends off this circle. -/
theorem fiveFar_off (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f)
    (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) (he : ∀ r, t ≤ r → r ≤ T → c r e = c t e)
    {Φ : ℝ} (Φ0 : 0 ≤ Φ) (h0 : ∀ j, j ≠ e → j ≠ f → FiveFarHeld o (c t) e f Φ j)
    (hsl : ∀ r, t ≤ r → r < T → ∀ j, j ≠ e → j ≠ f → ¬ FiveFarSlip (c r) e f j (c (r + 1) j)) :
    (outs c f t T : ℝ) ≤ 2 * Φ + 6 * ((Finset.Ico t T).filter fun r => FiveFarOff c e f r).card := by
  obtain ⟨Ψ, Ψ0, h1, -⟩ := fiveFar_run hr htT H hf he Φ0 h0 (fun r => if FiveFarOff c e f r then 3 else 0)
    (fun r => by split_ifs <;> norm_num) fun r r1 r2 j ja jb hj => by
      by_cases hR : Rim (c r e) (c r f) (c (r + 1) j)
      · exact .free hR
      have hO : FiveFarOff c e f r := ⟨j, ja, jb, hj, hR⟩
      rw [ite_eq_left hO]
      obtain ⟨s, hs, es⟩ := hr.step r
      have := fiveFar_bill (m := m) (col := col) hχ (hr.inj r) (H r r1 (by omega)) (τ := σ r) hs ja jb
      rw [← es] at this
      exact (this.resolve_left hj).resolve_left (hsl r r1 r2 j ja jb)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h1
  linarith

/-- **A round without a `Shift` has no slip.** -/
theorem fiveFar_slip_shift {r : ℕ} {j : Fin n} (ja : j ≠ e) (jb : j ≠ f) (h : FiveFarSlip (c r) e f j (c (r + 1) j)) : Shift c e f r := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  refine ⟨j, ja, jb, ⟨h1, Or.inr (not_or.2 ⟨h2, h3⟩)⟩, fun hl => ?_⟩
  obtain ⟨-, -, -, k, k1, k2⟩ := Finset.mem_filter.1 hl
  exact absurd (h4 k k1) (not_lt.2 k2)

/-- **The same for rounds without a `Shift`.** -/
theorem fiveFar_noShift (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f)
    (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) (he : ∀ r, t ≤ r → r ≤ T → c r e = c t e)
    {Φ : ℝ} (Φ0 : 0 ≤ Φ) (h0 : ∀ j, j ≠ e → j ≠ f → FiveFarHeld o (c t) e f Φ j) (hsh : ∀ r, t ≤ r → r < T → ¬ Shift c e f r) :
    (outs c f t T : ℝ) ≤ 2 * Φ + 6 * ((Finset.Ico t T).filter fun r => FiveFarOff c e f r).card :=
  fiveFar_off hχ hr htT H hf he Φ0 h0 fun r r1 r2 _ ja jb h => hsh r r1 r2 (fiveFar_slip_shift ja jb h)

end Series

end

end MobilityMatters.Survey.Separation.Opaque.FiveFar
