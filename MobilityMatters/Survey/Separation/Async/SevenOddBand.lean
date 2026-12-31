module

public import MobilityMatters.Survey.Separation.Async.SevenOddUnder

/-!
# Seventh revision, seven robots, two colours: a signal for `f` in the whole band of rule W

`SevenOddUnder.under_signal` ends a run after a signal for `f` with nobody at rest on the level, **under the hypothesis `UnderBand`**: after a fall of the level there is no room for a second one.  This file does it **without `UnderBand`**, for every band
`v - B ≤ 1/10` of rule W, with two exceptions that are stated in the theorem and not hidden:

* for `f` in an outermost column and the rank `1` (`N = 5`) the old bound `v - B < .0636` stays, as a hypothesis;
* after a signal for the rank `2` the conclusion has **one more alternative**, `BandTwo`: two called robots `f` and `g` are pending and all others are served (the state does not say that `g` moves: `g` at rest on the level is not excluded).  `SevenOddPair.pair_signal` proves that such a run ends, with a longer time (`522 * epochs`).  We know no run after an `Entry` in which the state occurs.

**Results.**

* `band_signal`: after an `Entry`, `f` obeys a signal for the rank `k` under `v`; every other follower is on `v` with a target between `B` and `v`, or rests on its row; `v - B ≤ 1/10`.  Within `261 * epochs` the start is over or all robots rest, or `f` is served
  under `v` or a lower level, or `k = 2` and the state `BandTwo` occurs.
* `band_signal_first`: for `k = 1` the conclusion is that of `under_signal`, with no further alternative.
* `band_signal_ends`: the same from the state `BandAim` at any time of a frame, with no `Entry`, within `9 + SevenOddEqual.time n (δ / α)` epochs.
* `band_pattern`: when a pattern of last signals can be read while `f` is under way.  `BandFree.foll`, `BandSunk`, `band_sunk_ends`: what such a last signal does, and that the run then ends within three epochs or goes on in the same state.
* `band_three`: three different followers never pay for a fall each within the band.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the paper; rule W is ours.
The statements, the states and the numbers here are ours and are not in the paper.

## The two obstacles named in `SevenOddUnder`

**(a) A pattern does not fix the level.**  `under_pat` takes the level from two free followers of different ranks.  With a second called robot `g` the followers besides `f`, `g` and the robot `i` that looks can all have the rank `1`.  Then `i` is the only free one with the
rank `2` (`BandLone`), it can read the level `M` about one unit above the band, and it takes the rank `1` for its own.  This last signal is wrong, and `band_pattern` shows that it is the only one that occurs.  It does no harm:

* *up*: `i` rises, but not above `Λ`.  The state `BandFree` allows this, and only for `i`.  All levels are read from followers that are not alone (`band_anchor`).
* *down*: `i` goes down by at most `1/4`.  This needs a leader on the middle column at the row of another rank for `M`, so more than `4/5` below the band.  This is the state `BandSunk`.  There nobody is called and the leader serves nobody.  When `f` rests, it is in no pattern,
  so no last signal is possible either, and all robots rest within three epochs.

**(b) Two called robots on their rows with targets below.**  After a signal for the rank `2` the target of `f` is below its row if `f` has the rank `1`.  If the level falls, a second follower `g` is called and pays for another fall, `f` and `g` can be under way together while all others are
on their rows.  `SevenOddFresh.Called` allows one such robot.  This is `BandTwo`.  *What is proved of it*: `f` and `g` have both paid, so `B ≤ Λ ≤ v - bandCost - bandCost` (`BandTwoAt`); `f` has the rank `1` and a target below its row; all followers are good for `Λ`; the leader rests at a place of
a service.  After a signal for the rank `1` it does not occur (`BandOff.below`): the target of `f` is then above its row for every lower level.

## Repeated falls of one follower

`under_three_falls` excludes three falls of three different followers, not repeated falls of one.  Here they are allowed and not counted.  Each fall is paid by the called robot, at least `bandCost` of its column (`band_cost`).  `BandPaid` keeps only this: if a robot other than `f` is called, `f` has
paid, and `g ≠ f` has paid too.  A second fall of `f`, or of `g`, lowers the level again and leaves the pair `f`, `g` as it is, so by `band_three` there is never a third called robot.  The number of falls is not needed for the time: after one epoch a call of `f` ends the run
(`band_late`), after two epochs `f` rests on no level and no row, and then nobody is called (`BandObeys.pending`).

What a second call of `f` can break is that its target is on no level.  It holds after any call for the rank `2` (`band_again`).  After a call for the rank `1` it holds if no fall is left: a fall from `N = 3` costs `.0631`, and what is left of the band is less than `.0526`.  From `N = 5` a
fall costs only `.0396`; then `f` can be called once more, fall again and rest on its row for a lower level.  This is why the bound `.0636` stays for `N = 5`.

## Status

The hypotheses have the names of `SevenOddUnder`.  `Run`: `0 < δ`, admitted run, two colours or more, an `Entry` at `s`, `l` leads the middle column at `s`.  `Frame`: the same with a frame in place of the `Entry`.  `Team` (`UnderTeam`): `n = 7`, `palette` of size `2`, `f ≠ l`, every colour of a
follower has two followers besides `f`.  `Near f`: from `s` to `t` `f` is at most `1/10` lower than at `s`.  `Open`: the start is not `Over` from `s` to `t`.  `At`: at `t` `f` *Looks*, it is on `v` or lower, and the leader is on the signal point of `f` for the rank `k` (`1` or `2`) under `v`.
`Whole`: the new target of `f` is at most `1/10` above the row of the signal.  `Others`: every follower but `f` is on `v` with a target from `B` to `v`, or rests on its row; `f` or another follower is on `v`; if somebody rests on its row, the target of the leader is not lower than its place.
`Fix` is the hypothesis on places of `SevenOddHeld`.  `Tenth`: `v ≤ B + 1/10`.  `Outer`: if `f` is in an outermost column and `k = 1`, then `v < B + 159/2500`.  `Going`: a `RisingRun` whose start is not over and whose robots do not all rest before `T` (`BandGoes`).

| statement | status | hypotheses |
|---|---|---|
| `band_cost`, `band_three` | PROVED | `Fix`, `n = 7`; for `band_cost` a follower, a rank at most `2`, a smaller angle; for `band_three` three different followers |
| `band_other`, `band_anchor` | PROVED | `n = 7` |
| `band_pattern` | PROVED | `Team`, `Fix`, `BandCrew`, `BandOff`; `i` rests in reach of a last signal, or is the leader |
| `BandAim.move`, `.foll`, `.lead`, `BandFree.move`, `.foll`, `.lead`, `BandSunk.move`, `.foll`, `.lead` | PROVED | the state, `Fix`, one event; `Team`, but not for `BandSunk.move` and `.lead`; for a *Look* no complete break |
| `band_good`, `band_served` | PROVED | `Team`, the parts of the state; all followers good for `Λ` |
| `band_late` | PROVED | `Team`, `Fix`, `BandCall` for `f`; all other followers but `g` rest or are `BandLone` |
| `band_state` | PROVED | `Team`, `Fix`, `RisingBase`, `Tenth`, `Whole`, `B ≤ v`, `f` not outermost if `k = 1`; the leader on the signal point, at rest or outwards; the others in the band or at rest on their rows, and then the target of the leader at most `1/3` under `v` |
| `band_sunk_ends` | PROVED | `Going`, `Team`, `BandSunk`, three epochs |
| `band_signal_ends` | PROVED | `Frame`, `Team`, `BandAim` for `f` at `s`, `9 + SevenOddEqual.time n (δ / α)` epochs; **alternatives in the conclusion**: `RisingServed`; for `κ = 2` also `BandTwo` |
| `band_signal_aim` | PROVED | those of `band_signal` but the epochs, `f` not outermost if `k = 1`; the conclusion is the state `BandAim` for `f` at `t + 1` |
| `band_signal` | PROVED | `Run`, `Team`, `Near f`, `Open`, `At`, `Tenth`, `Outer`, `Whole`, `Others`, `B ≤ v`, `261 * epochs` from `t + 1`; the same alternatives |
| `band_signal_first` | PROVED | those of `band_signal`, `k = 1`; the only alternative is `RisingServed` |
| `band_signal` without `BandTwo` in the conclusion | PROVED later, `SevenOddPair.pair_signal` | those of `band_signal`, `522 * epochs` |
| `band_signal` without `Outer`, `Whole`, `Team` or `Others` | OPEN | |
| `SevenOddLeft.LooseTwo` for `n = 7` | OPEN, not attempted | |

`Whole`, `Team`, `Others` and `Outer` are **not** derived from an `Entry`.  The run of `SevenOddUnder.under_none_rests` meets the hypotheses of `band_signal`: it meets those of `under_signal`, and there `f` is next to the middle column, so `Outer` says nothing.
The proof of `band_signal` up to the state at `t + 1` (`band_signal_aim`) is that of `under_signal`, which gives this state no name of its own.

**Search, not a proof.**  A program with the literal rules ran about 2.5 million planted two-colour states with two called followers under way, up to 4000 steps each; planted states need not be reachable from an `Entry`.  All but one ended, within two epochs; one was cut and says nothing.  A last signal for a wrong level raised a follower in 13 runs.  The
state with two robots on or below their rows and targets below occurred about 18,700 times, and all these runs ended.

## Open

1. `BandTwo` is settled: `SevenOddPair.pair_signal` has the conclusion without it.
2. `Outer`: `N = 5` with `v - B` from `.0636` to `.1`, where `f` can rest on its row after two falls.
3. `Whole`, `Others`, `Team`, as in `SevenOddUnder`.
4. The way on after `RisingServed`, and `LooseTwo` for `n = 7`.

Import closure: 152 files of `MobilityMatters`, this one included.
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

namespace SevenOddBand

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Srv Out)
open SevenSpanMid (rr row_eq rr_one Gd Mv Pat two_ranks)
open SevenMixed (Turn Snd)
open SevenOddHeld (Fix Brk Dn rad rad_eq rad_ge out_step way_ray lead_see event look_turn)
open SevenOddCalm (tau tau_sin sig_seven abs_col)
open SevenOddPrice (gd_le)
open SevenOddRising
open SevenOddUnder

section grid

variable {n m k κ N : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l f g g' i j c a b p q : Fin n} {z : ℝ × ℝ} {Ξ ρ v B Λ M : ℝ}

/-! ## The price of a fall by the column -/

/-- **The least price of a fall** from a signal point for the column `u`: `.0246` for an outermost column, else `.0526`. -/
def bandCost (u : ℝ) : ℝ := if |u| = 3 then 123 / 5000 else 263 / 5000

theorem band_cost_ge (u : ℝ) : 123 / 5000 ≤ bandCost u ∧ bandCost u ≤ 263 / 5000 := by
  unfold bandCost; split_ifs <;> constructor <;> norm_num

/-- A fall from a signal point of `c` costs at least `bandCost`, and from the angle `3 π/14` at least `.0631`. -/
theorem band_cost (C : Fix col x y e l) (h7 : n = 7) (hc : c ≠ l) (k2 : k ≤ 2) (hN : (N : ℝ) = (|(x c).1| - 1) * 2 + k) (Nl : N * tau < Real.pi / 2) {N' : ℕ} (n1 : 1 ≤ N') (n2 : N' < N) :
    bandCost (x c).1 ≤ (Real.sin (N * tau) - Real.sin (N' * tau)) / 3 ∧ (k = 1 → |(x c).1| ≠ 3 → 631 / 10000 ≤ (Real.sin (N * tau) - Real.sin (N' * tau)) / 3) := by
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast k2
  have h6 := under_six Nl
  have hcost := under_cost n1 n2 Nl
  obtain ⟨g1, g2⟩ := under_cost_ge (N := N) (by omega) h6
  have hcol := abs_col C h7 hc
  constructor
  · unfold bandCost
    split_ifs with h
    · exact g1.trans hcost
    · refine (g2 ?_).trans hcost
      have : (N : ℝ) ≤ 4 := by rcases hcol.imp_right fun h' => h'.resolve_right h with h' | h' <;> rw [h'] at hN <;> linarith
      exact_mod_cast this
  · rintro rfl h
    have h3 : N = 1 ∨ N = 3 := by
      rcases hcol.imp_right fun h' => h'.resolve_right h with h' | h' <;> rw [h'] at hN
      · left; exact_mod_cast (by rw [hN]; norm_num : (N : ℝ) = (1 : ℕ))
      · right; exact_mod_cast (by rw [hN]; norm_num : (N : ℝ) = (3 : ℕ))
    rcases h3 with rfl | rfl
    · omega
    · rw [under_cost_eq.2.1] at hcost; exact hcost

/-- Three different followers never pay for a fall each within the band. -/
theorem band_three (C : Fix col x y e l) (hi : i ≠ l) (hp : p ≠ l) (hq : q ≠ l) (hip : i ≠ p) (hiq : i ≠ q) (hpq : p ≠ q) :
    1 / 10 < bandCost (x i).1 + bandCost (x p).1 + bandCost (x q).1 := by
  have ne : ∀ {a b : Fin n}, a ≠ l → b ≠ l → a ≠ b → (x a).1 ≠ (x b).1 := fun ha hb h h' => h (SevenSpanOdd.same_col C.hc (C.inn ha) (C.inn hb) h')
  unfold bandCost
  split_ifs with h1 h2 h3 <;> try norm_num
  rcases abs_eq_abs.1 (h1.trans h2.symm) with h | h
  · exact ne hi hp hip h
  rcases abs_eq_abs.1 (h1.trans h3.symm) with h' | h'
  · exact ne hi hq hiq h'
  · exact ne hp hq hpq (by linarith)

/-! ## The bounds, with followers that rise in the band -/

/-- **Bounds.**  As `SevenOddRising.RisingBase`, without its condition on rising followers; instead the low follower that keeps a leader at `2/5` going stays low. -/
structure BandBase (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop where
  lo : ∀ j, j ≠ l → v - (palette col).card - 1 ≤ (x j).2 ∧ v - (palette col).card - 1 ≤ (y j).2
  hi : ∀ j, j ≠ l → (x j).2 ≤ v + 1 ∧ (y j).2 ≤ v + 1
  xl : v - 3 * (palette col).card - 3 ≤ (x l).2 ∧ (x l).2 ≤ v
  yl : v - 3 * (palette col).card - 3 ≤ (y l).2 ∧ (y l).2 ≤ v
  sd : 0 ≤ (x l).1 * (y l).1
  fa : 2 / 5 ≤ |(x l).1| → 2 / 5 ≤ |(y l).1|
  bk : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 → |(y l).1| < 2 / 5 ∨ ((y l).2 = (x l).2 ∧ ∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 1 / 10 ∧ (y j).2 < (x l).2 - 1 / 10) ∨
    (|(y l).1| = 2 / 5 ∧ (y l).2 = (x l).2 ∧ (x l).2 ≤ v - (palette col).card - 1)

theorem band_base (R : RisingBase col x y l v) (h : ∀ j, j ≠ l → (y j).2 ≤ (x j).2) : BandBase col x y l v :=
  ⟨R.lo, R.hi, R.xl, R.yl, R.sd, R.fa, fun hx => (R.bk hx).imp_right (Or.imp_left fun ⟨h1, j, j1, j2⟩ => ⟨h1, j, j1, j2, (h j j1).trans_lt j2⟩)⟩

namespace BandBase

variable (R : BandBase col x y l v)
include R

theorem move (h : Mv x y x') : BandBase col x' y l v := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have hle : |(x' l).1| ≤ |(x l).1| + β * (|(y l).1| - |(x l).1|) := by rw [e1]; exact SevenOddHeld.abs_mix b0 b1
  refine ⟨fun j hj => ⟨h.ge (R.lo j hj).1 (R.lo j hj).2, (R.lo j hj).2⟩, fun j hj => ⟨h.le (R.hi j hj).1 (R.hi j hj).2, (R.hi j hj).2⟩,
    ⟨h.ge R.xl.1 R.yl.1, h.le R.xl.2 R.yl.2⟩, R.yl, ?_, fun hx => ?_, fun hx => ?_⟩
  · rw [e1]
    nlinarith [mul_nonneg (sub_nonneg.2 b1) R.sd, mul_nonneg b0 (sq_nonneg (y l).1)]
  · by_contra hy
    rw [not_le] at hy
    have : |(x l).1| < 2 / 5 := not_le.1 fun h' => absurd (R.fa h') (not_le.2 hy)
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
      have hs : 0 < (x l).1 * (y l).1 := lt_of_le_of_ne R.sd (mul_ne_zero p1 p2).symm
      rw [e1, (SevenSpanOdd.mix_abs hs b0 b1).1] at hx
      rcases b0.eq_or_lt with h' | h'
      · rw [← h'] at hx; linarith
      · nlinarith
    have heq : (y l).2 = (x l).2 → (x' l).2 = (x l).2 := fun h' => by
      rw [hβ]; show (x l).2 + β * ((y l).2 - (x l).2) = _; rw [h']; ring
    rcases R.bk hx' with h1 | ⟨h1, j, hj, h3, h4⟩ | ⟨h1, h3, h4⟩
    · exact .inl h1
    · refine .inr (.inl ⟨by rw [heq h1, h1], j, hj, ?_, by rw [heq h1]; exact h4⟩)
      obtain ⟨γ, g0, g1, hγ⟩ := h j
      have : (x' j).2 = (x j).2 + γ * ((y j).2 - (x j).2) := by rw [hγ]; rfl
      rw [this, heq h1]
      rcases g0.eq_or_lt with h' | h'
      · rw [← h']; linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h3.le), mul_pos h' (sub_pos.2 h4)]
    · exact .inr (.inr ⟨h1, by rw [heq h3, h3], by rw [heq h3]; exact h4⟩)

theorem settled (C : Fix col x y e l) (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [SevenSpanOdd.offs_mid] at h1
  have key : |(y l).1| = 2 / 5 ∧ (x l).2 ≤ v - (palette col).card - 1 := by
    rcases R.bk (.inl h1.le) with h' | ⟨-, j, hj, h', -⟩ | ⟨h', -, h''⟩
    · exact absurd (R.fa h1.ge) (not_le.2 h')
    · have := h3 j (C.inn hj); linarith
    · exact ⟨h', h''⟩
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [SevenSpanOdd.offs_mid]; exact h1, by rw [SevenSpanOdd.offs_mid]; exact key.1⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  have := (R.lo f ((SevenSpanOdd.foll_iff C.ho C.hn C.hc C.hl).1 hf)).2
  linarith [key.2]

theorem close : SevenRow.Close (palette col).card x y v := fun i => by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rw [abs_le, abs_le]
  by_cases hi : i = l
  · rw [hi]
    obtain ⟨a1, a2⟩ := R.xl
    obtain ⟨b1, b2⟩ := R.yl
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨a1, a2⟩ := R.lo i hi
    obtain ⟨b1, b2⟩ := R.hi i hi
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A follower gets a new target. -/
theorem follow (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (h1 : v - (palette col).card - 1 ≤ (y' i).2) (h2 : (y' i).2 ≤ v + 1)
    (h3 : (x i).2 < (x l).2 - 1 / 10 → (y' i).2 < (x l).2 - 1 / 10) : BandBase col x y' l v := by
  have hl := hy l hi.symm
  refine ⟨fun j hj => ⟨(R.lo j hj).1, ?_⟩, fun j hj => ⟨(R.hi j hj).1, ?_⟩, R.xl, by rw [hl]; exact R.yl, by rw [hl]; exact R.sd, by rw [hl]; exact R.fa, fun hx => ?_⟩
  · by_cases h : j = i
    · rw [h]; exact h1
    · rw [hy j h]; exact (R.lo j hj).2
  · by_cases h : j = i
    · rw [h]; exact h2
    · rw [hy j h]; exact (R.hi j hj).2
  · rw [hl] at hx ⊢
    refine (R.bk hx).imp_right (Or.imp_left fun ⟨a1, j, a2, a3, a4⟩ => ⟨a1, j, a2, a3, ?_⟩)
    by_cases h : j = i
    · rw [h] at a3 ⊢; exact h3 a3
    · rw [hy j h]; exact a4

/-- The leader breaks. -/
theorem brk (ha : a ≠ l) (hav : (x a).2 ≤ v) (hy : ∀ j, j ≠ l → y' j = y j) (hd : ∀ j, j ≠ l → (x j).2 < (x l).2 - 1 / 10 → (y j).2 ≤ (x j).2) (K : Brk col x l (y' l)) :
    BandBase col x y' l v := by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have hg := K.ge (v - (palette col).card - 1) (fun j hj => (R.lo j hj).1) (by linarith [R.xl.1])
  refine ⟨fun j hj => by rw [hy j hj]; exact R.lo j hj, fun j hj => by rw [hy j hj]; exact R.hi j hj, R.xl, ⟨by linarith, K.le.trans R.xl.2⟩, ?_, fun hx => ?_, fun hx => ?_⟩
  · by_cases h0 : (x l).1 = 0
    · rw [h0, zero_mul]
    · exact (K.out h0).side.le
  · exact (K.out fun h0 => by rw [h0, abs_zero] at hx; linarith).far hx
  · rcases K.bk hx with h | ⟨h, j, hj, h'⟩ | ⟨h1, h2, h3⟩
    · exact .inl h
    · exact .inr (.inl ⟨h, j, hj, h', by rw [hy j hj]; exact (hd j hj h').trans_lt h'⟩)
    · exact .inr (.inr ⟨h1, h2, by linarith [h3 a ha]⟩)

/-- The new target of a leader at home or near it. -/
theorem near (hy : ∀ j, j ≠ l → y' j = y j) (h1 : |(x l).1| < 2 / 5) (h2 : |(y' l).1| < 2 / 5) (h3 : 0 ≤ (x l).1 * (y' l).1)
    (h4 : v - 3 * (palette col).card - 3 ≤ (y' l).2 ∧ (y' l).2 ≤ v) : BandBase col x y' l v :=
  ⟨fun j hj => by rw [hy j hj]; exact R.lo j hj, fun j hj => by rw [hy j hj]; exact R.hi j hj, R.xl, h4, h3, fun h => absurd h (not_le.2 h1), fun _ => .inl h2⟩

/-- From `2/5` a move does not come nearer. -/
theorem far (h : Mv x y x') (hlt : |(x' l).1| < 2 / 5) : |(x l).1| < 2 / 5 := by
  by_contra hx
  rw [not_lt] at hx
  have hy := R.fa hx
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have p1 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at hx; linarith
  have p2 : (y l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at hy; linarith
  have hs : 0 < (x l).1 * (y l).1 := lt_of_le_of_ne R.sd (mul_ne_zero p1 p2).symm
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  rw [e1, (SevenSpanOdd.mix_abs hs b0 b1).1] at hlt
  nlinarith

end BandBase

/-! ## The followers -/

theorem band_other (h7 : n = 7) (l f g i a b : Fin n) : ∃ p, p ≠ l ∧ p ≠ f ∧ p ≠ g ∧ p ≠ i ∧ p ≠ a ∧ p ≠ b := by
  by_contra hno
  push Not at hno
  have h1 : (Finset.univ : Finset (Fin n)) ⊆ {l, f, g, i, a, b} := fun p _ => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push Not at h
    exact h.2.2.2.2.2 (hno p h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1)
  have h2 := Finset.card_le_card h1
  have h3 : ({l, f, g, i, a, b} : Finset (Fin n)).card ≤ 6 := Finset.card_le_six
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- **`j` is the only one of its colour** among the followers besides `f` and `g`, and has the rank `2`.  Only such a follower can get a last signal for a wrong level. -/
def BandLone (col : Fin n → Fin m) (l f g j : Fin n) : Prop := rr col j = 2 ∧ ∀ p, p ≠ l → p ≠ f → p ≠ g → p ≠ j → rr col p = 1

/-- Apart from `f`, `g`, `c` and `i` there is a follower that never rises. -/
theorem band_anchor (h7 : n = 7) (l f g c i : Fin n) : ∃ a, a ≠ l ∧ a ≠ f ∧ a ≠ g ∧ a ≠ c ∧ a ≠ i ∧ ¬ BandLone col l f g a := by
  by_cases h : ∃ j, j ≠ l ∧ j ≠ f ∧ j ≠ g ∧ BandLone col l f g j
  · obtain ⟨j, j1, j2, j3, hj⟩ := h
    obtain ⟨a, a1, a2, a3, a4, a5, a6⟩ := band_other h7 l f g c i j
    refine ⟨a, a1, a2, a3, a4, a5, fun h => ?_⟩
    have := hj.2 a a1 a2 a3 a6
    have := h.1
    omega
  · obtain ⟨a, a1, a2, a3, a4, a5, -⟩ := band_other h7 l f g c i i
    exact ⟨a, a1, a2, a3, a4, a5, fun h' => h ⟨a, a1, a2, a3, h'⟩⟩

/-- **The followers.**  All but `f`, `g` and `c` are in the band from `B` to the level `Λ`, with their targets, or rest on their rows for `Λ`; a follower that is alone with its colour (`BandLone`) can also rise in the band.  `f`, `g` and `c` have been
called; they are between the lowest row and `Λ` and do not rise. -/
structure BandCrew (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f g c : Fin n) (B v Λ : ℝ) : Prop where
  b0 : B ≤ Λ
  bv : Λ ≤ v
  b1 : v ≤ B + 1 / 10
  ot : ∀ j, j ≠ l → j ≠ f → j ≠ g → j ≠ c → (B ≤ (y j).2 ∧ B ≤ (x j).2 ∧ (((y j).2 ≤ (x j).2 ∧ (x j).2 ≤ Λ) ∨ (BandLone col l f g j ∧ (y j).2 ≤ v ∧ (x j).2 ≤ v))) ∨ Dn col x y Λ j
  fo : ∀ j, j = f ∨ j = g ∨ j = c → Λ - 5 / 2 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ Λ

namespace BandCrew

variable (U : BandCrew col x y l f g c B v Λ)
include U

theorem low (j1 : j ≠ l) (h : (x j).2 < B) : (y j).2 ≤ (x j).2 := by
  by_cases hj : j = f ∨ j = g ∨ j = c
  · exact (U.fo j hj).2.1
  push Not at hj
  rcases U.ot j j1 hj.1 hj.2.1 hj.2.2 with ⟨-, h2, -⟩ | h2
  · linarith
  · rw [h2.1]

theorem top (j1 : j ≠ l) : (x j).2 ≤ v := by
  have := U.bv
  by_cases hj : j = f ∨ j = g ∨ j = c
  · exact (U.fo j hj).2.2.trans this
  push Not at hj
  rcases U.ot j j1 hj.1 hj.2.1 hj.2.2 with ⟨-, -, h | h⟩ | h2
  · exact h.2.trans this
  · exact h.2.2
  · have := h2.2; rw [row_eq] at this; linarith [rr_one col j]

theorem move (h : Mv x y x') : BandCrew col x' y l f g c B v Λ := by
  refine ⟨U.b0, U.bv, U.b1, fun j j1 j2 j3 j4 => ?_, fun j hj => ?_⟩
  · rcases U.ot j j1 j2 j3 j4 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, h.ge h2 h1, h3.imp (fun h3 => ⟨h.ge h3.1 le_rfl, h.le h3.2 (h3.1.trans h3.2)⟩) fun h3 => ⟨h3.1, h3.2.1, h.le h3.2.2 h3.2.1⟩⟩
    · exact .inr ⟨by rw [h.fix h1]; exact h1, by rw [h.fix h1]; exact h2⟩
  · obtain ⟨h1, h2, h3⟩ := U.fo j hj
    exact ⟨h1, h.ge h2 le_rfl, h.le h3 (h2.trans h3)⟩

/-- A follower in the band is on no row. -/
theorem up (hB : B ≤ (x j).2) (h : (x j).2 = rowOf col Λ j) : False := by
  rw [row_eq] at h; linarith [rr_one col j, U.b1, U.bv]

theorem dn_back (j1 : j ≠ l) (j2 : j ≠ f) (j3 : j ≠ g) (j4 : j ≠ c) (hd : Dn col x' y Λ j) : Dn col x y Λ j := by
  refine (U.ot j j1 j2 j3 j4).resolve_left fun ⟨a1, _, _⟩ => ?_
  have h1 := hd.2
  rw [← hd.1, row_eq] at h1
  linarith [rr_one col j, U.b1, U.bv]

/-- A follower on its row fixes the level. -/
theorem dn (hB : B ≤ Ξ) (hg : Gd col x Ξ j) (hd : Dn col x y Λ j) : Ξ = Λ := by
  have r := rr_one col j
  have := U.b1
  have := U.bv
  rcases hg with hg | hg
  · have h := hd.2; rw [row_eq] at h; linarith
  · have h := hd.2; rw [row_eq] at h hg; linarith

/-- A follower that never rises fixes the level, if the leader is near. -/
theorem lev (j1 : j ≠ l) (j2 : j ≠ f) (j3 : j ≠ g) (j4 : j ≠ c) (j5 : ¬ BandLone col l f g j) (hg : Gd col x Ξ j) {Y : ℝ} (h1 : Ξ - 1 / 3 ≤ Y) (h2 : Y ≤ Ξ) (h3 : Y ≤ v)
    (h4 : Dn col x y Λ j → Λ - 1 / 3 ≤ Y) : B ≤ Ξ ∧ Ξ ≤ Λ := by
  have r := rr_one col j
  have := U.b1
  rcases U.ot j j1 j2 j3 j4 with ⟨a1, a2, a3⟩ | hd
  · obtain ⟨-, a3⟩ := a3.resolve_right fun h => j5 h.1
    rcases hg with hg | hg
    · rw [← hg]; exact ⟨a2, a3⟩
    · rw [row_eq] at hg; linarith
  · have h5 := hd.2
    have h6 := h4 hd
    rw [row_eq] at h5
    have : Ξ = Λ := by
      rcases hg with hg | hg
      · linarith
      · rw [row_eq] at hg; linarith
    exact ⟨this ▸ U.b0, this.le⟩

/-- Two of the other followers with different ranks fix the level. -/
theorem lev_two (p1 : p ≠ l ∧ p ≠ f ∧ p ≠ g ∧ p ≠ c) (q1 : q ≠ l ∧ q ≠ f ∧ q ≠ g ∧ q ≠ c) (hp : rr col p = 1) (hq : rr col q = 2) (gp : Gd col x Ξ p) (gq : Gd col x Ξ q) : B ≤ Ξ ∧ Ξ ≤ Λ := by
  have b0 := U.b0
  have b1 := U.b1
  have bv := U.bv
  have a := (U.ot p p1.1 p1.2.1 p1.2.2.1 p1.2.2.2).imp_left fun ⟨h1, h2, h3⟩ => And.intro h2 (h3.resolve_right fun h => by have := h.1.1; omega).2
  have b := (U.ot q q1.1 q1.2.1 q1.2.2.1 q1.2.2.2).imp_left fun ⟨h1, h2, h3⟩ => And.intro h2 (h3.elim (fun h => h.2.trans bv) fun h => h.2.2)
  simp only [Dn, Gd, row_eq, hp, hq] at a b gp gq
  push_cast at a b gp gq
  rcases a with a | a <;> rcases b with b | b <;> rcases gp with gp | gp <;> rcases gq with gq | gq <;> constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- Who is on its row for the next level was so before, and then the level is the same. -/
theorem dn_next (hB : B ≤ Ξ) (hΛ : Ξ ≤ Λ) (hG : Gd col x Ξ j) (j1 : j ≠ l) (j2 : j ≠ f) (j3 : j ≠ g) (j4 : j ≠ c) (hd : Dn col x y' Ξ j) : Dn col x y Λ j ∧ Ξ = Λ := by
  have h := (U.ot j j1 j2 j3 j4).resolve_left fun ⟨a1, a2, a3⟩ => by
    have h1 := hd.2
    rw [row_eq] at h1
    linarith [rr_one col j, U.b1, U.bv]
  exact ⟨h, U.dn hB hG h⟩

/-- **The next level**: all followers but `i` are good for `Ξ`, and only `i` gets a target. -/
theorem next (hc : c = f ∨ c = g' ∨ c = i) (hg : g = f ∨ g = g') (hy : ∀ j, j ≠ l → j ≠ i → y' j = y j) (hB : B ≤ Ξ) (hΛ : Ξ ≤ Λ) (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (fl : f ≠ l)
    (gl : g' ≠ l) (hg' : g' = f ∨ g' = g ∨ g' = c) (hi : Ξ - 5 / 2 ≤ (y' i).2 ∧ (y' i).2 ≤ (x i).2 ∧ (x i).2 ≤ Ξ) : BandCrew col x y' l f g' i B v Ξ := by
  refine ⟨hB, hΛ.trans U.bv, U.b1, fun j j1 j2 j3 j4 => ?_, fun j hj => ?_⟩
  · have jc : j ≠ c := by rcases hc with h | h | h <;> rw [h] <;> assumption
    have jg : j ≠ g := by rcases hg with h | h <;> rw [h] <;> assumption
    have hg := hG j j1 j4
    have r := rr_one col j
    unfold Dn
    rw [hy j j1 j4]
    rcases U.ot j j1 j2 jg jc with ⟨a1, a2, a3⟩ | hd
    · rcases hg with hg | hg
      · refine .inl ⟨a1, a2, a3.imp (fun h => ⟨h.1, hg.le⟩) fun h => ⟨⟨h.1.1, fun p p1 p2 p3 p4 => h.1.2 p p1 p2 ?_ p4⟩, h.2⟩⟩
        rcases ‹g = f ∨ g = g'› with h' | h' <;> rw [h'] <;> assumption
      · rw [row_eq] at hg; linarith [U.b1, U.bv]
    · rw [U.dn hB hg hd]; exact .inr hd
  · by_cases h : j = i
    · rw [h]; exact hi
    · have h1 : j = f ∨ j = g ∨ j = c := by
        rcases hj with h' | h' | h'
        · exact .inl h'
        · rcases hg' with h'' | h'' | h'' <;> rw [h', h''] <;> simp
        · exact absurd h' h
      have jl : j ≠ l := by rcases hj with h' | h' | h' <;> [rw [h']; rw [h']; exact absurd h' h] <;> assumption
      rw [hy j jl h]
      obtain ⟨h2, h3, -⟩ := U.fo j h1
      exact ⟨by linarith, h3, gd_le (hG j jl h)⟩

end BandCrew

/-- **The target of `f` is on no level and on no row**, after a signal for the rank `κ`; after a signal for the rank `1` no fall is left for a follower that is not in an outermost column. -/
def BandOff (x y : Fin n → ℝ × ℝ) (f : Fin n) (κ : ℕ) (B Λ : ℝ) : Prop :=
  ((κ = 1 ∧ |(x f).1| ≠ 3 ∧ Λ - B < 263 / 5000) ∨ κ = 2) ∧ Λ - κ - 1 / 2 < (y f).2 ∧ (y f).2 ≤ B - κ - 3 / 10

theorem BandOff.mono (O : BandOff x y f κ B Λ) (h : Ξ ≤ Λ) : BandOff x y f κ B Ξ :=
  ⟨O.1.imp_left fun h' => ⟨h'.1, h'.2.1, by linarith [h'.2.2]⟩, by linarith [O.2.1], O.2.2⟩

theorem BandOff.under (O : BandOff x y f κ B Λ) : UnderOff y f B Λ := ⟨κ, O.1.imp And.left id, O.2⟩

/-- If `f` is on a place not above its row, its target is below this row, after a signal for the wrong rank `2`. -/
theorem BandOff.below (O : BandOff x y f κ B Λ) (T : UnderTeam col l f) (hB : B ≤ Λ) (h : (y f).2 ≤ rowOf col Λ f) : κ = 2 ∧ rr col f = 1 ∧ (y f).2 < rowOf col Λ f := by
  obtain ⟨h1, h2, h3⟩ := O
  rw [row_eq] at h ⊢
  rcases h1.imp And.left id with rfl | rfl <;> rcases SevenOddFresh.two_or T.hκ f with r | r <;> rw [r] at h <;> push_cast at h h2 h3
  · linarith
  · linarith
  · exact ⟨rfl, r, by rw [r]; push_cast; linarith⟩
  · linarith

/-- **A pattern of last signals in the view of `i`** (or of the leader, `i = l`).  Either all followers but `f` and `g` rest on their rows and `f` has a target below its row; or `i` is alone with its colour in the band and reads the rank `1`. -/
theorem band_pattern (U : BandCrew col x y l f g f B v Λ) (T : UnderTeam col l f) (C : Fix col x y e l) (O : BandOff x y f κ B Λ) (P : Pat col x (fun j => j ≠ l ∧ j ≠ i) M)
    (hi : i ≠ l → y i = x i ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ M - k - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ M - k) :
    ((∀ j, j ≠ l → j ≠ f → j ≠ g → Dn col x y Λ j) ∧ (y f).2 ≤ rowOf col Λ f) ∨
      (i ≠ l ∧ i ≠ f ∧ i ≠ g ∧ BandLone col l f g i ∧ B ≤ (x i).2 ∧ (∀ j, j ≠ l → j ≠ f → j ≠ g → j ≠ i → B ≤ (y j).2 ∧ B ≤ (x j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ Λ) ∧
        B + 1 ≤ M ∧ M ≤ Λ + 1) := by
  have b0 := U.b0
  have b1 := U.b1
  have bv := U.bv
  have two := SevenOddFresh.two_or T.hκ
  obtain ⟨a, a1, a2, a3, a4, -, -⟩ := band_other T.h7 l f g i i i
  obtain ⟨b, b1', b2, b3, b4, b5, -⟩ := band_other T.h7 l f g i a a
  obtain ⟨d, d1, d2, d3, d4, d5, d6⟩ := band_other T.h7 l f g i a b
  have ne : ∀ {i j : Fin n}, i ≠ l → j ≠ l → i ≠ j → (x i).1 ≠ (x j).1 := fun hi hj h h' => h (SevenSpanOdd.same_col C.hc (C.inn hi) (C.inn hj) h')
  -- one of the free followers is exactly on its row
  obtain ⟨s, ⟨s1, s2, s3, s4⟩, hs⟩ : ∃ s, (s ≠ l ∧ s ≠ f ∧ s ≠ g ∧ s ≠ i) ∧ (x s).2 = M - rr col s := by
    by_contra hno
    push Not at hno
    have oa := hno a ⟨a1, a2, a3, a4⟩
    have ob := hno b ⟨b1', b2, b3, b4⟩
    have od := hno d ⟨d1, d2, d3, d4⟩
    rcases abs_eq_abs.1 (P.2 a b ⟨a1, a4⟩ ⟨b1', b4⟩ oa ob) with h | h
    · exact ne a1 b1' b5.symm h
    rcases abs_eq_abs.1 (P.2 a d ⟨a1, a4⟩ ⟨d1, d4⟩ oa od) with h' | h'
    · exact ne a1 d1 d5.symm h'
    · exact ne b1' d1 d6.symm (by linarith)
  have band : ∀ {j}, j ≠ l → j ≠ f → j ≠ g → (B ≤ (y j).2 ∧ B ≤ (x j).2 ∧ (((y j).2 ≤ (x j).2 ∧ (x j).2 ≤ Λ) ∨ (BandLone col l f g j ∧ (y j).2 ≤ v ∧ (x j).2 ≤ v))) ∨ Dn col x y Λ j :=
    fun h1 h2 h3 => U.ot _ h1 h2 h3 h2
  rcases band s1 s2 s3 with hsb | hsd
  · -- in the band
    right
    have hsv := U.top s1
    have B2 := hsb.2.1
    -- the free followers besides `i` have the rank of `s`
    have same : ∀ {j}, j ≠ l → j ≠ f → j ≠ g → j ≠ i → rr col j = rr col s ∧ B ≤ (y j).2 ∧ B ≤ (x j).2 := fun {j} j1 j2 j3 j4 => by
      obtain ⟨h1, h2⟩ := P.1 j ⟨j1, j4⟩
      rcases band j1 j2 j3 with h | h
      · refine ⟨?_, h.1, h.2.1⟩
        have hjv := U.top j1
        rcases two j with r | r <;> rcases two s with r' | r' <;> rw [r] at h1 h2 ⊢ <;> rw [r'] at hs ⊢ <;> push_cast at * <;> exfalso <;> linarith [h.2.1]
      · exfalso
        have h3 := h.2
        rw [row_eq] at h3
        rcases two j with r | r <;> rcases two s with r' | r' <;> rw [r] at h1 h2 h3 <;> rw [r'] at hs <;> push_cast at * <;> linarith
    obtain ⟨p, q, ⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩, hp, hq⟩ := T.ranks C g
    -- so `i` is a free follower of the other rank
    have hif : i ≠ l ∧ i ≠ f ∧ i ≠ g ∧ rr col i ≠ rr col s := by
      by_cases h1 : p = i
      · subst h1
        have := (same q1 q2 q3 fun h => by rw [h] at hq; omega).1
        exact ⟨p1, p2, p3, by omega⟩
      · have h2 := (same p1 p2 p3 h1).1
        have h3 : q = i := by_contra fun h3 => by have := (same q1 q2 q3 h3).1; omega
        subst h3
        exact ⟨q1, q2, q3, by omega⟩
    obtain ⟨i1, i2, i3, i4⟩ := hif
    obtain ⟨-, k, k1, k2, k3, k4⟩ := hi i1
    have rs : rr col s = 1 := by
      refine (two s).resolve_right fun r => ?_
      have ri : rr col i = 1 := (two i).resolve_right fun h => i4 (h.trans r.symm)
      obtain ⟨u, u1, u2, u3, u4⟩ := T.many i i i1
      have ru : rr col u = 1 := by unfold rr at ri ⊢; rw [u4]; exact ri
      have hug : u = g := by_contra fun h => by have := (same u1 u2 h u3).1; omega
      have h1 := (P.1 u ⟨u1, u3⟩).1
      have h2 := (U.fo u (.inr (.inl hug))).2.2
      rw [ru] at h1
      rw [r] at hs
      push_cast at h1 hs
      linarith
    have ri : rr col i = 2 := (two i).resolve_left fun h => i4 (h.trans rs.symm)
    have lone : BandLone col l f g i := ⟨ri, fun p p1 p2 p3 p4 => (same p1 p2 p3 p4).1.trans rs⟩
    have fine : ∀ j, j ≠ l → j ≠ f → j ≠ g → j ≠ i → B ≤ (y j).2 ∧ B ≤ (x j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ Λ := fun j j1 j2 j3 j4 => by
      obtain ⟨h1, h2, h3⟩ := same j1 j2 j3 j4
      rcases band j1 j2 j3 with h | h
      · exact ⟨h2, h3, h.2.2.resolve_right fun h' => by have := h'.1.1; omega⟩
      · exact (U.up h3 h.2).elim
    have hsΛ := (fine s s1 s2 s3 s4).2.2.2
    rw [rs] at hs
    push_cast at hs
    refine ⟨i1, i2, i3, lone, ?_, fine, by linarith, by linarith⟩
    rcases band i1 i2 i3 with h | h
    · exact h.2.1
    · exfalso
      have h3 := h.2
      rw [row_eq, ri] at h3
      have : (k : ℝ) ≤ 2 := by exact_mod_cast k2
      push_cast at h3
      linarith
  · -- on the rows
    left
    have hM : M = Λ - 1 / 2 := by have := hsd.2; rw [row_eq] at this; linarith
    subst hM
    have hd : ∀ j, j ≠ l → j ≠ f → j ≠ g → Dn col x y Λ j := fun j j1 j2 j3 => (band j1 j2 j3).resolve_left fun h => by
      by_cases h4 : j = i
      · subst h4
        obtain ⟨-, k, k1, -, -, k3⟩ := hi j1
        have : (1 : ℝ) ≤ k := by exact_mod_cast k1
        linarith [h.2.1]
      · linarith [(P.1 j ⟨j1, h4⟩).2, rr_one col j, h.2.1]
    refine ⟨hd, ?_⟩
    obtain ⟨-, f2, f3⟩ := U.fo f (.inl rfl)
    by_cases hif : i = f
    · exfalso
      subst hif
      obtain ⟨h1, k', k1, k2, k3, k4⟩ := hi T.fl
      obtain ⟨hk, o1, o2⟩ := O
      rw [← h1] at k3 k4
      interval_cases k' <;> rcases hk.imp And.left id with rfl | rfl <;> push_cast at * <;> linarith
    · have h1 := (P.1 f ⟨T.fl, fun h => hif h.symm⟩).2
      rw [row_eq]; linarith

/-! ## The leader -/

/-- **The leader was on the signal point of `c`** for the rank `k` under `Λ`, with the angle `N π/14`, and has since gone only outwards, and not up inside `2/5`. -/
structure BandAt (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l c : Fin n) (Λ : ℝ) (k N : ℕ) : Prop where
  cl : c ≠ l
  k1 : 1 ≤ k
  k2 : k ≤ 2
  N1 : 1 ≤ N
  Nl : N * tau < Real.pi / 2
  Nc : (N : ℝ) = (|(x c).1| - 1) * 2 + k
  x0 : 0 < (x l).1 * (x c).1
  rg : 2 / 5 ≤ |(x l).1| ∨ Real.cos (N * tau) / 3 ≤ |(x l).1| ∧ (x l).2 ≤ Λ - Real.sin (N * tau) / 3
  ou : Out (x l) (y l) (fun _ : Fin n => False) x

theorem BandAt.move (A : BandAt col x y l c Λ k N) (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) : BandAt col x' y l c Λ k N := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have hs := out_step (x := x) A.ou b0 b1
  have hm := A.ou.move b0 b1
  rw [← hβ] at hs hm
  have hc := C.same C' A.cl
  exact ⟨A.cl, A.k1, A.k2, A.N1, A.Nl, by rw [hc]; exact A.Nc, by rw [hc]; exact under_side hs.side A.x0, under_out A.rg hs, hm.mono fun _ h => h.elim⟩

/-- The leader is on the ray to a signal point of `q`: it is the point of `c` under a level not higher, or the level has fallen (as `SevenOddUnder.UnderAim.reach`, which needs the whole state `UnderAim`). -/
theorem BandAt.reach (A : BandAt col x y l c Λ k N) (T : UnderTeam col l f) (C : Fix col x y e l) {t : ℝ} {k' : ℕ} (hq : q ≠ l) (k1 : 1 ≤ k') (k2 : k' ≤ 2) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (hx : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x q).1 k') t) : (q = c ∧ k' = k ∧ t = 1 ∧ Ξ ≤ Λ) ∨
      ∃ N' : ℕ, 1 ≤ N' ∧ N' < N ∧ Ξ ≤ Λ - (Real.sin (N * tau) - Real.sin (N' * tau)) / 3 := by
  obtain ⟨N', n1, n2, n3, n4, n5, n6⟩ := sig_seven C T.h7 T.hκ hq k1 k2 (rfl : sig n (palette col).card 0 Ξ (x q).1 k' = _)
  set S := sig n (palette col).card 0 Ξ (x q).1 k'
  have e1 : (x l).1 = t * S.1 := by rw [hx]; unfold onWay; simp only; ring
  have e2 : (x l).2 = Ξ - t * (Real.sin (N' * tau) / 3) := by
    have : (x l).2 = Ξ + t * (S.2 - Ξ) := by rw [hx]; rfl
    rw [this, n5]; ring
  rcases under_reach A.Nl n2 A.rg t0 t1 (by rw [e1, abs_mul, abs_of_nonneg t0, n4]) e2 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · left
    have hx0 := A.x0
    rw [e1, h2, one_mul] at hx0
    have hs := under_side n6 hx0
    have hN : (|(x q).1| - 1) * 2 + (k' : ℝ) = (|(x c).1| - 1) * 2 + k := by rw [← n3, ← A.Nc, h1]
    have ck : k' = k ∧ |(x q).1| = |(x c).1| := by
      have a1 := A.k1
      have a2 := A.k2
      have h4 : k' = k := by
        rcases abs_col C T.h7 hq with h | h | h <;> rcases abs_col C T.h7 A.cl with h' | h' | h' <;> rw [h, h'] at hN <;> interval_cases k' <;> interval_cases k <;>
          first | rfl | (exfalso; norm_num at hN)
      exact ⟨h4, by rw [h4] at hN; linarith⟩
    refine ⟨SevenSpanOdd.same_col C.hc (C.inn hq) (C.inn A.cl) ?_, ck.1, h2, h3⟩
    rcases abs_eq_abs.1 ck.2 with h | h
    · exact h
    · rw [h] at hs; nlinarith [sq_nonneg (x c).1]
  · exact .inr ⟨N', n1, h1, h2⟩

/-- **What the falls have cost.**  If another follower than `f` is called, `f` has paid for a fall; and `g`, if it is not `f`, too. -/
def BandPaid (x : Fin n → ℝ × ℝ) (f g c : Fin n) (v Λ : ℝ) : Prop :=
  (c ≠ f → Λ ≤ v - bandCost (x f).1) ∧ (g ≠ f → Λ ≤ v - bandCost (x f).1 - bandCost (x g).1)

/-- **What is known of the target of `f`.**  If `f` is the called one: no fall is left for it, or its target is near the row of the signal for the rank `κ`.  If another follower is called: the target of `f` is on no level and no row. -/
def BandBd (x y : Fin n → ℝ × ℝ) (f c : Fin n) (κ k : ℕ) (B Λ : ℝ) : Prop :=
  (c = f ∧ (Λ - B < bandCost (x f).1 ∨ (k = κ ∧ (y f).2 ≤ B - k - 3 / 10 ∧ (k = 1 → |(x f).1| ≠ 3)))) ∨ (c ≠ f ∧ BandOff x y f κ B Λ)

/-- **`c` has been called**, and the leader has not been in a service since then. -/
structure BandAim (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f g c : Fin n) (κ : ℕ) (B v Λ : ℝ) (k N : ℕ) : Prop where
  ba : BandBase col x y l v
  gl : g ≠ l
  cr : BandCrew col x y l f g c B v Λ
  lt : BandAt col x y l c Λ k N
  rk : Λ - k - 1 / 2 ≤ (y c).2
  dp : (∃ j, j ≠ l ∧ j ≠ f ∧ j ≠ g ∧ j ≠ c ∧ Dn col x y Λ j) → |(x l).1| < 2 / 5 → Λ - 1 / 3 ≤ (x l).2 ∧ Λ - 1 / 3 ≤ (y l).2
  bd : BandBd x y f c κ k B Λ
  pd : BandPaid x f g c v Λ

/-- **Nobody is called now.**  `f`, and `g` if it is another robot, have been called before; `f` has a target on no level and no row.  The leader is on its way outwards, or on the ray of a service, or not lower than `Λ`, or on the middle column. -/
structure BandFree (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f g : Fin n) (κ : ℕ) (B v Λ : ℝ) : Prop where
  ba : BandBase col x y l v
  gl : g ≠ l
  cr : BandCrew col x y l f g f B v Λ
  off : BandOff x y f κ B Λ
  nw : (∀ j, j ≠ l → j ≠ f → j ≠ g → Dn col x y Λ j) → rowOf col Λ f < (y f).2
  pd : Λ ≤ v - bandCost (x f).1 ∧ (g ≠ f → Λ ≤ v - bandCost (x f).1 - bandCost (x g).1)
  dp : (∃ j, j ≠ l ∧ j ≠ f ∧ j ≠ g ∧ Dn col x y Λ j) → |(x l).1| < 2 / 5 → Λ - 1 / 3 ≤ (x l).2 ∧ Λ - 1 / 3 ≤ (y l).2
  ld : ((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x) ∨
    (∃ q, q ≠ l ∧ ∃ L t t', Λ ≤ L ∧ L ≤ v ∧ 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 L (signalFor col x 0 L q) t ∧
      y l = onWay 0 L (signalFor col x 0 L q) t' ∧ (t = 1 → t' = 1 ∨ (x q).2 ≤ rowOf col L q)) ∨
    (Λ ≤ (x l).2 ∧ Λ ≤ (y l).2) ∨ ((x l).1 = 0 ∧ (y l).2 ≤ (x l).2 ∧ ((y l).1 = 0 ∨ (y l).2 = (x l).2))

/-- **A call of `i`** has just been obeyed. -/
def BandCall (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f g i : Fin n) (κ : ℕ) (B v : ℝ) : Prop :=
  ∃ Λ k N, BandAim col x y l f g i κ B v Λ k N ∧ x l = sig n (palette col).card 0 Λ (x i).1 k ∧ ∀ j, j ≠ l → j ≠ i → Gd col x Λ j

/-- **Two called robots, all others served**: the state `SevenOddFresh.Called` with a second called follower `g` that is not at rest on its row.  `f` has the rank `1` and a target below its row; all robots but `f` and `g` rest, the followers among them on their rows. -/
structure BandTwo (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f g : Fin n) (Λ : ℝ) : Prop where
  gl : g ≠ l
  gf : g ≠ f
  srv : Srv col x l Λ
  good : ∀ j, j ≠ l → Gd col x Λ j
  rest : ∀ j, j ≠ f → j ≠ g → y j = x j
  rows : ∀ j, j ≠ l → j ≠ f → j ≠ g → (x j).2 = rowOf col Λ j
  rf : rr col f = 1
  tf : Λ - 5 / 2 < (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ Λ ∧ (y f).2 < rowOf col Λ f
  tg : Λ - 5 / 2 ≤ (y g).2 ∧ (y g).2 ≤ (x g).2 ∧ (x g).2 ≤ Λ
  ng : ¬ Dn col x y Λ g

/-- **The leader is sunk**: it is lower than `B - 4/5` when it is near.  `a` and `b` are in the band and have the rank `1`, `i` has the rank `2` and is not much lower, `f` has a target far below. -/
structure BandSunk (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f i a b : Fin n) (B v : ℝ) : Prop where
  ba : BandBase col x y l v
  hv : v ≤ B + 1 / 10
  fl : f ≠ l ∧ f ≠ i
  il : i ≠ l
  al : a ≠ l ∧ a ≠ i ∧ a ≠ f
  bl : b ≠ l ∧ b ≠ i ∧ b ≠ f ∧ b ≠ a
  ri : rr col i = 2
  ra : rr col a = 1 ∧ rr col b = 1
  aa : (B ≤ (x a).2 ∧ B ≤ (y a).2) ∧ (x a).2 ≤ v ∧ (y a).2 ≤ v
  bb : (B ≤ (x b).2 ∧ B ≤ (y b).2) ∧ (x b).2 ≤ v ∧ (y b).2 ≤ v
  ii : B - 1 / 4 ≤ (x i).2 ∧ B - 1 / 4 ≤ (y i).2
  ff : (y f).2 ≤ B - 13 / 10
  lw : (x l).2 ≤ B - 4 / 5 ∧ (y l).2 ≤ (x l).2
  dn : ∀ j, j ≠ l → (x j).2 < (x l).2 - 1 / 10 → (y j).2 ≤ (x j).2

/-- **The new state after a call.** -/
theorem band_new (T : UnderTeam col l f) (C : Fix col x y e l) (hB : BandBase col x y' l v) (gl : g ≠ l) (U : BandCrew col x y' l f g i B v Ξ) (hi : i ≠ l)
    (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : x l = sig n (palette col).card 0 Ξ (x i).1 k) (ho : Out (x l) (y' l) (fun _ : Fin n => False) x) (hr : Ξ - k - 1 / 2 ≤ (y' i).2)
    (hd : (∃ j, j ≠ l ∧ j ≠ f ∧ j ≠ g ∧ j ≠ i ∧ Dn col x y' Ξ j) → |(x l).1| < 2 / 5 → Ξ - 1 / 3 ≤ (y' l).2)
    (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (hb : BandBd x y' f i κ k B Ξ) (hp : BandPaid x f g i v Ξ) : BandCall col x y' l f g i κ B v := by
  obtain ⟨N, N1, N2, N3, N4, N5, N6⟩ := sig_seven C T.h7 T.hκ hi k1 k2 hs
  obtain ⟨-, -, c3, -, -⟩ := C.facts hi k1 (by rw [T.hκ]; exact k2) hs
  exact ⟨Ξ, k, N, ⟨hB, gl, U, ⟨hi, k1, k2, N1, N2, N3, N6, .inr ⟨N4.ge, N5.le⟩, ho⟩, hr, fun h h' => ⟨c3.le, hd h h'⟩, hb, hp⟩, hs, hG⟩

theorem BandPaid.same (h : BandPaid x f g c v Λ) (hf : (x' f).1 = (x f).1) (hg : (x' g).1 = (x g).1) : BandPaid x' f g c v Λ := by
  unfold BandPaid; rw [hf, hg]; exact h

/-- The target of `f` after a signal for `f`, if its place was the target of an earlier signal. -/
theorem band_again (O : BandOff x y f κ B Λ) (hΞ : Ξ ≤ Λ) (hB : B ≤ Ξ) (hyf : y f = x f) (k1 : 1 ≤ k) (k2 : k ≤ 2)
    (h1 : Ξ - k - 1 / 2 ≤ (x f).2) (h2 : (y' f).2 ≤ (x f).2) : BandBd x y' f f κ k B Ξ := by
  obtain ⟨o1, o2, o3⟩ := O
  rw [hyf] at o2 o3
  refine .inl ⟨rfl, ?_⟩
  rcases o1 with ⟨rfl, a1, a2⟩ | rfl
  · left
    unfold bandCost; rw [ite_eq_right a1]; linarith
  · right
    have : k = 2 := by
      by_contra h
      have : k = 1 := by omega
      subst this
      push_cast at *
      linarith
    subst this
    exact ⟨rfl, by linarith, fun h => by omega⟩

namespace BandAim

variable (A : BandAim col x y l f g c κ B v Λ k N)
include A

/-- **A move keeps the state.** -/
theorem move (T : UnderTeam col l f) (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) : BandAim col x' y l f g c κ B v Λ k N := by
  have ef := C.same C' T.fl
  refine ⟨A.ba.move h, A.gl, A.cr.move h, A.lt.move C h C', A.rk, fun ⟨j, j1, j2, j3, j4, hd⟩ hlt => ?_, ?_, A.pd.same ef (C.same C' A.gl)⟩
  · obtain ⟨p1, p2⟩ := A.dp ⟨j, j1, j2, j3, j4, A.cr.dn_back j1 j2 j3 j4 hd⟩ (A.ba.far h hlt)
    exact ⟨h.ge p1 p2, p2⟩
  · have := A.bd
    unfold BandBd BandOff at this ⊢
    rw [ef]; exact this

/-- **A fall is paid by the called robot.**  After it `f` has a target on no level and no row; the called robot is `f`, or it is the second one, `g'`, from now on. -/
theorem fall (T : UnderTeam col l f) (C : Fix col x y e l) {N' : ℕ} (hB : B ≤ Ξ) (n1 : 1 ≤ N') (n2 : N' < N) (h : Ξ ≤ Λ - (Real.sin (N * tau) - Real.sin (N' * tau)) / 3) :
    Ξ < Λ ∧ BandOff x y f κ B Ξ ∧ ∃ g', g' ≠ l ∧ (g = f ∨ g = g') ∧ (g' = f ∨ g' = g ∨ g' = c) ∧ (c = f ∨ c = g') ∧
      Ξ ≤ v - bandCost (x f).1 ∧ (g' ≠ f → Ξ ≤ v - bandCost (x f).1 - bandCost (x g').1) := by
  obtain ⟨h1, h2⟩ := band_cost C T.h7 A.lt.cl A.lt.k2 A.lt.Nc A.lt.Nl n1 n2
  have bv := A.cr.bv
  have b1 := A.cr.b1
  have gf := (band_cost_ge (x f).1).1
  have gg := (band_cost_ge (x g).1).1
  have gc := (band_cost_ge (x c).1).1
  refine ⟨by linarith, ?_⟩
  rcases A.bd with ⟨rfl, hb⟩ | ⟨hc, hO⟩
  · obtain ⟨h3, h4, h5⟩ := hb.resolve_left fun hb => by linarith
    refine ⟨?_, g, A.gl, .inr rfl, .inr (.inl rfl), .inl rfl, by linarith, fun h => by have := A.pd.2 h; linarith⟩
    have hk := A.rk
    subst h3
    refine ⟨?_, by linarith, h4⟩
    have k1 := A.lt.k1
    have k2 := A.lt.k2
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · exact .inl ⟨rfl, h5 rfl, by linarith [h2 rfl (h5 rfl)]⟩
    · exact .inr rfl
  · refine ⟨hO.mono (by linarith), ?_⟩
    have p1 := A.pd.1 hc
    by_cases hg : g = f
    · exact ⟨c, A.lt.cl, .inl hg, .inr (.inr rfl), .inr rfl, by linarith, fun _ => by linarith⟩
    · have p2 := A.pd.2 hg
      by_cases hcg : c = g
      · exact ⟨g, A.gl, .inr rfl, .inr (.inl rfl), .inr hcg, by linarith, fun _ => by linarith⟩
      · exfalso
        have := band_three C T.fl A.gl A.lt.cl (Ne.symm hg) (Ne.symm hc) (Ne.symm hcg)
        linarith

/-- **A follower looks**: nothing changes, or it obeys a call. -/
theorem foll (T : UnderTeam col l f) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j)
    (hL : Look col x i (y' i)) : y' = y ∨ ∃ g', (g = f ∨ g = g') ∧ (c = f ∨ c = g' ∨ c = i) ∧ BandCall col x y' l f g' i κ B v := by
  have h0 : (x l).1 ≠ 0 := fun h => by have := A.lt.x0; rw [h, zero_mul] at this; exact lt_irrefl _ this
  have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨Ξ, k', k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact .inl (funext fun j => by
      by_cases hj : j = i
      · rw [hj, h, hyi]
      · exact hy j hj)
  right
  obtain ⟨c1, c2, c3, c4, c5⟩ := C.facts hi k1 k2 k3
  rw [T.hκ] at k2
  obtain ⟨j, j1, j2, j3, j4, j5, j6⟩ := band_anchor (col := col) T.h7 l f g c i
  have hxv := A.ba.xl.2
  have hv := A.cr.b1
  have bv := A.cr.bv
  obtain ⟨hB, hΛ⟩ := A.cr.lev j1 j2 j3 j4 j6 (hG j j1 j5) c3.le c2.le hxv fun hd => (A.dp ⟨j, j1, j2, j3, j4, hd⟩ (by linarith)).1
  have hyl := hy l hi.symm
  have hy' : ∀ j, j ≠ l → j ≠ i → y' j = y j := fun j _ h => hy j h
  unfold row at r1 z2
  have kk : (k' : ℝ) ≤ 2 := by exact_mod_cast k2
  have hBa : BandBase col x y' l v := A.ba.follow hi hy (by rw [hK]; linarith) (by linarith) fun h => z3.trans_lt h
  have hOu : Out (x l) (y' l) (fun _ : Fin n => False) x := by rw [hyl]; exact A.lt.ou
  have new : ∀ g', g' ≠ l → (c = f ∨ c = g' ∨ c = i) → (g = f ∨ g = g') → (g' = f ∨ g' = g ∨ g' = c) → BandBd x y' f i κ k' B Ξ → BandPaid x f g' i v Ξ → BandCall col x y' l f g' i κ B v :=
    fun g' gl hc hg hg' hb hp => by
    refine band_new T C hBa gl (A.cr.next hc hg hy' hB hΛ hG T.fl gl hg' ⟨by linarith, z3, r2⟩) hi k1 k2 k3 hOu (by linarith) (fun ⟨j, j1, j2, j3, j4, hd⟩ hlt => ?_) hG hb hp
    have jc : j ≠ c := by rcases hc with h | h | h <;> rw [h] <;> assumption
    have jg : j ≠ g := by rcases hg with h | h <;> rw [h] <;> assumption
    obtain ⟨hd, he⟩ := A.cr.dn_next hB hΛ (hG j j1 j4) j1 j2 jg jc hd
    rw [he, hyl]
    exact (A.dp ⟨j, j1, j2, jg, jc, hd⟩ hlt).2
  rcases A.lt.reach T C (t := 1) hi k1 k2 zero_le_one le_rfl (by rw [onWay_one]; exact k3) with ⟨rfl, rfl, -, -⟩ | ⟨N', n1, n2, n4⟩
  · refine ⟨g, .inr rfl, .inr (.inr rfl), new g A.gl (.inr (.inr rfl)) (.inr rfl) (.inr (.inl rfl)) ?_ ⟨fun h => hΛ.trans (A.pd.1 h), fun h => hΛ.trans (A.pd.2 h)⟩⟩
    rcases A.bd with ⟨rfl, h | ⟨h1, h2, h3⟩⟩ | ⟨h1, h2⟩
    · exact .inl ⟨rfl, .inl (by linarith)⟩
    · exact .inl ⟨rfl, .inr ⟨h1, by rw [hyi] at h2; linarith, h3⟩⟩
    · refine .inr ⟨h1, ?_⟩
      have := h2.mono hΛ
      unfold BandOff at this ⊢
      rw [hy f h1.symm]; exact this
  · obtain ⟨-, ho, g', gl, g1, g2, g3, g4, g5⟩ := A.fall T C hB n1 n2 n4
    refine ⟨g', g1, g3.imp_right .inl, new g' gl (g3.imp_right .inl) g1 g2 ?_ ⟨fun _ => g4, g5⟩⟩
    by_cases hif : i = f
    · subst hif
      exact band_again ho le_rfl hB hyi k1 k2 (by linarith) z3
    · refine .inr ⟨hif, ?_⟩
      unfold BandOff at ho ⊢
      rw [hy f (Ne.symm hif)]; exact ho

end BandAim

/-! ## The leader looks -/

/-- **All other followers are served and `f` has a target below its row**: the state `Called` of `SevenOddFresh`, or the same with a second called robot. -/
theorem band_served (T : UnderTeam col l f) (gl : g ≠ l) (hS : Srv col x l Λ) (U : BandCrew col x y l f g f B v Λ) (O : BandOff x y f κ B Λ) (hyl : y l = x l) (hG : ∀ j, j ≠ l → Gd col x Λ j)
    (hd : ∀ j, j ≠ l → j ≠ f → j ≠ g → Dn col x y Λ j) (hl : (y f).2 ≤ rowOf col Λ f) : UnderEnd col x y l f Λ ∨ (κ = 2 ∧ BandTwo col x y l f g Λ) := by
  obtain ⟨rfl, h1, h2⟩ := O.below T U.b0 hl
  obtain ⟨f1, f2, f3⟩ := U.fo f (.inl rfl)
  have ho := O.2.1
  push_cast at ho
  by_cases hg : g = f ∨ Dn col x y Λ g
  · refine .inl ⟨hS, fun j hj => ?_, f1, f2, h2⟩
    by_cases hjl : j = l
    · rw [hjl, hyl]
    by_cases hjg : j = g
    · rw [hjg] at hj ⊢; exact (hg.resolve_left hj).1
    · exact (hd j hjl hj hjg).1
  · push Not at hg
    refine .inr ⟨rfl, ⟨gl, hg.1, hS, hG, fun j j1 j2 => ?_, fun j j1 j2 j3 => (hd j j1 j2 j3).2, h1, ⟨by linarith, f2, f3, h2⟩, U.fo g (.inr (.inl rfl)), hg.2⟩⟩
    by_cases hjl : j = l
    · rw [hjl, hyl]
    · exact (hd j hjl j1 j2).1

/-- The bounds under the level `Λ`, if all followers but `f` are good for it. -/
theorem BandCrew.bounds (U : BandCrew col x y l f g c B v Λ) (T : UnderTeam col l f) (hG : ∀ j, j ≠ l → j ≠ f → Gd col x Λ j) (hj : j ≠ l) :
    (Λ - 3 ≤ (x j).2 ∧ Λ - 3 ≤ (y j).2) ∧ ((x j).2 ≤ Λ + 1 ∧ (y j).2 ≤ Λ + 1) ∧ ((y j).2 ≤ (x j).2 ∨ Λ ≤ (x j).2) := by
  have b0 := U.b0
  have b1 := U.b1
  have bv := U.bv
  by_cases h : j = f ∨ j = g ∨ j = c
  · obtain ⟨h1, h2, h3⟩ := U.fo j h
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, .inl h2⟩
  push Not at h
  rcases U.ot j hj h.1 h.2.1 h.2.2 with ⟨h1, h2, h3⟩ | h1
  · have h4 := U.top hj
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, ?_⟩, ?_⟩
    · rcases h3 with h3 | h3 <;> linarith [h3.1, h3.2]
    · refine .inr ((hG j hj h.1).elim (fun h => h.ge) fun h' => (U.up h2 h').elim)
  · have h2 := h1.2
    rw [row_eq] at h2
    rw [h1.1]
    refine ⟨?_, ?_, .inl le_rfl⟩ <;> rcases under_rr T j with h | h <;> rw [h] at h2 <;> constructor <;> linarith

/-- **The leader serves**: all followers are good for `Λ`, and the leader takes a new target. -/
theorem band_good (T : UnderTeam col l f) (C : Fix col x y e l) (R : BandBase col x y l v) (gl : g ≠ l) (U : BandCrew col x y l f g f B v Λ) (O : BandOff x y f κ B Λ)
    (nw : (∀ j, j ≠ l → j ≠ f → j ≠ g → Dn col x y Λ j) → rowOf col Λ f < (y f).2) (pd : Λ ≤ v - bandCost (x f).1 ∧ (g ≠ f → Λ ≤ v - bandCost (x f).1 - bandCost (x g).1))
    (hd : (∃ j, j ≠ l ∧ j ≠ f ∧ j ≠ g ∧ Dn col x y Λ j) → |(x l).1| < 2 / 5 → Λ - 1 / 3 ≤ (x l).2) (hG : ∀ j, j ≠ l → Gd col x Λ j) (hy : ∀ j, j ≠ l → y' j = y j)
    (hz : y' l ≠ x l) (hN : Snd col x l) (hS : SevenOddHeld.Sd col x l (y' l)) (hr : (x l).1 ≠ 0 → ∃ q, q ≠ l ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 Λ (signalFor col x 0 Λ q) t) :
    BandFree col x y' l f g κ B v Λ := by
  have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
  have b0 := U.b0
  have b1 := U.b1
  have bv := U.bv
  have yf := hy f T.fl
  have dn : ∀ {j}, j ≠ l → Dn col x y' Λ j → Dn col x y Λ j := fun {j} hj h => ⟨by rw [← hy j hj]; exact h.1, h.2⟩
  have U' : BandCrew col x y' l f g f B v Λ := ⟨U.b0, U.bv, U.b1, fun j j1 j2 j3 j4 => by unfold Dn; rw [hy j j1]; exact U.ot j j1 j2 j3 j4,
    fun j hj => by rw [hy j (by rcases hj with h | h | h <;> rw [h] <;> [exact T.fl; exact gl; exact T.fl])]; exact U.fo j hj⟩
  -- the new state from the new base, the heights and the way of the leader
  have build : |(x l).1| < 2 / 5 → |(y' l).1| < 2 / 5 → 0 ≤ (x l).1 * (y' l).1 → (v - 9 ≤ (y' l).2 ∧ (y' l).2 ≤ v) →
      (|(x l).1| < 2 / 5 → Λ - 1 / 3 ≤ (y' l).2) → _ → BandFree col x y' l f g κ B v Λ := fun h1 h2 h3 h4 h5 h6 =>
    ⟨R.near hy h1 h2 h3 ⟨by rw [hK]; linarith [h4.1], h4.2⟩, gl, U', by unfold BandOff at O ⊢; rw [yf]; exact O,
      fun h => by rw [yf]; exact nw fun j j1 j2 j3 => dn j1 (h j j1 j2 j3), pd,
      fun ⟨j, j1, j2, j3, h⟩ hlt => ⟨hd ⟨j, j1, j2, j3, dn j1 h⟩ hlt, h5 hlt⟩, h6⟩
  obtain ⟨-, hSd⟩ := hS.resolve_left hz
  by_cases h0 : (x l).1 = 0
  · have a0 : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
    rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ, hG', β, b0', b1', h⟩
    · exfalso
      rcases band_pattern U T C O (i := l) ⟨fun j hj => hP.1 j hj.1, fun j g hj hg => hP.2 j g hj.1 hg.1⟩ fun h => absurd rfl h with ⟨h1, h2⟩ | h
      · linarith [nw h1]
      · exact h.1 rfl
    obtain ⟨p, p', hp, hp', hne⟩ := two_ranks C.h2 C.tw l
    obtain rfl := SevenOddHeld.gd_two (hG p hp) (hG p' hp') (hG' p hp) (hG' p' hp') hne
    rcases h with ⟨-, h1, i, hi, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
    · obtain ⟨-, r1, r2, r3⟩ := C.ray hi b0' b1' h3
      refine build a0 (by linarith) (by rw [h0, zero_mul]) ⟨by linarith, by linarith⟩ (fun _ => r1)
        (.inr (.inl ⟨i, hi, Ξ, 0, β, le_rfl, bv, le_rfl, zero_le_one, b0', b1', ?_, h3, fun h => absurd h zero_ne_one⟩))
      rw [onWay_zero]; exact Prod.ext h0 h1
    · exact absurd h0 h1
    · -- the leader is at home already, or all followers are on their rows
      exfalso
      rcases SevenOddMate.place C h0 hN with h2 | ⟨Ξ', h2, -, -⟩
      · have h3 := SevenOddHeld.gd_two (hG p hp) (hG p' hp') (h2 p hp) (h2 p' hp') hne
        refine hz ?_
        rw [h1]; unfold partWay
        exact Prod.ext (by simp only; rw [h0]; ring) (by simp only; rw [h3]; ring)
      · obtain ⟨p, q, ⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩, hp, hq⟩ := T.ranks C g
        have hΞ : Ξ' ≤ Ξ + 1 / 4 := by
          have a1 := h2 p p1
          have a2 := h2 q q1
          have a3 := hG p p1
          have a4 := hG q q1
          simp only [Gd, row_eq, hp, hq] at a1 a2 a3 a4
          push_cast at a1 a2 a3 a4
          rcases a3 with a3 | a3 <;> rcases a4 with a4 | a4 <;> linarith [a1.1, a1.2, a2.1, a2.2]
        have hrow : ∀ j, j ≠ l → (x j).2 = rowOf col Ξ j := fun j hj => (hG j hj).resolve_left fun h => by linarith [(h2 j hj).2, rr_one col j]
        have := nw fun j j1 j2 j3 => (U.ot j j1 j2 j3 j2).resolve_left fun h => U.up h.2.1 (hrow j j1)
        linarith [(U.fo f (.inl rfl)).2.1, hrow f T.fl]
  · obtain ⟨q, hq, t, t0, t1, ht⟩ := hr h0
    obtain ⟨r0, -, -, r3⟩ := C.ray hq t0 t1 ht
    obtain ⟨q, hq, t, t', t0, t1, t0', t1', ht, ht', hrow⟩ : ∃ q, q ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧
        x l = onWay 0 Λ (signalFor col x 0 Λ q) t ∧ y' l = onWay 0 Λ (signalFor col x 0 Λ q) t' ∧ (t = 1 → (x q).2 = rowOf col Λ q) := by
      have home : ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 → y' l = partWay (x l) (0, Λ) β →
          ∃ t', 0 ≤ t' ∧ t' ≤ 1 ∧ y' l = onWay 0 Λ (signalFor col x 0 Λ q) t' := fun {β} b0 b1 h =>
        ⟨t + β * (0 - t), by nlinarith, by nlinarith, by rw [h, ← way_ray, ← ht, onWay_zero]⟩
      rcases hSd with ⟨M, hP, h⟩ | ⟨Ξ', hG', β, b0', b1', h⟩
      · obtain ⟨β, b0', b1', h⟩ := h h0
        obtain ⟨e1, e2⟩ := SevenSpanMid.pat_good C.ho C.hn C.h2 C.tw C.hc C.hl hP hG
        rw [← e1] at h
        obtain ⟨t', c1, c2, c3⟩ := home b0' b1' h
        exact ⟨q, hq, t, t', t0, t1, c1, c2, ht, c3, fun _ => e2 q hq⟩
      obtain ⟨p, p', hp, hp', hne⟩ := two_ranks C.h2 C.tw l
      obtain rfl := SevenOddHeld.gd_two (hG p hp) (hG p' hp') (hG' p hp) (hG' p' hp') hne
      rcases h with ⟨h1, -⟩ | ⟨-, i, hi, s, s0, h1, h3⟩ | ⟨h1, h3⟩
      · exact absurd h1 h0
      · have s1 : s ≤ 1 := by
          have := SevenOddPrice.ray_rad C hi h1
          rw [r0] at this
          nlinarith
        have e : y' l = onWay 0 Ξ' (signalFor col x 0 Ξ' i) (s + β * (1 - s)) := by rw [h3, ← way_ray, ← h1, onWay_one]
        refine ⟨i, hi, s, s + β * (1 - s), s0.le, s1, by nlinarith, by nlinarith, h1, e, fun hs => absurd ?_ hz⟩
        rw [e, h1, hs]; congr 1; ring
      · obtain ⟨t', c1, c2, c3⟩ := home b0' b1' h3
        exact ⟨q, hq, t, t', t0, t1, c1, c2, ht, c3, fun h => h1 q hq h0 (by rw [ht, h, onWay_one])⟩
    obtain ⟨-, r1, r2, r3⟩ := C.ray hq t0 t1 ht
    obtain ⟨-, r1', r2', r3'⟩ := C.ray hq t0' t1' ht'
    have hside : 0 ≤ (x l).1 * (y' l).1 := by
      rw [ht, ht']; unfold onWay; simp only
      have : (0 + t * ((signalFor col x 0 Λ q).1 - 0)) * (0 + t' * ((signalFor col x 0 Λ q).1 - 0)) = t * t' * (signalFor col x 0 Λ q).1 ^ 2 := by ring
      rw [this]; positivity
    exact build (by linarith) (by linarith) hside ⟨by linarith, by linarith⟩ (fun _ => r1')
      (.inr (.inl ⟨q, hq, Λ, t, t', le_rfl, bv, t0, t1, t0', t1', ht, ht', fun h => .inr (hrow h).le⟩))

/-- **The leader looks**: it goes on outwards; or it serves and nobody is called any more, and then `c`, if it is not `f` or the second called robot, has come to its row; or `f` is served; or all others are served and `f` has a target below its row. -/
theorem BandAim.lead (A : BandAim col x y l f g c κ B v Λ k N) (T : UnderTeam col l f) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) :
    BandAim col x y' l f g c κ B v Λ k N ∨ (∃ g' Ξ, (g = f ∨ g = g') ∧ (c = f ∨ c = g' ∨ y c = x c) ∧ BandFree col x y' l f g' κ B v Ξ) ∨
      RisingServed col x y l Λ f ∨ UnderEnd col x y l f Λ ∨ (κ = 2 ∧ BandTwo col x y l f g Λ) := by
  by_cases hz : y' l = x l
  · left
    have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact A
  have h0 : (x l).1 ≠ 0 := fun h => by have := A.lt.x0; rw [h, zero_mul] at this; exact lt_irrefl _ this
  have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
  have b0 := A.cr.b0
  have b1 := A.cr.b1
  have bv := A.cr.bv
  obtain ⟨a, a1, a2, a3, a4, -, a6⟩ := band_anchor (col := col) T.h7 l f g c c
  have hxv := A.ba.xl.2
  have hot := (A.cr.ot a a1 a2 a3 a4).imp_left fun ⟨h1, h2, h3⟩ => And.intro h2 (h3.resolve_right fun h => a6 h.1).2
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, h2, h3⟩ | K | ⟨hSnd, hSd⟩
  · exfalso
    have hlt := under_wait C hW h1 h2 h3
    obtain ⟨r1, r2⟩ := A.lt.rg.resolve_left (not_le.2 hlt)
    have hh := SevenOddCalm.home A.lt.N1 A.lt.Nl
    have hV := h1 a a1
    rcases hot with ⟨h4, h5⟩ | hd
    · linarith
    · have := (A.dp ⟨a, a1, a2, a3, a4, hd⟩ hlt).1
      have h4 := hd.2
      rw [row_eq] at h4
      linarith [rr_one col a]
  · left
    have hO : Out (x l) (y' l) (fun _ : Fin n => False) x := (K.out h0).mono fun _ h => h.elim
    have hyf := hy f T.fl
    have L := A.lt
    refine ⟨A.ba.brk a1 (A.cr.top a1) hy (fun j j1 h => A.cr.low j1 (by linarith)) K, A.gl, ⟨b0, bv, b1, fun j j1 j2 j3 j4 => by unfold Dn; rw [hy j j1]; exact A.cr.ot j j1 j2 j3 j4, fun j hj => ?_⟩,
      ⟨L.cl, L.k1, L.k2, L.N1, L.Nl, L.Nc, L.x0, L.rg, hO⟩, by rw [hy c L.cl]; exact A.rk, fun ⟨j, j1, j2, j3, j4, hd⟩ hlt => ?_, by have := A.bd; unfold BandBd BandOff at this ⊢; rw [hyf]; exact this, A.pd⟩
    · rw [hy j (by rcases hj with h | h | h <;> rw [h]; exacts [T.fl, A.gl, L.cl])]; exact A.cr.fo j hj
    · have hd : Dn col x y Λ j := ⟨by rw [← hy j j1]; exact hd.1, hd.2⟩
      have := (A.dp ⟨j, j1, j2, j3, j4, hd⟩ hlt).1
      exact ⟨this, under_brk K j1 hd this hlt⟩
  right
  obtain ⟨-, Ξ, hS⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hSnd
  have hG := (hSd.resolve_left hz).1 Ξ h0 hS
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, -⟩ := id hS
  obtain ⟨r0, r1, r2, r3⟩ := C.ray hq t0 t1 ht
  obtain ⟨hB, hΛ'⟩ := A.cr.lev a1 a2 a3 a4 a6 (hG a a1) r1 r2 hxv fun hd => (A.dp ⟨a, a1, a2, a3, a4, hd⟩ (by linarith)).1
  have fo := A.cr.fo f (.inl rfl)
  have fg := gd_le (hG f T.fl)
  rcases A.lt.reach T C hq (rk_pos (mem_palette col q)) (by rw [← T.hκ]; exact rk_le _ _) t0 t1 ht with ⟨rfl, hk, rfl, -⟩ | ⟨N', n1, n2, n4⟩
  · -- the leader is on the signal point of `q`, which has the right rank
    rw [onWay_one] at ht
    have hrow : (x q).2 = rowOf col Ξ q := by
      rcases (hSd.resolve_left hz).2 with ⟨M, hP, -⟩ | ⟨Ξ', hG', β, b0', b1', h⟩
      · exact (SevenSpanMid.pat_good C.ho C.hn C.h2 C.tw C.hc C.hl hP hG).2 q hq
      obtain ⟨p, p', hp, hp', hne⟩ := two_ranks C.h2 C.tw l
      obtain rfl := SevenOddHeld.gd_two (hG p hp) (hG p' hp') (hG' p hp) (hG' p' hp') hne
      rcases h with ⟨h1, -⟩ | ⟨-, i, hi, s, s0, h1, h3⟩ | ⟨h1, -⟩
      · exact absurd h1 h0
      · exfalso
        have es : s = 1 := by
          have := SevenOddPrice.ray_rad C hi h1
          rw [r0] at this
          nlinarith
        rw [es, onWay_one] at h1
        refine hz ?_
        rw [h3, ← h1]
        unfold partWay; exact Prod.ext (by simp only; ring) (by simp only; ring)
      · exact h1 q hq h0 ht
    have hk' : (rr col q : ℝ) = k := by exact_mod_cast hk
    have fq := A.cr.fo q (.inr (.inr rfl))
    have rk := A.rk
    have hrow' := hrow
    rw [row_eq, hk'] at hrow'
    obtain rfl : Ξ = Λ := by linarith
    have hyq : y q = x q := Prod.ext (C.yx hq) (by linarith)
    by_cases hqf : q = f
    · subst hqf
      have bo := fun {j} (hj : j ≠ l) => A.cr.bounds T (fun j j1 _ => hG j j1) hj
      refine .inr (.inl ⟨⟨fun j hj => ?_, fun j hj => (bo hj).2.1, fun j hj => (bo hj).2.2, ?_, ?_, by rw [hyl]; exact mul_self_nonneg _, fun h => by rw [hyl]; exact h,
        fun _ => .inl (by rw [hyl]; linarith)⟩, hS, hG, hrow, hyq, hyl, ht⟩)
      · rw [hK]; have := (bo hj).1; constructor <;> linarith [this.1, this.2]
      · rw [hK]; constructor <;> linarith
      · rw [hyl, hK]; constructor <;> linarith
    have ho := (A.bd.resolve_left fun h => hqf h.1).2
    have hdq : Dn col x y Ξ q := ⟨hyq, hrow⟩
    have U : BandCrew col x y l f g f B v Ξ := ⟨b0, bv, b1, fun j j1 j2 j3 _ => by
      by_cases h : j = q
      · rw [h]; exact .inr hdq
      · exact A.cr.ot j j1 j2 j3 h, fun j hj => A.cr.fo j (by rcases hj with h | h | h <;> simp [h])⟩
    by_cases hw : (∀ j, j ≠ l → j ≠ f → j ≠ g → Dn col x y Ξ j) ∧ (y f).2 ≤ rowOf col Ξ f
    · exact .inr (.inr (band_served T A.gl hS U ho hyl hG hw.1 hw.2))
    exact .inl ⟨g, Ξ, .inr rfl, .inr (.inr hyq), band_good T C A.ba A.gl U ho (fun h => not_le.1 fun h' => hw ⟨h, h'⟩) ⟨A.pd.1 hqf, A.pd.2⟩ (fun _ _ => r1) hG hy hz hSnd hSd
      fun _ => ⟨q, hq, 1, zero_le_one, le_rfl, by rw [onWay_one]; exact ht⟩⟩
  · -- the level has fallen
    obtain ⟨hlt, ho, g', gl, g1, g2, g3, g4, g5⟩ := A.fall T C hB n1 n2 n4
    have U : BandCrew col x y l f g' f B v Ξ := A.cr.next (i := f) (g3.imp_right .inl) g1 (fun _ _ _ => rfl) hB hΛ' (fun j j1 _ => hG j j1) T.fl gl g2 ⟨by linarith, fo.2.1, fg⟩
    have no : ∀ j, j ≠ l → j ≠ f → j ≠ g' → ¬ Dn col x y Ξ j := fun j j1 j2 j3 hd => by
      have jc : j ≠ c := by rcases g3 with h | h <;> rw [h] <;> assumption
      have jg : j ≠ g := by rcases g1 with h | h <;> rw [h] <;> assumption
      exact hlt.ne (A.cr.dn_next (y' := y) hB hΛ' (hG j j1) j1 j2 jg jc hd).2
    obtain ⟨b, b1, b2, b3, -, -, -⟩ := band_other T.h7 l f g' l l l
    exact .inl ⟨g', Ξ, g1, g3.imp_right .inl, band_good T C A.ba gl U ho (fun h => absurd (h b b1 b2 b3) (no b b1 b2 b3)) ⟨g4, g5⟩ (fun ⟨j, j1, j2, j3, hd⟩ => absurd hd (no j j1 j2 j3)) hG hy hz hSnd hSd
      fun _ => ⟨q, hq, t, t0, t1, ht⟩⟩

namespace BandFree

variable (F : BandFree col x y l f g κ B v Λ)
include F

/-- **A move keeps the state.** -/
theorem move (T : UnderTeam col l f) (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) : BandFree col x' y l f g κ B v Λ := by
  have hs : ∀ {q L}, q ≠ l → signalFor col x' 0 L q = signalFor col x 0 L q := fun {q L} hq => by unfold signalFor; rw [C.same C' hq]
  have back : ∀ {j}, j ≠ l → j ≠ f → j ≠ g → Dn col x' y Λ j → Dn col x y Λ j := fun j1 j2 j3 hd => F.cr.dn_back j1 j2 j3 j2 hd
  have ef := C.same C' T.fl
  have b1 := F.cr.b1
  have bv := F.cr.bv
  refine ⟨F.ba.move h, F.gl, F.cr.move h, by have := F.off; unfold BandOff at this ⊢; rw [ef]; exact this, fun hd => F.nw fun j j1 j2 j3 => back j1 j2 j3 (hd j j1 j2 j3),
    by rw [ef, C.same C' F.gl]; exact F.pd, fun ⟨j, j1, j2, j3, hd⟩ hlt => ?_, ?_⟩
  · obtain ⟨p1, p2⟩ := F.dp ⟨j, j1, j2, j3, back j1 j2 j3 hd⟩ (F.ba.far h hlt)
    exact ⟨h.ge p1 p2, p2⟩
  obtain ⟨β, b0, b1', hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  rcases F.ld with ⟨-, h1⟩ | ⟨q, hq, L, t, t', hL, hLv, t0, t1, t0', t1', h1, h3, h4⟩ | ⟨h1, h3⟩ | ⟨h0, h2, h1⟩
  · left
    have hm := h1.move b0 b1'
    rw [← hβ] at hm
    exact ⟨fun h' => by have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this, hm.mono fun _ h => h.elim⟩
  · refine .inr (.inl ⟨q, hq, L, t + β * (t' - t), t', hL, hLv, ?_, ?_, t0', t1', ?_, ?_, fun ht => ?_⟩)
    · nlinarith [mul_nonneg b0 t0', mul_nonneg (sub_nonneg.2 b1') t0]
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_nonneg (sub_nonneg.2 b1') (sub_nonneg.2 t1)]
    · rw [hs hq, hβ, ← way_ray, ← h1, ← h3]
    · rw [hs hq]; exact h3
    · rcases t1.lt_or_eq with ht1 | ht1
      · left
        rcases b1'.lt_or_eq with hb | hb
        · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_pos (sub_pos.2 hb) (sub_pos.2 ht1)]
        · rw [hb] at ht; linarith
      · refine (h4 ht1).imp_right fun h5 => h.le h5 (le_trans (F.cr.low hq ?_) h5)
        rw [row_eq] at h5; linarith [rr_one col q]
  · exact .inr (.inr (.inl ⟨h.ge h1 h3, h3⟩))
  · by_cases h0' : (x' l).1 = 0
    · refine .inr (.inr (.inr ⟨h0', h.ge h2 le_rfl, h1.imp_right fun h1 => ?_⟩))
      rw [hβ]; show _ = (x l).2 + β * ((y l).2 - (x l).2); rw [h1]; ring
    · left
      refine ⟨h0', ?_⟩
      have h1 := h1.resolve_left fun h2 => h0' (by rw [e1, h0, h2]; ring)
      rw [hβ] at h0' ⊢
      exact SevenSpanMid.out_of_col b0 b1' h0 h1 h0'

/-- **A follower looks**: nothing changes; or it is alone with its colour, `f` is under way, and it goes up in the band; or this robot goes down and the leader is sunk; or it obeys a call. -/
theorem foll (T : UnderTeam col l f) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j)
    (hL : Look col x i (y' i)) : y' = y ∨ (y f ≠ x f ∧ ((BandLone col l f g i ∧ BandFree col x y' l f g κ B v Λ) ∨ ∃ a b, BandSunk col x y' l f i a b B v)) ∨ BandCall col x y' l f g i κ B v := by
  have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
  have still : y' i = x i → y' = y := fun h => funext fun j => by
    by_cases hj : j = i
    · rw [hj, h, hyi]
    · exact hy j hj
  have b0 := F.cr.b0
  have b1 := F.cr.b1
  have bv := F.cr.bv
  have hxl := F.ba.xl.2
  by_cases h0 : (x l).1 = 0
  · rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨M, k, h⟩
    · exact .inl (still h)
    refine .inr (.inl ?_)
    rcases band_pattern F.cr T C F.off h.pat fun _ => ⟨hyi, k, h.k1, by rw [← T.hκ]; exact h.k2, h.own⟩ with ⟨h1, h2⟩ | ⟨-, i2, i3, lone, hiB, fine, m1, m2⟩
    · linarith [F.nw h1]
    obtain ⟨hk, o1, o2⟩ := F.off
    have k1 : k = 1 := by
      have := h.k1
      have k2 := h.k2
      rw [T.hκ] at k2
      by_contra hk
      have : k = 2 := by omega
      subst this
      have := h.own.2
      push_cast at this
      linarith
    subst k1
    have yf : (y f).2 ≤ B - 13 / 10 := by rcases hk.imp And.left id with rfl | rfl <;> push_cast at o2 <;> linarith
    refine ⟨fun he => ?_, ?_⟩
    · have h1 := (h.pat.1 f ⟨T.fl, i2.symm⟩).1
      rw [← he] at h1
      rcases hk.imp And.left id with rfl | rfl <;> rcases under_rr T f with r | r <;> rw [r] at h1 <;> push_cast at o1 o2 <;> linarith
    have hn := h.new
    push_cast at hn
    have hyl := hy l hi.symm
    have hBa : BandBase col x y' l v := F.ba.follow hi hy (by rw [hK]; linarith) (by linarith) fun h => by linarith
    by_cases hd : (y' i).2 < (x i).2
    · right
      obtain ⟨-, -, -, h3⟩ := h.down hd
      have hlow : (x l).2 ≤ B - 4 / 5 := by
        rcases h3 with h3 | ⟨k₀, c1, c2, h3⟩
        · linarith
        · have : (2 : ℝ) ≤ k₀ := by exact_mod_cast (by omega : 2 ≤ k₀)
          linarith
      have hyl' : (y l).2 ≤ (x l).2 := by
        rcases F.ld with ⟨h4, -⟩ | ⟨q, hq, L, t, t', hL, -, t0, t1, -, -, h1, -, -⟩ | ⟨h4, -⟩ | ⟨-, h4, -⟩
        · exact absurd h0 h4
        · have := (C.ray hq t0 t1 h1).2.1
          linarith
        · linarith
        · exact h4
      obtain ⟨a, a1, a2, a3, a4, -, -⟩ := band_other T.h7 l f g i i i
      obtain ⟨b, b1', b2, b3, b4, b5, -⟩ := band_other T.h7 l f g i a a
      have key : ∀ {j}, j ≠ l → j ≠ f → j ≠ g → j ≠ i → (B ≤ (x j).2 ∧ B ≤ (y' j).2) ∧ (x j).2 ≤ v ∧ (y' j).2 ≤ v := fun {j} j1 j2 j3 j4 => by
        obtain ⟨p1, p2, p3, p4⟩ := fine j j1 j2 j3 j4
        rw [hy j j4]
        exact ⟨⟨p2, p1⟩, by linarith, by linarith⟩
      refine ⟨a, b, hBa, b1, ⟨T.fl, i2.symm⟩, hi, ⟨a1, a4, a2⟩, ⟨b1', b4, b2, b5⟩, lone.1, ⟨lone.2 a a1 a2 a3 a4, lone.2 b b1' b2 b3 b4⟩, key a1 a2 a3 a4, key b1' b2 b3 b4,
        ⟨by linarith, by linarith⟩, by rw [hy f i2.symm]; exact yf, ⟨hlow, by rw [hyl]; exact hyl'⟩, fun j j1 hj => ?_⟩
      by_cases hji : j = i
      · rw [hji] at hj; linarith
      · rw [hy j hji]; exact F.cr.low j1 (by linarith)
    · left
      rw [not_lt] at hd
      have back : ∀ {j}, Dn col x y' Λ j → Dn col x y Λ j := fun {j} h => by
        by_cases hj : j = i
        · rw [hj] at h; exact (F.cr.up hiB h.2).elim
        · exact ⟨by rw [← hy j hj]; exact h.1, h.2⟩
      refine ⟨lone, hBa, F.gl, ⟨b0, bv, b1, fun j j1 j2 j3 j4 => ?_, fun j hj => ?_⟩, by unfold BandOff; rw [hy f i2.symm]; exact ⟨hk, o1, o2⟩, fun h => ?_, F.pd, fun ⟨j, j1, j2, j3, h⟩ => ?_, by rw [hyl]; exact F.ld⟩
      · by_cases hji : j = i
        · rw [hji]; exact .inl ⟨by linarith, hiB, .inr ⟨lone, by linarith, F.cr.top hi⟩⟩
        · unfold Dn; rw [hy j hji]; exact F.cr.ot j j1 j2 j3 j4
      · rw [hy j (by rcases hj with h | h | h <;> rw [h]; exacts [i2.symm, i3.symm, i2.symm])]; exact F.cr.fo j hj
      · rw [hy f i2.symm]; exact F.nw fun j j1 j2 j3 => back (h j j1 j2 j3)
      · rw [hyl]; exact F.dp ⟨j, j1, j2, j3, back h⟩
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨Ξ, k', k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact .inl (still h)
  obtain ⟨c1, c2, c3, c4, c5⟩ := C.facts hi k1 k2 k3
  have k2' := k2
  rw [T.hκ] at k2
  obtain ⟨j, j1, j2, j3, -, j5, j6⟩ := band_anchor (col := col) T.h7 l f g f i
  obtain ⟨hB, hΛ⟩ := F.cr.lev j1 j2 j3 j2 j6 (hG j j1 j5) c3.le c2.le hxl fun hd => (F.dp ⟨j, j1, j2, j3, hd⟩ (by linarith)).1
  have hyl := hy l hi.symm
  unfold row at r1 z2
  have kk : (k' : ℝ) ≤ 2 := by exact_mod_cast k2
  by_cases hO : Out (x l) (y l) (fun _ : Fin n => False) x
  · refine .inr (.inr ?_)
    refine band_new T C (F.ba.follow hi hy (by rw [hK]; linarith) (by linarith) fun h => z3.trans_lt h) F.gl
      (F.cr.next (.inl rfl) (.inr rfl) (fun j _ h => hy j h) hB hΛ hG T.fl F.gl (.inr (.inl rfl)) ⟨by linarith, z3, r2⟩) hi k1 k2 k3 (by rw [hyl]; exact hO) (by linarith)
      (fun ⟨j, j1, j2, j3, j4, hd⟩ hlt => ?_) hG ?_ ⟨fun _ => hΛ.trans F.pd.1, fun h => hΛ.trans (F.pd.2 h)⟩
    · obtain ⟨hd, he⟩ := F.cr.dn_next hB hΛ (hG j j1 j4) j1 j2 j3 j2 hd
      rw [he, hyl]
      exact (F.dp ⟨j, j1, j2, j3, hd⟩ hlt).2
    · by_cases hif : i = f
      · subst hif
        exact band_again F.off hΛ hB hyi k1 k2 (by linarith) z3
      · refine .inr ⟨hif, ?_⟩
        have := F.off.mono hΛ
        unfold BandOff at this ⊢
        rw [hy f (Ne.symm hif)]; exact this
  left
  rcases F.ld with ⟨-, h⟩ | ⟨q, hq, L, t, t', hL, -, t0, t1, t0', t1', h1, h3, h4⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h hO
  · -- on a ray: only at its end, under the same level
    have r0 := (C.ray hq t0 t1 h1).1
    have hLe : Ξ = L := by
      refine le_antisymm (hΛ.trans hL) (not_lt.1 fun hlt => ?_)
      unfold rad at r0 c1
      nlinarith [mul_pos (sub_pos.2 hlt) (show 0 < L + Ξ - 2 * (x l).2 by linarith)]
    subst hLe
    have ht : t = 1 := by rw [c1] at r0; nlinarith
    rw [ht, onWay_one] at h1
    obtain ⟨rfl, rfl⟩ := C.dec hi hq k1 k2' (rk_pos (mem_palette col q)) (rk_le _ _) k3 h1
    rcases h4 ht with h4 | h4
    · refine absurd ?_ hO
      rw [h3, h4, onWay_one, ← h1]
      exact Out.self c4
    · refine still (Prod.ext z1 (le_antisymm z3 (h4.trans ?_)))
      rw [row_eq]; linarith
  · linarith
  · exact absurd h h0

/-- **The leader looks.** -/
theorem lead (T : UnderTeam col l f) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) : ∃ Ξ, BandFree col x y' l f g κ B v Ξ := by
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact ⟨Λ, F⟩
  have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
  have b0 := F.cr.b0
  have b1 := F.cr.b1
  have bv := F.cr.bv
  have yf := hy f T.fl
  have fo := F.cr.fo f (.inl rfl)
  obtain ⟨a, a1, a2, a3, -, -, a6⟩ := band_anchor (col := col) T.h7 l f g f f
  have hxv := F.ba.xl.2
  have hot := (F.cr.ot a a1 a2 a3 a2).imp_left fun ⟨h1, h2, h3⟩ => And.intro h2 (h3.resolve_right fun h => a6 h.1).2
  have back : ∀ {j Ξ}, j ≠ l → Dn col x y' Ξ j → Dn col x y Ξ j := fun {j Ξ} hj hd => ⟨by rw [← hy j hj]; exact hd.1, hd.2⟩
  have old : ∀ {Ξ}, BandCrew col x y l f g f B v Ξ → BandCrew col x y' l f g f B v Ξ := fun {Ξ} U => ⟨U.b0, U.bv, U.b1, fun j j1 j2 j3 j4 => by unfold Dn; rw [hy j j1]; exact U.ot j j1 j2 j3 j4,
    fun j hj => by rw [hy j (by rcases hj with h | h | h <;> rw [h]; exacts [T.fl, F.gl, T.fl])]; exact U.fo j hj⟩
  have oof : ∀ {Ξ}, Ξ ≤ Λ → BandOff x y' f κ B Ξ := fun {Ξ} h => by have := F.off.mono h; unfold BandOff at this ⊢; rw [yf]; exact this
  -- all followers are good for a level `Ξ`
  have crew : ∀ {Ξ}, B ≤ Ξ → Ξ ≤ Λ → (∀ j, j ≠ l → Gd col x Ξ j) → BandCrew col x y l f g f B v Ξ ∧
      ∀ j, j ≠ l → j ≠ f → j ≠ g → Dn col x y Ξ j → Dn col x y Λ j ∧ Ξ = Λ := fun {Ξ} hB h hG =>
    ⟨F.cr.next (i := f) (.inl rfl) (.inr rfl) (fun _ _ _ => rfl) hB h (fun j j1 _ => hG j j1) T.fl F.gl (.inr (.inl rfl)) ⟨by linarith, fo.2.1, gd_le (hG f T.fl)⟩,
      fun j j1 j2 j3 hd => F.cr.dn_next hB h (hG j j1) j1 j2 j3 j2 hd⟩
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, V, h1, h2, h3⟩ | K | ⟨hSnd, hSd⟩
  · -- a homecoming
    have hlt := under_wait C hW h1 h2 h3
    have hV := h1 a a1
    have hpos := abs_nonneg (x l).1
    have hBV : B ≤ V ∧ V ≤ Λ := by
      rcases hot with ⟨h5, h6⟩ | hd
      · constructor <;> linarith
      · have := (F.dp ⟨a, a1, a2, a3, hd⟩ hlt).1
        have h4 := hd.2
        rw [row_eq] at h4
        linarith [rr_one col a]
    obtain ⟨U, -⟩ := crew hBV.1 hBV.2 fun j hj => .inl (h1 j hj)
    obtain ⟨β, b0', b1', h4⟩ := under_home C h0 h1 h2 h3 hT
    have no : ∀ j, j ≠ l → ¬ (x j).2 = rowOf col V j := fun j hj hd => by
      rw [h1 j hj, row_eq] at hd; linarith [rr_one col j]
    have e1 : (y' l).1 = (1 - β) * (x l).1 := by rw [h4]; show (x l).1 + β * (0 - (x l).1) = _; ring
    have e2 : (y' l).2 = (x l).2 + β * (V - (x l).2) := by rw [h4]; rfl
    have h5 : V ≤ (y' l).2 ∧ (y' l).2 ≤ (x l).2 := by constructor <;> rw [e2] <;> nlinarith
    refine ⟨V, F.ba.near hy hlt ?_ ?_ ⟨by rw [hK]; linarith, h5.2.trans hxv⟩, F.gl, old U, oof hBV.2,
      fun h => absurd (h a a1 a2 a3).2 (no a a1), ⟨hBV.2.trans F.pd.1, fun h => hBV.2.trans (F.pd.2 h)⟩, fun ⟨j, j1, _, _, hd⟩ => absurd hd.2 (no j j1), .inr (.inr (.inl ⟨by linarith, h5.1⟩))⟩
    · rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 b1')]; nlinarith
    · rw [e1]; nlinarith [mul_nonneg (sub_nonneg.2 b1') (sq_nonneg (x l).1)]
  · -- a break
    refine ⟨Λ, F.ba.brk a1 (F.cr.top a1) hy (fun j j1 h => F.cr.low j1 (by linarith)) K, F.gl, old F.cr, oof le_rfl, fun h => ?_, F.pd, fun ⟨j, j1, j2, j3, hd⟩ hlt => ?_, ?_⟩
    · rw [yf]; exact F.nw fun j j1 j2 j3 => back j1 (h j j1 j2 j3)
    · have := (F.dp ⟨j, j1, j2, j3, back j1 hd⟩ hlt).1
      exact ⟨this, under_brk K j1 (back j1 hd) this hlt⟩
    · by_cases h0 : (x l).1 = 0
      · exact .inr (.inr (.inr ⟨h0, K.le, K.mid h0⟩))
      · exact .inl ⟨h0, (K.out h0).mono fun _ h => h.elim⟩
  · -- a good view
    have go : ∀ {Ξ}, B ≤ Ξ → Ξ ≤ Λ → (∀ j, j ≠ l → Gd col x Ξ j) →
        ((x l).1 ≠ 0 → ∃ q, q ≠ l ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 Ξ (signalFor col x 0 Ξ q) t) → ∃ Ξ, BandFree col x y' l f g κ B v Ξ := fun {Ξ} hB h hG hr => by
      obtain ⟨U, hU⟩ := crew hB h hG
      refine ⟨Ξ, band_good T C F.ba F.gl U (F.off.mono h) (fun hd => ?_) ⟨h.trans F.pd.1, fun h' => h.trans (F.pd.2 h')⟩ (fun ⟨j, j1, j2, j3, hd⟩ hlt => ?_) hG hy hz hSnd hSd hr⟩
      · rw [(hU a a1 a2 a3 (hd a a1 a2 a3)).2]
        exact F.nw fun j j1 j2 j3 => (hU j j1 j2 j3 (hd j j1 j2 j3)).1
      · obtain ⟨h1, h2⟩ := hU j j1 j2 j3 hd
        rw [h2]; exact (F.dp ⟨j, j1, j2, j3, h1⟩ hlt).1
    by_cases h0 : (x l).1 = 0
    · rcases (hSd.resolve_left hz).2 with ⟨M, hP, -⟩ | ⟨Ξ, hG, -⟩
      · exfalso
        rcases band_pattern F.cr T C F.off (i := l) ⟨fun j hj => hP.1 j hj.1, fun j g hj hg => hP.2 j g hj.1 hg.1⟩ fun h => absurd rfl h with ⟨h1, h2⟩ | h
        · linarith [F.nw h1]
        · exact h.1 rfl
      · obtain ⟨p, q, ⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩, hp, hq⟩ := T.ranks C g
        obtain ⟨hB, h⟩ := F.cr.lev_two ⟨p1, p2, p3, p2⟩ ⟨q1, q2, q3, q2⟩ hp hq (hG p p1) (hG q q1)
        exact go hB h hG fun h => absurd h0 h
    · obtain ⟨-, Ξ, hS⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hSnd
      have hG := (hSd.resolve_left hz).1 Ξ h0 hS
      obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, -⟩ := id hS
      obtain ⟨-, r1, r2, r3⟩ := C.ray hq t0 t1 ht
      obtain ⟨hB, h⟩ := F.cr.lev a1 a2 a3 a2 a6 (hG a a1) r1 r2 hxv fun hd => (F.dp ⟨a, a1, a2, a3, hd⟩ (by linarith)).1
      exact go hB h hG fun _ => ⟨q, hq, t, t0, t1, ht⟩

end BandFree

namespace BandSunk

variable {i₀ : Fin n} (S : BandSunk col x y l f i a b B v)
include S

theorem move (h : Mv x y x') : BandSunk col x' y l f i a b B v := by
  refine ⟨S.ba.move h, S.hv, S.fl, S.il, S.al, S.bl, S.ri, S.ra, ⟨⟨h.ge S.aa.1.1 S.aa.1.2, S.aa.1.2⟩, h.le S.aa.2.1 S.aa.2.2, S.aa.2.2⟩,
    ⟨⟨h.ge S.bb.1.1 S.bb.1.2, S.bb.1.2⟩, h.le S.bb.2.1 S.bb.2.2, S.bb.2.2⟩, ⟨h.ge S.ii.1 S.ii.2, S.ii.2⟩, S.ff,
    ⟨h.le S.lw.1 (S.lw.2.trans S.lw.1), h.ge S.lw.2 le_rfl⟩, fun j hj hlt => ?_⟩
  have h1 : (x' l).2 ≤ (x l).2 := h.le le_rfl S.lw.2
  rcases le_total (y j).2 (x j).2 with h2 | h2
  · exact h.ge h2 le_rfl
  · have h3 : (x j).2 ≤ (x' j).2 := h.ge le_rfl h2
    have := S.dn j hj (by linarith)
    exact this.trans h3

/-- No pattern contains `i` and one of `a` and `b`. -/
theorem pat {F : Fin n → Prop} (P : Pat col x F M) (hi : F i) : ¬ F a ∧ ¬ F b := by
  have h1 := (P.1 i hi).2
  rw [S.ri] at h1
  push_cast at h1
  have := S.ii.1
  have hv := S.hv
  constructor <;> intro h
  · have h2 := (P.1 a h).1
    rw [S.ra.1] at h2
    push_cast at h2
    linarith [S.aa.2.1]
  · have h2 := (P.1 b h).1
    rw [S.ra.2] at h2
    push_cast at h2
    linarith [S.bb.2.1]

/-- The leader is too low for a service. -/
theorem lowly (h : Gd col x Ξ a ∨ Gd col x Ξ b) : (x l).2 < Ξ - 1 / 3 := by
  have := S.lw.1
  have a1 := S.aa.1.1
  have b1 := S.bb.1.1
  have ra := rr_one col a
  have rb := rr_one col b
  simp only [Gd, row_eq] at h
  rcases h with (h | h) | h | h <;> linarith

/-- **A follower looks**: only `i` can get a new target, and only while `f` is under way. -/
theorem foll (T : UnderTeam col l f) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hj : j ≠ l) (hyj : y j = x j) (hy : ∀ p, p ≠ j → y' p = y p)
    (hL : Look col x j (y' j)) : y' = y ∨ (j = i ∧ y f ≠ x f ∧ BandSunk col x y' l f i a b B v) := by
  have still : y' j = x j → y' = y := fun h => funext fun p => by
    by_cases hp : p = j
    · rw [hp, h, hyj]
    · exact hy p hp
  have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
  have ii := S.ii
  have aa := S.aa
  have hv := S.hv
  have lw := S.lw
  by_cases h0 : (x l).1 = 0
  · rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hj hW hL with h | ⟨M, k, h⟩
    · exact .inl (still h)
    have hji : j = i := by
      by_contra hji
      obtain ⟨h1, h2⟩ := S.pat h.pat ⟨S.il, fun h => hji h.symm⟩
      have e1 : a = j := by_contra fun h => h1 ⟨S.al.1, h⟩
      have e2 : b = j := by_contra fun h => h2 ⟨S.bl.1, h⟩
      exact S.bl.2.2.2 (e2.trans e1.symm)
    subst hji
    have p1 := h.pat.1 a ⟨S.al.1, S.al.2.1⟩
    rw [S.ra.1] at p1
    push_cast at p1
    have k1 : k = 1 := by
      have := h.k1
      have k2 := h.k2
      rw [T.hκ] at k2
      by_contra hk
      have : k = 2 := by omega
      subst this
      have := h.own.2
      push_cast at this
      linarith
    subst k1
    have hn := h.new
    push_cast at hn
    refine .inr ⟨rfl, fun he => ?_, ?_⟩
    · have h1 := (h.pat.1 f ⟨S.fl.1, S.fl.2⟩).1
      rw [← he] at h1
      have := S.ff
      rcases under_rr T f with r | r <;> rw [r] at h1 <;> linarith
    · refine ⟨S.ba.follow hj hy (by rw [hK]; linarith) (by linarith) fun h => by linarith, hv, S.fl, S.il, S.al, S.bl, S.ri, S.ra, by rw [hy a S.al.2.1]; exact S.aa, by rw [hy b S.bl.2.1]; exact S.bb,
        ⟨ii.1, by linarith⟩, by rw [hy f S.fl.2]; exact S.ff, by rw [hy l hj.symm]; exact S.lw, fun p p1 hp => ?_⟩
      by_cases hpj : p = j
      · rw [hpj] at hp; linarith
      · rw [hy p hpj]; exact S.dn p p1 hp
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hj hW hL with h | ⟨Ξ, k', k1, k2, k3, hG, -⟩
  · exact .inl (still h)
  exfalso
  obtain ⟨-, -, c3, -, -⟩ := C.facts hj k1 k2 k3
  have := S.lowly (Ξ := Ξ) (by
    by_cases h : a = j
    · exact .inr (hG b S.bl.1 fun h' => S.bl.2.2.2 (h'.trans h.symm))
    · exact .inl (hG a S.al.1 h))
  linarith

/-- **The leader looks**: it stays or goes on in the break. -/
theorem lead (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) : BandSunk col x y' l f i a b B v := by
  have lw := S.lw
  have aa := S.aa
  have ii := S.ii
  have hv := S.hv
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact S
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, -, h3⟩ | K | ⟨hSnd, hSd⟩
  · exfalso
    linarith [h1 a S.al.1, abs_nonneg (x l).1]
  · exact ⟨S.ba.brk S.al.1 aa.2.1 hy S.dn K, hv, S.fl, S.il, S.al, S.bl, S.ri, S.ra, by rw [hy a S.al.1]; exact aa, by rw [hy b S.bl.1]; exact S.bb, by rw [hy i S.il]; exact ii,
      by rw [hy f S.fl.1]; exact S.ff, ⟨lw.1, K.le⟩, fun j hj h => by rw [hy j hj]; exact S.dn j hj h⟩
  exfalso
  by_cases h0 : (x l).1 = 0
  · rcases (hSd.resolve_left hz).2 with ⟨M, hP, -⟩ | ⟨Ξ, hG, -⟩
    · exact (S.pat hP S.il).1 S.al.1
    · rcases SevenOddMate.place C h0 hSnd with h | ⟨Ξ', h, -⟩
      · linarith [S.lowly (.inl (h a S.al.1))]
      · have h1 := (h a S.al.1).1
        have h2 := (h i S.il).2
        rw [S.ra.1] at h1
        rw [S.ri] at h2
        push_cast at h1 h2
        linarith
  · obtain ⟨-, Ξ, hS⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hSnd
    have hG := (hSd.resolve_left hz).1 Ξ h0 hS
    obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, -⟩ := id hS
    obtain ⟨-, r1, -, -⟩ := C.ray hq t0 t1 ht
    linarith [S.lowly (.inl (hG a S.al.1))]

end BandSunk

/-- **A late call of `f`**: if the free followers rest, but perhaps not the one that is alone with its colour, the state is `RisingShown` or `RisingOut`. -/
theorem band_late (T : UnderTeam col l f) (C : Fix col x y e l) (H : BandCall col x y l f g f κ B v) (hr : ∀ j, j ≠ l → j ≠ f → j ≠ g → y j = x j ∨ BandLone col l f g j) :
    ∃ Λ a b k, Λ ≤ v ∧ (RisingShown col x y l Λ f a b k ∨ RisingOut col x y l Λ f a b) := by
  obtain ⟨Λ, k, N, A, hs, hG⟩ := H
  have hK : ((palette col).card : ℝ) = 2 := by rw [T.hκ]; norm_num
  have k2 : k ≤ (palette col).card := by rw [T.hκ]; exact A.lt.k2
  obtain ⟨c1, c2, c3, c4, c5⟩ := C.facts T.fl A.lt.k1 k2 hs
  have b1 := A.cr.b1
  have b0 := A.cr.b0
  have bv := A.cr.bv
  have fo := A.cr.fo f (.inl rfl)
  obtain ⟨a, b, hP, ag⟩ : ∃ a b, RisingPin col x y l Λ f a b ∧ a ≠ g := by
    obtain ⟨a, a1, a2, a3, -, -, a6⟩ := band_anchor (col := col) T.h7 l f g f f
    obtain ⟨b, b1, b2, b3, b4, -, b6⟩ := band_anchor (col := col) T.h7 l f g a a
    have ra := (hr a a1 a2 a3).resolve_right a6
    have rb := (hr b b1 b2 b3).resolve_right b6
    rcases hG a a1 a2 with ha | ha
    · exact ⟨a, a, ⟨a1, a2, ra, .inl ha⟩, a3⟩
    rcases hG b b1 b2 with hb | hb
    · exact ⟨b, b, ⟨b1, b2, rb, .inl hb⟩, b3⟩
    · exact ⟨a, b, ⟨a1, a2, ra, .inr ⟨ha, b1, b2, b4.symm, rb, hb⟩⟩, a3⟩
  have hB := fun {j} (hj : j ≠ l) => A.cr.bounds T hG hj
  have hlt : |(x l).1| < 2 / 5 := by linarith
  have yl : (y l).2 ≤ (x l).2 := (A.lt.ou.near hlt).2.1
  have hxl := A.ba.xl
  have hyl := A.ba.yl
  rw [hK] at hxl hyl
  have ba : RisingBase col x y l Λ := by
    refine ⟨fun j hj => ?_, fun j hj => (hB hj).2.1, fun j hj => (hB hj).2.2, ?_, ?_, A.ba.sd, A.ba.fa, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := (hB hj).1
      rw [hK]; constructor <;> linarith
    · rw [hK]; constructor <;> linarith
    · rw [hK]; constructor <;> linarith
    · rcases A.ba.bk h with h | ⟨h, j, j1, j2, -⟩ | ⟨-, -, h⟩
      · exact .inl h
      · exact .inr (.inl ⟨h, j, j1, j2⟩)
      · rw [hK] at h; linarith
  refine ⟨Λ, a, b, k, bv, ?_⟩
  by_cases hyx : y l = x l
  · exact .inl ⟨ba, T.fl, hP, hyx, A.lt.k1, k2, hs, by unfold row; linarith [A.rk], fo.2.1, fo.2.2⟩
  · refine .inr ⟨ba, T.fl, hP, c4, A.lt.ou, c1.ge, not_le.1 fun h => hyx (rad_eq A.lt.ou c2 c1 h), fun _ => ⟨k, A.lt.k1, k2, hs⟩, fun hd h => ?_⟩
    exact A.dp ⟨a, hP.1, hP.2.1, ag, hP.2.1, hP.2.2.1, hd⟩ h

/-- Where the second called robot changes, nobody becomes alone with its colour, and nobody else ceases to be so. -/
theorem BandLone.next (h : BandLone col l f g j) (hg : g = f ∨ g = g') : BandLone col l f g' j :=
  ⟨h.1, fun p p1 p2 p3 p4 => h.2 p p1 p2 (by rcases hg with h | h <;> rw [h] <;> assumption) p4⟩

/-- **The state at the signal**: as `SevenOddUnder.under_state`, for the whole band. -/
theorem band_state (T : UnderTeam col l f) (C : Fix col x y e l) (hB : RisingBase col x y l v) (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : x l = sig n (palette col).card 0 v (x f).1 k)
    (ho : Out (x l) (y l) (fun _ : Fin n => False) x) (hf : v - k - 1 / 2 ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ v) (hw : (y f).2 ≤ v - k - 2 / 5) (hv : v ≤ B + 1 / 10)
    (h3 : k = 1 → |(x f).1| ≠ 3) (hot : ∀ j, j ≠ l → j ≠ f → (B ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ v) ∨ Dn col x y v j)
    (hd : (∃ j, j ≠ l ∧ j ≠ f ∧ Dn col x y v j) → v - 1 / 3 ≤ (y l).2) (hBv : B ≤ v) : ∃ N, BandAim col x y l f f f k B v v k N := by
  obtain ⟨N, N1, N2, N3, N4, N5, N6⟩ := sig_seven C T.h7 T.hκ T.fl k1 k2 hs
  have c3 := (C.facts T.fl k1 (by rw [T.hκ]; exact k2) hs).2.2.1
  have kk : (k : ℝ) ≤ 2 := by exact_mod_cast k2
  have ff : v - 5 / 2 ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ v := ⟨by linarith, hf.2⟩
  refine ⟨N, band_base hB fun j hj => ?_, T.fl, ⟨hBv, le_rfl, hv, fun j j1 j2 _ _ => (hot j j1 j2).imp_left fun ⟨h1, h2, h3⟩ => ⟨h1, h1.trans h2, .inl ⟨h2, h3⟩⟩, fun j hj => ?_⟩,
    ⟨T.fl, k1, k2, N1, N2, N3, N6, .inr ⟨N4.ge, N5.le⟩, ho⟩, hf.1, fun ⟨j, j1, j2, _, _, h⟩ _ => ⟨c3.le, hd ⟨j, j1, j2, h⟩⟩, .inl ⟨rfl, .inr ⟨rfl, by linarith, h3⟩⟩,
    fun h => absurd rfl h, fun h => absurd rfl h⟩
  · by_cases h : j = f
    · rw [h]; exact hf.2.1
    · rcases hot j hj h with h | h
      · exact h.2.1
      · rw [h.1]
  · rcases hj with h | h | h <;> rw [h] <;> exact ff

end grid

/-! ## Runs -/

section runs

open SevenQuiet (looks_in)
open SevenOddEnter (Entry Soon near_of_close rests_of_units)
open SevenOddPrice (entry_fix)
open SevenOddCalm (Alone)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c B v : ℝ} {l f g i j p a b : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n} {k κ s t u T : ℕ}

/-- The leader was on the signal point of `p` (`BandAim`). -/
def BandAimAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (κ : ℕ) (B v : ℝ) (l f g p : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ Λ k N, BandAim w.1.col (plc r α c t) (tgt r α c t) l f g p κ B v Λ k N

/-- Nobody is called (`BandFree`). -/
def BandFreeAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (κ : ℕ) (B v : ℝ) (l f g : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ Λ, BandFree w.1.col (plc r α c t) (tgt r α c t) l f g κ B v Λ

/-- Two called robots, all others served (`BandTwo`), under a level that `f` and `g` have paid for. -/
def BandTwoAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c B v : ℝ) (l f : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ g Λ, B ≤ Λ ∧ Λ ≤ v - bandCost (plc r α c t f).1 - bandCost (plc r α c t g).1 ∧ BandTwo w.1.col (plc r α c t) (tgt r α c t) l f g Λ

/-- The leader is sunk (`BandSunk`). -/
def BandSunkAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c B v : ℝ) (l f i a b : Fin w.1.n) (t : ℕ) : Prop :=
  BandSunk w.1.col (plc r α c t) (tgt r α c t) l f i a b B v

/-- The robot `j` rests. -/
def BandRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (j : Fin w.1.n) (t : ℕ) : Prop := tgt r α c t j = plc r α c t j

/-- At the time `t` the robot `i` obeys a call. -/
def BandObeys (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (κ : ℕ) (B v : ℝ) (l f g i : Fin w.1.n) (t : ℕ) : Prop :=
  i ≠ l ∧ (∀ j, j ≠ i → (BandRest r α c j (t + 1) ↔ BandRest r α c j t)) ∧ BandCall w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l f g i κ B v

/-- The run goes on: under the bounds `BandBase` not all robots rest, and the start is not over. -/
def BandGoes (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l : Fin w.1.n) (s T : ℕ) : Prop :=
  ∀ t, s ≤ t → t ≤ T → BandBase w.1.col (plc r α c t) (tgt r α c t) l v → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h

theorem band_goes (G : RisingRun r α c v e l s T) (hno : ¬ Soon r α c (v * α) s T) : BandGoes r α c v l s T := fun t t1 t2 R => by
  have C := G.fix t t1
  have hα := (G.stay t t1).framed.1
  have hN := near_of_close (r := r) hα R.close
  exact ⟨fun h => hno ⟨t, t1, t2, .inr (rests_of_units (c := c) C.ho hα h), hN⟩, fun h => hno ⟨t, t1, t2, .inl (.inr (.inl (R.settled C h))), hN⟩⟩

theorem BandObeys.aim (H : BandObeys r α c κ B v l f g i t) : BandAimAt r α c κ B v l f g i (t + 1) := by
  obtain ⟨-, -, Λ, k, N, h, -⟩ := H
  exact ⟨Λ, k, N, h⟩

/-- **One event** after a call of `p`. -/
theorem band_aim_step (G : RisingRun r α c v e l s T) (Q : UnderTeam w.1.col l f) (hg : BandGoes r α c v l s T) (ht : s ≤ t) (hT : t ≤ T) (A : BandAimAt r α c κ B v l f g p t) :
    (UnderDone r α c v l f t ∨ (κ = 2 ∧ BandTwoAt r α c B v l f t)) ∨ (∃ g' i, (g = f ∨ g = g') ∧ (p = f ∨ p = g' ∨ p = i) ∧ BandObeys r α c κ B v l f g' i t) ∨
      ((∀ j, j ≠ l → BandRest r α c j t → BandRest r α c j (t + 1)) ∧
        (BandAimAt r α c κ B v l f g p (t + 1) ∨ ∃ g', (g = f ∨ g = g') ∧ (p = f ∨ p = g' ∨ BandRest r α c p (t + 1)) ∧ BandFreeAt r α c κ B v l f g' (t + 1))) := by
  obtain ⟨Λ, k, N, A⟩ := A
  have C := G.fix t ht
  have C' := G.fix (t + 1) (by omega)
  have hΛ := A.cr.bv
  unfold BandRest
  obtain ⟨-, hW⟩ := hg t ht hT A.ba
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · refine .inr (.inr ⟨fun j _ h => by rw [h1, h3.fix h]; exact h, .inl ⟨Λ, k, N, ?_⟩⟩)
    rw [h1] at C' ⊢
    exact A.move Q C h3 C'
  by_cases hi : i = l
  · subst hi
    have keep : ∀ j, j ≠ i → tgt r α c t j = plc r α c t j → tgt r α c (t + 1) j = plc r α c (t + 1) j := fun j hj h => by rw [h3, h4 j hj]; exact h
    rcases A.lead Q C hW h1 h4 hT with h | ⟨g', Ξ, h5, h6, h⟩ | h | h | ⟨h5, h⟩
    · exact .inr (.inr ⟨keep, .inl ⟨Λ, k, N, by rw [h3]; exact h⟩⟩)
    · exact .inr (.inr ⟨keep, .inr ⟨g', h5, h6.imp_right (Or.imp_right (keep p A.lt.cl)), Ξ, by rw [h3]; exact h⟩⟩)
    · exact .inl (.inl ⟨Λ, hΛ, .inl h⟩)
    · exact .inl (.inl ⟨Λ, hΛ, .inr h⟩)
    · exact .inl (.inr ⟨h5, g, Λ, A.cr.b0, A.pd.2 h.gf, h⟩)
  · obtain ⟨S, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
    rcases A.foll Q C hW hi h1 h4 ⟨S, σ, β, s', hQ, hs, b0, b1, hz⟩ with h | ⟨g', h5, h6, h⟩
    · exact .inr (.inr ⟨fun j _ hj => by rw [h, h3]; exact hj, .inl ⟨Λ, k, N, by rw [h, h3]; exact A⟩⟩)
    · exact .inr (.inl ⟨g', i, h5, h6, hi, fun j hj => by unfold BandRest; rw [h3, h4 j hj], by rw [h3]; exact h⟩)

/-- **One event** while nobody is called. -/
theorem band_free_step (G : RisingRun r α c v e l s T) (Q : UnderTeam w.1.col l f) (hg : BandGoes r α c v l s T) (ht : s ≤ t) (hT : t ≤ T) (F : BandFreeAt r α c κ B v l f g t) :
    (∃ i, BandObeys r α c κ B v l f g i t) ∨ ((∀ j, j ≠ l → BandRest r α c j t → BandRest r α c j (t + 1)) ∧ BandFreeAt r α c κ B v l f g (t + 1)) ∨
      (¬ BandRest r α c f t ∧ ((∃ i a b, BandSunkAt r α c B v l f i a b (t + 1)) ∨
        ∃ i, BandLone w.1.col l f g i ∧ (∀ j, j ≠ i → BandRest r α c j t → BandRest r α c j (t + 1)) ∧ BandFreeAt r α c κ B v l f g (t + 1))) := by
  obtain ⟨Λ, F⟩ := F
  have C := G.fix t ht
  have C' := G.fix (t + 1) (by omega)
  unfold BandRest
  obtain ⟨-, hW⟩ := hg t ht hT F.ba
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · refine .inr (.inl ⟨fun j _ h => by rw [h1, h3.fix h]; exact h, Λ, ?_⟩)
    rw [h1] at C' ⊢
    exact F.move Q C h3 C'
  by_cases hi : i = l
  · subst hi
    obtain ⟨Ξ, h⟩ := F.lead Q C hW h1 h4 hT
    exact .inr (.inl ⟨fun j hj h => by rw [h3, h4 j hj]; exact h, Ξ, by rw [h3]; exact h⟩)
  · obtain ⟨S, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
    rcases F.foll Q C hW hi h1 h4 ⟨S, σ, β, s', hQ, hs, b0, b1, hz⟩ with h | ⟨hf, h⟩ | h
    · exact .inr (.inl ⟨fun j _ hj => by rw [h, h3]; exact hj, Λ, by rw [h, h3]; exact F⟩)
    · refine .inr (.inr ⟨hf, ?_⟩)
      rcases h with ⟨h5, h⟩ | ⟨a, b, h⟩
      · exact .inr ⟨i, h5, fun j hj h => by rw [h3, h4 j hj]; exact h, Λ, by rw [h3]; exact h⟩
      · exact .inl ⟨i, a, b, by unfold BandSunkAt; rw [h3]; exact h⟩
    · exact .inl ⟨i, hi, fun j hj => by unfold BandRest; rw [h3, h4 j hj], by rw [h3]; exact h⟩

/-- **One event** while the leader is sunk. -/
theorem band_sunk_step (G : RisingRun r α c v e l s T) (Q : UnderTeam w.1.col l f) (hg : BandGoes r α c v l s T) (ht : s ≤ t) (hT : t ≤ T) (S : BandSunkAt r α c B v l f i a b t) :
    BandSunkAt r α c B v l f i a b (t + 1) ∧ ∀ j, j ≠ l → j ≠ i ∨ BandRest r α c f t → BandRest r α c j t → BandRest r α c j (t + 1) := by
  have C := G.fix t ht
  obtain ⟨-, hW⟩ := hg t ht hT S.ba
  unfold BandRest BandSunkAt at *
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨p, h1, h3, h4, hT⟩
  · refine ⟨?_, fun j _ _ h => by rw [h1, h3.fix h]; exact h⟩
    rw [h1]
    exact S.move h3
  by_cases hi : p = l
  · subst hi
    exact ⟨by rw [h3]; exact S.lead C hW h1 h4 hT, fun j hj _ h => by rw [h3, h4 j hj]; exact h⟩
  · obtain ⟨S', σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
    rcases S.foll Q C hW hi h1 h4 ⟨S', σ, β, s', hQ, hs, b0, b1, hz⟩ with h | ⟨hp, hf, h⟩
    · exact ⟨by rw [h, h3]; exact S, fun j _ _ hj => by rw [h, h3]; exact hj⟩
    · refine ⟨by rw [h3]; exact h, fun j _ hj hr => ?_⟩
      rw [h3, h4 j (by rw [hp]; exact hj.resolve_right hf)]; exact hr

/-- Who rests and is never given a target after that. -/
theorem band_rests {P : ℕ → Prop} (G : RisingRun r α c v e l s T) {u u' : ℕ} (hu : s ≤ u) (E : r.EpochsBetween 1 u u') (hj : ∀ t, u ≤ t → P t → t + 1 ≤ T → BandRest r α c j t → BandRest r α c j (t + 1))
    (hP : ∀ t, u ≤ t → t ≤ T → P t) (ht : u' ≤ t) (hT : t ≤ T) : BandRest r α c j t := by
  obtain ⟨p, p1, p2, p3⟩ := looks_in E j
  have h : ∀ t, p ≤ t → t ≤ T → BandRest r α c j t := fun t h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => G.rest (hu.trans p1) p3
    | succ t h1 ih => exact fun h3 => hj t (p1.trans h1) (hP t (p1.trans h1) (by omega)) h3 (ih (by omega))
  exact h t (by omega) hT

/-- **A sunk leader**: the run ends within three epochs. -/
theorem band_sunk_ends (G : RisingRun r α c v e l s T) (Q : UnderTeam w.1.col l f) (hg : BandGoes r α c v l s T) (hu : s ≤ u) (S : BandSunkAt r α c B v l f i a b u) (hE : r.EpochsBetween 3 u T) : False := by
  obtain ⟨u1, e1, hE⟩ := epochs_add 1 (b := 2) hE
  obtain ⟨u2, e2, e3⟩ := epochs_add 1 (b := 1) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have hS : ∀ t, u ≤ t → t ≤ T → BandSunkAt r α c B v l f i a b t := fun t h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => S
    | succ t h1 ih => exact fun h3 => (band_sunk_step G Q hg (hu.trans h1) (by omega) (ih (by omega))).1
  have hf : ∀ t, u1 ≤ t → t ≤ T → BandRest r α c f t := fun t h1 h3 =>
    band_rests G hu e1 (fun t t1 S t2 => (band_sunk_step G Q hg (hu.trans t1) (by omega) S).2 f Q.fl (.inl S.fl.2)) hS h1 h3
  obtain ⟨t, t1, t2, t3⟩ := looks_in e3 l
  refine (hg t (by omega) (by omega) (hS t (by omega) (by omega)).ba).1 (funext fun j => ?_)
  by_cases hj : j = l
  · rw [hj]; exact G.rest (by omega) t3
  · exact band_rests G (by omega) e2 (fun t t1 S t2 => (band_sunk_step G Q hg (by omega) (by omega) S).2 j hj (.inr (hf t t1 (by omega)))) (fun t a1 a2 => hS t (by omega) a2) t1 (by omega)

/-- `f` rests: nobody else is called. -/
theorem BandObeys.pending (H : BandObeys r α c κ B v l f g i t) (Q : UnderTeam w.1.col l f) (hi : i ≠ f) : ¬ BandRest r α c f t := fun hf => by
  obtain ⟨-, h4, Λ, k, N, A, -, hG⟩ := H
  exact (A.bd.resolve_left fun h => hi h.1).2.under.no Q A.cr.b0 ((h4 f hi.symm).2 hf) (hG f Q.fl hi.symm)

/-- **From a signal for `f`, in the whole band** (seven robots, two colours): within `9` epochs and the time of `SevenOddFresh.called` the start is over or all robots rest, or `f` is served, or, after a signal for the rank `2`, two called robots are on their
way while all others are served. -/
theorem band_signal_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hFr : Framed α c (r.posAt s) (aimAt r s))
    (hl : Leads (plc r α c s) 0 l) (Q : UnderTeam w.1.col l f) (H : BandAimAt r α c κ B v l f f f s) (hE : r.EpochsBetween (4 + (5 + SevenOddEqual.time w.1.n (δ / α))) s T) :
    (∃ Y, Soon r α c Y s T) ∨ (∃ Λ t, Λ ≤ v ∧ s ≤ t ∧ t ≤ T ∧ RisingServedAt r α c Λ l f t) ∨ (κ = 2 ∧ ∃ t, s ≤ t ∧ t ≤ T ∧ BandTwoAt r α c B v l f t) := by
  by_contra hno
  push Not at hno
  obtain ⟨hno, hA, hD⟩ := hno
  have ho : Odd w.1.n := by rw [Q.h7]; decide
  have hn : 5 ≤ w.1.n := by have := Q.h7; omega
  obtain ⟨e, G⟩ := rising_of hδ hr ho hn h2 hFr hl (hno (v * α))
  have hg := band_goes G (hno (v * α))
  obtain ⟨u4, e4, e5⟩ := epochs_add 4 hE
  obtain ⟨u1, e1, e4⟩ := epochs_add 1 (b := 3) e4
  obtain ⟨u2, e2, e4⟩ := epochs_add 1 (b := 2) e4
  obtain ⟨u3, e3, e4⟩ := epochs_add 1 (b := 1) e4
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have l5 := epochs_le e5
  have nd : ∀ t, s ≤ t → t ≤ u4 → ¬ UnderDone r α c v l f t := fun t t1 t2 ⟨Λ, hΛ, h⟩ => by
    rcases h with h | ⟨h1, h3, h4, h5, h6⟩
    · exact hA Λ t hΛ t1 (t2.trans l5) h
    · obtain ⟨Y, p, p1, p2, h⟩ := SevenOddFresh.called hδ hr ho hn h2 Q.hκ (G.stay t t1).framed (G.fix t t1).hl
        ⟨Λ, f, Q.fl, h1, h3, by rw [Q.hκ]; unfold row; push_cast; linarith, h5, h6⟩ (epochs_earlier t2 (epochs_fewer e5 (by omega)))
      exact hno Y ⟨p, t1.trans p1, p2, h⟩
  -- who has looked rests, if it is not alone with its colour
  let L : Fin w.1.n → ℕ → Prop := fun j t => ∃ p, s ≤ p ∧ p < t ∧ r.Looks p j
  let R : Fin w.1.n → Fin w.1.n → ℕ → Prop := fun g j t => L j t → BandRest r α c j t ∨ BandLone w.1.col l f g j
  have grow : ∀ {g j t}, R g j t → L j (t + 1) → BandRest r α c j t ∨ BandLone w.1.col l f g j := fun {g j t} h ⟨p, p1, p2, p3⟩ => by
    rcases (Nat.lt_succ_iff.1 p2).lt_or_eq with h' | h'
    · exact h ⟨p, p1, h', p3⟩
    · rw [← h']; exact .inl (G.rest p1 p3)
  let X : ℕ → Prop := fun t => (∃ g p, BandAimAt r α c κ B v l f g p t ∧ ∀ j, j ≠ l → j ≠ f → j ≠ g → j ≠ p → R g j t) ∨
    ∃ g, BandFreeAt r α c κ B v l f g t ∧ ∀ j, j ≠ l → j ≠ f → j ≠ g → R g j t
  have step : ∀ t, s ≤ t → t < u4 → X t → X (t + 1) ∧
      ((∃ g i, BandObeys r α c κ B v l f g i t ∧ (i = f → ∀ j, j ≠ l → j ≠ f → j ≠ g → R g j (t + 1))) ∨ ((BandRest r α c f t → ∀ j, j ≠ l → BandRest r α c j t → BandRest r α c j (t + 1)))) := fun t h1 h3 hX => by
    have obeys : ∀ {g i}, BandObeys r α c κ B v l f g i t → (∀ j, j ≠ l → j ≠ f → j ≠ g → j ≠ i → L j (t + 1) → BandRest r α c j t ∨ BandLone w.1.col l f g j) → X (t + 1) ∧
        ((∃ g i, BandObeys r α c κ B v l f g i t ∧ (i = f → ∀ j, j ≠ l → j ≠ f → j ≠ g → R g j (t + 1))) ∨ ((BandRest r α c f t → ∀ j, j ≠ l → BandRest r α c j t → BandRest r α c j (t + 1)))) := fun {g i} h hR =>
      ⟨.inl ⟨g, i, h.aim, fun j j1 j2 j3 j4 hj => (hR j j1 j2 j3 j4 hj).imp_left (h.2.1 j j4).2⟩,
        .inl ⟨g, i, h, fun hi j j1 j2 j3 hj => (hR j j1 j2 j3 (by rw [hi]; exact j2) hj).imp_left (h.2.1 j (by rw [hi]; exact j2)).2⟩⟩
    rcases hX with ⟨g, p, h, hR⟩ | ⟨g, h, hR⟩
    · rcases band_aim_step G Q hg h1 (by omega) h with (h | ⟨h4, h⟩) | ⟨g', i, h4, h5, h⟩ | ⟨h4, h⟩
      · exact absurd h (nd t h1 h3.le)
      · exact absurd h (hD h4 t h1 (by omega))
      · refine obeys h fun j j1 j2 j3 j4 hj => ?_
        exact (grow (hR j j1 j2 (by rcases h4 with h | h <;> rw [h] <;> assumption) (by rcases h5 with h | h | h <;> rw [h] <;> assumption)) hj).imp_right fun h => h.next h4
      · refine ⟨?_, .inr fun _ => h4⟩
        rcases h with h | ⟨g', h5, h6, h⟩
        · exact .inl ⟨g, p, h, fun j j1 j2 j3 j4 hj => (grow (hR j j1 j2 j3 j4) hj).imp_left (h4 j j1)⟩
        · refine .inr ⟨g', h, fun j j1 j2 j3 hj => ?_⟩
          have j3' : j ≠ g := by rcases h5 with h | h <;> rw [h] <;> assumption
          by_cases hjp : j = p
          · subst hjp; exact .inl ((h6.resolve_left j2).resolve_left j3)
          · exact (grow (hR j j1 j2 j3' hjp) hj).imp (h4 j j1) fun h => h.next h5
    · rcases band_free_step G Q hg h1 (by omega) h with ⟨i, h⟩ | ⟨h4, h⟩ | ⟨hf, ⟨i, a, b, h⟩ | ⟨i, h5, h4, h⟩⟩
      · exact obeys h fun j j1 j2 j3 _ hj => grow (hR j j1 j2 j3) hj
      · exact ⟨.inr ⟨g, h, fun j j1 j2 j3 hj => (grow (hR j j1 j2 j3) hj).imp_left (h4 j j1)⟩, .inr fun _ => h4⟩
      · exact (band_sunk_ends G Q hg (by omega) h (epochs_earlier (by omega : t + 1 ≤ u4) (epochs_fewer e5 (by omega)))).elim
      · refine ⟨.inr ⟨g, h, fun j j1 j2 j3 hj => ?_⟩, .inr fun h => absurd h hf⟩
        by_cases hji : j = i
        · rw [hji]; exact .inr h5
        · exact (grow (hR j j1 j2 j3) hj).imp_left (h4 j hji)
  have hX : ∀ t, s ≤ t → t ≤ u4 → X t := fun t h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => .inl ⟨f, f, H, fun j _ _ _ _ ⟨p, p1, p2, _⟩ => absurd p1 (not_le.2 p2)⟩
    | succ t h1 ih => exact fun h3 => (step t h1 (by omega) (ih (by omega))).1
  -- after one epoch `f` is not called any more
  have noF : ∀ t, u1 ≤ t → t < u4 → ∀ g i, BandObeys r α c κ B v l f g i t → (i = f → ∀ j, j ≠ l → j ≠ f → j ≠ g → R g j (t + 1)) → i ≠ f := fun t t1 t2 g i h h' hi => by
    subst hi
    have ht : s ≤ t + 1 := by omega
    obtain ⟨Λ, a, b, k, hΛ, h⟩ := band_late Q (G.fix (t + 1) ht) h.2.2 fun j j1 j2 j3 => by
      obtain ⟨p, p1, p2, p3⟩ := looks_in e1 j
      exact h' rfl j j1 j2 j3 ⟨p, p1, by omega, p3⟩
    rcases rising_ends hδ hr ho hn h2 (G.stay _ ht).framed (G.fix _ ht).hl h (epochs_earlier t2 (epochs_fewer e5 (by omega))) with ⟨p, p1, p2, h⟩ | ⟨-, p, p1, p2, h, -⟩
    · exact hno _ ⟨p, ht.trans p1, p2, h⟩
    · exact hA Λ p hΛ (ht.trans p1) p2 h
  have G4 : RisingRun r α c v e l s u4 := ⟨G.pos, G.adm, G.n5, G.two, G.stay, G.fix, fun t t1 t2 => G.goes t t1 (by omega)⟩
  have hF : ∀ t, u2 ≤ t → t ≤ u4 → BandRest r α c f t := fun t => band_rests G4 l1 e2 (P := X) (fun t t1 X t2 h => by
    rcases (step t (by omega) (by omega) X).2 with ⟨g, i, h3, h4⟩ | h3
    · exact (h3.2.1 f (noF t t1 (by omega) g i h3 h4).symm).2 h
    · exact h3 h f Q.fl h) fun t t1 t2 => hX t (by omega) t2
  -- after two epochs nobody gets a target
  obtain ⟨t, t1, t2, t3⟩ := looks_in e4 l
  have ba : BandBase w.1.col (plc r α c t) (tgt r α c t) l v := by
    rcases hX t (by omega) (by omega) with ⟨_, _, ⟨_, _, _, A⟩, _⟩ | ⟨_, ⟨_, A⟩, _⟩ <;> exact A.ba
  refine (hg t (by omega) (by omega) ba).1 (funext fun j => ?_)
  by_cases hj : j = l
  · rw [hj]; exact G.rest (by omega) t3
  · exact band_rests G4 (by omega) e3 (P := X) (fun t t1 X t2 h => by
      rcases (step t (by omega) (by omega) X).2 with ⟨g, i, h3, h4⟩ | h3
      · exact absurd (hF t t1 (by omega)) (h3.pending Q (noF t (by omega) (by omega) g i h3 h4))
      · exact h3 (hF t t1 (by omega)) j hj h) (fun t t1 t2 => hX t (by omega) t2) t1 (by omega)

/-- **The state after the call**: the first part of the proof of `band_signal`, for all signals but the nearest one for the rank `1` (`h13`). -/
theorem band_signal_aim (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l)
    (Q : UnderTeam w.1.col l f) (st : s ≤ t) (hN : ∀ u, s ≤ u → u ≤ t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u)
    (hL : r.Looks t f) (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 k) (hx : (plc r α c t f).2 ≤ v)
    (hBv : B ≤ v)
    (hot : ∀ j, j ≠ l → j ≠ f → ((plc r α c t j).2 = v ∧ B ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ v) ∨ Dn w.1.col (plc r α c t) (tgt r α c t) v j)
    (hv : (plc r α c t f).2 = v ∨ ∃ g, g ≠ l ∧ g ≠ f ∧ (plc r α c t g).2 = v)
    (hd : (∃ j, j ≠ l ∧ j ≠ f ∧ Dn w.1.col (plc r α c t) (tgt r α c t) v j) → (plc r α c t l).2 ≤ (tgt r α c t l).2) (hb : v ≤ B + 1 / 10) (h13 : ¬ (k = 1 ∧ |(plc r α c t f).1| = 3))
    (hw : (tgt r α c (t + 1) f).2 ≤ v - k - 2 / 5) :
    BandAimAt r α c k B v l f f f (t + 1) := by
  have ho : Odd w.1.n := by rw [Q.h7]; decide
  have hn : 5 ≤ w.1.n := by have := Q.h7; omega
  have hf := Q.fl
  have hκ := Q.hκ
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  have F := (C t st).2
  have hB' := fun u (u1 : s ≤ u) (u2 : u < t) => hN u u1 u2.le
  have hO' := fun u (u1 : s ≤ u) (u2 : u < t) => hO u u1 u2.le
  have P := SevenOddWait.pre_run hδ hr Q.h7 h2 hκ hE hl hf st hB' fun u u1 u2 =>
    SevenOddWait.wait_high hδ hr Q.h7 h2 hκ hE hl hf u1 (fun u' a1 a2 => hN u' a1 (by omega)) fun u' a1 a2 => hO u' a1 (by omega)
  have I := SevenOddCalm.inv_run hδ hr Q.h7 h2 hκ hE hl hf st hB'
  have rf : tgt r α c t f = plc r α c t f := (look_turn hδ hr hn h2 (C t st).1 hL).1
  have hK : ((palette w.1.col).card : ℝ) = 2 := by rw [hκ]; norm_num
  have k2' : k ≤ (palette w.1.col).card := by rw [hκ]; exact k2
  obtain ⟨c1, c2, c3, c4, c5⟩ := F.facts hf k1 k2' hs
  -- no follower is alone
  have al : ∀ {g}, g ≠ l → ¬ Alone w.1.col l g := fun {g} hg h => by
    obtain ⟨p, p1, -, p2, p3⟩ := Q.many g g hg
    exact h p p1 p2 p3
  have ha := al hf
  have hR : v ≤ (plc r α c s f).2 := by
    rcases hv with h | ⟨g, g1, -, h⟩
    · rw [← h]; exact (I.top f hf).1
    · rw [← h]; exact (I.top g g1).1
  have hxf := hN t st le_rfl
  have k1r : (1 : ℝ) ≤ k := by exact_mod_cast k1
  -- the leader rests or goes outwards and not up
  obtain ⟨hO1, hO2⟩ : Out (plc r α c t l) (tgt r α c t l) (fun _ : Fin w.1.n => False) (plc r α c t) ∧ (tgt r α c t l).2 ≤ (plc r α c t l).2 := by
    have key : tgt r α c t l = plc r α c t l ∨ (Out (plc r α c t l) (tgt r α c t l) (fun _ : Fin w.1.n => False) (plc r α c t) ∧ (tgt r α c t l).2 ≤ (plc r α c t l).2) := by
      rcases hv with h | ⟨g, g1, -, hgv⟩
      · exact (SevenOddSignal.course_run hδ hr Q.h7 h2 hκ hE hl hf ha st hB').signal F hf k1 k2' (by rw [h]; exact hs)
      have esf : (plc r α c s g).2 = (plc r α c s f).2 := by
        show (r.posAt s g 1 - 0) / α = (r.posAt s f 1 - 0) / α
        rw [(SevenOddEnter.entry_shape ho hn hE.framed hE.row hl).1 g f]
      have hG : ∀ u, s ≤ u → u < t → (plc r α c s g).2 ≤ (plc r α c u g).2 + 1 / 10 := fun u u1 u2 => by
        have h1 := SevenOddPended.not_up hδ hr Q.h7 h2 hκ hE hl hf ha g1 (al g1) st hB' hO' u u1 u2.le
        rw [esf]; linarith
      exact (SevenOddPended.road_run hδ hr Q.h7 h2 hκ hE hl hf ha g1 (al g1) st hB' hG).signal F hf k1 k2' (by rw [hgv]; exact hs) (by rw [hgv]; linarith)
    rcases key with h | h
    · rw [h]; exact ⟨Out.self c4, le_rfl⟩
    · exact h
  -- the *Look* of `f`
  have hlow : (tgt r α c (t + 1) f).2 < (plc r α c t f).2 := by linarith
  obtain ⟨hp, h4, hT'⟩ : plc r α c (t + 1) = plc r α c t ∧ (∀ j, j ≠ f → tgt r α c (t + 1) j = tgt r α c t j) ∧ Turn w.1.col (plc r α c t) f (δ / α) (tgt r α c (t + 1) f) := by
    rcases event hδ hr hn h2 (C t st).1 with ⟨h1, -⟩ | ⟨i, -, h3, h4, h5⟩
    · rw [h1, rf] at hlow; exact absurd hlow (lt_irrefl _)
    · by_cases hi : f = i
      · subst hi; exact ⟨h3, h4, h5⟩
      · rw [h4 f hi, rf] at hlow; exact absurd hlow (lt_irrefl _)
  have hWt : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun h => by
    have := SevenOddWait.wait_high hδ hr Q.h7 h2 hκ hE hl hf st hN hO h
    linarith
  obtain ⟨hz2, hz3⟩ : v - k - 1 / 2 ≤ (tgt r α c (t + 1) f).2 ∧ (tgt r α c (t + 1) f).2 ≤ (plc r α c t f).2 := by
    obtain ⟨S, σ, β, s', -, hQ, hs', b0, b1, hz, -⟩ := hT'
    rcases SevenSpanMid.call_look F.ho F.hn F.hc F.hl c4 hf hWt ⟨S, σ, β, s', hQ, hs', b0, b1, hz⟩ with h | ⟨Ξ, k', a1, a2, a3, hG, -, -, -, z2, z3⟩
    · rw [h] at hlow; exact absurd hlow (lt_irrefl _)
    · obtain ⟨-, rfl⟩ := F.dec hf hf k1 k2' a1 a2 hs a3
      obtain ⟨-, d2, d3, -, -⟩ := F.facts hf a1 a2 a3
      obtain ⟨g, g1, g2, -, -, -⟩ := Q.other l l l
      have hv : Ξ = v := SevenOddHeld.lev ((hot g g1 g2).imp And.left And.right) (hG g g1 g2) d3.le d2.le c2.le fun _ => c3.le
      rw [hv] at z2
      unfold row at z2
      exact ⟨by linarith, z3⟩
  have eo : ∀ j, j ≠ l → j ≠ f → (B ≤ (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 ≤ (plc r α c (t + 1) j).2 ∧ (plc r α c (t + 1) j).2 ≤ v) ∨
      Dn w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) v j := fun j j1 j2 => by
    unfold Dn
    rw [hp, h4 j j2]
    exact (hot j j1 j2).imp (fun ⟨a1, a2, a3⟩ => ⟨a2, by rw [a1]; exact a3, a1.le⟩) id
  have kr : (k : ℝ) ≤ 2 := by exact_mod_cast k2
  have hbv := hb
  have hlo : ∀ j, j ≠ l → v - 5 / 2 ≤ (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 ≤ (plc r α c (t + 1) j).2 ∧ (plc r α c (t + 1) j).2 ≤ v := fun j j1 => by
    by_cases h : j = f
    · rw [h, hp]; exact ⟨by linarith, hz3, hx⟩
    · rcases eo j j1 h with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
      · exact ⟨by linarith, a2, a3⟩
      · rw [row_eq] at a2
        rw [a1, a2]
        refine ⟨?_, le_rfl, ?_⟩ <;> rcases under_rr Q j with h | h <;> rw [h] <;> linarith
  have ba : RisingBase w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l v := by
    have hyl := h4 l hf.symm
    have hdeep := P.deep.2
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => .inl (hlo j hj).2.1, ?_, ?_, by rw [hp, hyl]; exact hO1.side.le, fun h => ?_, fun _ => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := hlo j hj
      rw [hK]; constructor <;> linarith
    · obtain ⟨a1, a2, a3⟩ := hlo j hj
      constructor <;> linarith
    · rw [hp, hK]; constructor <;> linarith
    · rw [hyl, hK]; constructor <;> linarith
    · rw [hp] at h; linarith
    · rw [hp, hyl]
      rcases P.stage with ⟨p1, -⟩ | ⟨⟨-, p1⟩, -, p3⟩ | ⟨p1, j, hj, p2, -⟩ | ⟨-, -, p1⟩ | ⟨p1, -⟩
      · linarith
      · rcases p1.lt_or_eq with h | h
        · exact .inl h
        · linarith [p3 h]
      · exact .inr (.inl ⟨p1, j, hj, p2⟩)
      · linarith
      · linarith
  have st' : s ≤ t + 1 := by omega
  have hdn : (∃ j, j ≠ l ∧ j ≠ f ∧ Dn w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) v j) → v - 1 / 3 ≤ (tgt r α c (t + 1) l).2 := fun ⟨j, j1, j2, h⟩ => by
    unfold Dn at h
    rw [hp, h4 j j2] at h
    rw [h4 l hf.symm]
    exact c3.le.trans (hd ⟨j, j1, j2, h⟩)
  obtain ⟨N, A⟩ := band_state Q (C (t + 1) st').2 ba k1 k2 (by rw [hp]; exact hs) (by rw [hp, h4 l hf.symm]; exact hO1) (by rw [hp]; exact ⟨hz2, hz3, hx⟩) hw hb (by rw [hp]; exact fun h h' => h13 ⟨h, h'⟩) eo hdn hBv
  exact ⟨v, k, N, A⟩

/-- **After an `Entry`, a signal for `f` in the whole band** (seven robots, two colours).  See the docstring of this file for the hypotheses; the proof up to the state at `t + 1` is that of `SevenOddUnder.under_signal`. -/
theorem band_signal (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l)
    (Q : UnderTeam w.1.col l f) (st : s ≤ t) (hN : ∀ u, s ≤ u → u ≤ t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u)
    (hL : r.Looks t f) (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 k) (hx : (plc r α c t f).2 ≤ v)
    (hBv : B ≤ v)
    (hot : ∀ j, j ≠ l → j ≠ f → ((plc r α c t j).2 = v ∧ B ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ v) ∨ Dn w.1.col (plc r α c t) (tgt r α c t) v j)
    (hv : (plc r α c t f).2 = v ∨ ∃ g, g ≠ l ∧ g ≠ f ∧ (plc r α c t g).2 = v)
    (hd : (∃ j, j ≠ l ∧ j ≠ f ∧ Dn w.1.col (plc r α c t) (tgt r α c t) v j) → (plc r α c t l).2 ≤ (tgt r α c t l).2) (hb : v ≤ B + 1 / 10) (h3 : |(plc r α c t f).1| = 3 → k = 1 → v < B + 159 / 2500)
    (hw : (tgt r α c (t + 1) f).2 ≤ v - k - 2 / 5) (hT : r.EpochsBetween (261 * epochs δ w.1) (t + 1) T) :
    (∃ Y, Soon r α c Y (t + 1) T) ∨ (∃ Λ t', Λ ≤ v ∧ t + 1 ≤ t' ∧ t' ≤ T ∧ RisingServedAt r α c Λ l f t') ∨ (k = 2 ∧ ∃ t', t + 1 ≤ t' ∧ t' ≤ T ∧ BandTwoAt r α c B v l f t') := by
  by_cases h13 : k = 1 ∧ |(plc r α c t f).1| = 3
  · have hb' := under_band_num hb (k := k) (.inr (.inr (.inr (.inr (.inl ⟨h13.2, h13.1, h3 h13.2 h13.1⟩)))))
    exact (under_signal hδ hr h2 hE hl Q st hN hO hL k1 k2 hs hx hBv hot hv hd hb' hw hT).imp_right .inl
  have ho : Odd w.1.n := by rw [Q.h7]; decide
  have hn : 5 ≤ w.1.n := by have := Q.h7; omega
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  have st' : s ≤ t + 1 := by omega
  exact band_signal_ends hδ hr h2 (C (t + 1) st').1.framed (C (t + 1) st').2.hl Q (band_signal_aim hδ hr h2 hE hl Q st hN hO hL k1 k2 hs hx hBv hot hv hd hb h13 hw) (epochs_fewer hT (under_time hδ hE.framed.1 hn hE.size))

/-- **For a signal for the rank `1` two called robots with targets below their rows do not occur.** -/
theorem band_signal_first (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l)
    (Q : UnderTeam w.1.col l f) (st : s ≤ t) (hN : ∀ u, s ≤ u → u ≤ t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u)
    (hL : r.Looks t f) (hs : plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 1) (hx : (plc r α c t f).2 ≤ v)
    (hBv : B ≤ v)
    (hot : ∀ j, j ≠ l → j ≠ f → ((plc r α c t j).2 = v ∧ B ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ v) ∨ Dn w.1.col (plc r α c t) (tgt r α c t) v j)
    (hv : (plc r α c t f).2 = v ∨ ∃ g, g ≠ l ∧ g ≠ f ∧ (plc r α c t g).2 = v)
    (hd : (∃ j, j ≠ l ∧ j ≠ f ∧ Dn w.1.col (plc r α c t) (tgt r α c t) v j) → (plc r α c t l).2 ≤ (tgt r α c t l).2) (hb : v ≤ B + 1 / 10) (h3 : |(plc r α c t f).1| = 3 → v < B + 159 / 2500)
    (hw : (tgt r α c (t + 1) f).2 ≤ v - 1 - 2 / 5) (hT : r.EpochsBetween (261 * epochs δ w.1) (t + 1) T) :
    (∃ Y, Soon r α c Y (t + 1) T) ∨ (∃ Λ t', Λ ≤ v ∧ t + 1 ≤ t' ∧ t' ≤ T ∧ RisingServedAt r α c Λ l f t') := by
  rcases band_signal hδ hr h2 hE hl Q st hN hO hL le_rfl one_le_two hs hx hBv hot hv hd hb (fun h _ => h3 h) (by push_cast; exact hw) hT with h | h | ⟨h, -⟩
  · exact .inl h
  · exact .inr h
  · omega
end runs

end SevenOddBand
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
