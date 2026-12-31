module

public import MobilityMatters.Survey.Separation.Async.SevenLoosePending
public import MobilityMatters.Survey.Separation.Async.SevenLooseRun

@[expose] public section

/-!
# Loose even teams: after a good return, and the last epochs before a leader goes out

Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH).
Nothing here says that the paper is right or wrong, and no survey row is booked.  The theorems are for **every even team of at least six robots with at least two colours**;
the counterexample is one run of six robots.

`SevenLoosePending` follows a run from a frame with both leaders inside up to the first **good return** (`GoodReturn`): a leader exactly on its base column has a good view at a *Look*, or
both leaders are on their base columns at once.

## Results

1. **After the first good return a follower can get a new target while the start is open** (`call_after_return`, `not_quiet`).  So the statement asked for, that this does not happen before the
   end of the start, is **false**, for six robots and every least move `δ ≤ 33/100`.
2. **What a good return does not destroy** (`Loose`, `loose_on`): followers have no target above their places, and a leader with a target outside is more than `3/4` above some follower or
   more than `2/5` outside.  Only a **last signal that lifts** a follower (`LastRise`) can end this; at such a moment all leaders are exactly on their base columns.
3. Hence a leader with its target outside ends the start within `outEpochs N = 2 N + 6` epochs, also after a good return, or a last signal lifts a follower (`over_of_target_out`).  A leader
   strictly outside ends it without this exception, from every time at which `Loose` holds (`over_of_place_out`); after an earlier `LastRise` it is not proved that `Loose` holds.  In particular a
   start with a leader more than `2/5` outside is over in that time, if the other leader is inside, on its base column, or more than `2/5` outside too (`start_outside_over`).
4. The bound of `SevenLoosePending.over_or_return` then holds, with the same number of epochs, with a rarer exception (`over_or_inner_return`): an **inner return** (`InnerReturn`), that is a
   leader exactly on its base column that looks with a good view while no leader has its place or target outside; or a last signal that lifts.
5. **The order of the calls holds up to the first good return** (`order_before_return`, `start_order_before_return`): the nearest follower of a half is not called after another one, wherever
   the leaders are, if the run is still open `N + 3` epochs later.  `SevenLoosePending.near_not_after` asks that both leaders are inside.

## The run of the counterexample

Colours `1, 0, 0, 1, 0, 1` from left to right.  All robots are idle; the left leader is on the signal point of follower `1` for its row under `0`, the right leader is `33/100` inside at
height `0`, and the followers are at `0, -3/2, 0, 0`.  No view is good, because the right leader is on no signal ray.

1. The left leader looks and breaks level, with a full move as target; it stays on the signal point for the rest of the run shown.
2. The right leader looks and breaks level too.  The scheduler stops it exactly on its base column, at height `0`; this needs `δ ≤ 33/100`.
3. The right leader arrives and looks again.  Now the places are those of a service under `0`: a **good return**.
4. Follower `1` looks.  The view is good, the left leader is on its signal point, and it gets the target `-3/2`.

The start is open up to that moment, because the left leader is inside with a target `1/2` outside.  By result 3 such a start is over soon, or a last signal lifts a follower.  So the run
refutes the statement, and it does not refute that starts end.

## Why result 5

A follower is called only while no leader is outside, and its own leader is then strictly inside on a signal point.  Without a good return a leader on its base column or outside does not come
back (`SevenLoosePending.exits_step`).  So at all earlier times that leader was inside and the other one inside or on its base column (`beside_of_call`), and this is all that the steps for a half
need (`SevenLooseHalves.Beside`).

## The search

Before the proof, programs outside the library (evidence, no proof): random walks of six robots with two and three colours.  Starts at random heights gave about 20000 open good returns and no
follower target after one of them.  Starts with leaders exactly at the height of a service or a row gave about 57000 open good returns, and there followers were called and leaders went inside
again.  About 50 of the returns in the classified runs were inner returns.  No homecoming was seen.

## Status

`O : Opn` is an open run up to `T` from a frame.  `D : Duo` is an admitted run, even `n ≥ 5`, two colours, the two leaders.  *Sizes* are `hB0`, `hR` (the heights) and `hN` (the size of `N`; it exists
by `SevenLooseBreak.count_exists`).  *Late* is `hE`: `N + 3` epochs of the open run are left after `T₁`.  *Frame* is `hF : IsFrame`, `hH : Low` (the heights of the start) and `hN`.

| Statement (with its hypotheses) | Status |
|---|---|
| Item 1, no new target after a good return: `not_quiet : ¬ QuietAfterReturn 6`, from `call_after_return` (`0 < δ`, `δ ≤ 33/100`) | REFUTED here, `n = 6` |
| `sink_or_rise` (`O`, `t ≤ T`, `hH` no homecoming, `hB` no `LastRise` at `t`, `F : AllSink`) | PROVED here |
| `stray_step`, `loose_step`, `loose_on` (`O`, sizes, late, `S : Loose`; for the last two `hB` no `LastRise`) | PROVED here |
| `target_out_end` (as `loose_on`, `h0` a target outside, `E` the epochs), `place_out_end` (`h0` a place outside, without `hB`) | PROVED here |
| Item 1, the bound for returns with a target outside: `over_of_target_out` (`D`, frame, `S : Loose` at `s`, `s ≤ t`, `h0` a target outside at `t`, `hE` the epochs) | PROVED here, up to `LastRise` |
| `over_of_place_out` (`D`, frame, `S : Loose`, `h0` a leader outside, `hE`) | PROVED here |
| Item 2 up to an inner return: `over_or_inner_return` (`D`, `6 ≤ n`, frame, `K : PendingOrder`, `hE : boundReturn`), `start_over_or_inner_return` (`W : Within` at time 0 for `K`) | PROVED here |
| Item 3, the time after a leader first left the inside: `order_before_return` (`O`, `6 ≤ n`, sizes, late, `K : PendingOrder`, `hB` no good return before `T₁`), `start_order_before_return` (`D`, `6 ≤ n`, frame, `W`, `hO` open, late, `hB`) | PROVED here |
| Item 3, the last `N + 3` epochs before a leader first goes out: `SevenLoosePending.near_not_after`, now with `Within` only up to `T₁` | PROVED there, if the run stays open `N + 3` epochs longer |
| Item 4, a leader more than `2/5` outside: `loose_start`, `start_outside_over` (`D`, frame, `h` the other leader is not strictly outside or more than `2/5` outside, `h'`, `hE`) | PROVED here |
| Item 2 after an inner return, or after a last signal that lifts: a bound on the epochs | OPEN |
| A call after an inner return, as the search shows them | NOT PROVED here |
| Item 3: the last `N + 3` epochs before the start is over | OPEN |
| Item 4: starts with a leader on its base column, or outside by at most `2/5` | OPEN |
| Odd teams | NOT TREATED here |
| Theorem 2 of the paper | NOT STATED here |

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

namespace SevenLooseReturn

open Settle (Cells le_mix mix_le)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix offs_end offs_half sign_sq)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenMixed (Turn Snd Duo out_not_snd rule_foll)
open SevenCalls (Even)
open SevenRowGroups (ne_zero Fol Shows fol_iff at_col shows_lead)
open SevenRowsNear (foll_of shown)
open SevenPoor (one_height called_step)
open SevenNotRich (points framed_points team)
open SevenSeenService (halfOf far)
open SevenLooseBreak (Opn Low Rel)
open SevenLooseCut (Within next_look)
open SevenLooseHalves (Beside beside_of_within Nearest half_at down kept_no_call kept_on)
open SevenLoosePending (GoodReturn AllSink Hangs Exits Tracked HalfKept PendingOrder boundReturn)
open SevenLooseRun (st A oA hue five6 odd6 twice two_hues Ends cells6 leads0 leads5 card6 r1 rO1 mem6 base6 baseL baseR c_1 c_2 in_l in_r fol6 cell_f cell_l cell_r c₁ s₁ sig_1 sig_4
  upd part_one now_open vis init look_ext move_ext fair_run even_run)

/-! ## 1. A follower with a new target after a good return -/

section six

/-- The right leader at the start, inside at height `0`: on no signal point, and its level break passes its base column at height `0`. -/
def C₀ : ℝ × ℝ := (5 / 2 - 33 / 100, 0)
/-- The right leader exactly on its base column, at the height of the service. -/
def C : ℝ × ℝ := (5 / 2, 0)

/-- **The start**, all robots idle, both leaders inside. -/
abbrev first : Fin 6 → ℝ × ℝ := st A C₀ 0 (-(3 / 2)) 0 0
/-- The places at the good return. -/
abbrev back : Fin 6 → ℝ × ℝ := st A C 0 (-(3 / 2)) 0 0

theorem ends_first : Ends A C₀ := ⟨SevenLooseRun.ends0.1, by unfold C₀; norm_num⟩
theorem ends_back : Ends A C := ⟨SevenLooseRun.ends0.1, by unfold C; norm_num⟩
theorem ends_out {R : ℝ × ℝ} (h : 5 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 3) : Ends oA R := ⟨SevenLooseRun.ends4.1, h⟩

theorem call_st {R : ℝ × ℝ} (h : Ends A R) : SevenPoor.Called (Equiv.refl _) hue (st A R 0 (-(3 / 2)) 0 0) (-(5 / 2)) 1 0 1 := by
  refine ⟨baseL, in_l.2 (.inl rfl), le_rfl, by rw [card6]; norm_num, ⟨0, leads0 h, ?_⟩, fun f hf h => ?_⟩
  · rw [card6, c_1, sig_1, zero_sub]; rfl
  · obtain rfl := (in_l.1 h).resolve_left hf
    exact .inr (by rw [rO1 0 (by decide), zero_sub]; rfl)

/-- **The start is not sound**, for the true colours of the followers: the right leader is inside at the height of the only possible service, so on no signal ray. -/
theorem blind {j : Fin 6} (hj : j = 0 ∨ j = 5) {v : ℝ} {S : GridView 2} (hV : Shows hue first j v S) : ¬ Sound 6 (palette hue) S := by
  obtain ⟨⟨s0, s1⟩, ⟨-, c2⟩, -⟩ := SevenLooseRun.nums
  have hc : Cells first (Equiv.refl _) := cells6 ends_first
  have hP : ∀ q ∈ S, q.2 ∈ palette hue := fun q _ => mem6 _
  have nj : ∀ f : Fin 6, f ≠ 0 ∧ f ≠ 5 → f ≠ j := fun f hf h => by rcases hj with rfl | rfl; exacts [hf.1 h, hf.2 h]
  rintro ⟨-, Y, hX⟩
  have eY := one_height (by norm_num) odd6 hc (call_st ends_first) hV hP hX
  rcases hX with hX | hX
  · obtain ⟨c, hcS, -⟩ := hV.all 5
    rcases hX.2.2 (5 / 2) baseR _ hcS (leads5 (p := 0) (q := -(3 / 2)) (g := 0) (a := 0) ends_first).2 with h | ⟨q, hq, hf, ho, ⟨t, t0, t1, h1, h2⟩, hnear⟩
    · have := congrArg Prod.fst h
      have this : (5 / 2 - 33 / 100 : ℝ) = 5 / 2 := this
      norm_num at this
    · obtain ⟨k, hk, hkc⟩ := hV.back q hq
      have hin : Inner 6 (first k).1 := by
        refine (Settle.inner_or five6 hc k).resolve_right ?_
        rintro ⟨b, hb⟩
        rcases (base6 b).1 hb.1 with rfl | rfl
        · obtain rfl := Settle.lead_one five6 hc hb (leads5 ends_first)
          rw [hk] at hf
          refine hf _ baseR ?_
          show |(5 / 2 - 33 / 100 : ℝ) - 5 / 2| < 1 / 3
          rw [abs_of_neg (by norm_num)]; norm_num
        · obtain rfl := Settle.lead_one five6 hc hb (leads0 ends_first)
          rw [hk] at ho
          have ho : 0 ≤ (-(5 / 2) + c₁) * (5 / 2) := ho
          linarith
      have hkf := (fol_iff five6 hc).2 hin
      rw [hk] at ho
      have ho : Own (5 / 2) (first k).1 := ho
      rw [at_col five6 hc hkf] at ho
      have hq2 := hkc hin (nj k (fol6.1 hkf))
      rcases in_r.1 ⟨hkf, ho⟩ with rfl | rfl
      · have h4 := hnear _ (shown five6 hc hV ((fol6 (j := 4)).2 (by decide)) (nj 4 (by decide))) (foll_of five6 hc (fol6.2 (by decide)))
          (by show (0 : ℝ) ≤ 3 / 2 * (5 / 2); norm_num) (by
            rw [hk]; show |(3 / 2 - 5 / 2 : ℝ)| < |(1 / 2 - 5 / 2 : ℝ)|
            rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)]; norm_num)
        have h4 : (0 : ℝ) - v = row Y (rk (palette hue) (hue 4)) := h4
        rw [show hue 4 = 0 by decide, SevenLooseRun.rk0, r1] at h4
        linarith
      · have es : sigOf 6 (palette hue) (5 / 2) Y q = (5 / 2 - c₁, Y - s₁) := by
          unfold sigOf; rw [hk, hq2, show hue 4 = 0 by decide, SevenLooseRun.rk0, card6]; exact sig_4 Y
        rw [es] at h1 h2
        have h1 : (5 / 2 - 33 / 100 : ℝ) - 5 / 2 = t * (5 / 2 - c₁ - 5 / 2) := h1
        have h2 : (0 : ℝ) - v - Y = t * (Y - s₁ - Y) := h2
        have : t * s₁ = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · rw [h] at h1; norm_num at h1
        · linarith
  · have h := (hX.1 _ (shown five6 hc hV ((fol6 (j := 1)).2 (by decide)) (nj 1 (by decide))) (foll_of five6 hc (fol6.2 (by decide)))).1
    have h : |(0 : ℝ) - v - row Y (rk (palette hue) (hue 1))| ≤ 1 / 4 := h
    rw [show hue 1 = 0 by decide, SevenLooseRun.rk0, r1, eY, abs_le] at h
    linarith [h.2]

/-- **At the start a leader breaks out**, sideways: follower `2` is `3/2` lower than the followers at `0`. -/
theorem look_out {b : ℝ} {l : Fin 6} (hj : l = 0 ∨ l = 5) (hl : Leads first b l) (h0 : offs b (first l).1 < 0) (hz : -s₁ ≤ (first l).2 ∧ (first l).2 ≤ 0)
    {Q : GridView 2} {s : ℝ × ℝ} (hQ : Sight (lower (first l).2 first) hue l Q) (hs : GridStep 1 6 (palette hue) Q (first l).1 s) :
    s = (b + Real.sign b / 2, 0) := by
  obtain ⟨⟨s0, s1⟩, -⟩ := SevenLooseRun.nums
  obtain ⟨hz, hz'⟩ := hz
  have hc : Cells first (Equiv.refl _) := cells6 ends_first
  have hv := view_pts hQ
  have hb0 := ne_zero five6 odd6 hl.1
  have I : ∀ f : Fin 6, f ≠ 0 ∧ f ≠ 5 → Inner 6 (first f).1 := fun f h => (fol_iff five6 hc).1 (fol6.2 h)
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · have h := (homeAt_iff hv).1 h
    have a1 : (0 : ℝ) = _ := h.1 1 (I 1 (by decide))
    have a2 : (-(3 / 2) : ℝ) = _ := h.1 2 (I 2 (by decide))
    linarith
  · have := (((waitAt_iff hv).1 hW).1 _ l hl).1
    linarith
  · exact absurd hl.2 (h' _ hl.1)
  have e1 := wide_unique five6 hb₁ hl.1 hw₁ hl.2
  subst e1
  rcases hs with ⟨⟨k, -, hS⟩, -⟩ | ⟨-, w, ⟨-, hw⟩, hB⟩
  · exact absurd hS (blind hj (shows_lead hQ k))
  have h2l : (2 : Fin 6) ≠ l := by rcases hj with rfl | rfl <;> decide
  have hwf : w ≤ (first 2).2 - (first l).2 := hw _ (inner_tidy (hQ.mem (j := 2) h2l) (I 2 (by decide))) (I 2 (by decide)).foll
  have hwf : w ≤ -(3 / 2) - (first l).2 := hwf
  have hκ : (0 : ℝ) ≤ (palette hue).card := Nat.cast_nonneg _
  unfold BreakAt at hB
  rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h, -⟩⟩⟩
  · linarith
  · linarith
  · unfold outward
    rw [ite_eq_right hb0]
  · exact absurd ⟨by linarith, by linarith⟩ h

/-- **The places at the good return are those of a service under `0`**, seen from any height: the right leader is on its base column at the height of the service, the left one on
the signal point of follower `1`.  The colours seen on the leaders do not matter. -/
theorem back_sound {v : ℝ} {S : GridView 2} (hB : ∀ q ∈ S, ∃ j, q.1 = lower v back j ∧ (Fol (Equiv.refl _) j → q.2 = hue j))
    (hA : ∀ j, ∃ a, (lower v back j, a) ∈ S ∧ (Fol (Equiv.refl _) j → a = hue j)) : Sound 6 (palette hue) S := by
  obtain ⟨⟨s0, s1⟩, ⟨c1, c2⟩, -⟩ := SevenLooseRun.nums
  have hc : Cells back (Equiv.refl _) := cells6 ends_back
  have hc' : Cells (lower v back) (Equiv.refl _) := hc
  have lead : ∀ b l, Leads (lower v back) b l → (b = 5 / 2 ∧ l = 5) ∨ (b = -(5 / 2) ∧ l = 0) := fun b l hl => by
    have hl : Leads back b l := hl
    rcases (base6 b).1 hl.1 with rfl | rfl
    · exact .inl ⟨rfl, Settle.lead_one five6 hc hl (leads5 ends_back)⟩
    · exact .inr ⟨rfl, Settle.lead_one five6 hc hl (leads0 ends_back)⟩
  have near : ∀ b l, Leads (lower v back) b l → Near (lower v back l).1 b ∧ ¬ Outside b (lower v back l).1 := fun b l hl => by
    rcases lead b l hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show Near (5 / 2) (5 / 2) ∧ ¬ Outside (5 / 2) (5 / 2)
      unfold Near Outside; norm_num
    · show Near (-(5 / 2) + c₁) (-(5 / 2)) ∧ ¬ Outside (-(5 / 2)) (-(5 / 2) + c₁)
      unfold Near Outside
      rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)]
      exact ⟨by rw [show -(5 / 2) + c₁ - -(5 / 2) = c₁ by ring, abs_of_pos (by linarith)]; linarith, by linarith⟩
  have fol : ∀ {j}, Foll 6 (lower v back j).1 → Fol (Equiv.refl _) j := fun {j} hf => (fol_iff five6 hc').2 <|
    (Settle.inner_or five6 hc' j).resolve_right fun ⟨b, hl⟩ => hf _ hl.1 (near b j hl).1
  have mem : ∀ {j}, Fol (Equiv.refl _) j → (lower v back j, hue j) ∈ S := fun {j} hj => by
    obtain ⟨a, h1, h2⟩ := hA j
    rwa [h2 hj] at h1
  have F1 : Fol (Equiv.refl (Fin 6)) 1 := fol6.2 (by decide)
  have F3 : Fol (Equiv.refl (Fin 6)) 3 := fol6.2 (by decide)
  refine ⟨fun b hb q hq hw => ?_, 0 - v, .inl ⟨?_, fun q hq hf => ?_, fun b hb q hq hw => ?_⟩⟩
  · obtain ⟨l, hl, -⟩ := hB q hq
    rw [hl] at hw ⊢
    exact near b l ⟨hb, hw⟩
  · exact ⟨_, mem F1, _, mem F3, foll_of five6 hc' F1, foll_of five6 hc' F3, (by decide : hue 1 ≠ hue 3)⟩
  · obtain ⟨j, hj, hjc⟩ := hB q hq
    rw [hj] at hf
    have hjf := fol hf
    obtain rfl : q = (lower v back j, hue j) := Prod.ext hj (hjc hjf)
    refine .inl ?_
    obtain h | h | h | h : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by have := fol6.1 hjf; revert this; clear * -; revert j; decide
    · subst h; exact .inl rfl
    · subst h
      refine .inr ?_
      show -(3 / 2) - v = row (0 - v) (rk (palette hue) (hue 2))
      rw [show hue 2 = 0 by decide, SevenLooseRun.rk0, r1]; ring
    · subst h; exact .inl rfl
    · subst h; exact .inl rfl
  · obtain ⟨l, hl, -⟩ := hB q hq
    rw [hl] at hw ⊢
    rcases lead b l ⟨hb, hw⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl rfl
    · have es : sigOf 6 (palette hue) (-(5 / 2)) (0 - v) (lower v back 1, hue 1) = (-(5 / 2) + c₁, 0 - v - s₁) := by
        unfold sigOf; rw [show hue 1 = 0 by decide, SevenLooseRun.rk0, card6]; exact sig_1 _
      refine .inr ⟨_, mem F1, foll_of five6 hc' F1, ?_, ⟨1, zero_le_one, le_rfl, ?_, ?_⟩, fun q' hq' hf ho hlt => ?_⟩
      · show (0 : ℝ) ≤ -(3 / 2) * -(5 / 2); norm_num
      · rw [one_mul, es]; rfl
      · rw [one_mul, es]
        show -s₁ - v - (0 - v) = 0 - v - s₁ - (0 - v); ring
      · obtain ⟨j, hj, -⟩ := hB q' hq'
        rw [hj] at hf ho hlt
        have hjf := fol hf
        have ho : Own (-(5 / 2)) (back j).1 := ho
        have hlt : |(back j).1 - -(5 / 2)| < |(-(3 / 2) : ℝ) - -(5 / 2)| := hlt
        rw [at_col five6 hc hjf] at ho hlt
        rcases in_l.1 ⟨hjf, ho⟩ with rfl | rfl
        · rw [c_1] at hlt; exact absurd hlt (lt_irrefl _)
        · rw [c_2] at hlt; norm_num [abs_of_pos] at hlt

/-- The right leader has a good view there. -/
theorem back_snd : Snd hue back 5 := by
  have hl : ∀ j : Fin 6, lower 0 back j = back j := fun j => Prod.ext rfl (sub_zero _)
  refine ⟨0, mem6 0, back_sound (v := 0) (fun q hq => ?_) fun j => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, (hl j).symm, fun hf => ite_eq_right (fol6.1 hf).2⟩
  · exact ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_univ j, by rw [hl]⟩, fun hf => ite_eq_right (fol6.1 hf).2⟩

/-- **Follower `1` obeys there**: it goes to its row under `0`. -/
theorem back_call {Q : GridView 2} {s : ℝ × ℝ} (hQ : Sight (lower (back 1).2 back) hue 1 Q) (hs : GridStep 1 6 (palette hue) Q (back 1).1 s) :
    (s.1, s.2 + (back 1).2) = (-(3 / 2), -(3 / 2)) := by
  have hc : Cells back (Equiv.refl _) := cells6 ends_back
  have hin : ∀ j, Fol (Equiv.refl _) j → Inner 6 (back j).1 := fun j hj => (fol_iff five6 hc).1 hj
  have hG : Gate 6 (palette hue) Q (back 1).1 := by
    refine ⟨hue 1, mem6 _, fun _ => hue 1, fun _ => mem6 _, back_sound (v := (back 1).2) (fun q hq => ?_) fun j => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨1, Prod.ext rfl (sub_self _).symm, fun hf => ite_eq_left (hin 1 hf)⟩
      · obtain ⟨j, -, rfl⟩ := (hQ p).1 hp
        exact ⟨j, rfl, fun hf => ite_eq_left (hin j hf)⟩
    · by_cases hj : j = 1
      · subst hj
        exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, Prod.ext (Prod.ext rfl (sub_self _).symm) rfl⟩, fun hf => ite_eq_left (hin 1 hf)⟩
      · exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem hj), Prod.ext rfl rfl⟩, fun hf => ite_eq_left (hin j hf)⟩
  rw [called_step five6 odd6 hc (call_st ends_back) (by rw [r1]; show (0 : ℝ) - 3 / 2 ≤ 0; norm_num) (le_refl (0 : ℝ)) hQ hG hs, r1]
  refine Prod.ext rfl ?_
  show 0 - 3 / 2 - (0 : ℝ) + 0 = _; norm_num

/-- The start itself is not over. -/
theorem first_open {δ : ℝ} {x₀ : Fin 6 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : SevenLooseRun.Run five6 twice δ x₀ h₀} {t : ℕ}
    (ex : plc r 1 0 t = first) : ¬ Over r 1 0 t := by
  obtain ⟨-, ⟨c1, -⟩, -⟩ := SevenLooseRun.nums
  have hl : Leads (plc r 1 0 t) (-(5 / 2)) 0 := by rw [ex]; exact leads0 ends_first
  have neg : offs (-(5 / 2)) (plc r 1 0 t 0).1 < 0 := by
    rw [ex, SevenLooseRun.offs_l]; show -(-(5 / 2) + c₁ + 5 / 2) < 0; linarith
  rintro (hC | hS | hH)
  · refine blind (j := 0) (.inl rfl) (v := 0) ?_ (hC.2 (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩)
    have e : ∀ j : Fin 6, (((plc r 1 0 t j).1 + 0 * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + 0 * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
        ((first j).1, (first j).2 - 0) := fun j => by rw [ex]; exact Prod.ext (by simp) (by simp)
    refine ⟨fun q hq => ?_, fun j => ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨j, e j, fun _ _ => rfl⟩
    · exact ⟨hue j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩
  · have h := (hS _ 0 hl).1.1
    have h : offs (-(5 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := h
    linarith
  · obtain ⟨H, -, -, h⟩ := hH
    have h := (h _ 0 hl).1
    have h1 : 0 ≤ offs (-(5 / 2)) (plc r 1 0 t 0).1 := h.1.trans h.2
    linarith

/-- **The four Looks**: both leaders begin a break, the right one is stopped on its base column, looks again there, and follower `1` obeys the left one. -/
theorem chain {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 33 / 100) : ∃ (r : SevenLooseRun.Run five6 twice δ first (cells6 ends_first)) (N u t : ℕ), SevenLooseRun.Good r ∧ (u < t ∧ t < N) ∧
    (∀ s ≤ N, (vis (r.state s)).1 = first ∨ SevenLooseRun.Now (vis (r.state s))) ∧ (r.Looks u 5 ∧ (vis (r.state u)).1 = back) ∧
    r.Looks t 1 ∧ (vis (r.state t)).1 = back ∧ (vis (r.state (t + 1))).2 1 = (-(3 / 2), -(3 / 2)) := by
  obtain ⟨⟨s0, s1⟩, ⟨c1, c2⟩, -⟩ := SevenLooseRun.nums
  have lA : -(5 / 2) < A.1 := by show -(5 / 2) < -(5 / 2) + c₁; linarith
  let O : (Fin 6 → ℝ × ℝ) × (Fin 6 → ℝ × ℝ) → Prop := fun q => q.1 = first ∨ SevenLooseRun.Now q
  have mk : ∀ {L R R' : ℝ × ℝ} {p q g a p' q' g' a' : ℝ}, Ends L R → -(5 / 2) < L.1 → O (st L R p q g a, st oA R' p' q' g' a') :=
    fun h h' => .inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, h, h'⟩)
  have cC : 5 / 2 - 1 / 3 < C.1 ∧ C.1 ≤ 3 := ends_back.2
  obtain ⟨r₀, g₀, m₀⟩ := init five6 twice δ first (cells6 ends_first)
  obtain ⟨r₁, N₁, g₁, E₁, m₁, -⟩ := look_ext (O := O) (i := 0) (d := oA) odd6 two_hues g₀ m₀ rfl
    (fun Q s hQ hs => by
      rw [look_out (.inl rfl) (leads0 ends_first) (by rw [SevenLooseRun.offs_l]; show -(-(5 / 2) + c₁ + 5 / 2) < 0; linarith) ⟨le_rfl, by show -s₁ ≤ 0; linarith⟩ hQ hs,
        Real.sign_of_neg (by norm_num)]
      refine Prod.ext ?_ (zero_add _)
      show (-(5 / 2) + -1 / 2 : ℝ) = -3; norm_num)
    (cell_l (ends_out cC).1) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd _ 0).1 (cells6 (ends_out ends_first.2)) (.inl rfl) (.inl rfl)
  -- the break of the right leader is stopped on the base column
  obtain ⟨r₂, N₂, g₂, E₂, m₂, -⟩ := look_ext (O := O) (i := 5) (d := (3, 0)) (z := C) (β := 33 / 83) odd6 two_hues g₁ m₁ rfl
    (fun Q s hQ hs => by
      rw [look_out (.inr rfl) (leads5 ends_first) (by
        unfold offs; rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)]
        show 1 * ((5 / 2 - 33 / 100 : ℝ) - 5 / 2) < 0; norm_num) ⟨by show -s₁ ≤ 0; linarith, le_rfl⟩ hQ hs, Real.sign_of_pos (by norm_num)]
      refine Prod.ext ?_ (zero_add _)
      show (5 / 2 + 1 / 2 : ℝ) = 3; norm_num)
    (cell_r ⟨by norm_num, le_rfl⟩) (by norm_num) (by norm_num)
    (by show C = partWay C₀ (3, 0) _; unfold C C₀ partWay; refine Prod.ext ?_ ?_ <;> norm_num)
    (.inr (by show δ ^ 2 ≤ Six.Service.sqDist C₀ C; unfold Six.Service.sqDist C C₀; simp only; nlinarith))
    (upd _ 0).2.1 (cells6 (ends_out cC)) (.inl rfl) (.inl rfl)
  obtain ⟨r₃, N₃, g₃, E₃, m₃⟩ := move_ext (O := O) (i := 5) (β := 1) (x' := back) odd6 g₂ m₂ zero_le_one le_rfl (.inl rfl)
    (by show Function.update first 5 (partWay C₀ C 1) = _; rw [part_one]; exact (upd _ 0).2.1) (cells6 ends_back) (mk ends_back lA)
  -- its next *Look*: a good view
  obtain ⟨d, hd, hdc⟩ : ∃ d : ℝ × ℝ, (∀ Q s, Sight (lower (back 5).2 back) hue 5 Q → GridStep 1 6 (palette hue) Q (back 5).1 s → (s.1, s.2 + (back 5).2) = d) ∧
      FCol 6 ((5 : Fin 6) : ℕ) d.1 := by
    have hQ : Sight (lower (back 5).2 back) hue 5 ((Finset.univ.erase 5).image fun j => (lower (back 5).2 back j, hue j)) := fun q => by
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
    have hF := Settle.facts_of (x := lower (back 5).2 back) five6 (cells6 ends_back) hQ
    obtain ⟨s₀, h₀, hu⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) hF
    have hd : FCol 6 ((5 : Fin 6) : ℕ) s₀.1 := gridStep_cell (.inl rfl) hF ((cells6 ends_back : Cells back (Equiv.refl _)) 5) h₀
    refine ⟨(s₀.1, s₀.2 + (back 5).2), fun Q s hQ' hs => ?_, hd⟩
    obtain rfl : Q = _ := Finset.ext fun q => (hQ' q).trans (hQ q).symm
    rw [hu s hs]
  have hcy : Cells (st oA d 0 (-(3 / 2)) 0 0) (Equiv.refl _) := fun j => by
    by_cases hj : j = 5
    · subst hj; exact hdc
    · have h := cells6 (p := 0) (q := -(3 / 2)) (g := 0) (a := 0) (ends_out cC) j
      have e : st oA d 0 (-(3 / 2)) 0 0 j = st oA C 0 (-(3 / 2)) 0 0 j := by rw [← (upd (L := oA) (R := C) d 0).2.1]; exact Function.update_of_ne hj _ _
      rw [e]; exact h
  obtain ⟨r₄, N₄, g₄, E₄, m₄, u, u1, u2, hlu, vu, -⟩ := look_ext (O := O) (i := 5) (z := d) odd6 two_hues g₃ m₃ rfl hd hdc zero_le_one le_rfl
    (part_one _ _).symm (.inl rfl) (upd _ 0).2.1 hcy (mk ends_back lA) (mk ends_back lA)
  -- the call after it
  have hcy' : Cells (st oA d (-(3 / 2)) (-(3 / 2)) 0 0) (Equiv.refl _) := fun j => by
    have h := hcy j
    fin_cases j <;> exact h
  obtain ⟨r₅, N₅, g₅, E₅, -, t, t1, t2, hlt, vt, vt', -⟩ := look_ext (O := O) (i := 1) odd6 two_hues g₄ m₄ rfl (fun Q s => back_call)
    (by have := cell_f (j := 1) (by decide); rw [c_1] at this; exact this) zero_le_one le_rfl
    (part_one _ _).symm (.inl rfl) (upd 0 _).2.2.1 hcy' (mk ends_back lA) (mk ends_back lA)
  have F := (((E₁.trans E₂).trans E₃).trans E₄).trans E₅
  exact ⟨r₅, N₅, u, t, g₅, ⟨by omega, t2⟩, fun s hs => F.ok s (Nat.zero_le s) hs, ⟨E₅.looks u2 hlu, by rw [E₅.old u u2.le, vu]⟩, hlt, by rw [vt], by rw [vt']; rfl⟩

/-- **(1) is false: a follower gets a new target after the first good return, while the start is open.**  Six robots, two colours, every least move `δ ≤ 33/100`: an admitted run from
idle robots in a frame, both leaders inside.  At `u` the right leader looks exactly on its base column with a good view.  At the later time `t` follower `1` looks, its leader calls it, and it
gets a target `3/2` below its place.  The start is not over up to `t + 1`. -/
theorem call_after_return {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 33 / 100) : ∃ (r : SevenLooseRun.Run five6 twice δ first (cells6 ends_first)) (u t : ℕ),
    EAdmitted (axesAt δ) (team five6 hue twice first (cells6 ends_first)).1 r ∧ Even r 1 0 (Equiv.refl _) ∧ IsFrame 6 1 0 (Finset.univ.image (points first)) ∧
      (∀ β p, Leads (plc r 1 0 0) β p → offs β (plc r 1 0 0 p).1 < 0) ∧ u < t ∧ (∀ s ≤ t + 1, ¬ Over r 1 0 s) ∧
      (Leads (plc r 1 0 u) (5 / 2) 5 ∧ (plc r 1 0 u 5).1 = 5 / 2 ∧ r.Looks u 5 ∧ Snd hue (plc r 1 0 u) 5) ∧
      (Inner 6 (plc r 1 0 t 1).1 ∧ r.Looks t 1 ∧ (plc r 1 0 t 1).2 = 0 ∧ (tgt r 1 0 (t + 1) 1).2 = -(3 / 2)) := by
  obtain ⟨r₀, N, u, t, g, ⟨hut, htN⟩, hO, ⟨lu, vu⟩, lt, vt, vt'⟩ := chain hδ hδ'
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D, e0⟩ := even_run odd6 two_hues hδ hr
  obtain ⟨-, ⟨c1, -⟩, -⟩ := SevenLooseRun.nums
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : ∀ {s i}, s < N → r₀.Looks s i → r.Looks s i := fun h hl => ⟨(he _ h).trans hl.1, by rw [hs _ h.le]; exact hl.2⟩
  have xu : plc r 1 0 u = back := (congrArg Prod.fst (V u (by omega))).trans vu
  have xt : plc r 1 0 t = back := (congrArg Prod.fst (V t (by omega))).trans vt
  have yt : tgt r 1 0 (t + 1) 1 = _ := (congrArg (fun q => q.2 1) (V (t + 1) htN)).trans vt'
  have e0 : plc r 1 0 0 = first := e0
  refine ⟨r, u, t, hr, D, (framed_points five6 (cells6 ends_first)).isFrame, fun β p hp => ?_, hut, fun s h => ?_, ⟨by rw [xu]; exact leads5 ends_back, by rw [xu]; rfl, L (by omega) lu,
    by rw [xu]; exact back_snd⟩, ?_, L htN lt, by rw [xt]; rfl, by rw [yt]⟩
  · rw [e0] at hp ⊢
    rcases (base6 β).1 hp.1 with rfl | rfl
    · obtain rfl := Settle.lead_one five6 (cells6 ends_first) hp (leads5 ends_first)
      unfold offs; rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)]
      show 1 * ((5 / 2 - 33 / 100 : ℝ) - 5 / 2) < 0; norm_num
    · obtain rfl := Settle.lead_one five6 (cells6 ends_first) hp (leads0 ends_first)
      rw [SevenLooseRun.offs_l]; show -(-(5 / 2) + c₁ + 5 / 2) < 0; linarith
  · rcases hO s (by omega) with h1 | h1
    · exact first_open ((congrArg Prod.fst (V s (by omega))).trans h1)
    · exact now_open (by have := V s (by omega); exact this ▸ h1)
  · rw [xt]; exact (fol_iff five6 (cells6 ends_back)).1 (fol6.2 (by decide))

/-- The statement asked for, for teams of `n` robots: from a frame with both leaders inside, after a good return no follower gets a new target while the start is open. -/
def QuietAfterReturn (n : ℕ) : Prop := ∀ (δ : ℝ) (w : SepWorld) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n), 0 < δ → w.1.n = n →
  EAdmitted (axesAt δ) w.1 r → Even r α c e → IsFrame w.1.n α c (Finset.univ.image w.1.start) → (∀ β p, Leads (plc r α c 0) β p → offs β (plc r α c 0 p).1 < 0) →
  ∀ u t, u < t → (∀ s ≤ t + 1, ¬ Over r α c s) → GoodReturn r α c u → ∀ g, ¬ SevenLooseCut.Called r α c t g

/-- **It is false for six robots.** -/
theorem not_quiet : ¬ QuietAfterReturn 6 := fun h => by
  obtain ⟨r, u, t, hr, D, hF, hW, hut, hO, ⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := call_after_return (δ := 1 / 10) (by norm_num) (by norm_num)
  refine h _ _ r 1 0 (Equiv.refl _) (by norm_num) rfl hr D hF hW u t hut hO (.inl ⟨_, _, a1, a2, a3, a4⟩) 1 ⟨b1, b2, fun h => ?_⟩
  have h : (tgt r 1 0 (t + 1) 1).2 = (plc r 1 0 t 1).2 := congrArg Prod.snd h
  rw [b3, b4] at h; norm_num at h

end six

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g q ν : Fin w.1.n}
  {s t u T T₁ N : ℕ} {a B H : ℝ}

/-! ## 2. What a good return does not destroy -/

/-- **What is known of a leader `p` with base `b`, also after a good return.**  Inside or on the base column: if its target is outside, it `Hangs`.  Outside: it does not come back, and it `Hangs`; or
place and target are more than `2/5` outside.  (`SevenLoosePending.Exits` asks `Hangs` also of a target on the base column, and a good return ends that.) -/
def Stray (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  (offs b (plc r α c t p).1 ≤ 0 ∧ (0 < offs b (tgt r α c t p).1 → Hangs r α c p t)) ∨
    (0 < offs b (plc r α c t p).1 ∧ offs b (plc r α c t p).1 ≤ offs b (tgt r α c t p).1 ∧ Hangs r α c p t) ∨
      (2 / 5 < offs b (plc r α c t p).1 ∧ 2 / 5 < offs b (tgt r α c t p).1)

/-- The three facts together. -/
structure Loose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  sink : AllSink r α c t
  way : Stray r α c b l t
  way' : Stray r α c b' l' t

theorem Loose.symm (h : Loose r α c b b' l l' t) : Loose r α c b' b l' l t := ⟨h.sink, h.way', h.way⟩

/-- **A last signal that lifts**: at `t` a follower looks and gets a target above its place, while all leaders are exactly on their base columns. -/
def LastRise (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  ∃ g, Inner w.1.n (plc r α c t g).1 ∧ r.Looks t g ∧ (plc r α c t g).2 < (tgt r α c (t + 1) g).2 ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β

theorem stray_of_exits (J : Exits r α c b l t) : Stray r α c b l t := by
  rcases J with ⟨j1, j2⟩ | ⟨j1, j2, j3⟩ | j
  · exact .inl ⟨j1.le, fun h => j2 h.le⟩
  · rcases j1.lt_or_eq with h | h
    · exact .inr (.inl ⟨h, j2, j3⟩)
    · exact .inl ⟨h.ge, fun _ => j3⟩
  · exact .inr (.inr j)

theorem loose_of_tracked (S : Tracked r α c b b' l l' t) : Loose r α c b b' l l' t := ⟨S.sink, stray_of_exits S.way, stray_of_exits S.way'⟩

/-- A leader outside has its target outside. -/
theorem Stray.out (J : Stray r α c b l t) (h : 0 < offs b (plc r α c t l).1) : 0 < offs b (tgt r α c t l).1 := by
  rcases J with ⟨j, -⟩ | ⟨-, j, -⟩ | ⟨-, j⟩ <;> linarith

theorem Stray.low (J : Stray r α c b l t) (h : offs b (plc r α c t l).1 = 2 / 5) :
    ∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 + 3 / 4 < (plc r α c t l).2 := by
  rcases J with ⟨j, -⟩ | ⟨-, -, g, hg, j, -⟩ | ⟨j, -⟩
  · linarith
  · exact ⟨g, hg, j⟩
  · linarith

/-- **No homecoming**: a leader off its base column would be outside, at most `2/5`, and near the height of all followers. -/
theorem Loose.no_home (S : Loose r α c b b' l l' t) (D : Duo r α c e b b' l l') : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h1, h2, β, p, hp, hne⟩
  obtain ⟨⟨k1, k2⟩, k3⟩ := h2 β p hp
  have k4 : 0 < offs β (plc r α c t p).1 := lt_of_le_of_ne k1 fun h => hne (SevenOver.offs_zero h.symm)
  have J : Stray r α c β p t := by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [S.way, S.way']
  rcases J with ⟨j, -⟩ | ⟨-, -, g, hg, j, -⟩ | ⟨j, -⟩
  · linarith
  · linarith [h1 g hg]
  · linarith

/-- **Followers only go down, except by a last signal.**  This does not ask that there was no good return. -/
theorem sink_or_rise (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hB : ¬ LastRise r α c t) (F : AllSink r α c t) : AllSink r α c (t + 1) := by
  have D := O.duo
  intro g hg'
  have hg := D.inner t hg'
  rcases D.one t g with ⟨-, -, -, -, e2⟩ | ⟨hl, -, e2, hT⟩
  · rw [e2]; exact (F.fall D hg).2
  by_contra hup
  rw [e2] at hup
  have hz : tgt r α c (t + 1) g ≠ plc r α c t g := fun h => hup (by rw [h])
  have hin : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => not_lt.1 fun ho => by
    have hβ := ne_zero D.n5 D.even hp.1
    rcases rule_foll D.n5 (D.cells t) hg hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
    · exact hz h
    · exact absurd ⟨h, h'⟩ (O.no_wait ht)
    · exact hz h
    · refine absurd ?_ (h.1 β p hp).1
      unfold Outside
      rw [ite_eq_right hβ, ← offs_end hβ]; exact ho
  rcases SevenSeenService.foll_look (SevenLoosePending.team_le D hin) (O.no_wait ht) hH hg.foll hT with h | h | ⟨-, -, -, -, -, -, -, -, -, -, -, -, m3⟩
  · exact hz h
  · exact hB ⟨g, hg, hl, not_le.1 hup, h⟩
  · exact hup m3

/-- **One event for a leader, also at and after a good return**: `Stray` lasts, while `N + 3` epochs of an open run are left. -/
theorem stray_step (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) (S : Loose r α c b b' l l' t) :
    Stray r α c b' l' (t + 1) := by
  have D := O.duo
  have hT' := epochs_le hE
  have hρ := D.step_pos
  have hH := S.no_home D
  obtain ⟨F, J₀, J⟩ := S
  by_cases hl : r.Looks t l'
  · obtain ⟨e1, e2, hT⟩ := D.look hl
    have hW := O.no_wait (t := t) (by omega)
    unfold Stray Hangs
    rw [e2]
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · -- a good view: no leader is outside, and the target is not outside
      have hS' := hS
      obtain ⟨a, ha, hsd⟩ := hS'
      obtain ⟨Q, σ, β, z, z1, z2, z3, z4, z5, z6, -⟩ := hT
      rcases SevenSeen.good_look D.n5 (D.cells t) (D.lead' t) ⟨Q, σ, β, z, z1, z2, z3, z4, z5, z6⟩ (.inr (.inr ⟨a, ha, hsd⟩)) with ⟨H, h, -⟩ | ⟨h, -⟩ | ⟨h, h'⟩
      · exact absurd ⟨H, h⟩ hH
      · exact absurd h hW
      · refine .inl ⟨not_lt.1 fun h0 => out_not_snd (D.lead' t) h0 D.b0' l' hS, fun h0 => absurd ?_ h'⟩
        unfold Outside
        rw [ite_eq_right D.b0', ← offs_end D.b0']; exact h0
    · have lost : ∀ W, ((∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 = W) ∧ ∀ g, Inner w.1.n (plc r α c t g).1 → W ≤ (plc r α c t g).2) →
          (plc r α c t l').2 ≤ W - 2 * (palette w.1.col).card - 2 → False := fun W hW1 h =>
        O.finished_end hB0 hR hl hH hS (.inr ⟨W, hW1, .inl h⟩) hN hE
      have far5 : 2 / 5 < offs b' (plc r α c t l').1 → offs b' (tgt r α c (t + 1) l').1 = offs b' (plc r α c t l').1 := fun h5 => by
        obtain ⟨W, hW1, hW2, o₁, h₁, β, -, -, hA, e3, -, -⟩ := O.bad_look (by omega) hl hH hS
        rcases hA with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨-, -, k, -⟩
        · linarith
        · linarith
        · exact (lost W ⟨hW1, hW2⟩ k).elim
        · rw [e3, k]; ring
      rcases J with ⟨j1, -⟩ | ⟨j1, -, g, hg, g1, -⟩ | ⟨j1, -⟩
      · refine .inl ⟨j1, fun h0 => ?_⟩
        obtain ⟨W, ⟨⟨g, hg, hgW⟩, hW'⟩, c1 | ⟨c1, -, c3⟩ | ⟨c1, -⟩⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (by linarith) hH hW hS
        · exact (lost W ⟨⟨g, hg, hgW⟩, hW'⟩ c1).elim
        · exact ⟨g, hg, by linarith, by linarith⟩
        · rw [c1] at h0; linarith
      · rcases le_or_gt (offs b' (plc r α c t l').1) (2 / 5) with h5 | h5
        · obtain ⟨k1, k2⟩ := SevenLoosePending.out_only D.n5 (D.lead' t) D.b0' hρ hT h5 hH hW hS hg g1 fun β p hp h => by
            rcases D.third hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2] at h; rw [h2]; exact J₀.low h
            · rw [h1, h2] at h; exact ⟨g, hg, by rw [h2]; exact g1⟩
          exact .inr (.inl ⟨j1, by rcases k2 with k2 | k2 <;> linarith, g, hg, g1, by rw [k1]; exact g1⟩)
        · have := far5 h5
          exact .inr (.inr ⟨h5, by rw [this]; exact h5⟩)
      · have := far5 j1
        exact .inr (.inr ⟨j1, by rw [this]; exact j1⟩)
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨h, -⟩
    swap
    · exact absurd h hl
    have o1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    have v1 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    have hang : Hangs r α c l' t → Hangs r α c l' (t + 1) := fun ⟨g, hg, g1, g2⟩ => by
      have h := (F.fall D hg).1
      have := SevenLooseHalves.lt_mix b0 b1 g1 g2
      exact ⟨g, D.inner (t + 1) hg, by rw [v1]; linarith, by rw [e2]; linarith⟩
    unfold Stray
    rw [o1, e2]
    rcases J with ⟨j1, j2⟩ | ⟨j1, j2, j3⟩ | ⟨j1, j2⟩
    · by_cases h : offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) ≤ 0
      · exact .inl ⟨h, fun h' => hang (j2 h')⟩
      · have h0 : 0 < offs b' (tgt r α c t l').1 := not_le.1 fun h' => h (mix_le b0 b1 j1 h')
        exact .inr (.inl ⟨not_le.1 h, mix_le b0 b1 (by linarith) le_rfl, hang (j2 h0)⟩)
    · exact .inr (.inl ⟨SevenLooseHalves.lt_mix b0 b1 j1 (j1.trans_le j2), mix_le b0 b1 j2 le_rfl, hang j3⟩)
    · exact .inr (.inr ⟨SevenLooseHalves.lt_mix b0 b1 j1 j2, j2⟩)

theorem loose_step (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) (S : Loose r α c b b' l l' t)
    (hB : ¬ LastRise r α c t) : Loose r α c b b' l l' (t + 1) :=
  ⟨sink_or_rise O (by have := epochs_le hE; omega) (S.no_home O.duo) hB S.sink, stray_step O.symm hB0 (fun t ht => (hR t ht).symm) hN hE S.symm, stray_step O hB0 hR hN hE S⟩

/-- **`Loose` lasts, through all good returns, as long as no last signal lifts a follower**, while `N + 3` epochs of an open run are left. -/
theorem loose_on (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (S : Loose r α c b b' l l' s)
    (hB : ∀ t, s ≤ t → t < T₁ → ¬ LastRise r α c t) : ∀ t, s ≤ t → t ≤ T₁ → Loose r α c b b' l l' t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => S
  | succ t ht ih => exact fun h => loose_step O hB0 hR hN (epochs_earlier h hE) (ih (by omega)) (hB t ht (by omega))

/-- **A leader with a target outside ends the start, also after a good return**: no open run in which no last signal lifts a follower has `N + 3` more epochs before its last `N + 3`. -/
theorem target_out_end (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (S : Loose r α c b b' l l' s)
    (hB : ∀ t, s ≤ t → t < T₁ → ¬ LastRise r α c t) (h0 : 0 < offs b' (tgt r α c s l').1) (E : r.EpochsBetween (N + 2 + 1) s T₁) : False := by
  have D := O.duo
  have hT := epochs_le hE
  obtain ⟨u, E₁, E₂⟩ := E
  have g2 := epochs_le E₂
  have g1 : s ≤ u := epochs_le (a := 1) ⟨u, E₁, le_rfl⟩
  have K := loose_on O hB0 hR hN hE S hB
  have pos : ∀ t, s ≤ t → t ≤ T₁ → 0 < offs b' (tgt r α c t l').1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h0
    | succ t ht ih =>
      intro h
      rcases D.one t l' with ⟨-, -, -, -, e2⟩ | ⟨-, e1, e2, -⟩
      · rw [e2]; exact ih (by omega)
      · refine (K (t + 1) (by omega) h).way'.out ?_
        rw [e2, ← e1]; exact ih (by omega)
  have a3 : 0 < offs b' (plc r α c u l').1 := SevenCalledBack.after (P := fun t => 0 < offs b' (plc r α c t l').1) E₁ l' fun t h1 h2 h => by
    have h3 := pos t h1 (by omega)
    rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, e2, -⟩
    · rcases h with h | h
      · have o1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
          rw [e1]; exact offs_mix D.b0' _ _ _
        show 0 < _
        rw [o1]; exact SevenLooseHalves.lt_mix b0 b1 h h3
      · obtain ⟨e1, e2, -⟩ := D.look h
        show 0 < _
        rw [e2, ← e1]; exact h3
    · show 0 < _
      rw [e2, ← e1]; exact h3
  exact (O.mono hT).outside_end hB0 (fun t ht => hR t (ht.trans hT)) ⟨a3, pos u g1 g2⟩ (fun t h1 h2 => (K t (by omega) h2).no_home D) hN E₂

/-- **A leader strictly outside ends the start, whatever follows**: then no last signal is possible any more. -/
theorem place_out_end (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (S : Loose r α c b b' l l' s)
    (h0 : 0 < offs b' (plc r α c s l').1) (E : r.EpochsBetween (N + 2 + 1) s T₁) : False := by
  have D := O.duo
  have no : ∀ {t}, 0 < offs b' (plc r α c t l').1 → ¬ LastRise r α c t := fun {t} h ⟨_, _, _, _, h'⟩ => by
    rw [h' b' l' (D.lead' t), SevenOver.offs_self] at h; exact h.false
  have key : ∀ t, s ≤ t → t ≤ T₁ → Loose r α c b b' l l' t ∧ 0 < offs b' (plc r α c t l').1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨S, h0⟩
    | succ t ht ih =>
      intro h
      obtain ⟨K, k⟩ := ih (by omega)
      refine ⟨loose_step O hB0 hR hN (epochs_earlier h hE) K (no k), ?_⟩
      rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
      · have o1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
          rw [e1]; exact offs_mix D.b0' _ _ _
        rw [o1]; exact SevenLooseHalves.lt_mix b0 b1 k (K.way'.out k)
      · rw [e2]; exact k
  exact target_out_end O hB0 hR hN hE S (fun t h1 h2 => no (key t h1 h2.le).2) (S.way'.out h0) E

/-- The number of epochs after which a start with a leader outside is over. -/
def outEpochs (N : ℕ) : ℕ := (N + 2 + 1) + (N + 2 + 1)

/-- **After a good return too, a leader with its target outside ends the start** within `outEpochs N` epochs, or a last signal lifts a follower.  `s` is a time at which places and targets
are `Loose`, for example `PendingOrder`; `t` is any later time, and there may be good returns before and after it. -/
theorem over_of_target_out (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (S : Loose r α c b b' l l' s) (ht : s ≤ t)
    (h0 : 0 < offs b (tgt r α c t l).1 ∨ 0 < offs b' (tgt r α c t l').1) (hE : r.EpochsBetween (outEpochs N) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ u, s ≤ u ∧ u < T ∧ LastRise r α c u := by
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun t ht h => hO ⟨t, ht, h⟩⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hN' : H + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have g1 := epochs_le E₁
  have g2 := epochs_le E₂
  have hB : ∀ v, s ≤ v → v < T₁ → ¬ LastRise r α c v := fun v h1 h2 h => hx ⟨v, h1, by omega, h⟩
  have K := loose_on O hB0 hR hN' E₂ S hB t ht g1
  rcases h0 with h0 | h0
  · exact target_out_end O.symm hB0 (fun t ht => (hR t ht).symm) hN' E₂ K.symm (fun v h1 h2 => hB v (by omega) h2) h0 E₁
  · exact target_out_end O hB0 hR hN' E₂ K (fun v h1 h2 => hB v (by omega) h2) h0 E₁

/-- **A leader strictly outside ends the start** within `outEpochs N` epochs, from every time at which places and targets are `Loose`. -/
theorem over_of_place_out (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (S : Loose r α c b b' l l' s)
    (h0 : 0 < offs b (plc r α c s l).1 ∨ 0 < offs b' (plc r α c s l').1) (hE : r.EpochsBetween (outEpochs N) s T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun t ht h => hO ⟨t, ht, h⟩⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hN' : H + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  rcases h0 with h0 | h0
  · exact place_out_end O.symm hB0 (fun t ht => (hR t ht).symm) hN' E₂ S.symm h0 E₁
  · exact place_out_end O hB0 hR hN' E₂ S h0 E₁

/-! ## 3. Up to a good return with nothing outside -/

/-- **An inner return at `t`**: a leader exactly on its base column looks and has a good view, and no leader has its place or its target outside, before and after this *Look*. -/
def InnerReturn (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 = β ∧ r.Looks t p ∧ Snd w.1.col (plc r α c t) p) ∧
    ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 ∧ offs β (tgt r α c t p).1 ≤ 0 ∧ offs β (tgt r α c (t + 1) p).1 ≤ 0

theorem InnerReturn.good (h : InnerReturn r α c t) : GoodReturn r α c t := .inl h.1

/-- A leader that arrives on its base column without a good return before looks there within an epoch, and has a good view, or it breaks out and the start ends. -/
theorem arrive_end (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (S : Tracked r α c b b' l l' s)
    (h0 : 0 ≤ offs b' (plc r α c s l').1) (hB : ∀ t, s ≤ t → t < T₁ → ¬ LastRise r α c t) (hI : ∀ t, s ≤ t → t < T₁ → ¬ InnerReturn r α c t)
    (E : r.EpochsBetween (N + 2 + 1 + 1) s T₁) : False := by
  have D := O.duo
  have hT := epochs_le hE
  obtain ⟨u, E₁, E₂⟩ := E
  have g2 := epochs_le E₂
  have K := loose_on O hB0 hR hN hE (loose_of_tracked S) hB
  have no : ∀ t, s ≤ t → t ≤ u → ∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0 := fun t h1 h2 β p hp => not_lt.1 fun h => by
    have E₃ := epochs_earlier h2 E₂
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact target_out_end O.symm hB0 (fun t ht => (hR t ht).symm) hN hE (K t h1 (h2.trans g2)).symm (fun v h3 h4 => hB v (by omega) h4) h E₃
    · exact target_out_end O hB0 hR hN hE (K t h1 (h2.trans g2)) (fun v h3 h4 => hB v (by omega) h4) h E₃
  have no' : ∀ t, s ≤ t → t ≤ u → ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun t h1 h2 β p hp => not_lt.1 fun h => by
    have h3 := no t h1 h2 β p hp
    have J : Stray r α c β p t := by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(K t h1 (h2.trans g2)).way, (K t h1 (h2.trans g2)).way']
    linarith [J.out h]
  have g1 : s ≤ u := epochs_le (a := 1) ⟨u, E₁, le_rfl⟩
  have k0 := no s le_rfl g1 b' l' (D.lead' s)
  rcases S.way' with ⟨j, -⟩ | ⟨-, j, g, hg, -, j2⟩ | ⟨-, j⟩
  · linarith
  swap
  · linarith
  obtain ⟨v, v1, v2, hl, v3, v4⟩ := next_look D E₁ l'
  have sinks : ∀ t, s ≤ t → t ≤ u → (plc r α c t g).2 ≤ (plc r α c s g).2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t ht ih => exact fun h => ((K t ht (by omega)).sink.fall D (D.inner t hg)).1.trans (ih (by omega))
  have hz : offs b' (plc r α c v l').1 = 0 := by rw [v3]; linarith
  have hlow : (plc r α c v g).2 + 3 / 4 < (plc r α c v l').2 := by rw [v3]; linarith [sinks v v1 v2.le]
  by_cases hS : Snd w.1.col (plc r α c v) l'
  · refine hI v v1 (by omega) ⟨⟨b', l', D.lead' v, SevenOver.offs_zero hz, hl, hS⟩, fun β p hp => ⟨no' v v1 v2.le β p hp, no v v1 v2.le β p hp, no (v + 1) (by omega) v2 β p ?_⟩⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [D.symm.lead' _, D.lead' _]
  · have hO : v ≤ T := by omega
    obtain ⟨-, k2⟩ := SevenLoosePending.out_only D.n5 (D.lead' v) D.b0' D.step_pos (D.look hl).2.2 (by linarith) ((K v v1 (by omega)).no_home D) (O.no_wait hO) hS (D.inner v hg) hlow
      fun β p hp h => by linarith [no' v v1 v2.le β p hp]
    have k3 := no (v + 1) (by omega) v2 b' l' (D.lead' _)
    have k4 := D.step_pos
    rcases k2 with k2 | k2 <;> linarith

/-- **The bound up to an inner return**, in place of any good return in `SevenLoosePending.over_or_return`, with the same number of epochs: the start is over, or a last signal lifts a
follower, or there is an inner return.  So a good return of the other kinds (both leaders on their base columns at once; a target of a leader outside) does not stop the bound. -/
theorem over_or_inner_return (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : PendingOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (boundReturn w.1.n (palette w.1.col).card (δ / α) H N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t < T ∧ (LastRise r α c t ∨ InnerReturn r α c t) := by
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun t ht h => hO ⟨t, ht, h⟩⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hN' : H + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  unfold boundReturn at hE
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  obtain ⟨T₀, E₀, E₁⟩ := epochs_add _ E₁
  have g1 := epochs_le E₀
  have g2 := epochs_le E₁
  have g3 := epochs_le E₂
  have hex : ∃ t, s ≤ t ∧ t ≤ T₀ ∧ (0 ≤ offs b (plc r α c t l).1 ∨ 0 ≤ offs b' (plc r α c t l').1) := by
    rcases SevenLoosePending.over_or_out_pending D hn hF hH hN K E₀ with ⟨u, h1, h2⟩ | h
    · exact absurd ⟨u, by omega, h2⟩ hO
    · exact h
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  have S := SevenLoosePending.tracked_on O hn hB0 hR hN' (epochs_earlier (show Nat.find hex ≤ T₁ by omega) E₂) K.track fun t h4 h5 => by
    refine SevenLoosePending.Within.no_return D (s := t) (T := t) (fun t' h6 h7 => ?_) le_rfl le_rfl
    obtain rfl : t' = t := by omega
    have := Nat.find_min hex h5
    exact ⟨not_le.1 fun h => this ⟨h4, by omega, .inl h⟩, not_le.1 fun h => this ⟨h4, by omega, .inr h⟩⟩
  have S := S _ h1 le_rfl
  have hB : ∀ v, Nat.find hex ≤ v → v < T₁ → ¬ LastRise r α c v := fun v h4 h5 h => hx ⟨v, by omega, by omega, .inl h⟩
  have hI : ∀ v, Nat.find hex ≤ v → v < T₁ → ¬ InnerReturn r α c v := fun v h4 h5 h => hx ⟨v, by omega, by omega, .inr h⟩
  rcases h3 with h3 | h3
  · exact arrive_end O.symm hB0 (fun t ht => (hR t ht).symm) hN' E₂ S.symm h3 hB hI (epochs_earlier h2 E₁)
  · exact arrive_end O hB0 hR hN' E₂ S h3 hB hI (epochs_earlier h2 E₁)

/-- **From the start of a run with both leaders inside.** -/
theorem start_over_or_inner_return (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (W : Within r α c b b' l l' 0 0)
    (hE : r.EpochsBetween (boundReturn w.1.n (palette w.1.col).card (δ / α) H N) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t < T, LastRise r α c t ∨ InnerReturn r α c t :=
  (over_or_inner_return D hn hF hH hN (SevenLoosePending.start_pendingOrder D hn hF W) hE).imp_right fun ⟨t, _, h1, h2⟩ => ⟨t, h1, h2⟩

/-! ## Starts with a leader outside -/

/-- **Every frame in which each leader is inside, on its base column, or more than `2/5` outside is `Loose` at the start.** -/
theorem loose_start (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (h : offs b (plc r α c 0 l).1 ≤ 0 ∨ 2 / 5 < offs b (plc r α c 0 l).1) (h' : offs b' (plc r α c 0 l').1 ≤ 0 ∨ 2 / 5 < offs b' (plc r α c 0 l').1) :
    Loose r α c b b' l l' 0 := by
  have h0 : tgt r α c 0 = plc r α c 0 := by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]
  exact ⟨fun g _ => by rw [h0], h.imp (fun h => ⟨h, fun h1 => by rw [h0] at h1; linarith⟩) fun h => .inr ⟨h, by rw [h0]; exact h⟩,
    h'.imp (fun h => ⟨h, fun h1 => by rw [h0] at h1; linarith⟩) fun h => .inr ⟨h, by rw [h0]; exact h⟩⟩

/-- **A start with a leader more than `2/5` outside is over within `outEpochs N` epochs**, if the other leader is inside, on its base column, or more than `2/5` outside too. -/
theorem start_outside_over (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (h : offs b (plc r α c 0 l).1 ≤ 0 ∨ 2 / 5 < offs b (plc r α c 0 l).1)
    (h' : 2 / 5 < offs b' (plc r α c 0 l').1) (hE : r.EpochsBetween (outEpochs N) 0 T) : ∃ u ≤ T, Over r α c u :=
  over_of_place_out D hF hH hN (loose_start D hF h (.inr h')) (.inr (by linarith)) hE

/-! ## 4. The order of the calls up to the first good return -/

/-- **`HalfKept` lasts while its leader is inside and the other one inside or on its base column.** -/
theorem half_on (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (W : Beside r α c b b' l l' s T₁)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (F : ∀ t, s ≤ t → t ≤ T₁ → AllSink r α c t)
    (K : HalfKept r α c b' l' s) : ∀ t, s ≤ t → t ≤ T₁ → HalfKept r α c b' l' t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => K
  | succ t ht ih => exact fun h => SevenLoosePending.halfKept_step O hn hB0 hR (W.mono ht le_rfl) hN hE (by omega) (F t ht (by omega)) (ih (by omega))

/-- **A call from a half shows where the leaders have been**: without a good return, its leader has been inside, and the other one inside or on its base column, all the time. -/
theorem beside_of_call (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (S : ∀ t, s ≤ t → t ≤ T₁ → Tracked r α c b b' l l' t)
    (hB : ∀ t, s ≤ t → t < T₁ → ¬ GoodReturn r α c t) (h1 : s ≤ t) (h2 : t < T₁) (ho : Own b' (plc r α c t g).1) (hC : SevenLooseCut.Called r α c t g) :
    Beside r α c b b' l l' s t := by
  have D := O.duo
  have hT := epochs_le hE
  obtain ⟨hg, hl, hz⟩ := hC
  have hTn := (D.look hl).2.2
  have hin : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => not_lt.1 fun ho => by
    have hβ := ne_zero D.n5 D.even hp.1
    rcases rule_foll D.n5 (D.cells t) hg hTn with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
    · exact hz h
    · exact absurd ⟨h, h'⟩ (O.no_wait (t := t) (by omega))
    · exact hz h
    · refine absurd ?_ (h.1 β p hp).1
      unfold Outside
      rw [ite_eq_right hβ, ← offs_end hβ]; exact ho
  have hneg : offs b' (plc r α c t l').1 < 0 := by
    rcases SevenSeenService.foll_look (SevenLoosePending.team_le D hin) (O.no_wait (by omega)) ((S t h1 h2.le).way'.no_home D) hg.foll hTn with
      h | h | ⟨β, p, hp, hown, X, k, k1, k2, hs, -⟩
    · exact absurd h hz
    · exact absurd (.inr h) (hB t h1 h2)
    · obtain rfl : β = b' := own_unique hp.1 (D.lead' t).1 ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells t) hg⟩ hown ho
      obtain rfl := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
      have hf := (fol_iff D.n5 (D.cells t)).2 hg
      rw [hs, at_col D.n5 (D.cells t) hf]
      exact (SevenRowGroups.sig_point D.n5 D.even hp.1 (SevenRowGroups.on_col g) (by rw [← at_col D.n5 (D.cells t) hf]; exact hown) (SevenRowGroups.foll_far hf hp.1) k1 k2).1
  -- a leader outside stays outside, and one on its base column or outside does not come inside
  have stay' : ∀ v, s ≤ v → 0 ≤ offs b' (plc r α c v l').1 → ∀ u, v ≤ u → u ≤ t → 0 ≤ offs b' (plc r α c u l').1 := by
    intro v hv h u hu
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => h
    | succ u hu ih =>
      exact fun hut => ((SevenLoosePending.exits_step O hn hB0 hR hN (epochs_earlier (show u + 1 ≤ T₁ by omega) hE) (S u (by omega) (by omega)) (hB u (by omega) (by omega))).2
        (ih (by omega))).1
  have stay : ∀ v, s ≤ v → 0 < offs b (plc r α c v l).1 → ∀ u, v ≤ u → u ≤ t → 0 < offs b (plc r α c u l).1 := by
    intro v hv h u hu
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => h
    | succ u hu ih =>
      intro hut
      have k := ih (by omega)
      rcases D.one u l with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
      · have o1 : offs b (plc r α c (u + 1) l).1 = offs b (plc r α c u l).1 + β * (offs b (tgt r α c u l).1 - offs b (plc r α c u l).1) := by
          rw [e1]; exact offs_mix (ne_zero D.n5 D.even (D.lead u).1) _ _ _
        rw [o1]; exact SevenLooseHalves.lt_mix b0 b1 k ((stray_of_exits (S u (by omega) (by omega)).way).out k)
      · rw [e2]; exact k
  exact fun v hv hvt => ⟨not_lt.1 fun h => absurd (hin b l (D.lead t)) (not_le.2 (stay v hv h t hvt le_rfl)),
    not_le.1 fun h => absurd hneg (not_lt.2 (stay' v hv h t hvt le_rfl))⟩

/-- **The order of the calls, up to the first good return.**  From a time `s` at which places and targets are `PendingOrder`, up to a time `T₁` before which there is no good return and
after which the run stays open for `N + 3` epochs: the nearest follower `ν` of a half is not called after another one.  Nothing is asked of the places of the leaders:
`SevenLoosePending.near_not_after` asks that both are inside up to `T₁`. -/
theorem order_before_return (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (K : PendingOrder r α c b b' l l' s)
    (hB : ∀ t, s ≤ t → t < T₁ → ¬ GoodReturn r α c t) :
    ∃ ν ∈ halfOf (plc r α c s) b', (∀ g ∈ halfOf (plc r α c s) b', g ≠ ν → far (plc r α c s) b' ν < far (plc r α c s) b' g) ∧
      ∀ u g t, s ≤ u → g ∈ halfOf (plc r α c s) b' → g ≠ ν → SevenLooseCut.Called r α c u g → u ≤ t → t < T₁ → ¬ SevenLooseCut.Called r α c t ν := by
  have D := O.duo
  have hT := epochs_le hE
  have S := SevenLoosePending.tracked_on O hn hB0 hR hN hE K.track hB
  obtain ⟨ν, a, V, -⟩ := K.half'
  refine ⟨ν, V.mem, V.min, fun u g t h1 hg hne hC h2 h3 hν => ?_⟩
  have hT₁ := epochs_earlier h3.le hE
  obtain ⟨hf, ho⟩ := SevenSeenService.mem_half.1 V.mem
  have W := beside_of_call O hn hB0 hR hN hE S hB (h1.trans h2) h3 (by rw [← D.column t (D.inner s hν.1)] at ho; exact ho) hν
  have Ku := half_on O hn hB0 hR W hN hT₁ (fun v h4 h5 => (S v h4 (by omega)).sink) K.half' u h1 h2
  obtain ⟨ν', a', V', K'⟩ := Ku
  have hh := SevenLoosePending.halfOf_eq D W h1 h2
  have V₂ := SevenLoosePending.nearest_eq D W h1 h2 V
  obtain rfl : ν' = ν := by
    by_contra h
    exact lt_asymm (V'.min ν V₂.mem (Ne.symm h)) (V₂.min ν' V'.mem h)
  have W' := W.mono h1 le_rfl
  have C := SevenLoosePending.kept_of_call D hn W' h2 V' (by rw [hh]; exact hg) hne hC (K'.imp_left And.left)
  have key : ∀ v, u ≤ v → v ≤ t → SevenLooseHalves.KeptAt r α c b' l' ν' a' v := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => C
    | succ v hv ih =>
      exact fun h => SevenLooseHalves.kept_step O hn hB0 hR W' hN hT₁ V' hv (by omega) ((S v (by omega) (by omega)).sink ν' (half_at D W' hv (by omega) V'.mem).1) (ih (by omega))
  exact kept_no_call D W' V' h2 le_rfl (key t h2 le_rfl) hν

/-- **In every run from a frame with both leaders inside**: the order of the calls in the half of `l'` up to the first good return.  (`D.symm` gives the other half.) -/
theorem start_order_before_return (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (W : Within r α c b b' l l' 0 0) (hO : ∀ u ≤ T, ¬ Over r α c u)
    (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (hB : ∀ t < T₁, ¬ GoodReturn r α c t) :
    ∃ ν ∈ halfOf (plc r α c 0) b', (∀ g ∈ halfOf (plc r α c 0) b', g ≠ ν → far (plc r α c 0) b' ν < far (plc r α c 0) b' g) ∧
      ∀ u g t, g ∈ halfOf (plc r α c 0) b' → g ≠ ν → SevenLooseCut.Called r α c u g → u ≤ t → t < T₁ → ¬ SevenLooseCut.Called r α c t ν := by
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  obtain ⟨ν, h1, h2, h3⟩ := order_before_return O hn hB0 hR (by linarith) hE (SevenLoosePending.start_pendingOrder D hn hF W) fun t _ h => hB t h
  exact ⟨ν, h1, h2, fun u g t => h3 u g t (Nat.zero_le u)⟩

end runs

end SevenLooseReturn

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
