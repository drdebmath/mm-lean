module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyRoot
public import MobilityMatters.Survey.Separation.Async.SevenLastAloneAfter

/-!
# Even teams, case C1: what follows the first last step of the run of task 7752

Hub task 7763, after 7752 (`SevenLastManyRoot.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: from the state that `root_reached` gives at its first
last step `t`, the start is over in time, whatever the scheduler does after `t`.  C1 for every even `n >= 8` is OPEN.**

## Results

1. **From the state `late` with the targets `late'` the start is over in time** (`over_of_late`): eight robots, the colours `hue`, any least move `δ > 0`, every admitted run that has this state at some time `t` in the fixed reading `plc r 1 0` with `IsFrame` as a hypothesis, with nothing assumed on the run after `t`.  For the start `first` of task 7752 all other hypotheses are proved (`over_after_root`, `over_some_time`).
2. **The run of task 7752 is no counterexample** (`root_ends`): its start is open up to the first last step, where C1 holds, and it is over later.  So C1 occurs, and this state of it does not refute the revision.
3. **After `t` no follower obeys a leader away from home** (`Inv.goes_home`), as long as the invariant holds.  So here a version of `keel_later` without `home` is not needed after `t`; for other states, and before the
   first last step, it is still missing.

## Why

At `t` the leaders `0` and `7` rest at home at height `0`, `1`, `2`, `5`, `6` (rank `1`) are at `-3/2` with the target `-5/2`, and `3`, `4` (rank `2`, the colour of the leaders) rest at `-5/2`.

* **What a follower reads** (`foll_home`).  The colour of the four pending followers is not the colour of a leader.  So a follower that moves sees them, but itself, on exactly one height `Y`; `3`, `4` and itself are between
  `Y - 5/4` and `Y - 1`; and it goes to `Y - 1` if its leader is there, and else to `Y - 5/4`.
* **The invariant** (`Inv`).  The four go to `-5/2`.  At most one of them, `j`, goes on from there; this happens only while the three others are still on `-3/2`, and then `3` and `4` are not under `-11/4`.  The leaders go
  down or outwards.  A follower that goes on from `-5/2` has a leader that is not on a home line to `-5/2` and does not get there (`Far`).  All this lasts (`Inv.next`) while there is no home line and no service with all
  robots on `-5/2` (`Calm`).
* **If the calm ends** (`Inv.stops`), then by `Far` all followers rest on `-5/2`.  Then the start is over at once, or some leader has a target strictly below the home line.  This leader leaves (`Gone`), the followers of its
  half stay, and it never has a good view again.  The other leader may begin a service with its half; this does not matter.
* **If it lasts** (`Inv.ends`), then after two epochs the four rest and `3`, `4` rest or are both on `-7/2` or lower.  If one of the four has gone on, or `3` or `4` is above `-7/2`, no view is good any more, and
  `SevenLastAloneAfter.dark_over` ends the start.  Else the places are those of a final phase under `-1`: with the leaders at home `SevenHaltSix.over_of_fit` ends it, and with a leader outside
  `SevenLooseBreak.over_or_home`.

## Status

`D : Duo` is an admitted run of an even team with the leaders `7` and `0`, on the bases `7/2` and `-7/2`; here the team is always the one of eight robots with the colours `hue`, from a start `x₀` with `h₀ : Cells`.
*Frame* is `hF : IsFrame`, *Low* is `hH : Low` (in the frame each leader is at most `H` above each robot).  *Sizes* are `hN : H + 21 + 2δ ≤ Nδ` and `hJ : H + 26 ≤ Jδ`.  *Epochs* is `hE`: that many epochs follow, up to `T`.
`O : Op` is `D`, Frame, and that the start is not over up to `T`; so what has it among its hypotheses is a step of a proof by contradiction, and `False` as a conclusion says that the start is over up to `T`.
*Late* is `ex`, `ey`: at `t` the places are `late` and the targets `late'`.  *One view* is `hc : Cells`, `tm : Team` (for `leads_iff`, `fo_inner`, `fo_col`, `across`, `own_iff`, `near_own`, `near_lt`, `final_gap`, `half_final` only
`hc`).  *Home* is `home`: both leaders are exactly on their base columns.  *Level half* is `hp` (`p` is a leader) and `hh` (the followers of its half are on `-5/2`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_late`** | `D`, Frame, Low, Sizes, Late, Epochs (`afterEpochs`) | PROVED here, over time |
| **`over_after_root`** | `0 < δ`, `hr` (an admitted run from `first`), `22 + 2δ ≤ Nδ`, `27 ≤ Jδ`, Late, Epochs (`afterEpochs`) | PROVED here, over time |
| `over_some_time` | `0 < δ`, `hr`, Late; no number of epochs in the conclusion | PROVED here, over time |
| **`root_ends`** | `0 < δ ≤ 1/50` | PROVED here, with `root_reached`: a run is given |
| `first_duo` | `0 < δ`, `hr`: the leaders, the frame, and Low with `H = 1` | PROVED here |
| `late_inv` | Late | PROVED here, one state |
| `Inv.ends` | `I : Inv` at `s`, `O`, Low, Sizes, Epochs (`afterEpochs`) | PROVED here, over time |
| `Inv.stops` | `I : Inv` at `s`, `O`, Low, Sizes, `h` (no `Calm` at `s`), Epochs (`goneEpochs`) | PROVED here, over time |
| `Inv.next`, `Inv.lead_next` | `I : Inv` at `t`, `O`, `t ≤ T`, `C : Calm` at `t`; `lead_next` also `hp` (a leader) | PROVED here, one event |
| `Inv.quiet` | `I : Inv`, `O`, `t ≤ T`, `dn` (all followers at `-5/2` or lower), `hi` (a follower) | PROVED here, one event |
| `Inv.goes_home` | `I : Inv`, `O`, `t ≤ T`, `hi` (a follower), `hl` (it looks), `hne` (its height changes) | PROVED here, one look |
| `Inv.kd`, `Inv.aims`, `Inv.low` | `I : Inv`, a follower (`kd`: `3` or `4`) | PROVED here, one state |
| `flat_ends` | `O`, Low, Sizes, `hf` (all followers rest on `-5/2`), `L : Lead` for both leaders, `h` (a home line, or `Level` and a good view of a leader), Epochs (`goneEpochs`) | PROVED here, over time |
| `Gone.ends` | `G : Gone`, `O`, Low, Sizes, `hp` (a leader), Epochs (`goneEpochs`) | PROVED here, over time |
| `Gone.next`, `Gone.dark` | `G : Gone`, `O`, `hp`; `next`: `t ≤ T`; `dark`: `h` (the place is strictly below the line) | PROVED here, one event; one state |
| `dark_ends` | `D`, Frame, Low, Sizes, `hp` (a leader), `hk` (a follower), `S : Dark`, `top`, Epochs (`darkEpochs`) | PROVED here, from `SevenLastAloneAfter.dark_over` |
| `lead_ev`, `foll_ev` | `O`, and a leader `hp`; or `t ≤ T`, a follower `hi` and `h0` (no leader inside) | PROVED here, one event |
| `cel`, `lds`, `inn`, `team_of`, `out_blind`, `at_base`, `snd_team`, `home_of` | `O` (not for `at_base`) and the leader, follower, place or good view that the statement names | PROVED here, one state |
| `foll_home` | One view, `hi` (a follower), `hT` (its look), Home | PROVED here, one look |
| `good_band` | One view, `hp` (a leader), `hT` (its look), Home, `hW` (no wait), `hB : Band`, `hS` (a good view) | PROVED here, one look |
| `good_bent`, `good_apart` | One view, `hp`, Home, `hS`; `good_bent`: `h0 : Pd j`, `hB : Bent`; `good_apart`: `h0` (the four on `-5/2`), `hk`, `hB` (the band of `3`, `4`), `out` (one of them above `-7/2`) | PROVED here, one view |
| `final_gap`, `final_step`, `svc_all` | One view, `hp`, `hI` (a final phase; for `svc_all` a service); `final_step` also `hT`, Home, `hW`; `svc_all` also Home | PROVED here, one view |
| `half_final`, `half_service` | One view, Level half, `hq` (a leader), `hI`; for `half_service` also `h0` (`p` on its base column) and `low` (`p` not above `-5/2`); `half_final` says that there is no final phase | PROVED here, one view |
| `half_foll` | One view, `hW` (no wait), `hH` (no home line), Level half, `h0`, `low`, `hi`, `hT` | PROVED here, one look |
| `leads_iff`, `fo_inner`, `fo_col`, `across`, `own_iff`, `near_own`, `near_lt` | `hc` and the robots that the statement names | PROVED here, geometry |
| the other lemmas (`fo_or`, `pd_fo`, `kd_fo`, `ld_hue`, `chief_*`, `third_*`, `three_*`, `not_*`, `pd_other`, `half_other`, `half_two`, `bs*`, `gap0`, `gap1`, `row0`, `row1`, `mix_*`, `Lead.out'`) | as stated | PROVED here: eight robots, numbers |
| `Fo`, `Pd`, `Kd`, `Ld`, `chief`, `third`, `bs`, `Reads`, `Level`, `Band`, `Bent`, `ox`, `oy`, `Op`, `Gone`, `Lead`, `Far`, `Inv`, `Calm`, `goneEpochs`, `afterEpochs` | | DEFINED |
| C1 for every even `n ≥ 8`; C2 with the true colour | | OPEN |

**Not covered here.**

* **C1 in full.**  Only the one state of `root_reached` is treated: `n = 8`, two colours, these colours of the robots, both leaders with the colour of the called followers, and exactly these places and targets.  Open are
  other even `n`, more colours, other orders of the colours and ranks, pending followers with the colour of a leader (then they need not be on one height in a reading, and `foll_home` fails), pending followers that are not
  all on their rows or have other targets, and leaders with old targets.
* **Calls from a leader away from home before the first last step** (item 2 of the task): there is no version of `keel_later` without `home` here.  `Inv.goes_home` is only about the time after `t`, from this state.
* **C2** with the true colour, and the cases A1, B and D of `SevenLastManyTrue.RootLeft`: not touched.
* That a run comes from every entry of the start to such a last step, so a bound for the whole start; `n = 4` and `n = 6`; odd teams; the correctness of the whole program and the headline row for Theorem 2.
* The bound `afterEpochs` is not claimed to be sharp.

All statements marked PROVED are proofs; no simulation and no search was run for this file.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastManyAfter

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo Turn Snd out_not_snd)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_near final_off)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of ne_of inside_of)
open SevenLastFalls (gap_eq Views)
open SevenLooseRun (Run)
open SevenLastManyRoot (hue two_hues twice card8 mem8 lead_or first first_cells late late' sideL sideR)
open SevenLastHomeOld (five8 odd8 base8 baseL baseR col8 fol8)

/-! ## The robots -/

section static

variable {x : Fin 8 → ℝ × ℝ} {β b X ρ : ℝ} {i j k f p q : Fin 8} {a : Fin 2} {z : ℝ × ℝ}

/-- A follower. -/
def Fo (j : Fin 8) : Prop := j ≠ 0 ∧ j ≠ 7
/-- One of the four followers that had old targets. -/
def Pd (j : Fin 8) : Prop := j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6
/-- One of the two followers with the colour of the leaders. -/
def Kd (j : Fin 8) : Prop := j = 3 ∨ j = 4
/-- A leader. -/
def Ld (j : Fin 8) : Prop := j = 0 ∨ j = 7
/-- The leader of the half of `j`. -/
def chief : Fin 8 → Fin 8 := ![0, 0, 0, 0, 7, 7, 7, 7]
/-- The follower of the half of `j` with the colour of the leaders. -/
def third : Fin 8 → Fin 8 := ![3, 3, 3, 3, 4, 4, 4, 4]
/-- The base of the half of `j`. -/
def bs (j : Fin 8) : ℝ := if chief j = 0 then -(7 / 2) else 7 / 2

instance : DecidablePred Fo := fun _ => by unfold Fo; infer_instance
instance : DecidablePred Pd := fun _ => by unfold Pd; infer_instance
instance : DecidablePred Kd := fun _ => by unfold Kd; infer_instance
instance : DecidablePred Ld := fun _ => by unfold Ld; infer_instance

theorem fo_or : ∀ {j : Fin 8}, Fo j → (Pd j ∧ hue j = 0 ∧ ¬ Kd j) ∨ (Kd j ∧ hue j = 1 ∧ ¬ Pd j) := by decide
theorem pd_fo : ∀ {j : Fin 8}, Pd j → Fo j ∧ hue j = 0 := by decide
theorem kd_fo : ∀ {j : Fin 8}, Kd j → Fo j ∧ hue j = 1 := by decide
theorem ld_hue : ∀ {j : Fin 8}, Ld j → hue j = 1 := by decide
theorem chief_ld : ∀ j : Fin 8, Ld (chief j) ∧ Kd (third j) ∧ chief (chief j) = chief j ∧ chief (third j) = chief j ∧ third (chief j) = third j := by decide
theorem chief_of : ∀ {j : Fin 8}, Ld j → chief j = j := by decide
theorem third_of : ∀ {j : Fin 8}, Kd j → third j = j := by decide

theorem not_fo : ∀ {j : Fin 8}, ¬ Fo j → Ld j := by decide
theorem pd_other : ∀ {j : Fin 8}, Pd j → ∃ g, Pd g ∧ g ≠ j := by decide
theorem half_other : ∀ {i p : Fin 8}, Ld p → Fo i → chief i = p → ∃ j, Pd j ∧ j ≠ i ∧ chief j = p := by decide
theorem half_two : ∀ {p : Fin 8}, Ld p → ∃ u v, Fo u ∧ Fo v ∧ u ≠ v ∧ hue u = 0 ∧ hue v = 1 ∧ chief u = p ∧ chief v = p := by decide

theorem bs0 : bs 0 = -(7 / 2) := by unfold bs; rw [ite_eq_left]; rfl
theorem bs7 : bs 7 = 7 / 2 := by unfold bs; rw [ite_eq_right]; decide
theorem bs_chief (j : Fin 8) : bs (chief j) = bs j := by unfold bs; rw [(chief_ld j).2.2.1]
theorem bs_ne (j : Fin 8) : bs j ≠ 0 := by unfold bs; split_ifs <;> norm_num
theorem bs_base (j : Fin 8) : Base 8 (bs j) := by unfold bs; split_ifs; exacts [baseL, baseR]

variable (hc : Settle.Cells x (Equiv.refl _))
include hc

theorem leads_iff : Leads x β p ↔ Ld p ∧ β = bs p := by
  constructor
  · intro h
    rcases lead_or hc h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.inr rfl, bs7.symm⟩
    · exact ⟨.inl rfl, bs0.symm⟩
  · rintro ⟨rfl | rfl, rfl⟩
    · rw [bs0]; exact sideL.leads hc
    · rw [bs7]; exact sideR.leads hc

theorem fo_inner : Inner 8 (x j).1 ↔ Fo j := (SevenRowGroups.fol_iff five8 hc).symm.trans fol8

theorem fo_col (hj : Fo j) : (x j).1 = ((j : ℕ) : ℝ) - 7 / 2 := by
  rw [SevenRowGroups.at_col five8 hc (fol8.2 hj), col8]

/-- Across, a follower with the colour of the leaders is nearer. -/
theorem across (hf : Fo f) (hβ : Base 8 β) (ho : ¬ Own β (x f).1) : ∃ k, Kd k ∧ k ≠ f ∧ |(x k).1 - β| < |(x f).1 - β| := by
  have h3 := fo_col hc (j := 3) (by decide)
  have h4 := fo_col hc (j := 4) (by decide)
  have hx := fo_col hc hf
  unfold Own at ho
  rcases (base8 β).1 hβ with rfl | rfl
  · refine ⟨4, .inr rfl, ?_, ?_⟩
    · rintro rfl; rw [h4] at ho; norm_num at ho
    · rw [hx] at ho ⊢; rw [h4]
      revert hf ho; fin_cases f <;> norm_num [Fo, abs_of_neg, abs_of_pos]
  · refine ⟨3, .inl rfl, ?_, ?_⟩
    · rintro rfl; rw [h3] at ho; norm_num at ho
    · rw [hx] at ho ⊢; rw [h3]
      revert hf ho; fin_cases f <;> norm_num [Fo, abs_of_neg, abs_of_pos]

theorem own_iff (hf : Fo f) (hp : Ld p) : Own (bs p) (x f).1 ↔ p = chief f := by
  rw [fo_col hc hf]; unfold Own
  rcases hp with rfl | rfl
  · rw [bs0]; revert hf; fin_cases f <;> norm_num [Fo, chief]
  · rw [bs7]; revert hf; fin_cases f <;> norm_num [Fo, chief]

theorem near_own (hf : Fo f) (hk : Kd k) : |(x f).1 - bs f| ≤ |(x k).1 - bs f| := by
  rw [fo_col hc hf, fo_col hc (kd_fo hk).1]
  revert hf
  rcases hk with rfl | rfl <;> fin_cases f <;> norm_num [Fo, bs, chief, abs_of_neg, abs_of_pos]

theorem near_lt (hf : Fo f) (hk : third f ≠ f) : |(x f).1 - bs f| < |(x (third f)).1 - bs f| := by
  rw [fo_col hc hf, fo_col hc (kd_fo (chief_ld f).2.1).1]
  revert hf hk
  fin_cases f <;> norm_num [Fo, bs, chief, third, abs_of_neg, abs_of_pos]

omit hc in
theorem gap0 (h : hue f = 0) : gap hue x X f = (x f).2 + 3 / 2 - X := by rw [gap_eq, h, SevenLastManyRoot.rk0]; push_cast; ring
omit hc in
theorem gap1 (h : hue f = 1) : gap hue x X f = (x f).2 + 5 / 2 - X := by rw [gap_eq, h, SevenLastManyRoot.rk1]; push_cast; ring
omit hc in
theorem row0 : row X (rk (palette hue) 0) = X - 3 / 2 := by rw [SevenLastManyRoot.rk0]; unfold row; push_cast; ring
omit hc in
theorem row1 : row X (rk (palette hue) 1) = X - 5 / 2 := by rw [SevenLastManyRoot.rk1]; unfold row; push_cast; ring

/-- **What a follower `i` that moves has read**, with both leaders at home: the four pending followers but `i` are on one height `Y`, the others are at most `1/4` under `Y - 1`, and so is `i`;
it goes to `Y - 1` if its leader is there, and else to `Y - 5/4`. -/
def Reads (x : Fin 8 → ℝ × ℝ) (i : Fin 8) (v : ℝ) : Prop :=
  ∃ Y, (∀ j, Pd j → j ≠ i → (x j).2 = Y) ∧ (∀ k, Kd k ∨ k = i → Y - 5 / 4 ≤ (x k).2 ∧ (x k).2 ≤ Y - 1) ∧ (third i ≠ i → (x (third i)).2 = Y - 1) ∧
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ ((v = (x i).2 + β * (Y - 5 / 4 - (x i).2) ∧ (x (chief i)).2 ≠ Y - 1) ∨ (v = (x i).2 + β * (Y - 1 - (x i).2) ∧ (x (chief i)).2 = Y - 1))

theorem foll_home (tm : Team x hue (Equiv.refl _)) (hi : Fo i) (hT : Turn hue x i ρ z) (home : ∀ β p, Leads x β p → (x p).1 = β) : z.2 = (x i).2 ∨ Reads x i z.2 := by
  have inn : ∀ {j}, Fo j → Foll 8 (x j).1 := fun h => ((fo_inner hc).2 h).foll
  have lh : ∀ {β p}, Leads x β p → hue p = 1 := fun h => ld_hue ((leads_iff hc).1 h).1
  rcases SevenLastDown.look_why tm odd8 (inn hi) hT home with h | ⟨a, X, V, β, s, b0, b1, hz, hs⟩
  · exact .inl (by rw [h])
  have pd : ∀ j, Pd j → j ≠ i → (x j).2 = X - 3 / 2 := fun j hj hji => by
    obtain ⟨-, h⟩ := V.others j hji (inn (pd_fo hj).1)
    by_contra hne
    obtain ⟨β, p, hp, hpc, -⟩ := h (by rw [gap0 (pd_fo hj).2]; intro h; apply hne; linarith)
    rw [lh hp, (pd_fo hj).2] at hpc; exact absurd hpc (by decide)
  obtain rfl | rfl : a = 0 ∨ a = 1 := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) a
  · left
    have own : (x i).2 - row X (rk (palette hue) 0) = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hpc, -⟩ := V.own.2 h0
      rw [lh hp] at hpc; exact absurd hpc (by decide)
    have s0 : s = 0 := by
      rcases hs with ⟨-, ⟨β, p, hp, hpc, -⟩, -⟩ | ⟨-, β, p, hp, hpc, -⟩ | ⟨h, -⟩
      · rw [lh hp] at hpc; exact absurd hpc (by decide)
      · rw [lh hp] at hpc; exact absurd hpc (by decide)
      · exact h
    rw [hz, s0]; linear_combination (-β) * own
  right
  have own : -(1 / 4) ≤ (x i).2 - (X - 5 / 2) ∧ (x i).2 - (X - 5 / 2) ≤ 0 := by
    have h := V.own
    rw [row1] at h
    refine ⟨(abs_le.1 h.1).1, not_lt.1 fun h0 => ?_⟩
    obtain ⟨β, p, hp, -, ht, hcl⟩ := h.2 h0.ne'
    obtain ⟨k, hk, hki, hlt⟩ := across hc hi hp.1 (ht.resolve_left fun h => absurd h.1 (not_lt.2 h0.le)).2
    exact absurd (hcl k hki (inn (kd_fo hk).1) (kd_fo hk).2) (not_le.2 hlt)
  have kd : ∀ k, Kd k → k ≠ i → -(1 / 4) ≤ (x k).2 - (X - 5 / 2) ∧ (x k).2 - (X - 5 / 2) ≤ 0 := fun k hk hki => by
    have h := V.others k hki (inn (kd_fo hk).1)
    rw [gap1 (kd_fo hk).2] at h
    refine ⟨by linarith [(abs_le.1 h.1).1], not_lt.1 fun h0 => ?_⟩
    obtain ⟨β, p, hp, -, ht, hcl, hcl'⟩ := h.2 (by linarith [h0] : (x k).2 + 5 / 2 - X > 0).ne'
    obtain ⟨g, hg, hgk, hlt⟩ := across hc (kd_fo hk).1 hp.1 (ht.resolve_left fun h => by linarith [h.1]).2
    by_cases hgi : g = i
    · exact absurd (hgi ▸ hcl' (kd_fo hk).2.symm) (not_le.2 hlt)
    · exact absurd (hcl g hgi (inn (kd_fo hg).1) ((kd_fo hg).2.trans (kd_fo hk).2.symm)) (not_le.2 hlt)
  have ex : third i ≠ i → (x (third i)).2 = X - 5 / 2 := fun hne => by
    have hk := (chief_ld i).2.1
    have h := V.others _ hne (inn (kd_fo hk).1)
    rw [gap1 (kd_fo hk).2] at h
    by_contra h0
    obtain ⟨β, p, hp, -, ht, -, hcl⟩ := h.2 (by intro h; apply h0; linarith)
    have h1 := (kd _ hk hne).2
    have ho := (ht.resolve_right fun h => by linarith [h.1]).2
    obtain ⟨hp1, rfl⟩ := (leads_iff hc).1 hp
    have e := (own_iff hc (kd_fo hk).1 hp1).1 ho
    rw [(chief_ld i).2.2.2.1] at e
    rw [e, bs_chief] at hcl
    exact absurd (hcl (kd_fo hk).2.symm) (not_le.2 (near_lt hc hi hne))
  refine ⟨X - 3 / 2, pd, fun k hk => ?_, fun h => by rw [ex h]; ring, β, b0, b1, ?_⟩
  · by_cases hki : k = i
    · rw [hki]; constructor <;> linarith [own.1, own.2]
    · obtain ⟨h1, h2⟩ := kd k (hk.resolve_right hki) hki; constructor <;> linarith
  have hcl : Leads x (bs (chief i)) (chief i) := (leads_iff hc).2 ⟨(chief_ld i).1, rfl⟩
  rw [row1] at hz hs
  rcases hs with ⟨rfl, ⟨β', p, hp, -, ho, hne, -⟩, -⟩ | ⟨-, β', p, hp, -, ho, hcl⟩ | ⟨rfl, h | h⟩
  · left
    obtain ⟨h1, rfl⟩ := (leads_iff hc).1 hp
    rw [← (own_iff hc hi h1).1 ho]
    exact ⟨by rw [hz]; ring, fun h => hne (by rw [h]; ring)⟩
  · obtain ⟨k, hk, hki, hlt⟩ := across hc hi hp.1 ho
    exact absurd (hcl k hki (inn (kd_fo hk).1) (kd_fo hk).2) (not_le.2 hlt)
  · obtain ⟨β', q, hq, hlt, -⟩ := h
    rw [lh hq] at hlt; exact absurd hlt (lt_irrefl _)
  · right
    refine ⟨by rw [hz]; ring, ?_⟩
    rw [h _ _ hcl (ld_hue (chief_ld i).1) fun k _ hkf hk => ?_]
    · ring
    · rw [bs_chief]
      have hk' : Fo k := (fo_inner hc).1 (inner_of tm hkf)
      exact near_own hc hi (((fo_or hk').resolve_left fun h => absurd (h.2.1.symm.trans hk) (by decide)).1)

/-- All followers are on `-5/2`, and both leaders at the same height on their base columns. -/
def Level (x : Fin 8 → ℝ × ℝ) : Prop := (∀ f, Fo f → (x f).2 = -(5 / 2)) ∧ ∀ q, Ld q → x q = (bs q, -(5 / 2))

theorem final_gap (hp : Ld p) (hI : InFinal 8 (palette hue) (seenBy hue x p a) X) :
    ((x 2).2 = X - 3 / 2 ∧ (x 5).2 = X - 3 / 2) ∧ (∀ k, Kd k → (x k).2 ≤ X - 5 / 2) ∧ ∀ f, Fo f → |gap hue x X f| ≤ 1 / 4 := by
  have np : ∀ {f}, Fo f → f ≠ p := fun hf e => by subst e; rcases hp with rfl | rfl; exacts [hf.1 rfl, hf.2 rfl]
  have c1 := fo_col hc (j := 1) (by decide)
  have c2 := fo_col hc (j := 2) (by decide)
  have c5 := fo_col hc (j := 5) (by decide)
  have c6 := fo_col hc (j := 6) (by decide)
  refine ⟨⟨?_, ?_⟩, fun k hk => ?_, fun f hf => ?_⟩
  · by_contra hne
    obtain ⟨β, q, hq, -, hcl, -⟩ := final_off hI ((fo_inner hc).2 (by decide : Fo 2)) (np (by decide)) (by
      rw [← sub_ne_zero, lev_gap, gap0 (by decide)]; intro h; apply hne; linarith)
    rcases (base8 β).1 hq.1 with rfl | rfl
    · have := hcl 5 (np (by decide)) ((fo_inner hc).2 (by decide)) (by decide)
      rw [c2, c5] at this; norm_num [abs_of_neg, abs_of_pos] at this
    · have := hcl 1 (np (by decide)) ((fo_inner hc).2 (by decide)) (by decide)
      rw [c2, c1] at this; norm_num [abs_of_neg, abs_of_pos] at this
  · by_contra hne
    obtain ⟨β, q, hq, -, hcl, -⟩ := final_off hI ((fo_inner hc).2 (by decide : Fo 5)) (np (by decide)) (by
      rw [← sub_ne_zero, lev_gap, gap0 (by decide)]; intro h; apply hne; linarith)
    rcases (base8 β).1 hq.1 with rfl | rfl
    · have := hcl 6 (np (by decide)) ((fo_inner hc).2 (by decide)) (by decide)
      rw [c5, c6] at this; norm_num [abs_of_neg, abs_of_pos] at this
    · have := hcl 2 (np (by decide)) ((fo_inner hc).2 (by decide)) (by decide)
      rw [c2, c5] at this; norm_num [abs_of_neg, abs_of_pos] at this
  · by_contra hlt
    have hk' := kd_fo hk
    have e : SevenSeenInside.lev hue x k - X = (x k).2 + 5 / 2 - X := by rw [lev_gap, gap1 hk'.2]
    obtain ⟨β, q, hq, -, hcl, hs⟩ := final_off hI ((fo_inner hc).2 hk'.1) (np hk'.1) (by
      rw [← sub_ne_zero, e]; intro h; apply hlt; linarith)
    obtain ⟨g, hg, hgk, h⟩ := across hc hk'.1 hq.1 (hs.resolve_left fun h => by linarith [h.1]).2
    exact absurd (hcl g (np (kd_fo hg).1) ((fo_inner hc).2 (kd_fo hg).1) ((kd_fo hg).2.trans hk'.2.symm)) (not_le.2 h)
  · have := final_near hI ((fo_inner hc).2 hf) (np hf)
    rwa [lev_gap] at this

theorem final_step (tm : Team x hue (Equiv.refl _)) (hp : Ld p) (hT : Turn hue x p ρ z) (home : ∀ β p, Leads x β p → (x p).1 = β) (hW : ¬ ∃ H, WaitX x H)
    (hI : InFinal 8 (palette hue) (seenBy hue x p a) X) : z.1 = bs p ∧ z.2 ≤ (x p).2 ∧
      ((x (third p)).2 = -(5 / 2) → (x 2).2 ≤ -(3 / 2) → -(3 / 2) ≤ (x p).2 → -(3 / 2) ≤ z.2) := by
  obtain ⟨⟨h2, h5⟩, hk, hg⟩ := final_gap hc hp hI
  have hl : Leads x (bs p) p := (leads_iff hc).2 ⟨hp, rfl⟩
  have F2 : Foll 8 (x 2).1 := ((fo_inner hc).2 (by decide)).foll
  have F3 : Foll 8 (x 3).1 := ((fo_inner hc).2 (by decide)).foll
  have hex : ∃ f, Foll 8 (x f).1 ∧ gap hue x X f = 0 := ⟨2, F2, by rw [gap0 (by decide), h2]; ring⟩
  obtain ⟨z1, z2⟩ := SevenHaltSix.final_look tm odd8 hl home hT hW (mem8 a) hI hex
  refine ⟨z1, z2 fun β q hq => ⟨3, F3, (ld_hue ((leads_iff hc).1 hq).1).symm⟩, fun hk3 x2 xp => ?_⟩
  have hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1 := fun β q hq => by
    rw [home β q hq]; unfold Outside
    rw [ite_eq_right (ne_zero five8 odd8 hq.1), sub_self, mul_zero]; exact lt_irrefl _
  have hH : ¬ ∃ H, HomeX x H := by
    rintro ⟨H, -, -, β, q, hq, hne⟩; exact hne (home β q hq)
  have X0 : X = 0 := by
    have := hk _ (chief_ld p).2.1
    linarith
  subst X0
  obtain ⟨zt, β, b0, b1, rfl, -, hcase⟩ := SevenSeenOver.lead_go tm odd8 hl hT hH hW hin (mem8 a) hI hex
  suffices h : -(3 / 2) ≤ zt.2 by
    rw [SevenOver.part_snd]; nlinarith
  rcases hcase with ⟨-, rfl⟩ | ⟨-, -, ⟨f, hf, hF, h⟩ | ⟨-, ⟨rfl, -⟩ | ⟨h, -⟩⟩⟩
  · norm_num
  · have hf' := (fo_inner hc).1 (inner_of tm hf)
    rcases fo_or hf' with ⟨-, hc0, -⟩ | ⟨hkf, hc1, -⟩
    · rw [h]; unfold rowOf; rw [hc0, row0]; norm_num
    · exfalso
      have h1 := hk f hkf
      rcases hF with ⟨ho, hq⟩ | ⟨-, hq⟩
      · have e1 := (own_iff hc hf' hp).1 ho
        have : third p = f := by rw [e1, (chief_ld f).2.2.2.2, third_of hkf]
        rw [this] at hk3
        rw [gap1 hc1, hk3] at hq; norm_num at hq
      · rw [gap1 hc1] at hq; linarith
  · exact xp
  · rw [h]; norm_num

theorem svc_all (tm : Team x hue (Equiv.refl _)) (hp : Ld p) (home : ∀ β p, Leads x β p → (x p).1 = β) (hI : InService 8 (palette hue) (seenBy hue x p a) X) :
    (∀ f, Pd f → (x f).2 = X ∨ (x f).2 = X - 3 / 2) ∧ (∀ f, Kd f → (x f).2 = X ∨ (x f).2 = X - 5 / 2) ∧ ∀ q, Ld q → x q = (bs q, X) := by
  have hl : Leads x (bs p) p := (leads_iff hc).2 ⟨hp, rfl⟩
  have key : ∀ f, Fo f → (x f).2 = X ∨ gap hue x X f = 0 := fun f hf =>
    SevenLastMono.service_good tm hl hI ((fo_inner hc).2 hf).foll fun β q hq _ => home β q hq
  refine ⟨fun f hf => (key f (pd_fo hf).1).imp_right fun h => ?_, fun f hf => (key f (kd_fo hf).1).imp_right fun h => ?_, fun q hq => ?_⟩
  · rw [gap0 (pd_fo hf).2] at h; linarith
  · rw [gap1 (kd_fo hf).2] at h; linarith
  · have h := (leads_iff hc).2 ⟨hq, rfl⟩
    exact SevenLastMono.service_home tm hl hI h (home _ _ h)

/-- The heights before any pending follower has gone on from `-5/2`. -/
def Band (x : Fin 8 → ℝ × ℝ) : Prop := (∀ j, Pd j → -(5 / 2) ≤ (x j).2 ∧ (x j).2 ≤ -(3 / 2)) ∧ ∀ k, Kd k → -(15 / 4) ≤ (x k).2 ∧ (x k).2 ≤ -(5 / 2)
/-- The heights after the pending follower `j₀` has gone on. -/
def Bent (x : Fin 8 → ℝ × ℝ) (j₀ : Fin 8) : Prop :=
  (∀ j, Pd j → j ≠ j₀ → -(5 / 2) ≤ (x j).2 ∧ (x j).2 ≤ -(3 / 2)) ∧ (-(13 / 4) ≤ (x j₀).2 ∧ (x j₀).2 ≤ -(5 / 2)) ∧ ∀ k, Kd k → -(11 / 4) ≤ (x k).2 ∧ (x k).2 ≤ -(5 / 2)

theorem good_band (tm : Team x hue (Equiv.refl _)) (hp : Ld p) (hT : Turn hue x p ρ z) (home : ∀ β p, Leads x β p → (x p).1 = β) (hW : ¬ ∃ H, WaitX x H)
    (hB : Band x) (hS : Snd hue x p) : Level x ∨ (z.1 = bs p ∧ z.2 ≤ (x p).2 ∧ ((x (third p)).2 = -(5 / 2) → -(3 / 2) ≤ (x p).2 → -(3 / 2) ≤ z.2)) := by
  have hl : Leads x (bs p) p := (leads_iff hc).2 ⟨hp, rfl⟩
  obtain ⟨B1, B2⟩ := hB
  have fin : ∀ {a X}, InFinal 8 (palette hue) (seenBy hue x p a) X → (z.1 = bs p ∧ z.2 ≤ (x p).2 ∧ ((x (third p)).2 = -(5 / 2) → -(3 / 2) ≤ (x p).2 → -(3 / 2) ≤ z.2)) :=
    fun hI => by obtain ⟨h1, h2, h3⟩ := final_step hc tm hp hT home hW hI; exact ⟨h1, h2, fun h => h3 h (B1 2 (by decide)).2⟩
  have hS' := hS
  obtain ⟨a, -, -, X, hI | hI⟩ := hS
  swap
  · exact .inr (fin hI)
  obtain ⟨s1, s2, s3⟩ := svc_all hc tm hp home hI
  by_cases hX : -(3 / 2) < X
  · right
    have near : ∀ f, Foll 8 (x f).1 → |gap hue x X f| ≤ 1 / 4 := fun f hf => by
      rcases fo_or ((fo_inner hc).1 (inner_of tm hf)) with ⟨h, h0, -⟩ | ⟨h, h1, -⟩
      · rw [gap0 h0, (s1 f h).resolve_left fun e => by linarith [(B1 f h).2]]; norm_num
      · rw [gap1 h1, (s2 f h).resolve_left fun e => by linarith [(B2 f h).2]]; norm_num
    obtain ⟨a, -, Ξ, hI⟩ := SevenHaltSix.final_of_good tm home near hl hS'
    exact fin hI
  · left
    have hX := not_lt.1 hX
    have p1 : ∀ f, Pd f → (x f).2 = X := fun f h => (s1 f h).resolve_right fun e => by linarith [(B1 f h).1]
    have hX' := (B1 1 (by decide)).1
    rw [p1 1 (by decide)] at hX'
    have k1 : ∀ f, Kd f → (x f).2 = X := fun f h => (s2 f h).resolve_right fun e => by linarith [(B2 f h).1]
    have e : X = -(5 / 2) := by have := (B2 3 (by decide)).2; rw [k1 3 (by decide)] at this; linarith
    subst e
    exact ⟨fun f hf => (fo_or hf).elim (fun h => p1 f h.1) fun h => k1 f h.1, s3⟩

theorem good_bent (tm : Team x hue (Equiv.refl _)) (hp : Ld p) (home : ∀ β p, Leads x β p → (x p).1 = β) (h0 : Pd j) (hB : Bent x j) (hS : Snd hue x p) : Level x := by
  obtain ⟨B1, B0, B2⟩ := hB
  obtain ⟨g, hg, hgj⟩ := pd_other h0
  obtain ⟨a, -, -, X, hI | hI⟩ := hS
  swap
  · exfalso
    obtain ⟨-, -, h⟩ := final_gap hc hp hI
    have h1 := h j (pd_fo h0).1
    have h2 := h 3 (by decide)
    rw [gap0 (pd_fo h0).2] at h1
    rw [gap1 (by decide)] at h2
    linarith [(abs_le.1 h1).1, (abs_le.1 h2).2, (B2 3 (by decide)).1]
  obtain ⟨s1, s2, s3⟩ := svc_all hc tm hp home hI
  have hX : X = -(5 / 2) := by
    have g1 := B1 g hg hgj
    have k1 := B2 3 (by decide)
    rcases s1 g hg with h | h <;> rcases s1 j h0 with h' | h' <;> rcases s2 3 (by decide) with h'' | h'' <;> linarith [g1.1, g1.2, B0.1, B0.2, k1.1, k1.2]
  subst hX
  refine ⟨fun f hf => (fo_or hf).elim (fun h => ?_) fun h => (s2 f h.1).resolve_right fun e => by linarith [(B2 f h.1).1], s3⟩
  refine (s1 f h.1).resolve_right fun e => ?_
  by_cases hfj : f = j
  · subst hfj; linarith [B0.1]
  · linarith [(B1 f h.1 hfj).1]

/-! ## One half at rest on `-5/2` -/

theorem half_final (hp : Ld p) (hh : ∀ f, Fo f → chief f = p → (x f).2 = -(5 / 2)) (hq : Ld q) : ¬ InFinal 8 (palette hue) (seenBy hue x q a) X := fun hI => by
  obtain ⟨⟨h2, h5⟩, -, h⟩ := final_gap hc hq hI
  rcases hp with rfl | rfl
  · have := h 3 (by decide)
    rw [gap1 (by decide), hh 3 (by decide) (by decide)] at this
    rw [hh 2 (by decide) (by decide)] at h2
    linarith [(abs_le.1 this).2]
  · have := h 4 (by decide)
    rw [gap1 (by decide), hh 4 (by decide) (by decide)] at this
    rw [hh 5 (by decide) (by decide)] at h5
    linarith [(abs_le.1 this).2]

theorem half_service (tm : Team x hue (Equiv.refl _)) (hp : Ld p) (hh : ∀ f, Fo f → chief f = p → (x f).2 = -(5 / 2)) (h0 : (x p).1 = bs p) (low : (x p).2 ≤ -(5 / 2))
    (hq : Ld q) (hI : InService 8 (palette hue) (seenBy hue x q a) X) : X = -(5 / 2) ∧ (x p).2 = -(5 / 2) := by
  have hlq : Leads x (bs q) q := (leads_iff hc).2 ⟨hq, rfl⟩
  have e := SevenLastMono.service_home tm hlq hI ((leads_iff hc).2 ⟨hp, rfl⟩) h0
  have eX : (x p).2 = X := by rw [e]
  have hk : Fo (third p) := (kd_fo (chief_ld p).2.1).1
  have hck : chief (third p) = p := (chief_ld p).2.2.2.1.trans (chief_of hp)
  have h3 := hh _ hk hck
  have hX : (x (third p)).2 = X ∨ gap hue x X (third p) = 0 := SevenLastMono.service_good tm hlq hI ((fo_inner hc).2 hk).foll fun β r hr ho => by
    obtain ⟨h1, rfl⟩ := (leads_iff hc).1 hr
    rw [(own_iff hc hk h1).1 ho, hck]; exact h0
  rcases hX with h | h
  · rw [h3] at h; exact ⟨h.symm, by rw [eX, ← h]⟩
  · rw [gap1 (kd_fo (chief_ld p).2.1).2, h3] at h; linarith

/-- A follower of the half at rest stays, and one of the other half does not get under `-15/2`. -/
theorem half_foll (tm : Team x hue (Equiv.refl _)) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hp : Ld p) (hh : ∀ f, Fo f → chief f = p → (x f).2 = -(5 / 2))
    (h0 : (x p).1 = bs p) (low : (x p).2 ≤ -(5 / 2)) (hi : Fo i) (hT : Turn hue x i ρ z) : (chief i = p → z.2 = (x i).2) ∧ (-(15 / 2) ≤ (x i).2 → -(15 / 2) ≤ z.2) := by
  have hF : Foll 8 (x i).1 := ((fo_inner hc).2 hi).foll
  have first : chief i = p → z.2 = (x i).2 := fun hip => by
    rcases SevenSeenService.foll_look tm hW hH hF hT with h | home | ⟨b, l, hl, ho, Ξ, k, k1, k2, e, -⟩
    · rw [h]
    · rcases foll_home hc tm hi hT home with h | ⟨Y, h1, h2, -⟩
      · exact h
      · exfalso
        have h3 := (h2 i (.inr rfl)).2
        rw [hh i hi hip] at h3
        obtain ⟨j, hj, hji, hjp⟩ := half_other hp hi hip
        have := h1 j hj hji
        rw [hh j (pd_fo hj).1 hjp] at this; linarith
    · exfalso
      obtain ⟨h1, rfl⟩ := (leads_iff hc).1 hl
      have := (own_iff hc hi h1).1 ho
      rw [hip] at this; subst this
      exact SevenMixed.sig_off hl.1 (tm.onCol hF) ho hF k1 k2 ((congrArg Prod.fst e).symm.trans h0)
  refine ⟨first, fun hx => ?_⟩
  by_cases hip : chief i = p
  · rw [first hip]; exact hx
  have hκ : ((palette hue).card : ℝ) = 2 := by rw [card8]; norm_num
  rcases SevenMixed.rule_foll five8 hc ((fo_inner hc).2 hi) hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
  · rw [h]; exact hx
  · exact absurd ⟨h, h'⟩ hW
  · rw [h]; exact hx
  have hz := h.2.1
  rw [hκ] at hz
  rcases SevenLastBadInside.gate tm hW hH hF hT with h | ⟨c, -, hcol, X, hI | hI⟩
  · rw [h]; exact hx
  · obtain ⟨u, v, hu, hv, huv, -, -, hup, hvp⟩ := half_two hp
    have Fu := ((fo_inner hc).2 hu).foll
    have Fv := ((fo_inner hc).2 hv).foll
    have W : SevenLastBadInside.Two x (-(5 / 2)) u v := by
      refine ⟨huv, Fu, Fv, ?_, ?_, ?_⟩
      · exact ⟨bs p, bs_base p, (own_iff hc hu hp).2 hup.symm, (own_iff hc hv hp).2 hvp.symm⟩
      · exact hh u hu hup
      · exact hh v hv hvp
    have hX := SevenLastBadInside.svc_level tm W (hcol u (fun e => hip (e ▸ hup)) Fu) (hcol v (fun e => hip (e ▸ hvp)) Fv) ((leads_iff hc).2 ⟨hp, rfl⟩) low hI
    have lf : (rk (palette hue) (c i) : ℝ) ≤ (palette hue).card := by exact_mod_cast rk_le _ _
    rw [hκ] at lf
    have hl : X - (2 + 1 / 2) ≤ (x i).2 - (x i).2 := by
      rcases hI.2.1 _ (SevenLastBadInside.Shown.mem i) hF with (h1 | h1) | ⟨-, -, -, ⟨h1, -⟩, -⟩
      · have h1 : (x i).2 - (x i).2 = X := h1
        linarith
      · have h1 : (x i).2 - (x i).2 = X - ((rk (palette hue) (c i) : ℝ) + 1 / 2) := h1
        linarith
      · have h1 : X - ((rk (palette hue) (c i) : ℝ) + 1 / 2) < (x i).2 - (x i).2 := h1
        linarith
    linarith
  · exfalso
    obtain ⟨u, v, hu, hv, -, h0, h1, hup, hvp⟩ := half_two hp
    have Fu := ((fo_inner hc).2 hu).foll
    have Fv := ((fo_inner hc).2 hv).foll
    have a1 : |(x u).2 - (x i).2 - row X (rk (palette hue) (c u))| ≤ 1 / 4 := (hI.1 _ (SevenLastBadInside.Shown.mem u) Fu).1
    have a2 : |(x v).2 - (x i).2 - row X (rk (palette hue) (c v))| ≤ 1 / 4 := (hI.1 _ (SevenLastBadInside.Shown.mem v) Fv).1
    rw [hcol u (fun e => hip (e ▸ hup)) Fu, h0, row0, hh u hu hup] at a1
    rw [hcol v (fun e => hip (e ▸ hvp)) Fv, h1, row1, hh v hv hvp] at a2
    linarith [(abs_le.1 a1).1, (abs_le.1 a2).2]

/-- All followers beside `3` and `4` on `-5/2`, and one of these two neither on its row under `-1` nor at most `1/4` under it: a good view needs `Level`. -/
theorem good_apart (tm : Team x hue (Equiv.refl _)) (hp : Ld p) (home : ∀ β p, Leads x β p → (x p).1 = β) (h0 : ∀ j, Pd j → (x j).2 = -(5 / 2))
    (hk : Kd k) (hB : ∀ k, Kd k → -(15 / 4) ≤ (x k).2 ∧ (x k).2 ≤ -(5 / 2)) (out : -(7 / 2) < (x k).2) (hS : Snd hue x p) : Level x := by
  obtain ⟨a, -, -, X, hI | hI⟩ := hS
  swap
  · obtain ⟨⟨h, -⟩, h', -⟩ := final_gap hc hp hI
    rw [h0 2 (by decide)] at h
    linarith [h' k hk]
  obtain ⟨s1, s2, s3⟩ := svc_all hc tm hp home hI
  rcases s1 1 (by decide) with h | h
  · rw [h0 1 (by decide)] at h
    subst h
    exact ⟨fun f hf => (fo_or hf).elim (fun h => h0 f h.1) fun h => (s2 f h.1).resolve_right fun e => by linarith [(hB f h.1).1], s3⟩
  · rw [h0 1 (by decide)] at h
    rcases s2 k hk with h' | h' <;> linarith [(hB k hk).2]

end static

/-! ## Runs -/

variable {δ H : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Settle.Cells x₀ (Equiv.refl _)} {r : Run five8 twice δ x₀ h₀} {s t u T N J : ℕ} {p q i f : Fin 8}

/-- The place of a leader outside its base. -/
def ox (r : Run five8 twice δ x₀ h₀) (t : ℕ) (p : Fin 8) : ℝ := offs (bs p) (plc r 1 0 t p).1
/-- The target of a leader outside its base. -/
def oy (r : Run five8 twice δ x₀ h₀) (t : ℕ) (p : Fin 8) : ℝ := offs (bs p) (tgt r 1 0 t p).1

/-- The run is open up to `T`, with the leaders `7` and `0`. -/
abbrev Op (r : Run five8 twice δ x₀ h₀) (T : ℕ) : Prop := Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 T

section one_event

variable (O : Op r T)
include O

theorem cel (t : ℕ) : Settle.Cells (plc r 1 0 t) (Equiv.refl _) := O.duo.cells t

theorem lds (t : ℕ) (hp : Ld p) : Leads (plc r 1 0 t) (bs p) p := (leads_iff (cel O t)).2 ⟨hp, rfl⟩

theorem inn (t : ℕ) (hf : Fo f) : Inner 8 (plc r 1 0 t f).1 := (fo_inner (cel O t)).2 hf

theorem team_of (h : ∀ p, Ld p → ox r t p ≤ 0) : Team (plc r 1 0 t) hue (Equiv.refl _) :=
  SevenLoosePending.team_le O.duo fun β p hp => by
    obtain ⟨h1, rfl⟩ := (leads_iff (cel O t)).1 hp; exact h p h1

/-- **One event of a leader**: it goes on, or it looks from its target; a look without a good view does not lead inwards from `2/5` or less, and not up. -/
theorem lead_ev (t : ℕ) (hp : Ld p) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ ox r (t + 1) p = ox r t p + β * (oy r t p - ox r t p) ∧ (plc r 1 0 (t + 1) p).2 = (plc r 1 0 t p).2 + β * ((tgt r 1 0 t p).2 - (plc r 1 0 t p).2) ∧
      oy r (t + 1) p = oy r t p ∧ (tgt r 1 0 (t + 1) p).2 = (tgt r 1 0 t p).2) ∨
    (tgt r 1 0 t p = plc r 1 0 t p ∧ oy r t p = ox r t p ∧ ox r (t + 1) p = ox r t p ∧ (plc r 1 0 (t + 1) p).2 = (plc r 1 0 t p).2 ∧
      Turn hue (plc r 1 0 t) p (δ / 1) (tgt r 1 0 (t + 1) p) ∧
      ((¬ ∃ H, HomeX (plc r 1 0 t) H) → ¬ Snd hue (plc r 1 0 t) p → min (2 / 5) (ox r t p) ≤ oy r (t + 1) p ∧ (tgt r 1 0 (t + 1) p).2 ≤ (plc r 1 0 t p).2)) := by
  have D := O.duo
  rcases D.one t p with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · left
    refine ⟨β, b0, b1, ?_, by rw [e1, SevenOver.part_snd], by unfold oy; rw [e2], by rw [e2]⟩
    unfold ox oy; rw [e1, SevenOver.part_fst, SevenReturns.offs_mix (bs_ne p)]
  · right
    refine ⟨e0, by unfold ox oy; rw [e0], by unfold ox; rw [e1], by rw [e1], hT, fun hH hS => ?_⟩
    unfold ox oy
    rcases hp with rfl | rfl
    · rw [bs0]; exact D.bad_mono hl ⟨hH, hS⟩
    · rw [bs7]; exact D.symm.bad_mono hl ⟨hH, hS⟩

theorem out_blind (hp : Ld p) (h : 0 < ox r t p) (q : Fin 8) : ¬ Snd hue (plc r 1 0 t) q := out_not_snd (lds O t hp) h (bs_ne p) q

omit O in
theorem at_base (h : ox r t p = 0) : (plc r 1 0 t p).1 = bs p := SevenHaltSix.base_of_offs (bs_ne p) h

theorem snd_team (h : Snd hue (plc r 1 0 t) q) : (∀ p, Ld p → ox r t p ≤ 0) ∧ Team (plc r 1 0 t) hue (Equiv.refl _) := by
  have h1 : ∀ p, Ld p → ox r t p ≤ 0 := fun p hp => not_lt.1 fun h0 => out_blind O hp h0 q h
  exact ⟨h1, team_of O h1⟩

theorem home_of (h : ∀ p, Ld p → ox r t p = 0) : ∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β := fun β p hp => by
  obtain ⟨h1, rfl⟩ := (leads_iff (cel O t)).1 hp; exact at_base (h p h1)

/-- **One event of a follower** while the leaders are at home or one of them is outside. -/
theorem foll_ev (ht : t ≤ T) (hi : Fo i) (h0 : ∀ p, Ld p → 0 ≤ ox r t p) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r 1 0 (t + 1) i).2 = (plc r 1 0 t i).2 + β * ((tgt r 1 0 t i).2 - (plc r 1 0 t i).2) ∧ (tgt r 1 0 (t + 1) i).2 = (tgt r 1 0 t i).2) ∨
    ((tgt r 1 0 t i).2 = (plc r 1 0 t i).2 ∧ (plc r 1 0 (t + 1) i).2 = (plc r 1 0 t i).2 ∧
      ((tgt r 1 0 (t + 1) i).2 = (plc r 1 0 t i).2 ∨ (Reads (plc r 1 0 t) i (tgt r 1 0 (t + 1) i).2 ∧ ∀ p, Ld p → ox r t p = 0))) := by
  rcases O.duo.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact .inl ⟨β, b0, b1, by rw [e1, SevenOver.part_snd], by rw [e2]⟩
  · refine .inr ⟨by rw [e0], by rw [e1], ?_⟩
    by_cases ho : ∃ p, Ld p ∧ 0 < ox r t p
    · obtain ⟨p, hp, h⟩ := ho
      left; rw [SevenLastMono.out_stay O ht (inn O t hi) hT (lds O t hp) h]
    · push Not at ho
      have e : ∀ p, Ld p → ox r t p = 0 := fun p hp => le_antisymm (ho p hp) (h0 p hp)
      rcases foll_home (cel O t) (team_of O ho) hi hT (home_of O e) with h | h
      · exact .inl h
      · exact .inr ⟨h, e⟩

end one_event

theorem mix_between {a b β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) : min a b ≤ a + β * (b - a) ∧ a + β * (b - a) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith

theorem mix_up {a b β c : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h1 : c ≤ a) (h2 : c ≤ b) : c ≤ a + β * (b - a) := (le_min h1 h2).trans (mix_between b0 b1).1
theorem mix_dn {a b β c : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h1 : a ≤ c) (h2 : b ≤ c) : a + β * (b - a) ≤ c := (mix_between b0 b1).2.trans (max_le h1 h2)
theorem mix_up' {a b β c : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h1 : c < a) (h2 : c < b) : c < a + β * (b - a) := (lt_min h1 h2).trans_le (mix_between b0 b1).1
theorem mix_dn' {a b β c : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h1 : a < c) (h2 : b < c) : a + β * (b - a) < c := (mix_between b0 b1).2.trans_lt (max_lt h1 h2)

/-! ## A leader that leaves a level half -/

/-- **The leader `p` leaves**: the followers of its half rest on `-5/2`; its place is not above the home line to `-5/2`, and its target is strictly below this line. -/
structure Gone (r : Run five8 twice δ x₀ h₀) (p : Fin 8) (t : ℕ) : Prop where
  half : ∀ f, Fo f → chief f = p → (plc r 1 0 t f).2 = -(5 / 2) ∧ (tgt r 1 0 t f).2 = -(5 / 2)
  low : ∀ f, Fo f → -(15 / 2) ≤ (plc r 1 0 t f).2 ∧ -(15 / 2) ≤ (tgt r 1 0 t f).2
  out : 0 ≤ ox r t p ∧ 0 ≤ oy r t p
  ht : (plc r 1 0 t p).2 ≤ -(12 / 5) ∧ (tgt r 1 0 t p).2 ≤ -(12 / 5)
  wx : (plc r 1 0 t p).2 ≤ -(5 / 2) + ox r t p / 4
  wy : (tgt r 1 0 t p).2 < -(5 / 2) + oy r t p / 4

theorem third_half (hp : Ld p) : Fo (third p) ∧ chief (third p) = p := ⟨(kd_fo (chief_ld p).2.1).1, (chief_ld p).2.2.2.1.trans (chief_of hp)⟩

/-- Strictly below the line there is no home line and no good view of the leader. -/
theorem Gone.dark (G : Gone r p t) (O : Op r T) (hp : Ld p) (h : (plc r 1 0 t p).2 < -(5 / 2) + ox r t p / 4) :
    (¬ ∃ H, HomeX (plc r 1 0 t) H) ∧ ¬ Snd hue (plc r 1 0 t) p := by
  have hc := cel O t
  obtain ⟨k1, k2⟩ := third_half hp
  constructor
  · rintro ⟨H, h1, h2, -⟩
    have h3 := h1 _ (inn O t k1)
    rw [(G.half _ k1 k2).1] at h3
    have h4 := (h2 _ _ (lds O t hp)).2
    rw [← h3] at h4
    exact absurd h4 h.ne
  · intro hS
    obtain ⟨h1, tm⟩ := snd_team O hS
    have h0 : ox r t p = 0 := le_antisymm (h1 p hp) G.out.1
    rw [h0] at h
    obtain ⟨a, -, -, X, hI | hI⟩ := hS
    · have := half_service hc tm hp (fun f hf hfp => (G.half f hf hfp).1) (at_base h0) (by linarith) hp hI
      linarith [this.2]
    · exact half_final hc hp (fun f hf hfp => (G.half f hf hfp).1) hp hI

theorem Gone.next (G : Gone r p t) (O : Op r T) (hp : Ld p) (ht : t ≤ T) :
    Gone r p (t + 1) ∧ ((plc r 1 0 t p).2 < -(5 / 2) + ox r t p / 4 → (plc r 1 0 (t + 1) p).2 < -(5 / 2) + ox r (t + 1) p / 4) := by
  have hc := cel O t
  have hW := O.no_wait ht
  -- the followers
  have F : ∀ i, Fo i → (chief i = p → (plc r 1 0 (t + 1) i).2 = -(5 / 2) ∧ (tgt r 1 0 (t + 1) i).2 = -(5 / 2)) ∧
      (-(15 / 2) ≤ (plc r 1 0 (t + 1) i).2 ∧ -(15 / 2) ≤ (tgt r 1 0 (t + 1) i).2) := fun i hi => by
    obtain ⟨l1, l2⟩ := G.low i hi
    rcases O.duo.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
    · rw [e1, e2, SevenOver.part_snd]
      refine ⟨fun h => ?_, mix_up b0 b1 l1 l2, l2⟩
      obtain ⟨h1, h2⟩ := G.half i hi h
      rw [h1, h2]; exact ⟨by ring, rfl⟩
    · rw [e1]
      have key : (chief i = p → (tgt r 1 0 (t + 1) i).2 = (plc r 1 0 t i).2) ∧ (-(15 / 2) ≤ (plc r 1 0 t i).2 → -(15 / 2) ≤ (tgt r 1 0 (t + 1) i).2) := by
        by_cases hH : ∃ H, HomeX (plc r 1 0 t) H
        · obtain ⟨-, -, -, h⟩ := SevenGoodForever.turn_home five8 hT hH (b := 0)
          rw [h (inn O t hi)]; exact ⟨fun _ => rfl, id⟩
        by_cases ho : ∃ q, Ld q ∧ 0 < ox r t q
        · obtain ⟨q, hq, h⟩ := ho
          rw [SevenLastMono.out_stay O ht (inn O t hi) hT (lds O t hq) h]; exact ⟨fun _ => rfl, id⟩
        · push Not at ho
          have h0 : ox r t p = 0 := le_antisymm (ho p hp) G.out.1
          exact half_foll hc (team_of O ho) hW hH hp (fun f hf hfp => (G.half f hf hfp).1) (at_base h0) (by have := G.wx; rw [h0] at this; linarith) hi hT
      exact ⟨fun h => ⟨(G.half i hi h).1, (key.1 h).trans (G.half i hi h).1⟩, l1, key.2 l1⟩
  obtain ⟨g1, g2⟩ := G.out
  obtain ⟨t1, t2⟩ := G.ht
  have wx := G.wx
  have wy := G.wy
  rcases lead_ev O t hp with ⟨β, b0, b1, e1, e2, e3, e4⟩ | ⟨e0, e0', e1, e2, hT, bad⟩
  · refine ⟨⟨fun f hf => (F f hf).1, fun f hf => (F f hf).2, ?_, ?_, ?_, ?_⟩, fun h => ?_⟩
    · rw [e1, e3]; exact ⟨mix_up b0 b1 g1 g2, g2⟩
    · rw [e2, e4]; exact ⟨mix_dn b0 b1 t1 t2, t2⟩
    · rw [e1, e2]; nlinarith
    · rw [e3, e4]; exact wy
    · rw [e1, e2]
      have := mix_dn' b0 b1 (sub_neg.2 h) (sub_neg.2 wy)
      linarith
  · have st : (plc r 1 0 t p).2 < -(5 / 2) + ox r t p / 4 := by rw [← e0', ← e0]; exact wy
    obtain ⟨hH, hS⟩ := G.dark O hp st
    obtain ⟨m1, m2⟩ := bad hH hS
    have y0 : 0 ≤ oy r (t + 1) p := (le_min (by norm_num) g1).trans m1
    refine ⟨⟨fun f hf => (F f hf).1, fun f hf => (F f hf).2, ?_, ?_, ?_, ?_⟩, fun h => ?_⟩
    · rw [e1]; exact ⟨g1, y0⟩
    · rw [e2]; exact ⟨t1, m2.trans t1⟩
    · rw [e1, e2]; exact wx
    · rcases le_or_gt (ox r t p) (2 / 5) with h | h
      · rw [min_eq_right h] at m1; linarith
      · obtain ⟨k1, k2⟩ := third_half hp
        rcases SevenLastDown.far_look five8 (lds O t hp) (bs_ne p) hT hW hH (inn O t k1) h with h' | h'
        · have h' : 2 / 5 < oy r (t + 1) p := h'
          linarith
        · rw [(G.half _ k1 k2).1] at h'; linarith
    · rw [e1, e2]; exact h

/-- Epochs up to `Over` when a leader leaves. -/
def goneEpochs (J N : ℕ) : ℕ := 1 + SevenLastAloneAfter.darkEpochs J N

theorem dark_ends {k : Fin 8} {F y : ℝ} (D : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0) (hF : IsFrame 8 1 0 (Finset.univ.image (SevenNotRich.team five8 hue twice x₀ h₀).1.start)) (hH : Low r 1 0 H 7 0)
    (hN : H + 21 + 2 * δ ≤ N * δ) (hJ : H + 26 ≤ J * δ) (hp : Ld p) (hk : Fo k) (S : SevenLastAloneAfter.Dark r 1 0 p F y k s T)
    (top : (plc r 1 0 s p).2 ≤ F + (H + 13) ∧ (tgt r 1 0 s p).2 ≤ F + (H + 13)) (hE : r.EpochsBetween (SevenLastAloneAfter.darkEpochs J N) s T) : ∃ u ≤ T, Over r 1 0 u := by
  have hκ : ((palette hue).card : ℝ) = 2 := by rw [card8]; norm_num
  have hk0 : Inner 8 (plc r 1 0 0 k).1 := (fo_inner (D.cells 0)).2 hk
  have n1 : H + 6 * ((palette hue).card : ℝ) + 9 + 2 * (δ / 1) ≤ N * (δ / 1) := by rw [hκ, div_one]; linarith
  have j1 : H + 8 * ((palette hue).card : ℝ) + 10 ≤ J * (δ / 1) := by rw [hκ, div_one]; linarith
  have e : H + 4 * ((palette hue).card : ℝ) + 5 = H + 13 := by rw [hκ]; ring
  rcases hp with rfl | rfl
  · exact SevenLastAloneAfter.dark_over D hF hH n1 j1 hk0 S (by rw [← e] at top; exact top) hE
  · exact SevenLastAloneAfter.dark_over D.symm hF hH.symm n1 j1 hk0 S (by rw [← e] at top; exact top) hE

theorem Gone.ends (G : Gone r p s) (O : Op r T) (hH : Low r 1 0 H 7 0) (hN : H + 21 + 2 * δ ≤ N * δ) (hJ : H + 26 ≤ J * δ) (hp : Ld p)
    (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have huT := epochs_le hE
  have all : ∀ τ, s ≤ τ → τ ≤ T → Gone r p τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => G
    | succ τ hτ ih => exact fun h => ((ih (by omega)).next O hp (by omega)).1
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look O.duo E p
  have str : ∀ τ, v ≤ τ → τ ≤ T → (plc r 1 0 τ p).2 < -(5 / 2) + ox r τ p / 4 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro _
      have h := (all v v1 (by omega)).wy
      unfold oy at h; unfold ox
      rw [v3]; rw [v4] at h; exact h
    | succ τ hτ ih => exact fun h => ((all τ (by omega) (by omega)).next O hp (by omega)).2 (ih (by omega))
  obtain ⟨k1, k2⟩ := third_half hp
  obtain ⟨u, h1, h2⟩ := dark_ends (s := v) (T := T) (k := third p) (F := -(15 / 2)) (y := -(5 / 2)) O.duo O.frame hH hN hJ hp k1
    ⟨fun τ a b => ((all τ (by omega) b).dark O hp (str τ a b)).1, fun τ a b => ((all τ (by omega) b).dark O hp (str τ a b)).2,
      fun τ a b i hi => ((all τ (by omega) b).low i ((fo_inner (cel O τ)).1 hi)).1, fun τ a b => (all τ (by omega) b).half _ k1 k2⟩
    (by have := (all v v1 (by omega)).ht; have := hH.1; constructor <;> linarith) (epochs_earlier (by omega) hE)
  exact O.opn u h1 h2

/-- **What is known of a leader**: it is at home or outside, place and target; it is on the way outwards, or its target is `2/5` or more outside; it goes down, and it is not above `0`. -/
structure Lead (r : Run five8 twice δ x₀ h₀) (p : Fin 8) (t : ℕ) : Prop where
  out : 0 ≤ ox r t p
  aim : min (2 / 5) (ox r t p) ≤ oy r t p
  down : (tgt r 1 0 t p).2 ≤ (plc r 1 0 t p).2
  top : (plc r 1 0 t p).2 ≤ 0

theorem Lead.out' (L : Lead r p t) : 0 ≤ oy r t p := (le_min (by norm_num) L.out).trans L.aim

/-- **All followers at rest on `-5/2`, and a home line or a service: over in time.** -/
theorem flat_ends (O : Op r T) (hH : Low r 1 0 H 7 0) (hN : H + 21 + 2 * δ ≤ N * δ) (hJ : H + 26 ≤ J * δ)
    (hf : ∀ f, Fo f → (plc r 1 0 s f).2 = -(5 / 2) ∧ (tgt r 1 0 s f).2 = -(5 / 2)) (L : ∀ p, Ld p → Lead r p s)
    (h : (∃ H, HomeX (plc r 1 0 s) H) ∨ (Level (plc r 1 0 s) ∧ ∃ q, Ld q ∧ Snd hue (plc r 1 0 s) q)) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have hc := cel O s
  have hsT := epochs_le hE
  -- the leaders are on the home line
  have line : ∀ p, Ld p → ox r s p ≤ 2 / 5 ∧ (plc r 1 0 s p).2 = -(5 / 2) + ox r s p / 4 := fun p hp => by
    rcases h with ⟨X, h1, h2, -⟩ | ⟨h, -⟩
    · have h3 := h1 _ (inn O s (by decide : Fo 1))
      rw [(hf 1 (by decide)).1] at h3
      obtain ⟨⟨-, h4⟩, h5⟩ := h2 _ _ (lds O s hp)
      rw [← h3] at h5
      exact ⟨h4, h5⟩
    · have h3 := h.2 p hp
      have h4 : ox r s p = 0 := by unfold ox; rw [h3]; exact offs_base (bs_ne p)
      rw [h4, h3]; norm_num
  by_cases hr : ∀ p, Ld p → tgt r 1 0 s p = plc r 1 0 s p
  · have rest : ∀ f, Fo f → tgt r 1 0 s f = plc r 1 0 s f := fun f h => by
      have hc' : Settle.Cells (tgt r 1 0 s) (Equiv.refl _) := fun j => ((O.duo.stay s).2 j).2
      refine Prod.ext ?_ ((hf f h).2.trans (hf f h).1.symm)
      rw [fo_col hc' h, fo_col hc h]
    have all : tgt r 1 0 s = plc r 1 0 s := funext fun j => by
      by_cases hj : Fo j
      · exact rest j hj
      · exact hr j (not_fo hj)
    rcases h with ⟨X, hX⟩ | ⟨-, q, hq, hS⟩
    · refine O.opn s hsT (.inr (.inr ⟨X, ?_, fun f hf' => ?_, fun b l hl => ?_⟩))
      · exact (SevenOver.homeAt_iff (SevenSpan.image_iff (plc r 1 0 s))).2 (by rw [add_zero]; exact hX)
      · show (tgt r 1 0 s f).2 = X
        rw [all]; exact hX.1 f hf'
      · show (0 ≤ offs b (tgt r 1 0 s l).1 ∧ offs b (tgt r 1 0 s l).1 ≤ offs b (plc r 1 0 s l).1) ∧ (tgt r 1 0 s l).2 = X + offs b (tgt r 1 0 s l).1 / 4
        rw [all]
        obtain ⟨⟨h1, -⟩, h2⟩ := hX.2.1 b l hl
        exact ⟨⟨h1, le_rfl⟩, h2⟩
    · rcases SevenLooseHalt.final_or_over O.duo all (lds O s hq) hS with h | ⟨a, -, X, hI⟩
      · exact O.opn s hsT h
      · exact half_final hc hq (fun f h _ => (hf f h).1) hq hI
  · push Not at hr
    obtain ⟨p, hp, hne⟩ := hr
    have Lp := L p hp
    obtain ⟨l1, l2⟩ := line p hp
    have a1 := Lp.aim
    rw [min_eq_right l1] at a1
    have a2 := Lp.down
    refine Gone.ends (p := p) (s := s) ⟨fun f h _ => hf f h, fun f h => by rw [(hf f h).1, (hf f h).2]; norm_num, ⟨Lp.out, Lp.out'⟩, ⟨by linarith, by linarith⟩, l2.le, ?_⟩ O hH hN hJ hp hE
    by_contra hlt
    have hlt := not_lt.1 hlt
    have e1 : (tgt r 1 0 s p).2 = (plc r 1 0 s p).2 := by linarith
    have e2 : oy r s p = ox r s p := by linarith
    exact hne (Prod.ext (SevenReturns.offs_inj (bs_ne p) e2) e1)

/-! ## The invariant -/

/-- **The leader `p` is not on a home line to `-5/2`, and does not get there**: it is high, or it is lower than `-5/2`, or it is more than `2/5` outside, or both leaders are at least `2/5` outside. -/
def Far (r : Run five8 twice δ x₀ h₀) (p : Fin 8) (t : ℕ) : Prop :=
  (-(3 / 2) ≤ (plc r 1 0 t p).2 ∧ -(3 / 2) ≤ (tgt r 1 0 t p).2) ∨ (plc r 1 0 t p).2 < -(5 / 2) ∨ (2 / 5 < ox r t p ∧ 2 / 5 < oy r t p) ∨
    ∀ q, Ld q → 2 / 5 ≤ ox r t q ∧ 2 / 5 ≤ oy r t q

/-- **The invariant**, places and targets.  `foll`: the four followers `Pd` go to `-5/2`, or one of them, `j₀`, has gone on from there while the three others were on `-3/2`.  `kk`: the band of the two others.
`lead`: the leaders.  `g`, `rr`, `tt`: where the leader of a half is while a follower of this half is on `-5/2`, or goes there, or goes on from there. -/
structure Inv (r : Run five8 twice δ x₀ h₀) (t : ℕ) : Prop where
  foll : (Band (plc r 1 0 t) ∧ (∀ j, Pd j → (tgt r 1 0 t j).2 = -(5 / 2)) ∧ ∀ k j, Kd k → Pd j → (plc r 1 0 t j).2 - 5 / 4 ≤ (plc r 1 0 t k).2 ∧ (plc r 1 0 t j).2 - 5 / 4 ≤ (tgt r 1 0 t k).2) ∨
    ∃ j₀, Pd j₀ ∧ Bent (plc r 1 0 t) j₀ ∧ (∀ j, Pd j → j ≠ j₀ → (tgt r 1 0 t j).2 = -(5 / 2)) ∧ (-(13 / 4) ≤ (tgt r 1 0 t j₀).2 ∧ (tgt r 1 0 t j₀).2 ≤ -(5 / 2)) ∧
      ∀ k, Kd k → -(11 / 4) ≤ (tgt r 1 0 t k).2
  kk : ∀ k, Kd k → -(15 / 4) ≤ (tgt r 1 0 t k).2 ∧ (tgt r 1 0 t k).2 ≤ -(5 / 2)
  lead : ∀ p, Ld p → Lead r p t
  g : ∀ k, Kd k → (plc r 1 0 t k).2 = -(5 / 2) → (plc r 1 0 t (chief k)).2 ≤ -(5 / 2) ∨ Far r (chief k) t
  rr : ∀ k, Kd k → (plc r 1 0 t k).2 ≠ -(5 / 2) → (tgt r 1 0 t k).2 = -(5 / 2) → (plc r 1 0 t (chief k)).2 ≤ -(5 / 2)
  tt : ∀ f, Fo f → (plc r 1 0 t f).2 = -(5 / 2) → (tgt r 1 0 t f).2 < -(5 / 2) → Far r (chief f) t

theorem Inv.kd (I : Inv r t) {k : Fin 8} (hk : Kd k) : -(15 / 4) ≤ (plc r 1 0 t k).2 ∧ (plc r 1 0 t k).2 ≤ -(5 / 2) := by
  rcases I.foll with ⟨B, -⟩ | ⟨j, -, B, -⟩
  · exact B.2 k hk
  · have := B.2.2 k hk; exact ⟨by linarith [this.1], this.2⟩

/-- No home line, and no service with all robots on `-5/2`. -/
def Calm (r : Run five8 twice δ x₀ h₀) (t : ℕ) : Prop :=
  (¬ ∃ H, HomeX (plc r 1 0 t) H) ∧ ∀ q, Ld q → Snd hue (plc r 1 0 t) q → ¬ Level (plc r 1 0 t)

/-- **If the calm ends, the start is over in time.** -/
theorem Inv.stops (I : Inv r s) (O : Op r T) (hH : Low r 1 0 H 7 0) (hN : H + 21 + 2 * δ ≤ N * δ) (hJ : H + 26 ≤ J * δ) (h : ¬ Calm r s)
    (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have hsT := epochs_le hE
  have h' : (∃ H, HomeX (plc r 1 0 s) H) ∨ (Level (plc r 1 0 s) ∧ ∃ q, Ld q ∧ Snd hue (plc r 1 0 s) q) := by
    by_contra hn
    obtain ⟨h1, h2⟩ := not_or.1 hn
    exact h ⟨h1, fun q hq hS hL => h2 ⟨hL, q, hq, hS⟩⟩
  -- all followers are on `-5/2`
  have pl : ∀ f, Fo f → (plc r 1 0 s f).2 = -(5 / 2) := by
    rcases h' with ⟨X, hX⟩ | ⟨hL, -⟩
    · have lev : ∀ f, Fo f → (plc r 1 0 s f).2 = X := fun f hf => hX.1 f (inn O s hf)
      have k3 := I.kd (k := 3) (by decide)
      rw [lev 3 (by decide)] at k3
      have : -(5 / 2) ≤ X := by
        rcases I.foll with ⟨B, -⟩ | ⟨j, hj, B, -⟩
        · have := (B.1 1 (by decide)).1; rwa [lev 1 (by decide)] at this
        · obtain ⟨g, hg, hgj⟩ := pd_other hj
          have := (B.1 g hg hgj).1; rwa [lev g (pd_fo hg).1] at this
      intro f hf; rw [lev f hf]; linarith [k3.2]
    · exact hL.1
  have near : ∀ p, Ld p → ¬ Far r p s := fun p hp hZ => by
    have Lp := I.lead p hp
    rcases h' with ⟨X, hX⟩ | ⟨hL, -⟩
    · have h1 : ∀ q, Ld q → ox r s q ≤ 2 / 5 ∧ (plc r 1 0 s q).2 = -(5 / 2) + ox r s q / 4 := fun q hq => by
        obtain ⟨⟨-, h1⟩, h2⟩ := hX.2.1 _ _ (lds O s hq)
        have h3 := hX.1 _ (inn O s (by decide : Fo 1))
        rw [pl 1 (by decide)] at h3
        rw [← h3] at h2; exact ⟨h1, h2⟩
      obtain ⟨a1, a2⟩ := h1 p hp
      have a3 := Lp.out
      rcases hZ with ⟨h, -⟩ | h | ⟨h, -⟩ | h
      · linarith
      · linarith
      · linarith
      · refine O.no_wait hsT ⟨-(12 / 5), fun b q hq => ?_, fun f hf => ?_⟩
        · obtain ⟨hq', rfl⟩ := (leads_iff (cel O s)).1 hq
          obtain ⟨b1, b2⟩ := h1 q hq'
          have e : ox r s q = 2 / 5 := le_antisymm b1 (h q hq').1
          rw [e] at b2
          exact ⟨e, by rw [b2]; norm_num⟩
        · rw [pl f ((fo_inner (cel O s)).1 hf)]; norm_num
    · have h1 := hL.2 p hp
      have h2 : ox r s p = 0 := by unfold ox; rw [h1]; exact offs_base (bs_ne p)
      rcases hZ with ⟨h, -⟩ | h | ⟨h, -⟩ | h
      · rw [h1] at h; norm_num at h
      · rw [h1] at h; norm_num at h
      · rw [h2] at h; norm_num at h
      · have := (h p hp).1; rw [h2] at this; norm_num at this
  have ta : ∀ f, Fo f → (tgt r 1 0 s f).2 = -(5 / 2) := fun f hf => by
    have le : (tgt r 1 0 s f).2 ≤ -(5 / 2) := by
      rcases fo_or hf with ⟨h1, -⟩ | ⟨h1, -⟩
      · rcases I.foll with ⟨-, h2, -⟩ | ⟨j, -, -, h2, h3, -⟩
        · exact (h2 f h1).le
        · by_cases hfj : f = j
          · rw [hfj]; exact h3.2
          · exact (h2 f h1 hfj).le
      · exact (I.kk f h1).2
    exact le_antisymm le (not_lt.1 fun h1 => near _ (chief_ld f).1 (I.tt f hf (pl f hf) h1))
  exact flat_ends O hH hN hJ (fun f hf => ⟨pl f hf, ta f hf⟩) I.lead h' hE

/-- One event of a leader in the calm. -/
theorem Inv.lead_next (I : Inv r t) (O : Op r T) (ht : t ≤ T) (C : Calm r t) (hp : Ld p) :
    Lead r p (t + 1) ∧ ((plc r 1 0 t p).2 ≤ -(5 / 2) → (plc r 1 0 (t + 1) p).2 ≤ -(5 / 2)) ∧
      (((plc r 1 0 t (third p)).2 = -(5 / 2) ∨ ¬ ∀ j, Pd j → (tgt r 1 0 t j).2 = -(5 / 2)) → Far r p t → Far r p (t + 1)) := by
  have hc := cel O t
  have hW := O.no_wait ht
  obtain ⟨hH, hL⟩ := C
  -- what a look does to a leader
  have key : ∀ q, Ld q → (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ ox r (t + 1) q = ox r t q + β * (oy r t q - ox r t q) ∧ (plc r 1 0 (t + 1) q).2 = (plc r 1 0 t q).2 + β * ((tgt r 1 0 t q).2 - (plc r 1 0 t q).2) ∧
      oy r (t + 1) q = oy r t q ∧ (tgt r 1 0 (t + 1) q).2 = (tgt r 1 0 t q).2) ∨
      ((ox r (t + 1) q = ox r t q ∧ (plc r 1 0 (t + 1) q).2 = (plc r 1 0 t q).2 ∧ min (2 / 5) (ox r t q) ≤ oy r (t + 1) q ∧ (tgt r 1 0 (t + 1) q).2 ≤ (plc r 1 0 t q).2) ∧
        ((((∀ p, Ld p → ox r t p = 0) ∧ (((plc r 1 0 t (third q)).2 = -(5 / 2) ∨ ¬ ∀ j, Pd j → (tgt r 1 0 t j).2 = -(5 / 2)) → -(3 / 2) ≤ (plc r 1 0 t q).2 → -(3 / 2) ≤ (tgt r 1 0 (t + 1) q).2)) ∨
          ((-(3 / 2) ≤ (plc r 1 0 t q).2 → -(3 / 2) ≤ (tgt r 1 0 (t + 1) q).2 ∨ (2 / 5 < ox r t q ∧ 2 / 5 < oy r (t + 1) q) ∨ ∀ p, Ld p → 2 / 5 ≤ ox r t p) ∧
            (2 / 5 < ox r t q → 2 / 5 < oy r (t + 1) q ∨ (plc r 1 0 t q).2 < -(5 / 2)))))) := fun q hq => by
    rcases lead_ev O t hq with h | ⟨-, -, e1, e2, hT, bad⟩
    · exact .inl h
    right
    by_cases hS : Snd hue (plc r 1 0 t) q
    · obtain ⟨h1, tm⟩ := snd_team O hS
      have h0 : ∀ p, Ld p → ox r t p = 0 := fun p hp => le_antisymm (h1 p hp) (I.lead p hp).out
      rcases I.foll with ⟨B, hy, -⟩ | ⟨j, hj, B, -⟩
      · rcases good_band hc tm hq hT (home_of O h0) hW B hS with h | ⟨z1, z2, z3⟩
        · exact absurd h (hL q hq hS)
        · have y0 : oy r (t + 1) q = 0 := by unfold oy; rw [z1]; exact offs_base (bs_ne q)
          refine ⟨⟨e1, e2, ?_, z2⟩, .inl ⟨h0, fun h => z3 (h.resolve_right fun h => h hy)⟩⟩
          rw [y0, h0 q hq]; exact min_le_right _ _
      · exact absurd (good_bent hc tm hq (home_of O h0) hj B hS) (hL q hq hS)
    · obtain ⟨m1, m2⟩ := bad hH hS
      refine ⟨⟨e1, e2, m1, m2⟩, .inr ⟨fun hi => ?_, fun hi => ?_⟩⟩
      · have k3 := (I.kd (k := 3) (by decide)).2
        rcases SevenLastDown.high_look (R := 0) five8 (lds O t hq) (bs_ne q) hT hW hH hS (inn O t (by decide : Fo 3)) (by linarith) (by linarith) with h | h | ⟨h, β, j, hne, hj, h', -⟩
        · left; linarith
        · exact .inr (.inl h)
        · refine .inr (.inr fun p hp => ?_)
          by_cases hpq : p = q
          · subst hpq; exact h.ge
          · obtain ⟨hj1, rfl⟩ := (leads_iff hc).1 hj
            have e : p = j := by
              have hjq : j ≠ q := fun h => hne (by rw [h])
              revert hj1 hp hq hpq hjq; clear * -; revert p q j; decide
            subst e; exact h'.ge
      · rcases SevenLastDown.far_look five8 (lds O t hq) (bs_ne q) hT hW hH (inn O t (by decide : Fo 3)) hi with h | h
        · exact .inl h
        · exact .inr (by linarith [(I.kd (k := 3) (by decide)).2])
  have Lp := I.lead p hp
  have l1 := Lp.out
  have l2 := Lp.out'
  have l3 := Lp.aim
  have l4 := Lp.down
  have l5 := Lp.top
  refine ⟨?_, ?_, ?_⟩
  · rcases key p hp with ⟨β, b0, b1, e1, e2, e3, e4⟩ | ⟨⟨e1, e2, m1, m2⟩, -⟩
    · refine ⟨by rw [e1]; exact mix_up b0 b1 l1 l2, ?_, by rw [e2, e4]; nlinarith, by rw [e2]; exact mix_dn b0 b1 l5 (l4.trans l5)⟩
      rw [e1, e3]
      rcases min_le_iff.1 l3 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (mix_dn b0 b1 h le_rfl)
    · exact ⟨by rw [e1]; exact l1, by rw [e1]; exact m1, by rw [e2]; exact m2, by rw [e2]; exact l5⟩
  · intro h
    rcases key p hp with ⟨β, b0, b1, -, e2, -⟩ | ⟨⟨-, e2, -⟩, -⟩
    · rw [e2]; exact mix_dn b0 b1 h (l4.trans h)
    · rw [e2]; exact h
  · intro hcond hZ
    have two : (∀ q, Ld q → 2 / 5 ≤ ox r t q) → ∀ q, Ld q → 2 / 5 ≤ ox r (t + 1) q ∧ 2 / 5 ≤ oy r (t + 1) q := fun h q hq => by
      have h1 := h q hq
      have h2 : 2 / 5 ≤ oy r t q := by have := (I.lead q hq).aim; rwa [min_eq_left h1] at this
      rcases key q hq with ⟨β, b0, b1, e1, -, e3, -⟩ | ⟨⟨e1, -, m1, -⟩, -⟩
      · rw [e1, e3]; exact ⟨mix_up b0 b1 h1 h2, h2⟩
      · rw [min_eq_left h1] at m1; rw [e1]; exact ⟨h1, m1⟩
    rcases hZ with ⟨z1, z2⟩ | z1 | ⟨z1, z2⟩ | z
    · rcases key p hp with ⟨β, b0, b1, -, e2, -, e4⟩ | ⟨⟨e1, e2, -⟩, ⟨-, h⟩ | ⟨h, -⟩⟩
      · left; rw [e2, e4]; exact ⟨mix_up b0 b1 z1 z2, z2⟩
      · left; rw [e2]; exact ⟨z1, h hcond z1⟩
      · rcases h z1 with h | ⟨h, h'⟩ | h
        · left; rw [e2]; exact ⟨z1, h⟩
        · right; right; left; rw [e1]; exact ⟨h, h'⟩
        · right; right; right; exact two h
    · right; left
      rcases key p hp with ⟨β, b0, b1, -, e2, -⟩ | ⟨⟨-, e2, -⟩, -⟩
      · rw [e2]; exact mix_dn' b0 b1 z1 (l4.trans_lt z1)
      · rw [e2]; exact z1
    · rcases key p hp with ⟨β, b0, b1, e1, -, e3, -⟩ | ⟨⟨e1, e2, -⟩, ⟨h, -⟩ | ⟨-, h⟩⟩
      · right; right; left; rw [e1, e3]; exact ⟨mix_up' b0 b1 z1 z2, z2⟩
      · rw [h p hp] at z1; norm_num at z1
      · rcases h z1 with h | h
        · right; right; left; rw [e1]; exact ⟨z1, h⟩
        · right; left; rw [e2]; exact h
    · right; right; right; exact two fun q hq => (z q hq).1

/-- **The invariant lasts as long as the calm.** -/
theorem Inv.next (I : Inv r t) (O : Op r T) (ht : t ≤ T) (C : Calm r t) : Inv r (t + 1) := by
  have L := fun p (hp : Ld p) => I.lead_next O ht C hp
  have ev := fun i (hi : Fo i) => foll_ev O ht hi fun p hp => (I.lead p hp).out
  have kx := fun k (hk : Kd k) => I.kd hk
  -- the followers
  have F : (Band (plc r 1 0 (t + 1)) ∧ (∀ j, Pd j → (tgt r 1 0 (t + 1) j).2 = -(5 / 2)) ∧
        ∀ k j, Kd k → Pd j → (plc r 1 0 (t + 1) j).2 - 5 / 4 ≤ (plc r 1 0 (t + 1) k).2 ∧ (plc r 1 0 (t + 1) j).2 - 5 / 4 ≤ (tgt r 1 0 (t + 1) k).2) ∨
      ∃ j₀, Pd j₀ ∧ Bent (plc r 1 0 (t + 1)) j₀ ∧ (∀ j, Pd j → j ≠ j₀ → (tgt r 1 0 (t + 1) j).2 = -(5 / 2)) ∧ (-(13 / 4) ≤ (tgt r 1 0 (t + 1) j₀).2 ∧ (tgt r 1 0 (t + 1) j₀).2 ≤ -(5 / 2)) ∧
        ∀ k, Kd k → -(11 / 4) ≤ (tgt r 1 0 (t + 1) k).2 := by
    rcases I.foll with ⟨⟨B1, B2⟩, hy, hk⟩ | ⟨j₀, h0, ⟨B1, B0, B2⟩, hy, hy0, hk⟩
    · by_cases hR : ∃ j, Pd j ∧ (tgt r 1 0 t j).2 = (plc r 1 0 t j).2 ∧ (plc r 1 0 (t + 1) j).2 = (plc r 1 0 t j).2 ∧ Reads (plc r 1 0 t) j (tgt r 1 0 (t + 1) j).2
      · -- `j` goes on from `-5/2`
        right
        obtain ⟨j, hj, e0, e1, Y, y1, y2, -, β, b0, b1, hv⟩ := hR
        rw [hy j hj] at e0
        have hjY := y2 j (.inr rfl)
        rw [← e0] at hjY hv
        obtain ⟨g, hg, hgj⟩ := pd_other hj
        have hY : Y = -(3 / 2) := by have := (B1 g hg).2; rw [y1 g hg hgj] at this; linarith [hjY.2]
        subst hY
        have oth : ∀ i, Pd i → i ≠ j → (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r 1 0 (t + 1) i).2 = -(3 / 2) + β * (-(5 / 2) - -(3 / 2))) ∧ (tgt r 1 0 (t + 1) i).2 = -(5 / 2) := fun i hi hij => by
          have h1 := y1 i hi hij
          have h2 := hy i hi
          rcases ev i (pd_fo hi).1 with ⟨β, b0, b1, e1, e2⟩ | ⟨e, -⟩
          · rw [h1, h2] at e1; rw [h2] at e2; exact ⟨⟨β, b0, b1, e1⟩, e2⟩
          · rw [h1, h2] at e; norm_num at e
        refine ⟨j, hj, ⟨fun i hi hij => ?_, by rw [e1, ← e0]; norm_num, fun k hk' => ?_⟩, fun i hi hij => (oth i hi hij).2, ?_, fun k hk' => ?_⟩
        · obtain ⟨⟨β, b0, b1, h⟩, -⟩ := oth i hi hij
          rw [h]; constructor <;> linarith
        · have h1 := y2 k (.inl hk')
          have h2 := hk k g hk' hg
          rw [y1 g hg hgj] at h2
          have h3 := (I.kk k hk').2
          rcases ev k (kd_fo hk').1 with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
          · rw [e1]; exact ⟨mix_up b0 b1 (by linarith) (by linarith [h2.2]), mix_dn b0 b1 (kx k hk').2 h3⟩
          · rw [e1]; exact ⟨by linarith, (kx k hk').2⟩
        · rcases hv with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv] <;> constructor <;> nlinarith
        · have h1 := y2 k (.inl hk')
          have h2 := hk k g hk' hg
          rw [y1 g hg hgj] at h2
          rcases ev k (kd_fo hk').1 with ⟨β, b0, b1, -, e2⟩ | ⟨-, -, e2 | ⟨⟨Y', z1, -⟩, -⟩⟩
          · rw [e2]; linarith [h2.2]
          · rw [e2]; linarith
          · exfalso
            have hkj : ∀ i, Pd i → i ≠ k := fun i hi h => by subst h; exact ((fo_or (kd_fo hk').1).resolve_left fun h => h.2.2 hk').2.2 hi
            have a1 := z1 j hj (hkj j hj)
            have a2 := z1 g hg (hkj g hg)
            rw [y1 g hg hgj] at a2
            rw [← e0] at a1; linarith
      · left
        push Not at hR
        have P : ∀ j, Pd j → (-(5 / 2) ≤ (plc r 1 0 (t + 1) j).2 ∧ (plc r 1 0 (t + 1) j).2 ≤ (plc r 1 0 t j).2) ∧ (tgt r 1 0 (t + 1) j).2 = -(5 / 2) := fun j hj => by
          have h1 := hy j hj
          have h2 := (B1 j hj).1
          rcases ev j (pd_fo hj).1 with ⟨β, b0, b1, e1, e2⟩ | ⟨e, e1, e2 | ⟨h, -⟩⟩
          · rw [e1, e2, h1]; exact ⟨⟨mix_up b0 b1 h2 le_rfl, mix_dn b0 b1 le_rfl h2⟩, rfl⟩
          · rw [e1, e2, ← e, h1]; exact ⟨⟨le_rfl, le_rfl⟩, rfl⟩
          · exact absurd h (hR j hj e e1)
        have K : ∀ k, Kd k → (∀ j, Pd j → (plc r 1 0 t j).2 - 5 / 4 ≤ (plc r 1 0 (t + 1) k).2 ∧ (plc r 1 0 t j).2 - 5 / 4 ≤ (tgt r 1 0 (t + 1) k).2) ∧
            -(15 / 4) ≤ (plc r 1 0 (t + 1) k).2 ∧ (plc r 1 0 (t + 1) k).2 ≤ -(5 / 2) := fun k hk' => by
          have hkj : ∀ i, Pd i → i ≠ k := fun i hi h => by subst h; exact ((fo_or (kd_fo hk').1).resolve_left fun h => h.2.2 hk').2.2 hi
          obtain ⟨a1, a2⟩ := B2 k hk'
          obtain ⟨a3, a4⟩ := I.kk k hk'
          rcases ev k (kd_fo hk').1 with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, e2⟩
          · rw [e1, e2]
            exact ⟨fun j hj => ⟨mix_up b0 b1 (hk k j hk' hj).1 (hk k j hk' hj).2, (hk k j hk' hj).2⟩, mix_up b0 b1 a1 a3, mix_dn b0 b1 a2 a4⟩
          · rw [e1]
            refine ⟨fun j hj => ⟨(hk k j hk' hj).1, ?_⟩, a1, a2⟩
            rcases e2 with e2 | ⟨⟨Y, z1, z2, -, β, b0, b1, hv⟩, -⟩
            · rw [e2]; exact (hk k j hk' hj).1
            · rw [z1 j hj (hkj j hj)]
              have z3 := z2 k (.inr rfl)
              rcases hv with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv] <;> nlinarith
        refine ⟨⟨fun j hj => ⟨(P j hj).1.1, (P j hj).1.2.trans (B1 j hj).2⟩, fun k hk' => (K k hk').2⟩, fun j hj => (P j hj).2, fun k j hk' hj => ?_⟩
        have h1 := (P j hj).1.2
        have h2 := (K k hk').1 j hj
        constructor <;> linarith [h2.1, h2.2]
    · right
      obtain ⟨g, hg, hgj⟩ := pd_other h0
      refine ⟨j₀, h0, ⟨fun j hj hjj => ?_, ?_, fun k hk' => ?_⟩, fun j hj hjj => ?_, ?_, fun k hk' => ?_⟩
      · obtain ⟨b1', b2'⟩ := B1 j hj hjj
        rcases ev j (pd_fo hj).1 with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
        · rw [e1, hy j hj hjj]; exact ⟨mix_up b0 b1 b1' le_rfl, mix_dn b0 b1 b2' (by norm_num)⟩
        · rw [e1]; exact ⟨b1', b2'⟩
      · rcases ev j₀ (pd_fo h0).1 with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
        · rw [e1]; exact ⟨mix_up b0 b1 B0.1 hy0.1, mix_dn b0 b1 B0.2 hy0.2⟩
        · rw [e1]; exact B0
      · rcases ev k (kd_fo hk').1 with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
        · rw [e1]; exact ⟨mix_up b0 b1 (B2 k hk').1 (hk k hk'), mix_dn b0 b1 (B2 k hk').2 (I.kk k hk').2⟩
        · rw [e1]; exact B2 k hk'
      · rcases ev j (pd_fo hj).1 with ⟨β, b0, b1, -, e2⟩ | ⟨e, -, e2 | ⟨⟨Y, z1, z2, -⟩, -⟩⟩
        · rw [e2]; exact hy j hj hjj
        · rw [e2, ← e]; exact hy j hj hjj
        · exfalso
          have a1 := z1 j₀ h0 (Ne.symm hjj)
          have a2 := (z2 j (.inr rfl)).2
          rw [← e, hy j hj hjj] at a2; linarith [B0.2]
      · rcases ev j₀ (pd_fo h0).1 with ⟨β, b0, b1, -, e2⟩ | ⟨e, -, e2 | ⟨⟨Y, z1, z2, -, β, b0, b1, hv⟩, -⟩⟩
        · rw [e2]; exact hy0
        · rw [e2]; exact B0
        · have a1 := z1 g hg hgj
          have a2 := B1 g hg hgj
          rw [a1] at a2
          have a3 := z2 3 (.inl (by decide))
          have a4 := (B2 3 (by decide)).1
          have a5 := z2 j₀ (.inr rfl)
          rcases hv with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv]
          · exact ⟨mix_up b0 b1 B0.1 (by linarith), mix_dn b0 b1 B0.2 (by linarith)⟩
          · exact ⟨mix_up b0 b1 B0.1 (by linarith), mix_dn b0 b1 B0.2 (by linarith)⟩
      · rcases ev k (kd_fo hk').1 with ⟨β, b0, b1, -, e2⟩ | ⟨-, -, e2 | ⟨⟨Y, z1, z2, -⟩, -⟩⟩
        · rw [e2]; exact hk k hk'
        · rw [e2]; exact (B2 k hk').1
        · exfalso
          have hkj : j₀ ≠ k := fun h => by subst h; exact ((fo_or (kd_fo hk').1).resolve_left fun h => h.2.2 hk').2.2 h0
          have a1 := z1 j₀ h0 hkj
          have a2 := (z2 k (.inr rfl)).2
          linarith [B0.2, (B2 k hk').1]
  -- a follower that goes on from `-5/2`
  have on : ∀ f, Fo f → (tgt r 1 0 t f).2 = (plc r 1 0 t f).2 → (plc r 1 0 t f).2 = -(5 / 2) → (tgt r 1 0 (t + 1) f).2 < -(5 / 2) → Reads (plc r 1 0 t) f (tgt r 1 0 (t + 1) f).2 →
      Far r (chief f) t ∧ (plc r 1 0 t (third f)).2 = -(5 / 2) := fun f hf e hx hlt ⟨Y, z1, z2, z3, β, b0, b1, hv⟩ => by
    have a1 := (z2 f (.inr rfl)).2
    rw [hx] at a1
    have hY : Y = -(3 / 2) := by
      obtain ⟨g, hg, hgf⟩ : ∃ g, Pd g ∧ g ≠ f := by
        by_cases h : f = 1
        · subst h; exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, fun h' => h h'.symm⟩
      have a2 := z1 g hg hgf
      have a3 : (plc r 1 0 t g).2 ≤ -(3 / 2) := by
        rcases I.foll with ⟨⟨B1, -⟩, -⟩ | ⟨j, -, ⟨B1, B0, -⟩, -⟩
        · exact (B1 g hg).2
        · by_cases hgj : g = j
          · rw [hgj]; linarith [B0.2]
          · exact (B1 g hg hgj).2
      linarith
    subst hY
    have k3 : (plc r 1 0 t (third f)).2 = -(5 / 2) := by
      by_cases h : third f = f
      · rw [h]; exact hx
      · rw [z3 h]; norm_num
    refine ⟨?_, k3⟩
    have ne : (plc r 1 0 t (chief f)).2 ≠ -(5 / 2) := by
      rcases hv with ⟨-, h⟩ | ⟨hv, -⟩
      · intro h'; apply h; rw [h']; norm_num
      · exfalso; rw [hv, hx] at hlt; linarith
    have hk := (chief_ld f).2.1
    have := I.g _ hk k3
    rw [(chief_ld f).2.2.2.1] at this
    rcases this with h | h
    · exact .inr (.inl (lt_of_le_of_ne h ne))
    · exact h
  have c3 : ∀ {k}, Kd k → third (chief k) = k := fun hk => (chief_ld _).2.2.2.2.trans (third_of hk)
  refine ⟨F, fun k hk => ?_, fun p hp => (L p hp).1, fun k hk hx => ?_, fun k hk hx hy => ?_, fun f hf hx hy => ?_⟩
  · obtain ⟨a1, a2⟩ := I.kk k hk
    obtain ⟨a3, a4⟩ := kx k hk
    rcases ev k (kd_fo hk).1 with ⟨β, b0, b1, -, e2⟩ | ⟨-, -, e2 | ⟨⟨Y, z1, z2, -, β, b0, b1, hv⟩, -⟩⟩
    · rw [e2]; exact ⟨a1, a2⟩
    · rw [e2]; exact ⟨a3, a4⟩
    · have hY : -(5 / 2) ≤ Y ∧ Y ≤ -(3 / 2) := by
        have hkj : ∀ i, Pd i → i ≠ k := fun i hi h => by subst h; exact ((fo_or (kd_fo hk).1).resolve_left fun h => h.2.2 hk).2.2 hi
        rcases I.foll with ⟨⟨B1, -⟩, -⟩ | ⟨j, hj, ⟨B1, -⟩, -⟩
        · have := B1 1 (by decide); rwa [z1 1 (by decide) (hkj 1 (by decide))] at this
        · obtain ⟨g, hg, hgj⟩ := pd_other hj
          have := B1 g hg hgj; rwa [z1 g hg (hkj g hg)] at this
      rcases hv with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv]
      · exact ⟨mix_up b0 b1 a3 (by linarith [hY.1]), mix_dn b0 b1 a4 (by linarith [hY.2])⟩
      · exact ⟨mix_up b0 b1 a3 (by linarith [hY.1]), mix_dn b0 b1 a4 (by linarith [hY.2])⟩
  · obtain ⟨-, l2, l3⟩ := L _ (chief_ld k).1
    rw [c3 hk] at l3
    have a2 := (I.kk k hk).2
    have a4 := (kx k hk).2
    by_cases h : (plc r 1 0 t k).2 = -(5 / 2)
    · exact (I.g k hk h).imp l2 (l3 (.inl h))
    · left
      apply l2
      refine I.rr k hk h ?_
      rcases ev k (kd_fo hk).1 with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
      · by_contra h'
        have := mix_dn' b0 b1 (lt_of_le_of_ne a4 h) (lt_of_le_of_ne a2 h')
        rw [← e1, hx] at this; exact lt_irrefl _ this
      · rw [e1] at hx; exact absurd hx h
  · have l2 := (L _ (chief_ld k).1).2.1
    apply l2
    have a4 := (kx k hk).2
    rcases ev k (kd_fo hk).1 with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, e2 | ⟨⟨Y, z1, z2, -, β, b0, b1, hv⟩, -⟩⟩
    · rw [e2] at hy
      refine I.rr k hk (fun h => hx ?_) hy
      rw [e1, h, hy]; ring
    · rw [e1] at hx; rw [e2] at hy; exact absurd hy hx
    · rw [e1] at hx
      have lt := lt_of_le_of_ne a4 hx
      have a5 := (z2 k (.inr rfl)).2
      have hY : Y ≤ -(3 / 2) := by
        have hkj : ∀ i, Pd i → i ≠ k := fun i hi h => by subst h; exact ((fo_or (kd_fo hk).1).resolve_left fun h => h.2.2 hk).2.2 hi
        rcases I.foll with ⟨⟨B1, -⟩, -⟩ | ⟨j, hj, ⟨B1, -⟩, -⟩
        · have := (B1 1 (by decide)).2; rwa [z1 1 (by decide) (hkj 1 (by decide))] at this
        · obtain ⟨g, hg, hgj⟩ := pd_other hj
          have := (B1 g hg hgj).2; rwa [z1 g hg (hkj g hg)] at this
      rcases hv with ⟨hv, -⟩ | ⟨hv, e⟩ <;> rw [hv] at hy
      · have := mix_dn' b0 b1 lt (show Y - 5 / 4 < -(5 / 2) by linarith)
        rw [hy] at this; exact absurd this (lt_irrefl _)
      · rw [e]; linarith
  · have l3 := (L _ (chief_ld f).1).2.2
    rw [(chief_ld f).2.2.2.2] at l3
    have le : (plc r 1 0 t f).2 ≤ -(5 / 2) ∨ (tgt r 1 0 t f).2 = -(5 / 2) := by
      rcases fo_or hf with ⟨h1, -⟩ | ⟨h1, -⟩
      · rcases I.foll with ⟨-, h2, -⟩ | ⟨j, -, ⟨-, B0, -⟩, h2, -⟩
        · exact .inr (h2 f h1)
        · by_cases hfj : f = j
          · rw [hfj]; exact .inl B0.2
          · exact .inr (h2 f h1 hfj)
      · exact .inl (kx f h1).2
    rcases ev f hf with ⟨β, b0, b1, e1, e2⟩ | ⟨e, e1, e2 | ⟨h, -⟩⟩
    · rw [e2] at hy
      have le := le.resolve_right hy.ne
      have hx' : (plc r 1 0 t f).2 = -(5 / 2) := by
        by_contra h
        have := mix_dn' b0 b1 (lt_of_le_of_ne le h) hy
        rw [← e1, hx] at this; exact lt_irrefl _ this
      refine l3 ?_ (I.tt f hf hx' hy)
      rcases fo_or hf with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact .inr fun h => by rw [h f h1] at hy; exact lt_irrefl _ hy
      · left; rw [third_of h1]; exact hx'
    · rw [e1] at hx; rw [e2, hx] at hy; exact absurd hy (lt_irrefl _)
    · rw [e1] at hx
      obtain ⟨h1, h2⟩ := on f hf e hx hy h
      exact l3 (.inl h2) h1

/-! ## The end -/

/-- Epochs that are enough from the state `late`. -/
def afterEpochs (J N S : ℕ) : ℕ := 1 + (1 + ((SevenLastAloneAfter.darkEpochs J N + SevenHaltSix.haltEpochs J N S + (N + 3)) + goneEpochs J N))

theorem three_fo : Fo 3 := by decide
theorem three_hue : hue 3 = hue 7 ∧ hue 3 = hue 0 := by decide

theorem not_both {j k : Fin 8} (hj : Pd j) (hk : Kd k) : j ≠ k := fun h => by
  subst h; exact ((fo_or (kd_fo hk).1).resolve_left fun h => h.2.2 hk).2.2 hj

theorem Inv.aims (I : Inv r t) (hf : Fo f) : (tgt r 1 0 t f).2 ≤ -(5 / 2) := by
  rcases fo_or hf with ⟨h1, -⟩ | ⟨h1, -⟩
  · rcases I.foll with ⟨-, h2, -⟩ | ⟨j, -, -, h2, h3, -⟩
    · exact (h2 f h1).le
    · by_cases hfj : f = j
      · rw [hfj]; exact h3.2
      · exact (h2 f h1 hfj).le
  · exact (I.kk f h1).2

theorem Inv.low (I : Inv r t) (hf : Fo f) : -(15 / 4) ≤ (plc r 1 0 t f).2 := by
  rcases fo_or hf with ⟨h1, -⟩ | ⟨h1, -⟩
  · rcases I.foll with ⟨⟨B1, -⟩, -⟩ | ⟨j, -, ⟨B1, B0, -⟩, -⟩
    · linarith [(B1 f h1).1]
    · by_cases hfj : f = j
      · rw [hfj]; linarith [B0.1]
      · linarith [(B1 f h1 hfj).1]
  · exact (I.kd h1).1

/-- **When all followers are at `-5/2` or lower**, a look changes the target only of `3` and `4`, and only if both are on `-7/2` or lower; the new target is there too. -/
theorem Inv.quiet (I : Inv r t) (O : Op r T) (ht : t ≤ T) (dn : ∀ f, Fo f → (plc r 1 0 t f).2 ≤ -(5 / 2)) (hi : Fo i) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r 1 0 (t + 1) i).2 = (plc r 1 0 t i).2 + β * ((tgt r 1 0 t i).2 - (plc r 1 0 t i).2) ∧ (tgt r 1 0 (t + 1) i).2 = (tgt r 1 0 t i).2) ∨
    ((tgt r 1 0 t i).2 = (plc r 1 0 t i).2 ∧ (plc r 1 0 (t + 1) i).2 = (plc r 1 0 t i).2 ∧
      ((tgt r 1 0 (t + 1) i).2 = (plc r 1 0 t i).2 ∨ (Kd i ∧ (plc r 1 0 t i).2 ≤ -(7 / 2) ∧ (tgt r 1 0 (t + 1) i).2 ≤ -(7 / 2)))) := by
  rcases foll_ev O ht hi fun p hp => (I.lead p hp).out with h | ⟨e, e1, h | ⟨⟨Y, z1, z2, -, β, b0, b1, hv⟩, -⟩⟩
  · exact .inl h
  · exact .inr ⟨e, e1, .inl h⟩
  · refine .inr ⟨e, e1, .inr ?_⟩
    have a1 := (z2 i (.inr rfl)).2
    have hY : Y ≤ -(5 / 2) := by
      by_cases h : i = 1
      · subst h; rw [← z1 2 (by decide) (by decide)]; exact dn 2 (by decide)
      · rw [← z1 1 (by decide) (Ne.symm h)]; exact dn 1 (by decide)
    have a2 : (plc r 1 0 t i).2 ≤ -(7 / 2) := by linarith
    refine ⟨?_, a2, ?_⟩
    · rcases fo_or hi with ⟨h1, -⟩ | ⟨h1, -⟩
      · exfalso
        rcases I.foll with ⟨⟨B1, -⟩, -⟩ | ⟨j, hj, ⟨-, -, B2⟩, -⟩
        · linarith [(B1 i h1).1]
        · have := (B2 3 (by decide)).1
          linarith [(z2 3 (.inl (by decide))).2]
      · exact h1
    · rcases hv with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv] <;> exact mix_dn b0 b1 a2 (by linarith)

/-- **From the invariant the start is over in time.** -/
theorem Inv.ends (I : Inv r s) (O : Op r T) (hH : Low r 1 0 H 7 0) (hN : H + 21 + 2 * δ ≤ N * δ) (hJ : H + 26 ≤ J * δ)
    (hE : r.EpochsBetween (afterEpochs J N (SevenStartEnds.size δ (SevenNotRich.team five8 hue twice x₀ h₀).1)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E₁, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨m, ⟨m', E₂, hm⟩, hE⟩ := epochs_add 1 hE
  have hm : m' ≤ m := hm
  obtain ⟨T', E₃, E₄⟩ := epochs_add _ hE
  have hT := epochs_le E₄
  have hmT := epochs_le E₃
  have su : s ≤ u' := E₁.1
  have um : u ≤ m' := E₂.1
  have calm : ∀ {τ}, τ ≤ T' → Inv r τ → Calm r τ := fun hτ I => by
    by_contra h; exact I.stops O hH hN hJ h (epochs_earlier hτ E₄)
  have inv : ∀ τ, s ≤ τ → τ ≤ T' → Inv r τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => I
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega) (calm (by omega) (ih (by omega)))
  have cal : ∀ τ, s ≤ τ → τ ≤ T' → Calm r τ := fun τ h1 h2 => calm h2 (inv τ h1 h2)
  -- after one epoch all followers are at `-5/2` or lower
  have dn : ∀ τ, u ≤ τ → τ ≤ T' → ∀ f, Fo f → (plc r 1 0 τ f).2 ≤ -(5 / 2) := by
    intro τ h1 h2 f hf
    obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E₁ f
    have vτ : v ≤ τ := by omega
    induction τ, vτ using Nat.le_induction with
    | base => rw [v3]; exact I.aims hf
    | succ τ hτ ih =>
      have key : ∀ τ, v ≤ τ → τ ≤ T' → (plc r 1 0 τ f).2 ≤ -(5 / 2) := by
        intro τ hτ
        induction τ, hτ using Nat.le_induction with
        | base => intro _; rw [v3]; exact I.aims hf
        | succ τ hτ ih =>
          intro h
          rcases D.one τ f with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
          · rw [e1, SevenOver.part_snd]; exact mix_dn b0 b1 (ih (by omega)) ((inv τ (by omega) (by omega)).aims hf)
          · rw [e1]; exact ih (by omega)
      exact key _ (by omega) h2
  have qu := fun τ (h1 : u ≤ τ) (h2 : τ ≤ T') i (hi : Fo i) => (inv τ (by omega) h2).quiet O (h2.trans hT) (dn τ h1 h2) hi
  -- a follower at rest above `-7/2`, or not one of `3` and `4`, stays at rest
  have rest : ∀ i, Fo i → ∀ v, u ≤ v → (tgt r 1 0 v i).2 = (plc r 1 0 v i).2 → (Kd i → -(7 / 2) < (plc r 1 0 v i).2) →
      ∀ τ, v ≤ τ → τ ≤ T' → (plc r 1 0 τ i).2 = (plc r 1 0 v i).2 ∧ (tgt r 1 0 τ i).2 = (plc r 1 0 v i).2 := by
    intro i hi v hv h0 hk τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, h0⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases qu τ (by omega) (by omega) i hi with ⟨β, -, -, e1, e2⟩ | ⟨-, e1, e2 | ⟨h1, h2, -⟩⟩
      · rw [e1, e2, i1, i2]; exact ⟨by ring, rfl⟩
      · rw [e1, e2, i1]; exact ⟨rfl, rfl⟩
      · rw [i1] at h2; exact absurd (hk h1) (not_lt.2 h2)
  -- the four followers rest from `m` on
  have restP : ∀ j, Pd j → (tgt r 1 0 m j).2 = (plc r 1 0 m j).2 := fun j hj => by
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E₂ j
    obtain ⟨h1, h2⟩ := rest j (pd_fo hj).1 v v1 (by rw [v3, v4]) (fun h => absurd rfl (not_both hj h)) m (by omega) hmT
    rw [h1, h2]
  have restK : ∀ k, Kd k → (tgt r 1 0 m k).2 = (plc r 1 0 m k).2 ∨ ((plc r 1 0 m k).2 ≤ -(7 / 2) ∧ (tgt r 1 0 m k).2 ≤ -(7 / 2)) := fun k hk => by
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E₂ k
    have key : ∀ τ, v ≤ τ → τ ≤ T' → (tgt r 1 0 τ k).2 = (plc r 1 0 τ k).2 ∨ ((plc r 1 0 τ k).2 ≤ -(7 / 2) ∧ (tgt r 1 0 τ k).2 ≤ -(7 / 2)) := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => .inl (by rw [v3, v4])
      | succ τ hτ ih =>
        intro h
        rcases qu τ (by omega) (by omega) k (kd_fo hk).1 with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, e2 | ⟨-, h2, h3⟩⟩
        · rw [e1, e2]
          rcases ih (by omega) with h | ⟨h1, h2⟩
          · left; rw [h]; ring
          · exact .inr ⟨mix_dn b0 b1 h1 h2, h2⟩
        · left; rw [e1, e2]
        · right; rw [e1]; exact ⟨h2, h3⟩
    exact key m (by omega) hmT
  have h0H := hH.1
  -- a follower at rest and no good view: dark
  have dark : ∀ k, Fo k → (∀ τ, m ≤ τ → τ ≤ T' → (plc r 1 0 τ k).2 = (plc r 1 0 m k).2 ∧ (tgt r 1 0 τ k).2 = (plc r 1 0 m k).2) →
      (∀ τ, m ≤ τ → τ ≤ T' → Snd hue (plc r 1 0 τ) 0 → Level (plc r 1 0 τ)) → False := fun k hk hr hs => by
    have Lp := (inv m (by omega) hmT).lead 0 (.inl rfl)
    obtain ⟨u, h1, h2⟩ := dark_ends (s := m) (T := T') (p := 0) (k := k) (F := -(15 / 4)) (y := (plc r 1 0 m k).2) D O.frame hH hN hJ (.inl rfl) hk
      ⟨fun τ a b => (cal τ (by omega) b).1, fun τ a b hS => (cal τ (by omega) b).2 0 (.inl rfl) hS (hs τ a b hS),
        fun τ a b i hi => (inv τ (by omega) b).low ((fo_inner (cel O τ)).1 hi), hr⟩
      (by have := Lp.top; have := Lp.down; constructor <;> linarith) (epochs_fewer E₃ (by omega))
    exact O.opn u (h1.trans hT) h2
  have hom : ∀ τ, s ≤ τ → τ ≤ T' → ∀ {q}, Snd hue (plc r 1 0 τ) q → Team (plc r 1 0 τ) hue (Equiv.refl _) ∧ ∀ β p, Leads (plc r 1 0 τ) β p → (plc r 1 0 τ p).1 = β := fun τ a b q hS => by
    obtain ⟨h1, tm⟩ := snd_team O hS
    exact ⟨tm, home_of O fun p hp => le_antisymm (h1 p hp) ((inv τ a b).lead p hp).out⟩
  by_cases hj : ∃ j, Pd j ∧ (plc r 1 0 m j).2 ≠ -(5 / 2)
  · -- one of the four has gone on
    obtain ⟨j, hj, hne⟩ := hj
    have R := rest j (pd_fo hj).1 m (by omega) (restP j hj) fun h => absurd rfl (not_both hj h)
    refine dark j (pd_fo hj).1 R fun τ a b hS => ?_
    obtain ⟨tm, ho⟩ := hom τ (by omega) b hS
    rcases (inv τ (by omega) b).foll with ⟨⟨B1, -⟩, -⟩ | ⟨j₀, h0, B, -⟩
    · exact absurd (le_antisymm (dn τ (by omega) b j (pd_fo hj).1) (B1 j hj).1) (by rw [(R τ a b).1]; exact hne)
    · exact good_bent (cel O τ) tm (.inl rfl) ho h0 B hS
  push Not at hj
  have fourP : ∀ τ, m ≤ τ → τ ≤ T' → ∀ j, Pd j → (plc r 1 0 τ j).2 = -(5 / 2) := fun τ a b j h => by
    rw [(rest j (pd_fo h).1 m (by omega) (restP j h) (fun h' => absurd rfl (not_both h h')) τ a b).1, hj j h]
  by_cases hk : ∃ k, Kd k ∧ -(7 / 2) < (plc r 1 0 m k).2
  · -- one of `3` and `4` rests too high
    obtain ⟨k, hk, hlt⟩ := hk
    have R := rest k (kd_fo hk).1 m (by omega) ((restK k hk).resolve_right fun h => by linarith [h.1]) fun _ => hlt
    refine dark k (kd_fo hk).1 R fun τ a b hS => ?_
    obtain ⟨tm, ho⟩ := hom τ (by omega) b hS
    exact good_apart (cel O τ) tm (.inl rfl) ho (fourP τ a b) hk (fun k hk => (inv τ (by omega) b).kd hk) (by rw [(R τ a b).1]; exact hlt) hS
  push Not at hk
  have hκ : ((palette hue).card : ℝ) = 2 := by rw [card8]; norm_num
  have n1 : H + 6 * ((palette hue).card : ℝ) + 9 + 2 * (δ / 1) ≤ N * (δ / 1) := by rw [hκ, div_one]; linarith
  have Im := inv m (by omega) hmT
  by_cases ho : ∃ p, Ld p ∧ 0 < oy r m p
  · -- a leader goes outside
    obtain ⟨p, hp, h⟩ := ho
    obtain ⟨m₁, ⟨m₂, E₅, h5⟩, E₆⟩ := epochs_add 1 (epochs_fewer E₃ (by omega : 1 + (N + 2) ≤ _))
    have h5 : m₂ ≤ m₁ := h5
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E₅ p
    have E₇ := epochs_earlier (by omega : v ≤ m₁) E₆
    have fin : (∃ u ≤ T', Over r 1 0 u) ∨ ∃ t, v ≤ t ∧ t ≤ T' ∧ ∃ H, HomeX (plc r 1 0 t) H := by
      have a1 : 0 < offs (bs p) (plc r 1 0 v p).1 ∧ 0 < offs (bs p) (tgt r 1 0 v p).1 := by rw [v3, v4]; exact ⟨h, h⟩
      rcases hp with rfl | rfl
      · rw [bs0] at a1; exact SevenLooseBreak.over_or_home D O.frame hH n1 a1 E₇
      · rw [bs7] at a1; exact SevenLooseBreak.over_or_home D.symm O.frame hH.symm n1 a1 E₇
    rcases fin with ⟨u, h1, h2⟩ | ⟨τ, h1, h2, h3⟩
    · exact O.opn u (h1.trans hT) h2
    · exact (cal τ (by omega) h2).1 h3
  · -- both leaders are at home: the final phase under `-1`
    push Not at ho
    have hy0 : ∀ p, Ld p → oy r m p = 0 := fun p hp => le_antisymm (ho p hp) (Im.lead p hp).out'
    have hx0 : ∀ p, Ld p → ox r m p = 0 := fun p hp => by
      have h1 := (Im.lead p hp).aim
      rw [hy0 p hp] at h1
      exact le_antisymm ((min_le_iff.1 h1).resolve_left (by norm_num)) (Im.lead p hp).out
    have hc := cel O m
    have fitK : ∀ k, Kd k → ∀ v : ℝ, -(1 / 4) ≤ v → v ≤ 0 → SevenHaltSix.Fit hue (plc r 1 0 m) k v := fun k hk v h1 h2 => by
      have hk' := kd_fo hk
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun h => ⟨bs (chief k), chief k, lds O m (chief_ld k).1, ⟨(inn O m hk'.1).foll, hk'.2.trans (ld_hue (chief_ld k).1).symm, fun g hg hgc => ?_⟩, ?_⟩⟩
      · have hg' : Fo g := (fo_inner hc).1 (inner_of (team_of O fun p hp => (hx0 p hp).le) hg)
        rw [bs_chief]
        exact near_own hc hk'.1 (((fo_or hg').resolve_left fun h => absurd (h.2.1.symm.trans (hgc.trans (ld_hue (chief_ld k).1))) (by decide)).1)
      · exact .inl ⟨lt_of_le_of_ne h2 h, (own_iff hc hk'.1 (chief_ld k).1).2 rfl⟩
    obtain ⟨u, h1, h2⟩ := SevenHaltSix.over_of_fit (t := m) (T := T') (Ξ := -1) (R := 1) (J := J) D (by show 6 ≤ 8; norm_num) O.frame hH n1
      (by show (1 : ℝ) + 3 * ((palette hue).card : ℝ) + 3 ≤ J * (δ / 1); rw [hκ, div_one]; linarith)
      (fun p hp => ⟨3, inn O 0 three_fo, hp.elim (fun h => h ▸ three_hue.1) fun h => h ▸ three_hue.2⟩)
      (fun β p hp => by
        obtain ⟨hp', rfl⟩ := (leads_iff hc).1 hp
        have Lp := Im.lead p hp'
        exact ⟨at_base (hx0 p hp'), SevenHaltSix.base_of_offs (bs_ne p) (hy0 p hp'), by linarith [Lp.down, Lp.top]⟩)
      (fun f hf => by
        have hf' := (fo_inner hc).1 hf
        have e : (tgt r 1 0 m f).2 - rowOf hue (-1) f = gap hue (tgt r 1 0 m) (-1) f := rfl
        show SevenHaltSix.Fit hue (plc r 1 0 m) f (gap hue (plc r 1 0 m) (-1) f) ∧ SevenHaltSix.Fit hue (plc r 1 0 m) f ((tgt r 1 0 m f).2 - rowOf hue (-1) f)
        rw [e]
        rcases fo_or hf' with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
        · rw [gap0 h2, gap0 h2, restP f h1, hj f h1]
          norm_num
          exact SevenHaltSix.Fit.zero
        · have a1 := Im.kd h1
          have a2 := Im.kk f h1
          have a3 := hk f h1
          have a4 : (tgt r 1 0 m f).2 ≤ -(7 / 2) := (restK f h1).elim (fun h => h ▸ a3) And.right
          rw [gap1 h2, gap1 h2]
          exact ⟨fitK f h1 _ (by linarith) (by linarith), fitK f h1 _ (by linarith) (by linarith)⟩)
      (epochs_fewer E₃ (by omega))
    exact O.opn u (h1.trans hT) h2

/-! ## From the state `late` -/

/-- **The state at the first last step has the invariant.** -/
theorem late_inv (ex : plc r 1 0 t = late) (ey : tgt r 1 0 t = late') : Inv r t := by
  have xP : ∀ j, Pd j → (late j).2 = -(3 / 2) := by rintro j (rfl | rfl | rfl | rfl) <;> rfl
  have xK : ∀ k, Kd k → (late k).2 = -(5 / 2) := by rintro k (rfl | rfl) <;> rfl
  have yF : ∀ j, Fo j → (late' j).2 = -(5 / 2) := fun j h => SevenLastManyRoot.late_tgt h
  have xL : ∀ p, Ld p → late p = (bs p, 0) ∧ late' p = (bs p, 0) := by
    rintro p (rfl | rfl)
    · rw [bs0]; exact ⟨rfl, rfl⟩
    · rw [bs7]; exact ⟨rfl, rfl⟩
  have oL : ∀ p, Ld p → ox r t p = 0 ∧ oy r t p = 0 := fun p hp => by
    unfold ox oy; rw [ex, ey, (xL p hp).1, (xL p hp).2]; exact ⟨offs_base (bs_ne p), offs_base (bs_ne p)⟩
  refine ⟨.inl ⟨⟨fun j hj => ?_, fun k hk => ?_⟩, fun j hj => ?_, fun k j hk hj => ?_⟩, fun k hk => ?_, fun p hp => ?_, fun k hk _ => ?_, fun k hk h => ?_, fun f hf _ h => ?_⟩
  · rw [ex, xP j hj]; norm_num
  · rw [ex, xK k hk]; norm_num
  · rw [ey]; exact yF j (pd_fo hj).1
  · rw [ex, ey, xP j hj, xK k hk, yF k (kd_fo hk).1]; norm_num
  · rw [ey, yF k (kd_fo hk).1]; norm_num
  · obtain ⟨h1, h2⟩ := oL p hp
    refine ⟨h1.ge, ?_, ?_, ?_⟩
    · rw [h1, h2]; exact min_le_right _ _
    · rw [ex, ey, (xL p hp).1, (xL p hp).2]
    · rw [ex, (xL p hp).1]
  · right; left
    rw [ex, ey, (xL _ (chief_ld k).1).1, (xL _ (chief_ld k).1).2]; norm_num
  · rw [ex, xK k hk] at h; exact absurd rfl h
  · rw [ey, yF f hf] at h; exact absurd h (lt_irrefl _)

/-- **From the state of `SevenLastManyRoot.root_reached` at `t` the start is over in time**, for every run that has it, in the fixed reading `plc r 1 0` with `IsFrame` as a hypothesis, and whatever the scheduler does after `t`. -/
theorem over_of_late (D : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0) (hF : IsFrame 8 1 0 (Finset.univ.image (SevenNotRich.team five8 hue twice x₀ h₀).1.start)) (hH : Low r 1 0 H 7 0)
    (hN : H + 21 + 2 * δ ≤ N * δ) (hJ : H + 26 ≤ J * δ) (ex : plc r 1 0 t = late) (ey : tgt r 1 0 t = late')
    (hE : r.EpochsBetween (afterEpochs J N (SevenStartEnds.size δ (SevenNotRich.team five8 hue twice x₀ h₀).1)) t T) : ∃ u ≤ T, Over r 1 0 u := by
  by_contra hno
  exact (late_inv ex ey).ends ⟨D, hF, fun u h1 h2 => hno ⟨u, h1, h2⟩⟩ hH hN hJ hE

/-- **As long as the invariant holds, a follower goes on only while both leaders are exactly on their base columns**: no call from a leader away from home is obeyed. -/
theorem Inv.goes_home (I : Inv r t) (O : Op r T) (ht : t ≤ T) (hi : Fo i) (hl : r.Looks t i) (hne : (tgt r 1 0 (t + 1) i).2 ≠ (plc r 1 0 t i).2) :
    ∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β := by
  obtain ⟨e0, e1, -⟩ := O.duo.look hl
  rcases foll_ev O ht hi fun p hp => (I.lead p hp).out with ⟨β, -, -, -, e2⟩ | ⟨-, -, h | ⟨-, h⟩⟩
  · exact absurd (e2.trans (by rw [e0])) hne
  · exact absurd h hne
  · exact home_of O h

section root

variable {r : Run five8 twice δ first first_cells}

/-- The two leaders of an admitted run from `first`, its frame, and the heights of `first`. -/
theorem first_duo (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) (SevenNotRich.team five8 hue twice first first_cells).1 r) :
    Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 ∧ IsFrame 8 1 0 (Finset.univ.image (SevenNotRich.team five8 hue twice first first_cells).1.start) ∧ Low r 1 0 1 7 0 := by
  obtain ⟨D₀, e0⟩ := SevenLooseRun.even_run odd8 two_hues hδ hr
  have e0 : plc r 1 0 0 = first := e0
  have D : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := 0) (b' := -(7 / 2)) (l' := 0) (by show Leads (plc r 1 0 0) _ _; rw [e0]; exact sideL.leads first_cells)
    have h1 := D₂.lead 0
    rw [e0] at h1
    rcases lead_or first_cells h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D₂
    · exact absurd rfl D₂.ne
  refine ⟨D, (SevenNotRich.framed_points five8 first_cells).isFrame, zero_le_one, fun g => ?_⟩
  obtain ⟨⟨t0, t1⟩, -⟩ := SevenLastManyRoot.stops
  have s1 := SevenLastHomeOld.nums.1.2
  have e7 : (first 7).2 = 1 / 2 := rfl
  have e0' : (first 0).2 = -SevenLastManyRoot.t₁ := rfl
  have low : -(1 / 5) ≤ (first g).2 := by
    by_cases h : Fo g
    · have : ∀ g, Fo g → (first g).2 = 0 := by
        intro g hg; fin_cases g
        · exact absurd rfl hg.1
        all_goals first | rfl | exact absurd rfl hg.2
      rw [this g h]; norm_num
    · rcases not_fo h with rfl | rfl
      · rw [e0']; linarith
      · rw [e7]; norm_num
  rw [e0, e7, e0']
  constructor <;> linarith

/-- **Every admitted run from the start `first` of `SevenLastManyRoot` that comes to the state `late` with the targets `late'` ends the start in time.**  The scheduler is free after `t`. -/
theorem over_after_root (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) (SevenNotRich.team five8 hue twice first first_cells).1 r) (hN : 22 + 2 * δ ≤ N * δ) (hJ : 27 ≤ J * δ)
    (ex : plc r 1 0 t = late) (ey : tgt r 1 0 t = late')
    (hE : r.EpochsBetween (afterEpochs J N (SevenStartEnds.size δ (SevenNotRich.team five8 hue twice first first_cells).1)) t T) : ∃ u ≤ T, Over r 1 0 u := by
  obtain ⟨D, hF, hH⟩ := first_duo hδ hr
  exact over_of_late D hF hH (by linarith) (by linarith) ex ey hE

/-- The same without numbers of epochs: such a run ends the start at some time. -/
theorem over_some_time (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) (SevenNotRich.team five8 hue twice first first_cells).1 r) (ex : plc r 1 0 t = late) (ey : tgt r 1 0 t = late') :
    ∃ u, Over r 1 0 u := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((22 + 2 * δ) / δ)
  obtain ⟨J, hJ⟩ := exists_nat_ge (27 / δ)
  obtain ⟨T, hE⟩ := epochs_exist hr.2.1 (afterEpochs J N (SevenStartEnds.size δ (SevenNotRich.team five8 hue twice first first_cells).1)) t
  obtain ⟨u, -, h⟩ := over_after_root hδ hr ((div_le_iff₀ hδ).1 hN) ((div_le_iff₀ hδ).1 hJ) ex ey hE
  exact ⟨u, h⟩

end root

/-- **The run of `SevenLastManyRoot.root_reached` is no counterexample**: its start is open up to its first last step `t`, where C1 holds, and it is over later. -/
theorem root_ends (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 twice δ first first_cells) (t : ℕ), EAdmitted (axesAt δ) (SevenNotRich.team five8 hue twice first first_cells).1 r ∧
    (∀ s ≤ t, ¬ Over r 1 0 s) ∧ SevenLooseInner.LastStep r 1 0 t ∧ (plc r 1 0 t = late ∧ tgt r 1 0 t = late') ∧ ∃ u, t < u ∧ Over r 1 0 u := by
  obtain ⟨r, t, ⟨hr, -⟩, ⟨no, -, hl⟩, ⟨ex, ey, -⟩, -⟩ := SevenLastManyRoot.root_reached hδ hδ'
  obtain ⟨u, hu⟩ := over_some_time hδ hr ex ey
  exact ⟨r, t, hr, no, hl, ⟨ex, ey⟩, u, not_le.1 fun h => no u h hu, hu⟩

end SevenLastManyAfter

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
