module

public import MobilityMatters.Survey.Separation.Async.SevenLastAloneAfter

/-!
# Even teams, `n ≥ 8`: case A2.1 is over in time

Hub task 7735, after 7727 (`SevenLastAloneAfter.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory
in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

Case A2.1 of `SevenLastAloneHigh.over_or_left_high`: at the first last step `t` a leader looks with a final view under `X`, all leaders are on their base columns with their targets, one follower `f` is
pending, the others rest and have one colour `a`, and the colour of `f` comes after `a`.  `SevenLastAloneAfter.over_or_served` ends the start or comes to a service with the level `R`, the row of `a` under
`X`, with `f` stopped on its row under `R`: either (i) this row is the old target of `f`, or (ii) `f` leaves it later.  **Here both are shown to be over in time, so case A2.1 disappears.**

## Results

1. **Case A2.1 is over in time** (`over_of_aloneAfter`), for every depth of the old target of `f`, so with (i) and (ii).
2. **The reduction without case A2.1** (`over_or_left_served`), the new version of `over_or_left_after`: the first last step is in A1, B, C or D.

## Why

* **The invariant** `Era`, with the level `R` and the old target `d` of `f`; there is no lower bound on `d`.  The other followers go down, from `R` to their row at `R - 3/2`; in each half they do it one after
  the other, the nearest one first (`low`).  A leader is in the disc of its signal points under `R`, or it goes outside on its height from an old target.  The leader of a follower that does not rest on `R` is in the zone of
  its column (`SevenLastPairLost.Zone`), and strictly under `R` if this follower is on the way to its row.
* **It holds at the beginning** (`era_of_served`).  `Served` alone does not give this: it allows a target under `R` for each other follower.  The state `Way` before it does: such a follower was called by the leader of its
  own half, so it is the nearest one there (`way_only`).  `serves_way` is `Way.serves` with this state kept.
* **It stays** (`Era.next`) as long as there is no last step.  A good view is a service with the level `R`, and then `f` is exactly on its row (`Scene.service`), or a final phase with the level `R`, and then the other followers
  are on their rows, and the step is a last step.  A follower is called to its own row under `R` only (`Scene.look`).  A leader that gets outside ends the start (`Era.not_out`).
* **A last step comes in time** (`Era.turn`).  `SevenLastPending.over_or_first` gives it from `LooseOrder`.  In case (i) `LooseOrder` holds when the service begins.  In case (ii) it holds when `f` is at its target:
  no other follower rests on `R` then (`Parts.no_rest`), so the leaders are too near to their base columns to call a farther follower down past the nearest one (`Era.half_low`).
* **At the last step** (`Era.last`) the other followers are on their rows under `R`, both leaders are on their base columns, and none has a target inside.  If `d > R - 4`, the start ends by the proofs of
  `over_of_fit`, `over_of_nearOld` or `over_of_far`, here with leaders that may have old targets outside (`Era.closes`).  If `d ≤ R - 4`, this is again a start of A2.1, with the level `R` in place of `X`
  (`Era.again`), and the next service has the level `R - 3/2`.
* **The quantity that falls** is the level: `3/2` for each service, and `d` is at most `H + 4κ + 5` under a leader (`Era.ends`).

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders.  *Frame* is `hF : IsFrame`.  *Low* is `hH`: in the frame each leader is at most `H` above each
follower.  *Sizes* are `hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + 8κ + 10 ≤ J(δ/α)`, with `κ` the number of colours.  *Epochs* is `hE`: that many epochs follow, up to `T`; "over in time" is `Over` at
some `u ≤ T`.  `O : Opn` is `D`, Frame, and that the start is not over up to `T`; so what has it among its hypotheses is a step of a proof by contradiction, and `False` as a conclusion says that the start is over
up to `T`.  *Base* is `5 ≤ n`, `n` even, `β` a base column.

`P : Parts` is `O`, `8 ≤ n`, `Team x₀`, `f` a follower without the colour `a`, all other followers with it, `Present`, two colours, `a` of rank `1` and in the palette, the colour of `f` of rank `2`, and `d ≤ X - 4`; here
`X = R + 3/2`.  `W : Way` is the state of `SevenLastAloneAfter` before the service, `S : Served` the one when it begins, `h0` says that `x₀` is the state at an earlier time.  `E : Era` is the invariant at
one time, `S : Scene` what it says of the places.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_aloneAfter`** (A2.1) | `D`, `8 ≤ n`, Frame, Low, Sizes, `K : LooseOrder` at `t`, `hb` (each leader is on its base column with its target), `hf` (`f` a follower), `rest` (each other follower has its place as its target), `hfa`, `one` (`f` has not the colour `a`, the others have), `fit` (their heights are `Fit` under `X`), `nf` (`f` is at most `1/4` off its row under `X`), `hP : Present`, `far` (its target is at least `3/4` below this row), Epochs (`fallEpochs + J + N + 5`) | PROVED here, over time |
| **`over_or_left_served`** | `D`, `8 ≤ n`, Frame, Low, Sizes, `K : LooseOrder` at `s`, Epochs (those of `over_or_left_high`, and `fallEpochs + J + N + 5`): over, or a first last step in A1, B, C or D | PROVED here, over time; the four cases are OPEN |
| `way_ends` | `P` for `X`, `h0` and `W` at `t`, Low, Sizes, Epochs (`fallEpochs`) | PROVED here, over time |
| `Era.ends` | Low, Sizes, `P`, `E`, `LooseOrder` if `d = R - 5/2`, `R - 5/2 - d ≤ 3m/2`, Epochs (`levelEpochs` for `m`) | PROVED here, over time |
| `Era.turn` | `P`, `E`, `LooseOrder` if `d = R - 5/2`, Low, Sizes, Epochs (`turnEpochs`) | PROVED here, over time |
| `serves_way` | `P` for `X`, `h0` and `W` at `t`, Low, Sizes, Epochs (`afterEpochs`, `darkEpochs`, `sunkEpochs` and `k`) | PROVED here, over time |
| `Era.closes` | `P`, `E`, Low, Sizes, a last step at `t`, `R - 4 < d`, Epochs (`haltEpochs + J + N + 6`) | PROVED here, over time |
| `Era.again`, `Era.last` | `P`, `E`, `t ≤ T`, a last step at `t`; `again`: `d ≤ R - 4` | PROVED here, one state |
| `over_of_fit_rim` | `O`, `6 ≤ n`, Low, `hN`, `hJ : K + 3κ + 3 ≤ J(δ/α)`, `Present`, `Team`, `Rim` for both leaders, their targets at most `K` above `R`, place and target of each follower `Fit`, Epochs (`haltEpochs`) | PROVED here, over time |
| `over_of_near_rim` | `O`, `6 ≤ n`, Low, `hN`, `hJ : H + 7κ + 9 ≤ J(δ/α)`, `Team`, `Rim` for both leaders, `f` a follower, the others `Calm`, place and target of `f` less than `3/4` off its row, the target not `Fit`, Epochs (`J + N + 6`) | PROVED here, over time |
| `over_of_far_rim` | `O`, `8 ≤ n`, Low, `hN`, `hJ : H + 7κ + 10 ≤ J(δ/α)`, `Team`, `Rim` for both leaders, `f` a follower, the others on their rows with their targets, `f` `Aside`, its target from `3/4` to `2` off its row, `f`, place and target, more than `1/4` under `R`, Epochs (`J + N + 5`) | PROVED here, over time |
| `Era.until` | `P`, `E` at `s`, Low, `hN`, `s ≤ t`, no last step from `s` up to `t`, Epochs (`N + 2`, from `t`) | PROVED here, over time |
| `Era.not_out` | `P`, `E` at `t`, Low, `hN`, no last step at `t`, Epochs (`N + 2`, from `t + 1`) | PROVED here, over time |
| `Era.next`, `Era.foll_ev`, `Era.lead_ev`, `Era.zone_step` | `P`, `E`, `t ≤ T`, no last step at `t`; `next`: no leader outside at `t + 1`; `foll_ev`: `i` a follower; `lead_ev`: `p` a leader; `zone_step`: `p` a leader, `i ≠ f` in its half, the nearer ones but `f` on their rows, place and target of `p` in the zone of `i` | PROVED here, one event |
| `era_of_served`, `way_only` | `P`, `h0`, `W`; `era_of_served`: `S : Served`; `way_only`: `i` and `g` in one half, neither is `f`, the target of `i` is not on `R` | PROVED here, one state |
| `half_of_served`, `order_of_served` | `P`, `h0`, `W`, `S : Served`, `d = R - 5/2` | PROVED here, one state |
| `Era.half_low`, `Era.order` | `P`, `E`, no follower but `f` rests on `R` | PROVED here, one state |
| `Era.loose`, `Era.scene`, `Era.team`, `Era.called`, `Era.symm` | `E`, and `P` but for `symm`; `called`: the leader is on the signal point of `i ≠ f` in its half | PROVED here, one state |
| `ray_zone`, `one_card`, `fol_f`, `col_a`, `row_i`, `row_ff`, `in0`, `below_i`, `below_f`, `Led.base`, `Led.symm` | `P` (not for `Led.symm`, which swaps the leaders); `D` for `ray_zone` (`i` not farther than `g`, a point on the ray of `g`) and `Led.base`; for `col_a`, `row_i`, `below_i` a follower `i ≠ f`, for `in0` a follower | PROVED here |
| `Scene.look`, `Scene.lead`, `Scene.bad` | `S : Scene`, no wait, a `Turn`; `look`: no home line, a follower; `lead`: no home line, a leader with a good view; `bad`: a leader that is not outside, without a good view | PROVED here, one view |
| `Scene.reads`, `Scene.service`, `Scene.obeyed`, `Scene.nearer` | `S : Scene`; `reads`: `Reads` under `X`, and `X ≤ R + 1/4` if `f` reads; `service`: a service that a leader sees with true colours of the followers; `obeyed`: a leader on a signal point under `Ξ` for `i`, the others of the half on `Ξ` or their rows, `i` not above `Ξ`; `nearer`: a leader on the signal point of `i`, the others of the half on `R` or their rows, a service or final phase with true colours but for `i`, `g ≠ f` nearer than `i` | PROVED here, one view |
| `Scene.no_home`, `pinned`, `three`, `two`, `sides`, `row_a`, `row_f`, `dist`, `ofHalf`, `foll`, `fol` | `S : Scene`, and the robots and halves that the statement names | PROVED here, one state |
| `Scene.ne_of_half` | `i` in a half without `f` | PROVED here |
| `Disc.le`, `Disc.mix`, `Disc.out`, `ray_disc` | *Base*; one point of the disc, or two for `mix`; `out`: a point at the same height, farther out, not outside; `ray_disc`: a point on the ray of a follower of the half | PROVED here, geometry |

**Not covered here.**  At the first last step `t` of `over_or_left_served`, `Loose` holds, some robot has an old target, and one of these is true.

* **A1.**  A leader strictly inside its base column with its target on it, all followers exactly on their rows, at most one of them with an old target: not touched.
* **B.**  Some leader has an old target off its base column, inside or outside: not touched.  The lemmas `over_of_fit_rim`, `over_of_near_rim` and `over_of_far_rim` allow old targets outside, but only
  with all leaders on or outside their base columns and with the followers as in their hypotheses.
* **C** (two or more followers with old targets) and **D** (the step of a called follower while one other follower is pending, with `Remains`) as in `SevenLastSixAway.lean`: not touched.
* **`n = 6`** in A2.1: `Parts` and `Scene` need `n ≥ 8` (three followers in each half); `SevenLastFarAlone.over_or_left_far` is what is known.

Also not covered: that a run comes to `LooseOrder` from every entry to the start; what follows such a last step in the four cases, so a bound for the whole start; `n = 4`; odd teams; the correctness of
the whole program and the headline row for Theorem 2.  The bound `fallEpochs` is not claimed to be sharp.  No admitted run that is never over is given, and none is excluded in the open cases.

No simulation and no search was run for this file; all statements marked PROVED are proofs.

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

namespace SevenLastServedAfter

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenRowGroups (ne_zero offs_base Fol sg fol_iff at_col colOf on_col foll_far sig_point sg_point)
open SevenGoodViews (Half away)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep LooseOrder)
open SevenLastFalls (Views look_read gap_eq)
open SevenHaltSix (Fit Rim)
open SevenLastBadInside (Shown gate reach_ge svc_foll mix_lt mix_ge)
open SevenLastInside (sg_eq half_of of_half mix_le)
open SevenLastPairLost (Zone Led Reads reads_final reads_views zone_ray zone_not_sig zone_not_near zone_base)
open SevenLastAloneAfter (Parts Way Served)
open SevenLastPending (Present crowd_eight tame_fit)
open SevenSeenService (mem_half)
open SevenLooseHalves (nearest_ex mem_folls FitAt KeptAt)
open SevenLoosePending (HalfKept team_le)
open SevenLastAlone (aloneEpochs)

/-! ## Where a leader can be -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β R X v ρ Ξ : ℝ} {p i j k f g l l' i₀ : Fin n} {a : Fin m} {z y : ℝ × ℝ}
  {c : Fin n → Fin m}

/-- **The disc of a leader** with base `β` under `R`: the open disc with radius `1/3` about `(β, R)`, and on its circle only the signal points under `R` for the true colours. -/
def Disc (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (β R : ℝ) (z : ℝ × ℝ) : Prop :=
  offs β z.1 ^ 2 + (R - z.2) ^ 2 < 1 / 9 ∨ ∃ i, Half e β i ∧ z = sg e col β R i

theorem Disc.le (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (h : Disc e col β R z) : offs β z.1 ^ 2 + (R - z.2) ^ 2 ≤ 1 / 9 := by
  rcases h with h | ⟨i, hi, rfl⟩
  · exact h.le
  · exact (sg_point hn ho hb hi.1 hi.2).2.2.2.le

theorem ray_disc (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hi : Half e β i) {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) : Disc e col β R (partWay (β, R) (sg e col β R i) u) := by
  obtain ⟨-, -, -, h⟩ := sg_point (col := col) (Ξ := R) hn ho hb hi.1 hi.2
  rcases u1.eq_or_lt with rfl | u1
  · right; refine ⟨i, hi, ?_⟩
    unfold partWay; exact Prod.ext (by simp) (by simp)
  · left
    rw [SevenLastBadInside.ray_offs (ne_zero hn ho hb), SevenLastBadInside.ray_snd]
    have : u ^ 2 < 1 := by nlinarith
    nlinarith

/-- The disc is closed under moves. -/
theorem Disc.mix (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (h : Disc e col β R z) (h' : Disc e col β R y) {γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : Disc e col β R (partWay z y γ) := by
  have e0 : partWay z y 0 = z := by unfold partWay; exact Prod.ext (by simp) (by simp)
  have e1 : partWay z y 1 = y := by unfold partWay; exact Prod.ext (by simp) (by simp)
  rcases g0.eq_or_lt with rfl | g0
  · rw [e0]; exact h
  rcases g1.eq_or_lt with rfl | g1
  · rw [e1]; exact h'
  have hb0 := ne_zero hn ho hb
  by_cases ne : offs β z.1 = offs β y.1 ∧ z.2 = y.2
  · have hz : z = y := by
      refine Prod.ext ?_ ne.2
      have := ne.1
      unfold offs at this
      rw [ite_eq_right hb0, ite_eq_right hb0] at this
      have hs : Real.sign β ≠ 0 := by simpa [Real.sign_eq_zero_iff] using hb0
      have := mul_left_cancel₀ hs this
      linarith
    rw [hz, show partWay y y γ = y by unfold partWay; exact Prod.ext (by simp) (by simp)]; exact h'
  left
  have h1 := h.le hn ho hb
  have h2 := h'.le hn ho hb
  rw [SevenOver.part_snd, SevenOver.part_fst, offs_mix hb0]
  have h3 : 0 < (offs β z.1 - offs β y.1) ^ 2 + (z.2 - y.2) ^ 2 := by
    by_contra h4
    have a1 := sq_nonneg (offs β z.1 - offs β y.1)
    have a2 := sq_nonneg (z.2 - y.2)
    have a3 : (offs β z.1 - offs β y.1) ^ 2 = 0 := by linarith
    have a4 : (z.2 - y.2) ^ 2 = 0 := by linarith
    exact ne ⟨sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 a3), sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 a4)⟩
  have h4 := mul_pos (mul_pos g0 (sub_pos.2 g1)) h3
  have h5 := mul_le_mul_of_nonneg_left h1 (sub_pos.2 g1).le
  have h6 := mul_le_mul_of_nonneg_left h2 g0.le
  nlinarith

/-- A level move outwards that does not leave the inside stays in the disc. -/
theorem Disc.out (h : Disc e col β R z) (hy : y.2 = z.2) (h0 : offs β z.1 ≤ offs β y.1) (h1 : offs β y.1 ≤ 0) (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) : Disc e col β R y := by
  rcases h0.eq_or_lt with h2 | h2
  · have hb0 := ne_zero hn ho hb
    have hz : y = z := by
      refine Prod.ext ?_ hy
      unfold offs at h2
      rw [ite_eq_right hb0, ite_eq_right hb0] at h2
      have hs : Real.sign β ≠ 0 := by simpa [Real.sign_eq_zero_iff] using hb0
      have := mul_left_cancel₀ hs h2
      linarith
    rw [hz]; exact h
  · left
    have := h.le hn ho hb
    rw [hy]; nlinarith

/-! ## One state of the service, with the level `R` or lower -/

/-- **The places after `Served`.**  Two colours, `a` of rank `1` and that of `f` of rank `2`; `f` is on its row under `R`, or lower; the others are between their row and `R`.  `low`: in one half all others that
are nearer than one that is off `R` are on their row.  The leaders are in their discs, not lower than `R - 1/3`, and in the zone of each other follower that is off `R`. -/
structure Scene (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (f : Fin n) (a : Fin m) (R : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  n8 : 8 ≤ n
  cells : Settle.Cells x e
  hf : Fol e f
  cf : col f ≠ a
  one : ∀ i, Fol e i → i ≠ f → col i = a
  k2 : (palette col).card = 2
  ra : (rk (palette col) a : ℝ) = 1
  rf : (rk (palette col) (col f) : ℝ) = 2
  pal : ∀ d ∈ palette col, d = a ∨ d = col f
  pf : (x f).2 ≤ R - 5 / 2
  lo : ∀ i, Fol e i → i ≠ f → R - 3 / 2 ≤ (x i).2 ∧ (x i).2 ≤ R
  low : ∀ β i g, Base n β → Half e β i → i ≠ f → (x i).2 ≠ R → Half e β g → g ≠ f → away e β g < away e β i → (x g).2 = R - 3 / 2
  hi : ∀ β p, Leads x β p → R - 1 / 3 ≤ (x p).2 ∧ (x p).2 ≤ R
  disc : ∀ β p, Leads x β p → Disc e col β R (x p)
  zone : ∀ β p i, Leads x β p → Half e β i → i ≠ f → (x i).2 ≠ R → Zone n (palette col).card β R (colOf e i) (x p)

namespace Scene

variable (S : Scene x col e f a R)
include S

theorem fol (h : Foll n (x i).1) : Fol e i := (fol_iff S.tm.n5 S.cells).2 (inner_of S.tm h)

theorem foll (h : Fol e i) : Foll n (x i).1 := ((fol_iff S.tm.n5 S.cells).1 h).foll

theorem ofHalf (h : Half e β i) : Foll n (x i).1 ∧ Own β (x i).1 := by
  obtain ⟨h1, h2, -⟩ := of_half S.tm.n5 S.cells h; exact ⟨h1.foll, h2⟩

theorem dist (h : Fol e i) : |(x i).1 - β| = away e β i := by rw [at_col S.tm.n5 S.cells h]; rfl

theorem row_a (h : Fol e i) (hf : i ≠ f) (X : ℝ) : rowOf col X i = X - 3 / 2 := by unfold rowOf row; rw [S.one i h hf, S.ra]; ring

theorem row_f (X : ℝ) : rowOf col X f = X - 5 / 2 := by unfold rowOf row; rw [S.rf]; ring

/-- Three followers of a half, by their distances. -/
theorem three (hb : Base n β) : ∃ k₁ k₂ k₃, Half e β k₁ ∧ Half e β k₂ ∧ Half e β k₃ ∧ away e β k₁ < away e β k₂ ∧ away e β k₂ < away e β k₃ := by
  have h8 := S.n8
  have key : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∃ k, Half e β k ∧ away e β k = i := fun i h1 h2 => by
    obtain ⟨k, k1, k2, k3⟩ := SevenLastMono.half_at S.tm S.cells S.even hb h1 (by omega)
    have hk := half_of S.tm.n5 S.cells S.tm k1.foll k2
    exact ⟨k, hk, by rw [← S.dist hk.1]; exact k3⟩
  obtain ⟨k₁, h1, e1⟩ := key 1 le_rfl (by norm_num)
  obtain ⟨k₂, h2, e2⟩ := key 2 (by norm_num) (by norm_num)
  obtain ⟨k₃, h3, e3⟩ := key 3 (by norm_num) le_rfl
  exact ⟨k₁, k₂, k₃, h1, h2, h3, by rw [e1, e2]; norm_num, by rw [e2, e3]; norm_num⟩

/-- A half has two followers besides any one, the first of them nearer. -/
theorem two (hb : Base n β) (i : Fin n) : ∃ k₁ k₂, Half e β k₁ ∧ Half e β k₂ ∧ k₁ ≠ i ∧ k₂ ≠ i ∧ away e β k₁ < away e β k₂ := by
  obtain ⟨k₁, k₂, k₃, h1, h2, h3, l1, l2⟩ := S.three hb
  by_cases c1 : k₁ = i
  · subst c1
    exact ⟨k₂, k₃, h2, h3, fun h => by rw [h] at l1; exact lt_irrefl _ l1, fun h => by rw [h] at l2; exact lt_asymm l1 l2, l2⟩
  by_cases c2 : k₂ = i
  · subst c2
    exact ⟨k₁, k₃, h1, h3, c1, fun h => by rw [h] at l2; exact lt_irrefl _ l2, l1.trans l2⟩
  exact ⟨k₁, k₂, h1, h2, c1, c2, l1⟩

/-- The half without `f`, and that of `f`. -/
theorem sides : ∃ β β', Base n β ∧ Base n β' ∧ Half e β f ∧ ¬ Half e β' f ∧ ∀ i, Fol e i → Half e β i ∨ Half e β' i := by
  have hh := SevenRowGroups.half_pos S.tm.n5
  have key : ∀ i, Fol e i → Half e (half n) i ∨ Half e (-half n) i := fun i hi => by
    by_cases h : 0 ≤ colOf e i
    · exact .inl ⟨hi, mul_nonneg h hh.le⟩
    · exact .inr ⟨hi, by unfold Own; nlinarith [not_le.1 h]⟩
  have b1 : Base n (half n) := (base_even S.even).2 (.inl rfl)
  have b2 : Base n (-half n) := (base_even S.even).2 (.inr rfl)
  have no : ¬ (Half e (half n) f ∧ Half e (-half n) f) := fun ⟨h1, h2⟩ => by
    have := own_unique b1 b2 (on_col f) h1.2 h2.2
    linarith
  rcases key f S.hf with h | h
  · exact ⟨_, _, b1, b2, h, fun h' => no ⟨h, h'⟩, key⟩
  · exact ⟨_, _, b2, b1, h, fun h' => no ⟨h', h⟩, fun i hi => (key i hi).symm⟩

omit S in
theorem ne_of_half (h : ¬ Half e β f) (hi : Half e β i) : i ≠ f := fun h' => h (h' ▸ hi)

/-- Of two followers of the colour `a` in one half one is on `R` or on its row. -/
theorem pinned (hb : Base n β) (hi : Half e β i) (hj : Half e β j) (fi : i ≠ f) (fj : j ≠ f) (lt : away e β i < away e β j) :
    (x j).2 = R ∨ (x i).2 = R - 3 / 2 := by
  by_cases h : (x j).2 = R
  · exact .inl h
  · exact .inr (S.low β j i hb hj fj h hi fi lt)

/-- **The signal that a follower obeys is under `R`**, and it is the one for its colour. -/
theorem obeyed {q : ℕ} (hi : Half e β i) (hp : Leads x β p) (q1 : 1 ≤ q) (q2 : q ≤ (palette col).card) (e1 : x p = sig n (palette col).card β Ξ (x i).1 q)
    (hr : ∀ g, Foll n (x g).1 → Own β (x g).1 → g ≠ i → (x g).2 = Ξ ∨ (x g).2 = rowOf col Ξ g) (hx : (x i).2 ≤ Ξ) :
    Ξ = R ∧ q = rk (palette col) (col i) ∧ x p = sg e col β R i := by
  have hn := S.tm.n5
  have hb := hp.1
  rw [at_col hn S.cells hi.1] at e1
  obtain ⟨-, h3, h4, h5⟩ := sig_point (Ξ := Ξ) hn S.even hb (on_col i) hi.2 (foll_far hi.1 hb) q1 q2
  rw [← e1] at h3 h4 h5
  have hh := S.hi β p hp
  have pin : ∀ {g}, Half e β g → g ≠ f → g ≠ i → ((x g).2 = R ∨ (x g).2 = R - 3 / 2) → Ξ = R := fun {g} hg gf gi h => by
    have h6 := hr g (S.ofHalf hg).1 (S.ofHalf hg).2 gi
    rw [S.row_a hg.1 gf] at h6
    rcases h with h | h <;> rcases h6 with h6 | h6 <;> linarith
  have eR : Ξ = R := by
    by_cases hf : Half e β f ∧ i ≠ f
    · obtain ⟨hf, fi⟩ := hf
      have h6 := hr f (S.ofHalf hf).1 (S.ofHalf hf).2 fi.symm
      rw [S.row_f] at h6
      have h7 := S.pf
      have h8 : Ξ ≤ R := by rcases h6 with h6 | h6 <;> linarith
      obtain ⟨j, hj, jf, ji⟩ : ∃ j, Half e β j ∧ j ≠ f ∧ j ≠ i := by
        obtain ⟨k₁, k₂, m1, m2, n1, n2, lt⟩ := S.two hb f
        by_cases h : k₁ = i
        · exact ⟨k₂, m2, n2, fun h' => by rw [h, h'] at lt; exact lt_irrefl _ lt⟩
        · exact ⟨k₁, m1, n1, h⟩
      by_contra hne
      have h9 := hr j (S.ofHalf hj).1 (S.ofHalf hj).2 ji
      rw [S.row_a hj.1 jf] at h9
      have l1 := S.lo j hj.1 jf
      have lt := lt_of_le_of_ne h8 hne
      have h10 : (x j).2 = Ξ := h9.resolve_right fun h => by linarith
      rcases lt_trichotomy (away e β i) (away e β j) with h | h | h
      · refine zone_not_sig hn S.even hb (on_col j) hj.2 (foll_far hj.1 hb) (on_col i) hi.2 (foll_far hi.1 hb) q1 q2 h (R := R) (X := Ξ) ?_
        rw [← e1]; exact S.zone β p j hp hj jf (by rw [h10]; exact hne)
      · exact ji (SevenRowGroups.dist_inj hn S.even hb h).symm
      · have := S.low β i j hb hi fi (by linarith) hj jf h
        linarith
    · obtain ⟨k₁, k₂, m1, m2, n1, n2, lt⟩ := S.two hb i
      have nf : ∀ {k}, Half e β k → k ≠ i → k ≠ f := fun {k} hk hki h => hf ⟨h ▸ hk, fun h' => hki (h.trans h'.symm)⟩
      rcases S.pinned hb m1 m2 (nf m1 n1) (nf m2 n2) lt with h | h
      · exact pin m2 (nf m2 n2) n2 (.inl h)
      · exact pin m1 (nf m1 n1) n1 (.inr h)
  subst eR
  rcases S.disc β p hp with h | ⟨j, hj, h⟩
  · linarith
  have h6 : onWay β Ξ (signalFor col x β Ξ j) 1 = sig n (palette col).card β Ξ (x i).1 q := by
    rw [onWay_one, sg_eq hn S.cells hj.1, ← h, e1, at_col hn S.cells hi.1]
  obtain ⟨-, rfl, rfl⟩ := S.tm.way_decode hb (S.ofHalf hj).1 (S.ofHalf hj).2 (S.ofHalf hi).1 (S.ofHalf hi).2 zero_le_one le_rfl q1 q2 h6
  exact ⟨rfl, rfl, h⟩

/-- **The nearer followers of a called one are on their rows.** -/
theorem nearer (hi : Half e β i) (hp : Leads x β p) (e1 : x p = sg e col β R i) (hr : ∀ g, Foll n (x g).1 → Own β (x g).1 → g ≠ i → (x g).2 = R ∨ (x g).2 = rowOf col R g)
    (hg : Half e β g) (gf : g ≠ f) (lt : away e β g < away e β i) (hc : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f)
    (hX : InService n (palette col) (Shown x c v) X ∨ InFinal n (palette col) (Shown x c v) X) : (x g).2 = R - 3 / 2 := by
  have hn := S.tm.n5
  have hb := hp.1
  obtain ⟨i1, i2⟩ := S.ofHalf hi
  obtain ⟨g1, g2⟩ := S.ofHalf hg
  have gi : g ≠ i := fun h => by rw [h] at lt; exact lt_irrefl _ lt
  have h0 := hr g g1 g2 gi
  rw [S.row_a hg.1 gf] at h0
  refine h0.resolve_left fun h0 => ?_
  have e1' : x p = signalFor col x β R i := by rw [e1, sg_eq hn S.cells hi.1]
  have off := SevenMixed.sig_off (Ξ := R) hb (S.tm.onCol i1) i2 i1 (rk_pos (mem_palette col i)) (rk_le (palette col) (col i))
  have off : (x p).1 ≠ β := fun h => off (by rw [e1'] at h; exact h)
  have hh := S.hi β p hp
  rcases hX with hI | hF
  · have reach := hI.2.2 β hb _ (Shown.mem p) hp.2
    have h1 : X - 1 / 3 ≤ (x p).2 - v := reach_ge reach
    have eX : X + v = R := by
      have h2 := svc_foll (hc g gi g1) g1 hI
      rw [S.row_a hg.1 gf, h0] at h2
      rcases h2 with h2 | h2 | ⟨β', p', hp', o', h2, -⟩
      · exact h2.symm
      · linarith
      · exfalso
        obtain rfl := own_unique hp'.1 hb (S.tm.onCol g1) o' g2
        obtain rfl := S.tm.lead_one hp hp'
        -- two signal points on one column
        have h3 : (signalFor col x β' (X + v) g).1 = (signalFor col x β' R i).1 := by rw [← h2, e1']
        obtain ⟨j1, a1, a2, a3, a4⟩ := SevenLastPairLost.sig_polar hn S.even hb (S.tm.onCol g1) g2 g1 (palette col).card
        obtain ⟨j2, b1, b2, b3, b4⟩ := SevenLastPairLost.sig_polar hn S.even hb (S.tm.onCol i1) i2 i1 (palette col).card
        have a5 := ((a4 (rk (palette col) (col g))).2 (rk_pos (mem_palette col g)) (rk_le _ _) (X + v)).1
        have b5 := ((b4 (rk (palette col) (col i))).2 (rk_pos (mem_palette col i)) (rk_le _ _) R).1
        have h6 : offs β' (signalFor col x β' (X + v) g).1 = offs β' (signalFor col x β' R i).1 := by rw [h3]
        have a6 : offs β' (signalFor col x β' (X + v) g).1 = _ := a5
        have b6 : offs β' (signalFor col x β' R i).1 = _ := b5
        rw [a6, b6] at h6
        have lt' : j1 < j2 := by
          have : (j1 : ℝ) < j2 := by rw [← a3, ← b3, S.dist hg.1, S.dist hi.1]; exact lt
          exact_mod_cast this
        have h7 := SevenGoodViews.ray_lt (n := n) (κ := (palette col).card) (by omega) (rk_pos (mem_palette col g)) (rk_le _ _) (rk_pos (mem_palette col i)) lt'
        obtain ⟨c1, c2⟩ := theta_mem a1 a2 (rk_pos (mem_palette col g)) (rk_le (palette col) (col g))
        obtain ⟨d1, d2⟩ := theta_mem b1 b2 (rk_pos (mem_palette col i)) (rk_le (palette col) (col i))
        have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two c1.le d2.le h7
        linarith
    rcases reach with h | ⟨q', hq, fq, oq, ⟨s, s0, s1, e2, e3⟩, cl⟩
    · exact off (by have := congrArg Prod.fst h; exact this)
    obtain ⟨j, rfl⟩ := Shown.ex hq
    have ji : j = i := by
      by_contra ji
      have e4 : x p = onWay β R (signalFor col x β R j) s := by
        have cj := hc j ji fq
        refine Prod.ext ?_ ?_
        · have e2 : (x p).1 - β = s * ((sig n (palette col).card β X (x j).1 (rk (palette col) (c j))).1 - β) := e2
          rw [cj] at e2
          show (x p).1 = β + s * ((sig n (palette col).card β R (x j).1 (rk (palette col) (col j))).1 - β)
          have e5 : (sig n (palette col).card β R (x j).1 (rk (palette col) (col j))).1 = (sig n (palette col).card β X (x j).1 (rk (palette col) (col j))).1 := rfl
          rw [e5]; linarith
        · have e3 : (x p).2 - v - X = s * (X - Real.sin (ang n (palette col).card β (x j).1 (rk (palette col) (c j))) / 3 - X) := e3
          rw [cj] at e3
          show (x p).2 = R + s * (R - Real.sin (ang n (palette col).card β (x j).1 (rk (palette col) (col j))) / 3 - R)
          linear_combination e3 + eX
      exact ji (S.tm.way_decode (Ξ := R) hb fq oq i1 i2 s0 s1 (rk_pos (mem_palette col i)) (rk_le _ _) (e4.symm.trans e1')).2.1
    subst ji
    have h5 : (x g).2 - v = X - ((rk (palette col) (c g) : ℝ) + 1 / 2) := cl _ (Shown.mem g) g1 g2 (by show |(x g).1 - β| < |(x j).1 - β|; rw [S.dist hg.1, S.dist hi.1]; exact lt)
    rw [hc g gi g1, S.one g hg.1 gf, S.ra] at h5
    linarith
  · have h1 := (abs_le.1 (reads_final hc hF g gi g1).1).2
    unfold gap at h1
    rw [S.row_a hg.1 gf, h0] at h1
    have reach : Reach n (palette col) (Shown x c v) β X ((x p).1, (x p).2 - v) := by
      rcases hF.2 β hb _ (Shown.mem p) hp.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨-, h' | ⟨-, h', -⟩⟩
      · exact absurd h off
      · exact absurd (congrArg Prod.fst h) off
      · exact absurd h off
      · exact h'
      · exact absurd h' off
    have h4 : X - 1 / 3 ≤ (x p).2 - v := reach_ge reach
    linarith

/-- **A reading of a final phase has the level `R`, and all others that are seen are on their row.** -/
theorem reads (H : Reads x col c i₀ X) (own : i₀ = f → X ≤ R + 1 / 4) : X = R ∧ ∀ g, Fol e g → g ≠ i₀ → g ≠ f → (x g).2 = R - 3 / 2 := by
  have hn := S.tm.n5
  have g_eq : ∀ {g}, Fol e g → g ≠ f → gap col x X g = (x g).2 - (X - 3 / 2) := fun {g} h h' => by unfold gap; rw [S.row_a h h']
  have g_f : gap col x X f = (x f).2 - (X - 5 / 2) := by unfold gap; rw [S.row_f]
  obtain ⟨βf, βs, bf, bs, hf, hs, all⟩ := S.sides
  have le : ∀ g, Fol e g → g ≠ i₀ → g ≠ f → gap col x X g ≤ 0 := fun g hg gi gf => by
    by_contra h
    obtain ⟨β, p, hp, -, t, cl⟩ := (H g gi (S.foll hg)).2 (by linarith)
    rcases t with ⟨h1, -⟩ | ⟨-, no⟩
    · linarith
    obtain ⟨k₁, k₂, m1, m2, n1, n2, lt⟩ := S.two hp.1 f
    obtain ⟨k, hk, ki, kf⟩ : ∃ k, Half e β k ∧ k ≠ i₀ ∧ k ≠ f := by
      by_cases h : k₁ = i₀
      · exact ⟨k₂, m2, fun h' => by rw [h, h'] at lt; exact lt_irrefl _ lt, n2⟩
      · exact ⟨k₁, m1, h, n1⟩
    exact absurd (own_closer hp.1 (S.tm.onCol (S.ofHalf hk).1) (S.ofHalf hk).2 no) (not_lt.2 (cl k ki (S.ofHalf hk).1 ((S.one k hk.1 kf).trans (S.one g hg gf).symm)))
  obtain ⟨k₁, k₂, m1, m2, n1, n2, lt⟩ := S.two bs i₀
  have f1 := ne_of_half hs m1
  have f2 := ne_of_half hs m2
  have ge : R ≤ X := by
    have h1 := le k₁ m1.1 n1 f1
    have h2 := (S.lo k₁ m1.1 f1).1
    rw [g_eq m1.1 f1] at h1; linarith
  have up : X ≤ R + 1 / 4 := by
    by_cases h : i₀ = f
    · exact own h
    · have h1 := (abs_le.1 (H f (Ne.symm h) (S.foll S.hf)).1).1
      rw [g_f] at h1; linarith [S.pf]
  -- a follower on its row is the closest one of its colour to a base, if the level is higher
  have closest : ∀ {β k}, Base n β → Half e β k → k ≠ i₀ → k ≠ f → R < X → (x k).2 = R - 3 / 2 → (∃ p, Leads x β p ∧ c p = a) ∧
      ∀ k', Half e β k' → k' ≠ i₀ → k' ≠ f → away e β k ≤ away e β k' := fun {β k} hb hk ki kf lt h => by
    obtain ⟨β', p, hp, e2, t, cl⟩ := (H k ki (S.ofHalf hk).1).2 (by rw [g_eq hk.1 kf, h]; linarith)
    rcases t with ⟨-, h1⟩ | ⟨h1, -⟩
    swap
    · exact absurd h1 (not_lt.2 (le k hk.1 ki kf))
    obtain rfl := own_unique hp.1 hb (S.tm.onCol (S.ofHalf hk).1) h1 (S.ofHalf hk).2
    refine ⟨⟨p, hp, e2.trans (S.one k hk.1 kf)⟩, fun k' hk' h2 h3 => ?_⟩
    have := cl k' h2 (S.ofHalf hk').1 ((S.one k' hk'.1 h3).trans (S.one k hk.1 kf).symm)
    rwa [S.dist hk.1, S.dist hk'.1] at this
  have nR : ∀ {k}, Fol e k → k ≠ i₀ → k ≠ f → (x k).2 ≠ R := fun {k} hk ki kf h => by
    have := le k hk ki kf
    rw [g_eq hk kf, h] at this; linarith
  have eX : X = R := by
    refine le_antisymm (not_lt.1 fun gt => ?_) ge
    by_cases hi : Half e βs i₀
    · have fi : f ≠ i₀ := fun h => hs (h ▸ hi)
      obtain ⟨j₁, j₂, u1, u2, v1, v2, lt'⟩ := S.two bf f
      have ni : ∀ {j}, Half e βf j → j ≠ i₀ := fun {j} hj h => by
        have := own_unique bf bs (on_col j) hj.2 (h ▸ hi).2
        exact hs (this ▸ hf)
      have h1 := S.low βf j₂ j₁ bf u2 v2 (nR u2.1 (ni u2) v2) u1 v1 lt'
      obtain ⟨⟨p, hp, e2⟩, -⟩ := closest bf u1 (ni u1) v1 gt h1
      obtain ⟨β', p', hp', e3, t, -⟩ := (H f fi (S.foll S.hf)).2 (by rw [g_f]; intro h; linarith [S.pf])
      rcases t with ⟨-, h2⟩ | ⟨h2, -⟩
      swap
      · rw [g_f] at h2; linarith [S.pf]
      obtain rfl := own_unique hp'.1 bf (S.tm.onCol (S.ofHalf hf).1) h2 (S.ofHalf hf).2
      obtain rfl := S.tm.lead_one hp hp'
      exact S.cf (e3.symm.trans e2)
    · obtain ⟨j₁, j₂, j₃, u1, u2, u3, l1, l2⟩ := S.three bs
      have ni : ∀ {j}, Half e βs j → j ≠ i₀ := fun {j} hj h => hi (h ▸ hj)
      have nf : ∀ {j}, Half e βs j → j ≠ f := fun hj => ne_of_half hs hj
      have h1 := S.low βs j₃ j₂ bs u3 (nf u3) (nR u3.1 (ni u3) (nf u3)) u2 (nf u2) l2
      exact absurd l1 (not_lt.2 ((closest bs u2 (ni u2) (nf u2) gt h1).2 j₁ u1 (ni u1) (nf u1)))
  refine ⟨eX, fun g hg gi gf => le_antisymm ?_ (S.lo g hg gf).1⟩
  have := le g hg gi gf
  rw [g_eq hg gf, eX] at this; linarith

/-- **One look of a follower.**  It stays; or the leaders are on their base columns and all others are on their row; or its leader is at its signal point under `R`, and it goes down, not below its row. -/
theorem look (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hi : Fol e i) (hT : Turn col x i ρ z) :
    z = x i ∨ ((∀ β p, Leads x β p → (x p).1 = β) ∧ ∀ g, Fol e g → g ≠ f → (x g).2 = R - 3 / 2) ∨
    ∃ β p, Leads x β p ∧ Half e β i ∧ x p = sg e col β R i ∧ (∀ g, Half e β g → g ≠ f → away e β g < away e β i → (x g).2 = R - 3 / 2) ∧
      rowOf col R i ≤ z.2 ∧ z.2 ≤ (x i).2 := by
  have fi := S.foll hi
  rcases gate S.tm hW hH fi hT with h | ⟨c, hm, hc, X, hX⟩
  · exact .inl h
  rcases SevenSeenService.foll_look S.tm hW hH fi hT with h | home | ⟨β, p, hp, o, Ξ, q, q1, q2, e1, hr, h1, h2, h3⟩
  · exact .inl h
  · rcases look_read S.tm S.even fi hT home with h | ⟨d, X₂, V, -⟩
    · exact .inl h
    right; left
    refine ⟨home, ?_⟩
    have v1 := abs_le.1 V.own.1
    obtain ⟨eX, all⟩ := S.reads (reads_views V) fun h => by
      have h4 := S.pf
      rw [← h] at h4
      have : (rk (palette col) d : ℝ) ≤ 2 := by exact_mod_cast S.k2 ▸ rk_le (palette col) d
      unfold row at v1; linarith
    subst eX
    intro g hg gf
    by_cases gi : g = i
    swap
    · exact all g hg gi gf
    subst gi
    have l1 := S.lo g hg gf
    by_contra ne
    have up : X₂ - 3 / 2 < (x g).2 := lt_of_le_of_ne l1.1 (Ne.symm ne)
    rcases S.pal d V.mem with rfl | rfl
    · have er : row X₂ (rk (palette col) d) = X₂ - 3 / 2 := by unfold row; rw [S.ra]; ring
      rw [er] at v1
      obtain ⟨β, p, hp, -, t, cl⟩ := V.own.2 (by rw [er]; intro h; linarith)
      rw [er] at t
      rcases t with ⟨h1, -⟩ | ⟨-, no⟩
      · linarith
      obtain ⟨k₁, -, m1, -, n1, -, -⟩ := S.two hp.1 f
      have hk := S.ofHalf m1
      exact absurd (own_closer hp.1 (S.tm.onCol hk.1) hk.2 no) (not_lt.2 (cl k₁ (fun h => no (h ▸ hk.2)) hk.1 (S.one k₁ m1.1 n1)))
    · unfold row at v1; rw [S.rf] at v1; linarith
  · right; right
    have hh := half_of S.tm.n5 S.cells S.tm fi o
    obtain ⟨rfl, rfl, e2⟩ := S.obeyed hh hp q1 q2 e1 hr h1
    exact ⟨β, p, hp, hh, e2, fun g hg gf lt => S.nearer hh hp e2 hr hg gf lt hc hX, h2, h3⟩

/-- **The level of a service that a leader sees** is `R`, and then `f` is exactly on its row. -/
theorem service (hp : Leads x β p) (hm : ∀ j, c j ∈ palette col) (hc : ∀ i, Fol e i → c i = col i) (hI : InService n (palette col) (Shown x c v) X) : X + v = R ∧ (x f).2 = R - 5 / 2 := by
  have hn := S.tm.n5
  have reach := hI.2.2 β hp.1 _ (Shown.mem p) hp.2
  have h1 : X - 1 / 3 ≤ (x p).2 - v := reach_ge reach
  have h2 := SevenLastPairLost.reach_le hp.1 reach (fun q hq hf => by obtain ⟨j, rfl⟩ := Shown.ex hq; exact S.tm.onCol hf) hm
  have hh := S.hi β p hp
  have h3 := svc_foll (hc f S.hf) (S.foll S.hf) hI
  rw [S.row_f] at h3
  have pf := S.pf
  have ge : R - 1 / 3 ≤ X + v := by
    have : (x p).2 - v ≤ X := h2
    linarith
  have le : X + v ≤ R := by rcases h3 with h3 | h3 | ⟨-, -, -, -, -, h3, -⟩ <;> linarith
  have eX : X + v = R := by
    by_contra hne
    have lt := lt_of_le_of_ne le hne
    obtain ⟨-, βs, -, bs, -, hs, -⟩ := S.sides
    obtain ⟨k₁, k₂, k₃, u1, u2, u3, l1, l2⟩ := S.three bs
    have nf : ∀ {j}, Half e βs j → j ≠ f := fun hj => ne_of_half hs hj
    have at_ : ∀ {k}, Half e βs k → (x k).2 = X + v ∨ ∃ β p, Leads x β p ∧ Own β (x k).1 ∧ x p = signalFor col x β (X + v) k ∧ (x k).2 < X + v := fun {k} hk => by
      have h4 := svc_foll (hc k hk.1) (S.foll hk.1) hI
      rw [S.row_a hk.1 (nf hk)] at h4
      have := (S.lo k hk.1 (nf hk)).1
      rcases h4 with h4 | h4 | ⟨β', p', hp', o', h4, -, h5⟩
      · exact .inl h4
      · linarith
      · exact .inr ⟨β', p', hp', o', h4, h5⟩
    have nR : (x k₃).2 ≠ R := fun h => by rcases at_ u3 with h' | ⟨-, -, -, -, -, h'⟩ <;> linarith
    have e1 := S.low βs k₃ k₁ bs u3 (nf u3) nR u1 (nf u1) (l1.trans l2)
    have e2 := S.low βs k₃ k₂ bs u3 (nf u3) nR u2 (nf u2) l2
    rcases at_ u1 with h' | ⟨β₁, p₁, hp₁, o₁, h', -⟩
    · linarith
    rcases at_ u2 with h'' | ⟨β₂, p₂, hp₂, o₂, h'', -⟩
    · linarith
    obtain ⟨f1, g1⟩ := S.ofHalf u1
    obtain ⟨f2, g2⟩ := S.ofHalf u2
    obtain rfl := own_unique hp₁.1 bs (S.tm.onCol f1) o₁ g1
    obtain rfl := own_unique hp₂.1 bs (S.tm.onCol f2) o₂ g2
    obtain rfl := S.tm.lead_one hp₁ hp₂
    have := (S.tm.signal_inj (Ξ := X + v) bs f1 g1 f2 g2 zero_le_one le_rfl (by rw [onWay_one, ← h', h''])).2
    rw [this] at l1; exact lt_irrefl _ l1
  refine ⟨eX, ?_⟩
  rcases h3 with h3 | h3 | ⟨-, -, -, -, -, h3, -⟩ <;> linarith

/-- **One look of a leader with a good view.**  It stays; or all leaders are on their base columns, all others are on their row, and it stays on its base column; or `f` is exactly on its row, and the leader goes
along the ray of one follower under `R`. -/
theorem lead (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hp : Leads x β p) (hG : Snd col x p) (hT : Turn col x p ρ z) :
    z = x p ∨ ((∀ β p, Leads x β p → (x p).1 = β) ∧ (∀ g, Fol e g → g ≠ f → (x g).2 = R - 3 / 2) ∧ z.1 = β) ∨
    ((x f).2 = R - 5 / 2 ∧ ∃ i, Half e β i ∧ ∃ u u' : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ u' ∧ u' ≤ 1 ∧ x p = partWay (β, R) (sg e col β R i) u ∧ z = partWay (β, R) (sg e col β R i) u' ∧
      (u < u' → (x i).2 ≠ rowOf col R i) ∧ (0 < u ∨ 0 < u' → ∀ g, Half e β g → g ≠ f → away e β g < away e β i → (x g).2 = R - 3 / 2) ∧ (u' < u → (x i).2 = rowOf col R i)) := by
  have hn := S.tm.n5
  have ne : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf h => S.tm.not_foll hp (h ▸ hf)
  have eS : ∀ d, SevenSeenInside.seenBy col x p d = Shown x (fun j => if j = p then d else col j) 0 := fun d => by
    unfold Shown
    refine Finset.image_congr fun j _ => ?_
    simp only [sub_zero]
  have hcc : ∀ d i, Fol e i → (if i = p then d else col i) = col i := fun d i hi => ite_eq_right (ne (S.foll hi))
  obtain ⟨-, βs, -, bs, -, hs, -⟩ := S.sides
  obtain ⟨k₀, -, -, m0, -, -, -⟩ := S.three bs
  have n0 := ne_of_half hs m0
  have svc : ∀ {d X}, d ∈ palette col → InService n (palette col) (SevenSeenInside.seenBy col x p d) X → X = R ∧ (x f).2 = R - 5 / 2 := fun {d X} hd h => by
    rw [eS] at h
    obtain ⟨h1, h2⟩ := S.service hp (fun j => by split_ifs; exacts [hd, mem_palette col j]) (hcc d) h
    exact ⟨by linarith, h2⟩
  by_cases hF : ∃ d ∈ palette col, ∃ X, InFinal n (palette col) (SevenSeenInside.seenBy col x p d) X
  swap
  · -- a service, and no final phase
    obtain ⟨d, hd, -, X, hI | hF'⟩ := hG
    swap
    · exact absurd ⟨d, hd, X, hF'⟩ hF
    have hI : InService n (palette col) (SevenSeenInside.seenBy col x p d) X := hI
    obtain ⟨rfl, ef⟩ := svc hd hI
    obtain ⟨S', O⟩ := SevenSeenService.lead_look S.tm hp hT hI hF
    obtain ⟨i, hi, ho, s, s', s0, s1, s0', s1', e1, e2, h2, h3⟩ := S'.lead β p hp
    rw [Function.update_self] at e2
    have hh := half_of hn S.cells S.tm hi ho
    have es := sg_eq (col := col) (b := β) (R := X) hn S.cells hh.1
    refine .inr (.inr ⟨ef, i, hh, s, s', s0, s1, s0', s1', by rw [e1, es]; rfl, by rw [e2, es]; rfl, h2, fun hpos g hg gf lt => ?_, h3⟩)
    obtain ⟨O1, O2⟩ := O β p hp
    obtain ⟨g1, g2⟩ := S.ofHalf hg
    have lt' : |(x g).1 - β| < |(x i).1 - β| := by rw [S.dist hg.1, S.dist hh.1]; exact lt
    rw [← S.row_a hg.1 gf]
    rcases hpos with hs | hs
    · exact O1 i hi ho s hs s1 e1 g g1 g2 lt'
    · exact O2 i hi ho s' hs s1' (by rw [Function.update_self]; exact e2) g g1 g2 lt'
  obtain ⟨d, hd, X, hF⟩ := hF
  obtain ⟨eX, all⟩ : X = R ∧ ∀ g, Fol e g → g ≠ f → (x g).2 = R - 3 / 2 := by
    have h2 := hF
    rw [eS] at h2
    obtain ⟨h3, h4⟩ := S.reads (reads_final (fun i ip hi => hcc d i (S.fol hi)) h2) fun h => absurd (S.foll S.hf) (h ▸ S.tm.not_foll hp)
    exact ⟨by linarith, fun g hg gf => h4 g hg (ne (S.foll hg)) gf⟩
  subst eX
  have k0 : ∃ i, Foll n (x i).1 ∧ gap col x X i = 0 := ⟨k₀, S.foll m0.1, by unfold gap; rw [all k₀ m0.1 n0, S.row_a m0.1 n0, sub_self]⟩
  by_cases home : ∀ β q, Leads x β q → (x q).1 = β
  · exact .inr (.inl ⟨home, all, (SevenHaltSix.final_look S.tm S.even hp home hT hW hd hF k0).1⟩)
  right; right
  push Not at home
  obtain ⟨β', q, hq, hne⟩ := home
  have cp : ∀ q, (if q = p then d else col q) ∈ palette col := fun q => by split_ifs; exacts [hd, mem_palette col q]
  have pl : ∀ {β q}, Leads x β q → LeadPlace n (palette col) (SevenSeenInside.seenBy col x p d) β X (x q, if q = p then d else col q) := fun {β q} hq =>
    hF.2 β hq.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)) hq.2
  have nrow : ∀ {β q}, Leads x β q → ∀ c ∈ palette col, (x q).2 ≠ row X (rk (palette col) c) := fun {β q} hq c hc h => by
    have h1 := S.hi β q hq
    have h2 : (1 : ℝ) ≤ rk (palette col) c := by exact_mod_cast rk_pos hc
    rw [h] at h1; unfold row at h1; linarith
  have np : ∀ {β q}, Leads x β q → ¬ Placed n (palette col) (SevenSeenInside.seenBy col x p d) β X (x q, if q = p then d else col q) := fun {β q} hq h => nrow hq _ (cp q) h.2.2
  have right : ∀ q ∈ SevenSeenInside.seenBy col x p d, Foll n q.1.1 → Right (palette col) X q := by
    rcases pl hq with h | h | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (np hq)
    · exact absurd (congrArg Prod.fst h) hne
    · exact absurd h hne
    · exact h
  have mem : ∀ {i}, Foll n (x i).1 → (x i, col i) ∈ SevenSeenInside.seenBy col x p d := fun hf => SevenSeenInside.mem_seenBy (ne hf)
  have g0 : ∀ i, Foll n (x i).1 → gap col x X i = 0 := fun i hi => by
    have : (x i).2 = row X (rk (palette col) (col i)) := right _ (mem hi) hi
    unfold gap rowOf; rw [this, sub_self]
  have ex : ∀ i, Foll n (x i).1 → (x i).2 = rowOf col X i := fun i hi => sub_eq_zero.1 (g0 i hi)
  have fk := S.foll m0.1
  have ck := S.one k₀ m0.1 n0
  have hI : InService n (palette col) (SevenSeenInside.seenBy col x p d) X := by
    refine ⟨⟨_, mem (S.foll S.hf), _, mem fk, S.foll S.hf, fk, by show col f ≠ col k₀; rw [ck]; exact S.cf⟩, fun q hq hf => .inl (.inr (right q hq hf)), fun β₁ hb q₁ hq₁ hw => ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq₁
    have hj : Leads x β₁ j := ⟨hb, hw⟩
    rcases pl hj with h | h | ⟨-, -, -, q₂, hq₂, f₂, -, -, h⟩ | ⟨-, h | ⟨h, -⟩⟩
    · exact absurd h (np hj)
    · exact .inl h
    · have h1 : q₂.1.2 = row X (rk (palette col) q₂.2) := right q₂ hq₂ f₂
      unfold off at h
      rw [h1, sub_self, abs_zero] at h
      norm_num at h
    · exact h
    · exfalso
      rcases S.pal _ (cp j) with h1 | h1
      · exact h _ (mem fk) fk (ck.trans h1.symm)
      · exact h _ (mem (S.foll S.hf)) (S.foll S.hf) h1.symm
  obtain ⟨-, ef⟩ := svc hd hI
  obtain ⟨S', -⟩ := SevenSeenService.serve_of S.tm hp hI
  obtain ⟨i, hi, ho, s, -, s0, s1, -, -, e1, -⟩ := S'.lead β p hp
  have hh := half_of hn S.cells S.tm hi ho
  have es := sg_eq (col := col) (b := β) (R := X) hn S.cells hh.1
  have e1 : x p = partWay (β, X) (sg e col β X i) s := by rw [e1, es]; rfl
  have hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1 := fun b₁ l₁ h => by
    obtain ⟨_, _, hin, _⟩ := hG
    exact (hin b₁ h.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l₁)) h.2).2
  obtain ⟨zt, γ, b0, b1, e2, -, hc⟩ := SevenSeenOver.lead_go S.tm S.even hp hT hH hW hin hd hF k0
  have dest : zt = x p ∨ zt = (β, X) := by
    rcases hc with ⟨-, h⟩ | ⟨-, h3, ⟨j, hj, hF', -⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩⟩
    · exact .inr h
    · rcases hF' with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [g0 j hj] at h <;> norm_num at h
    · exact .inl h
    · exact .inr (Prod.ext h3 h)
  have fin : ∀ s', 0 ≤ s' → s' ≤ s → z = partWay (β, X) (sg e col β X i) s' →
      (x f).2 = X - 5 / 2 ∧ ∃ i, Half e β i ∧ ∃ u u' : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ u' ∧ u' ≤ 1 ∧ x p = partWay (β, X) (sg e col β X i) u ∧ z = partWay (β, X) (sg e col β X i) u' ∧
      (u < u' → (x i).2 ≠ rowOf col X i) ∧ (0 < u ∨ 0 < u' → ∀ g, Half e β g → g ≠ f → away e β g < away e β i → (x g).2 = X - 3 / 2) ∧ (u' < u → (x i).2 = rowOf col X i) :=
    fun s' h1 h2 h3 => ⟨ef, i, hh, s, s', s0, s1, h1, h2.trans s1, e1, h3, fun h => absurd h (not_lt.2 h2), fun _ g hg gf _ => all g hg.1 gf, fun _ => ex i hi⟩
  rcases dest with h | h
  · refine fin s s0 le_rfl ?_
    rw [e2, h, ← e1]; unfold partWay; exact Prod.ext (by simp) (by simp)
  · refine fin (s * (1 - γ)) (mul_nonneg s0 (sub_nonneg.2 b1)) (by nlinarith) ?_
    rw [e2, h, e1]; unfold partWay; exact Prod.ext (by simp only; ring) (by simp only; ring)

/-- There is no homecoming: `f` is lower than the others. -/
theorem no_home : ¬ ∃ H, HomeX x H := by
  rintro ⟨H, h, -⟩
  obtain ⟨-, βs, -, bs, -, hs, -⟩ := S.sides
  obtain ⟨k₀, -, -, m0, -, -, -⟩ := S.three bs
  have h1 := h k₀ ((fol_iff S.tm.n5 S.cells).1 m0.1)
  have h2 := h f ((fol_iff S.tm.n5 S.cells).1 S.hf)
  linarith [(S.lo k₀ m0.1 (ne_of_half hs m0)).1, S.pf]

/-- **One look of a leader with a bad view**: outwards on its height. -/
theorem bad (hW : ¬ ∃ H, WaitX x H) (hp : Leads x β p) (hin : offs β (x p).1 ≤ 0) (hG : ¬ Snd col x p) (hT : Turn col x p ρ z) : z.2 = (x p).2 ∧ offs β (x p).1 ≤ offs β z.1 := by
  obtain ⟨W, ⟨-, h1⟩, h2⟩ := SevenLooseHalves.break_in S.tm.n5 hp (ne_zero S.tm.n5 S.even hp.1) hT (by linarith) S.no_home hW hG
  have h3 := h1 f ((fol_iff S.tm.n5 S.cells).1 S.hf)
  have h4 := S.pf
  have h5 := (S.hi β p hp).1
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rcases h2 with h2 | ⟨h2, h6, -⟩ | ⟨-, -, h2⟩
  · linarith
  · exact ⟨h2, h6⟩
  · linarith

end Scene

end places

/-! ## The invariant of the service -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β X R d H : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f i g k p : Fin w.1.n} {s t v T N J m : ℕ} {a : Fin w.1.m}
  {x₀ : Fin w.1.n → ℝ × ℝ}

/-- `i` rests on `R`. -/
def Top (r : SepERun (axesAt δ) program w.1 w.junk) (α c R : ℝ) (i : Fin w.1.n) (t : ℕ) : Prop := (plc r α c t i).2 = R ∧ (tgt r α c t i).2 = R

/-- **The invariant**, places and targets; no lower bound on the target `d` of `f`.  `aim`, `pl`: `f` keeps its old target and is between it and its row under `R`.  `lo`: the others go down, not below their row.
`low`: a follower does not rest on `R` only if the nearer ones of its half are on their row.  `y`: the leaders are in their discs, or go outside on their height.  `way`: how they go.  `zone`: the leader of a
follower that does not rest on `R` is in its zone, and strictly under `R` if the follower is on the way to its row.  `st`: a leader goes inside from its base column only for a follower that has not got to its
row and is not on the way to it. -/
structure Era (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' f : Fin w.1.n) (R d : ℝ) (t : ℕ) : Prop where
  win : offs b (plc r α c t l).1 ≤ 0 ∧ offs b' (plc r α c t l').1 ≤ 0
  aim : (tgt r α c t f).2 = d
  pl : d ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ R - 5 / 2
  lo : ∀ i, Fol e i → i ≠ f → R - 3 / 2 ≤ (tgt r α c t i).2 ∧ (tgt r α c t i).2 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ R
  low : ∀ β i g, Base w.1.n β → Half e β i → i ≠ f → ¬ Top r α c R i t → Half e β g → g ≠ f → away e β g < away e β i → (plc r α c t g).2 = R - 3 / 2
  y : ∀ β p, Led b b' l l' β p → ((R - 1 / 3 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ R) ∧ R - 1 / 3 ≤ (tgt r α c t p).2 ∧ (tgt r α c t p).2 ≤ R) ∧
    Disc e w.1.col β R (plc r α c t p) ∧ (Disc e w.1.col β R (tgt r α c t p) ∨ (0 < offs β (tgt r α c t p).1 ∧ (tgt r α c t p).2 = (plc r α c t p).2))
  way : ∀ β p, Led b b' l l' β p → ((tgt r α c t p).2 ≤ (plc r α c t p).2 ∧ offs β (plc r α c t p).1 ≤ offs β (tgt r α c t p).1) ∨
    ∃ i, Half e β i ∧ ∃ u u' : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ u' ∧ u' ≤ 1 ∧ plc r α c t p = partWay (β, R) (sg e w.1.col β R i) u ∧ tgt r α c t p = partWay (β, R) (sg e w.1.col β R i) u' ∧
      (u' < u → (plc r α c t i).2 ≤ rowOf w.1.col R i)
  zone : ∀ β p i, Led b b' l l' β p → Half e β i → i ≠ f → ¬ Top r α c R i t →
    (Zone w.1.n (palette w.1.col).card β R (colOf e i) (plc r α c t p) ∧ Zone w.1.n (palette w.1.col).card β R (colOf e i) (tgt r α c t p)) ∧
      (R - 3 / 2 < (plc r α c t i).2 → (tgt r α c t i).2 = R - 3 / 2 → (plc r α c t p).2 < R ∧ (tgt r α c t p).2 < R)
  st : ∀ β p, Led b b' l l' β p → 0 ≤ offs β (plc r α c t p).1 → offs β (tgt r α c t p).1 < 0 →
    ∃ i, Half e β i ∧ i ≠ f ∧ R - 3 / 2 < (plc r α c t i).2 ∧ R - 3 / 2 < (tgt r α c t i).2

theorem Led.base (hp : Led b b' l l' β p) (D : Duo r α c e b b' l l') : Base w.1.n β := (hp.lead D 0).1

variable (P : Parts r α c e b b' l l' f a (R + 3 / 2) d x₀ T)

include P

theorem fol_f : Fol e f := (fol_iff P.O.duo.n5 (P.O.duo.cells 0)).2 P.hf

theorem col_a (hi : Fol e i) (h : i ≠ f) : w.1.col i = a := P.one i h ((fol_iff P.O.duo.n5 (P.O.duo.cells 0)).1 hi)

theorem row_i (hi : Fol e i) (h : i ≠ f) : rowOf w.1.col R i = R - 3 / 2 := by unfold rowOf row; rw [col_a P hi h, P.ra]; ring

theorem row_ff : rowOf w.1.col R f = R - 5 / 2 := by unfold rowOf row; rw [P.rf]; ring

theorem Era.team (E : Era r α c e b b' l l' f R d t) : Team (plc r α c t) w.1.col e := SevenLastMono.team_in P.O.duo E.win.1 E.win.2

theorem Era.scene (E : Era r α c e b b' l l' f R d t) : Scene (plc r α c t) w.1.col e f a R := by
  have D := P.O.duo
  have sub : ({a, w.1.col f} : Finset (Fin w.1.m)) = palette w.1.col := by
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) (by rw [P.k2, Finset.card_pair (Ne.symm P.hfa)])
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact P.mem
    · rw [Finset.mem_singleton.1 hj]; exact mem_palette _ _
  exact ⟨E.team P, D.even, P.n8, D.cells t, fol_f P, P.hfa, fun i h h' => col_a P h h', P.k2, P.ra, P.rf, fun j hj => by rw [← sub] at hj; simpa using hj, E.pl.2,
    fun i h h' => ⟨(E.lo i h h').1.trans (E.lo i h h').2.1, (E.lo i h h').2.2⟩, fun β i g hb hi fi h hg gf lt => E.low β i g hb hi fi (fun h' => h h'.1) hg gf lt,
    fun β p hp => (E.y β p (D.third hp)).1.1, fun β p hp => (E.y β p (D.third hp)).2.1, fun β p i hp hi fi h => (E.zone β p i (D.third hp) hi fi fun h' => h h'.1).1.1⟩

/-- **What one event does to a follower**, if it is no last step: it moves; or it looks and stays; or it is called under `R`. -/
theorem Era.foll_ev (E : Era r α c e b b' l l' f R d t) (tT : t ≤ T) (hL : ¬ LastStep r α c t) (hi : Fol e i) :
    (∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 + γ * ((tgt r α c t i).2 - (plc r α c t i).2) ∧ tgt r α c (t + 1) i = tgt r α c t i) ∨
    (r.Looks t i ∧ tgt r α c t i = plc r α c t i ∧ plc r α c (t + 1) = plc r α c t ∧ ((tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨
      ∃ β p, Led b b' l l' β p ∧ Half e β i ∧ plc r α c t p = sg e w.1.col β R i ∧ (∀ g, Half e β g → g ≠ f → away e β g < away e β i → (plc r α c t g).2 = R - 3 / 2) ∧
        rowOf w.1.col R i ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2)) := by
  have D := P.O.duo
  have S := E.scene P
  rcases D.one t i with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · exact .inl ⟨γ, b0, b1, by rw [e1, SevenOver.part_snd], e2⟩
  refine .inr ⟨hl, e0, e1, ?_⟩
  rcases S.look (P.O.no_wait tT) S.no_home hi hT with h | ⟨home, -⟩ | ⟨β, p, hp, h⟩
  · exact .inl (by rw [h])
  · by_cases hz : tgt r α c (t + 1) i = plc r α c t i
    · exact .inl (by rw [hz])
    · exact absurd (.inl ⟨i, ⟨(fol_iff D.n5 (D.cells t)).1 hi, hl, hz⟩, home⟩) hL
  · exact .inr ⟨β, p, D.third hp, h⟩

/-- **What one event does to a leader**, if it is no last step: it moves; or it looks, and goes outwards on its height or stays, or it goes along a ray under `R`, and then `f` is exactly on its row. -/
theorem Era.lead_ev (E : Era r α c e b b' l l' f R d t) (tT : t ≤ T) (hL : ¬ LastStep r α c t) (hp : Led b b' l l' β p) :
    (∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c (t + 1) p = partWay (plc r α c t p) (tgt r α c t p) γ ∧ tgt r α c (t + 1) p = tgt r α c t p) ∨
    (r.Looks t p ∧ plc r α c (t + 1) = plc r α c t ∧ (((tgt r α c (t + 1) p).2 = (plc r α c t p).2 ∧ offs β (plc r α c t p).1 ≤ offs β (tgt r α c (t + 1) p).1) ∨
      ((plc r α c t f).2 = R - 5 / 2 ∧ ∃ i, Half e β i ∧ ∃ u u' : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ u' ∧ u' ≤ 1 ∧ plc r α c t p = partWay (β, R) (sg e w.1.col β R i) u ∧
        tgt r α c (t + 1) p = partWay (β, R) (sg e w.1.col β R i) u' ∧ (u < u' → (plc r α c t i).2 ≠ rowOf w.1.col R i) ∧
        (0 < u ∨ 0 < u' → ∀ g, Half e β g → g ≠ f → away e β g < away e β i → (plc r α c t g).2 = R - 3 / 2) ∧ (u' < u → (plc r α c t i).2 = rowOf w.1.col R i)))) := by
  have D := P.O.duo
  have S := E.scene P
  have hl := hp.lead D t
  rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hlo, -, e1, hT⟩
  · exact .inl ⟨γ, b0, b1, e1, e2⟩
  refine .inr ⟨hlo, e1, ?_⟩
  by_cases hG : Snd w.1.col (plc r α c t) p
  · rcases S.lead (P.O.no_wait tT) S.no_home hl hG hT with h | ⟨home, -, h⟩ | h
    · exact .inl (by rw [h]; exact ⟨rfl, le_rfl⟩)
    · by_cases hz : tgt r α c (t + 1) p = plc r α c t p
      · exact .inl (by rw [hz]; exact ⟨rfl, le_rfl⟩)
      · exact absurd (.inr ⟨β, p, hl, home β p hl, hlo, hG, hz, h⟩) hL
    · exact .inr h
  · refine .inl (S.bad (P.O.no_wait tT) hl ?_ hG hT)
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact E.win.1
    · exact E.win.2

omit P in
theorem ray_zone (D : Duo r α c e b b' l l') {u : ℝ} {z : ℝ × ℝ} (hb : Base w.1.n β) (hi : Half e β i) (hf : Half e β g) (far : away e β i ≤ away e β g) (u0 : 0 ≤ u) (u1 : u ≤ 1)
    (hz : z = partWay (β, R) (sg e w.1.col β R g) u) : Zone w.1.n (palette w.1.col).card β R (colOf e i) z := by
  have hb0 := ne_zero D.n5 D.even hb
  exact zone_ray D.n5 D.even hb (on_col i) hi.2 (foll_far hi.1 hb) (on_col g) hf.2 (foll_far hf.1 hb) (rk_pos (mem_palette w.1.col g)) (rk_le _ _) far u0 u1
    (by rw [hz, SevenLastBadInside.ray_offs hb0]; rfl) (by rw [hz, SevenLastBadInside.ray_snd]; unfold sg; ring)

theorem one_card : 1 ≤ (palette w.1.col).card := by rw [P.k2]; norm_num

/-- One event keeps a leader in the zone of a follower whose nearer ones are on their rows, and strictly under `R`. -/
theorem Era.zone_step (E : Era r α c e b b' l l' f R d t) (tT : t ≤ T) (hL : ¬ LastStep r α c t) (hp : Led b b' l l' β p) (hi : Half e β i) (fi : i ≠ f)
    (near : ∀ g, Half e β g → g ≠ f → away e β g < away e β i → (plc r α c t g).2 = R - 3 / 2)
    (z1 : Zone w.1.n (palette w.1.col).card β R (colOf e i) (plc r α c t p)) (z2 : Zone w.1.n (palette w.1.col).card β R (colOf e i) (tgt r α c t p)) :
    (Zone w.1.n (palette w.1.col).card β R (colOf e i) (plc r α c (t + 1) p) ∧ Zone w.1.n (palette w.1.col).card β R (colOf e i) (tgt r α c (t + 1) p)) ∧
      (R - 3 / 2 < (plc r α c t i).2 → (plc r α c t p).2 < R ∧ (tgt r α c t p).2 < R → (plc r α c (t + 1) p).2 < R ∧ (tgt r α c (t + 1) p).2 < R) := by
  have D := P.O.duo
  have hb := Led.base hp D
  have hb0 := hp.b0 D
  have foi := foll_far hi.1 hb
  have oi := on_col (e := e) i
  rcases E.lead_ev P tT hL hp with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, e1, ⟨h1, h2⟩ | ⟨ef, j, hj, u, u', u0, u1, u0', u1', p1, p2, m0, m1, m2⟩⟩
  · rw [e1, e2]
    exact ⟨⟨z1.mix hb0 z2 b0 b1, z2⟩, fun _ h => ⟨by rw [SevenOver.part_snd]; exact mix_lt b0 b1 h.1 h.2, h.2⟩⟩
  · rw [e1]
    exact ⟨⟨z1, z1.down D.n5 D.even hb oi hi.2 foi (one_card P) h1.le h2⟩, fun _ h => ⟨h.1, by rw [h1]; exact h.1⟩⟩
  rw [e1]
  have a2 := (sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hb hj.1 hj.2).2.1
  have up : (plc r α c t p).2 < R → 0 < u := fun h => by
    rcases u0.eq_or_lt with h0 | h0
    · rw [p1, SevenLastBadInside.ray_snd, ← h0] at h; linarith
    · exact h0
  rcases lt_or_ge (away e β j) (away e β i) with lt | ge
  · have uz : u = 0 := by
      by_contra h
      exact zone_not_near D.n5 D.even hb oi hi.2 foi (on_col j) hj.2 (foll_far hj.1 hb) (rk_pos (mem_palette w.1.col j)) (rk_le _ _) lt
        (lt_of_le_of_ne u0 (Ne.symm h)) (by rw [p1, SevenLastBadInside.ray_offs hb0]; rfl) (by rw [p1, SevenLastBadInside.ray_snd]; unfold sg; ring) z1
    have uz' : u' = 0 := by
      by_contra h
      refine m0 (by rw [uz]; exact lt_of_le_of_ne u0' (Ne.symm h)) ?_
      by_cases jf : j = f
      · rw [jf, ef, row_ff P]
      · rw [near j hj jf lt, row_i P hj.1 jf]
    refine ⟨⟨z1, ?_⟩, fun _ h => absurd (up h.1) (by rw [uz]; exact lt_irrefl _)⟩
    have e3 : tgt r α c (t + 1) p = (β, R) := by rw [p2, uz']; unfold partWay; exact Prod.ext (by simp) (by simp)
    rw [e3]; exact zone_base D.n5 D.even hb oi hi.2 foi (one_card P)
  · refine ⟨⟨z1, ray_zone D hb hi hj ge u0' u1' p2⟩, fun h h' => ⟨h'.1, ?_⟩⟩
    rcases u0'.eq_or_lt with h0 | h0
    · exfalso
      have hr := m2 (by rw [← h0]; exact up h'.1)
      rcases ge.eq_or_lt with h1 | h1
      · obtain rfl : i = j := SevenRowGroups.dist_inj D.n5 D.even hb h1
        rw [hr, row_i P hi.1 fi] at h; exact lt_irrefl _ h
      · exact h.ne' (m1 (.inl (up h'.1)) i hi fi h1)
    · rw [p2, SevenLastBadInside.ray_snd]; nlinarith

/-- The leader of a follower that is called is in its zone with its target, and strictly under `R`. -/
theorem Era.called (E : Era r α c e b b' l l' f R d t) (hp : Led b b' l l' β p) (hi : Half e β i) (fi : i ≠ f) (e3 : plc r α c t p = sg e w.1.col β R i) :
    (Zone w.1.n (palette w.1.col).card β R (colOf e i) (plc r α c t p) ∧ Zone w.1.n (palette w.1.col).card β R (colOf e i) (tgt r α c t p)) ∧
      (R - 3 / 2 < (plc r α c t i).2 → (plc r α c t p).2 < R ∧ (tgt r α c t p).2 < R) := by
  have D := P.O.duo
  have hb := Led.base hp D
  have tm := E.team P
  have a2 := (sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hb hi.1 hi.2).2.1
  rw [← e3] at a2
  have z1 := ray_zone D (R := R) hb hi hi le_rfl zero_le_one le_rfl (z := plc r α c t p) (by rw [e3]; unfold partWay; exact Prod.ext (by simp) (by simp))
  rcases E.way β p hp with ⟨h1, h2⟩ | ⟨j, hj, u, u', u0, u1, u0', u1', p1, p2, hq⟩
  · exact ⟨⟨z1, z1.down D.n5 D.even hb (on_col i) hi.2 (foll_far hi.1 hb) (one_card P) h1 h2⟩, fun _ => ⟨a2, h1.trans_lt a2⟩⟩
  obtain ⟨f1, f2, -⟩ := of_half D.n5 (D.cells t) hj
  obtain ⟨i1, i2, -⟩ := of_half D.n5 (D.cells t) hi
  obtain ⟨rfl, rfl⟩ := tm.signal_inj (Ξ := R) (s := u) hb f1.foll f2 i1.foll i2 u0 u1 (by
    rw [sg_eq D.n5 (D.cells t) hj.1, sg_eq D.n5 (D.cells t) hi.1, ← e3, p1]; rfl)
  refine ⟨⟨z1, ray_zone D hb hi hi le_rfl u0' u1' p2⟩, fun h => ⟨a2, ?_⟩⟩
  have : u' = 1 := le_antisymm u1' (by
    by_contra h'
    have := hq (not_le.1 h')
    rw [row_i P hi.1 fi] at this
    exact absurd this (not_le.2 h))
  subst this
  rw [p2, ← p1]; exact a2

/-- **One event keeps the invariant**, if it is no last step and no leader is outside after it. -/
theorem Era.next (E : Era r α c e b b' l l' f R d t) (tT : t ≤ T) (hL : ¬ LastStep r α c t) (W : offs b (plc r α c (t + 1) l).1 ≤ 0 ∧ offs b' (plc r α c (t + 1) l').1 ≤ 0) :
    Era r α c e b b' l l' f R d (t + 1) := by
  have D := P.O.duo
  have hn := D.n5
  have ff := fol_f P
  have dR : d ≤ R - 5 / 2 := E.pl.1.trans E.pl.2
  have win' : ∀ {β p}, Led b b' l l' β p → offs β (plc r α c (t + 1) p).1 ≤ 0 := fun hp => by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [W.1, W.2]
  have stay : ∀ {g}, Fol e g → g ≠ f → (plc r α c t g).2 = R - 3 / 2 → (plc r α c (t + 1) g).2 = R - 3 / 2 := fun {g} hg gf h => by
    have h1 := E.lo g hg gf
    rcases E.foll_ev P tT hL hg with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, h, show (tgt r α c t g).2 = R - 3 / 2 by linarith [h1.1, h1.2.1]]; ring
    · rw [e1]; exact h
  -- a follower that does not rest on `R` after the event
  have off : ∀ {β i}, Base w.1.n β → Half e β i → i ≠ f → ¬ Top r α c R i (t + 1) → (∀ g, Half e β g → g ≠ f → away e β g < away e β i → (plc r α c t g).2 = R - 3 / 2) ∧
      ∀ p, Led b b' l l' β p → (Zone w.1.n (palette w.1.col).card β R (colOf e i) (plc r α c t p) ∧ Zone w.1.n (palette w.1.col).card β R (colOf e i) (tgt r α c t p)) ∧
        (R - 3 / 2 < (plc r α c (t + 1) i).2 → (tgt r α c (t + 1) i).2 = R - 3 / 2 → R - 3 / 2 < (plc r α c t i).2 ∧ (plc r α c t p).2 < R ∧ (tgt r α c t p).2 < R) := fun {β i} hb hi fi nt => by
    rcases E.foll_ev P tT hL hi.1 with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, e0, e1, h⟩
    · have nt' : ¬ Top r α c R i t := fun ⟨h1, h2⟩ => nt ⟨by rw [e1, h1, h2]; ring, by rw [e2, h2]⟩
      refine ⟨fun g hg gf lt => E.low β i g hb hi fi nt' hg gf lt, fun p hp => ⟨(E.zone β p i hp hi fi nt').1, fun h1 h2 => ?_⟩⟩
      rw [e2] at h2
      have h3 : R - 3 / 2 < (plc r α c t i).2 := by
        rw [e1, h2] at h1
        by_contra h4
        nlinarith [not_lt.1 h4]
      exact ⟨h3, (E.zone β p i hp hi fi nt').2 h3 h2⟩
    · rcases h with h | ⟨β', p', hp', h1, h2, h3, -⟩
      · have nt' : ¬ Top r α c R i t := fun ⟨h1, h2⟩ => nt ⟨by rw [e1, h1], by rw [h, h1]⟩
        refine ⟨fun g hg gf lt => E.low β i g hb hi fi nt' hg gf lt, fun p hp => ⟨(E.zone β p i hp hi fi nt').1, fun h1 h2 => ?_⟩⟩
        rw [e1] at h1; rw [h] at h2; exact absurd h2 h1.ne'
      · obtain rfl := own_unique (Led.base hp' D) hb (on_col i) h1.2 hi.2
        refine ⟨h3, fun p hp => ?_⟩
        obtain rfl := hp'.one hp D
        obtain ⟨k1, k2⟩ := E.called P hp hi fi h2
        exact ⟨k1, fun h4 _ => by rw [e1] at h4; exact ⟨h4, k2 h4⟩⟩
  refine ⟨W, ?_, ?_, fun i hi fi => ?_, fun β i g hb hi fi nt hg gf lt => stay hg.1 gf ((off hb hi fi nt).1 g hg gf lt), fun β p hp => ?_, fun β p hp => ?_, fun β p i hp hi fi nt => ?_, fun β p hp h1 h2 => ?_⟩
  · rcases E.foll_ev P tT hL ff with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, h | ⟨-, -, -, -, -, -, h1, h2⟩⟩
    · rw [e2]; exact E.aim
    · rw [h, ← e0]; exact E.aim
    · have h3 := E.aim
      rw [e0] at h3
      rw [row_ff P] at h1
      linarith
  · rcases E.foll_ev P tT hL ff with ⟨γ, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, E.aim]; exact ⟨mix_ge b0 b1 E.pl.1 le_rfl, mix_le b0 b1 E.pl.2 dR⟩
    · rw [e1]; exact E.pl
  · obtain ⟨l1, l2, l3⟩ := E.lo i hi fi
    rcases E.foll_ev P tT hL hi with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, -, e1, h | ⟨-, -, -, -, -, -, h1, h2⟩⟩
    · rw [e1, e2]; exact ⟨l1, mix_ge b0 b1 l2 le_rfl, mix_le b0 b1 l3 (l2.trans l3)⟩
    · rw [e1, h]; exact ⟨l1.trans l2, le_rfl, l3⟩
    · rw [e1]; rw [row_i P hi fi] at h1; exact ⟨h1, h2, l3⟩
  · have hb := Led.base hp D
    have hb0 := hp.b0 D
    obtain ⟨⟨y1, y2⟩, d1, d2⟩ := E.y β p hp
    rcases E.lead_ev P tT hL hp with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, e1, ⟨h1, h2⟩ | ⟨-, j, hj, u, u', u0, u1, u0', u1', p1, p2, -⟩⟩
    · refine ⟨by rw [e1, e2, SevenOver.part_snd]; exact ⟨⟨mix_ge b0 b1 y1.1 y2.1, mix_le b0 b1 y1.2 y2.2⟩, y2⟩, ?_, ?_⟩
      · rcases d2 with d2 | ⟨d2, d3⟩
        · rw [e1]; exact d1.mix hn D.even hb d2 b0 b1
        · refine d1.out (by rw [e1, SevenOver.part_snd, d3]; ring) ?_ (win' hp) hn D.even hb
          rw [e1, SevenOver.part_fst, offs_mix hb0]
          have : offs β (plc r α c t p).1 ≤ 0 := by
            rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [E.win.1, E.win.2]
          nlinarith
      · rw [e2]
        exact d2.imp_right fun h => ⟨h.1, by rw [e1, SevenOver.part_snd, h.2]; ring⟩
    · rw [e1, h1]
      refine ⟨⟨y1, y1⟩, d1, ?_⟩
      by_cases h3 : offs β (tgt r α c (t + 1) p).1 ≤ 0
      · exact .inl (d1.out h1 h2 h3 hn D.even hb)
      · exact .inr ⟨not_le.1 h3, rfl⟩
    · obtain ⟨-, a2, a3, -⟩ := sg_point (col := w.1.col) (Ξ := R) hn D.even hb hj.1 hj.2
      rw [e1]
      refine ⟨⟨y1, ?_⟩, d1, .inl (by rw [p2]; exact ray_disc hn D.even hb hj u0' u1')⟩
      rw [p2, SevenLastBadInside.ray_snd]
      constructor <;> nlinarith
  · have hb0 := hp.b0 D
    rcases E.lead_ev P tT hL hp with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, e1, ⟨h1, h2⟩ | ⟨-, j, hj, u, u', u0, u1, u0', u1', p1, p2, -, -, m2⟩⟩
    · rcases E.way β p hp with ⟨h1, h2⟩ | ⟨j, hj, u, u', u0, u1, u0', u1', p1, p2, q⟩
      · left
        rw [e1, e2, SevenOver.part_snd, SevenOver.part_fst, offs_mix hb0]
        exact ⟨mix_ge b0 b1 h1 le_rfl, mix_le b0 b1 h2 le_rfl⟩
      · refine .inr ⟨j, hj, u + γ * (u' - u), u', mix_ge b0 b1 u0 u0', mix_le b0 b1 u1 u1', u0', u1', ?_, by rw [e2, p2], fun h => ?_⟩
        · rw [e1, p1, p2]; unfold partWay
          exact Prod.ext (by simp only; ring) (by simp only; ring)
        · have h3 := q (by
            by_contra h'
            have := mix_le b0 b1 (not_lt.1 h') le_rfl
            linarith)
          by_cases jf : j = f
          · subst jf
            rw [row_ff P]
            rcases E.foll_ev P tT hL ff with ⟨γ, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
            · rw [e1, E.aim]; exact mix_le b0 b1 E.pl.2 dR
            · rw [e1]; exact E.pl.2
          · rw [row_i P hj.1 jf] at h3 ⊢
            have := E.lo j hj.1 jf
            exact (stay hj.1 jf (by linarith)).le
    · left; rw [e1]; exact ⟨h1.le, h2⟩
    · right; rw [e1]; exact ⟨j, hj, u, u', u0, u1, u0', u1', p1, p2, fun h => (m2 h).le⟩
  · obtain ⟨o1, o2⟩ := off (Led.base hp D) hi fi nt
    obtain ⟨⟨z1, z2⟩, o3⟩ := o2 p hp
    obtain ⟨n1, n2⟩ := E.zone_step P tT hL hp hi fi o1 z1 z2
    exact ⟨n1, fun h1 h2 => n2 (o3 h1 h2).1 (o3 h1 h2).2⟩
  · have hb := Led.base hp D
    have hb0 := hp.b0 D
    rcases E.lead_ev P tT hL hp with ⟨γ, b0, b1, e1, e2⟩ | ⟨hlo, e1, ⟨h3, h4⟩ | ⟨ef, j, hj, u, u', u0, u1, u0', u1', p1, p2, m0, -⟩⟩
    · rw [e2] at h2
      have h3 : 0 ≤ offs β (plc r α c t p).1 := by
        by_contra h3
        rw [e1, SevenOver.part_fst, offs_mix hb0] at h1
        exact absurd h1 (not_le.2 (mix_lt b0 b1 (not_le.1 h3) h2))
      obtain ⟨j, hj, jf, j1, j2⟩ := E.st β p hp h3 h2
      refine ⟨j, hj, jf, ?_⟩
      rcases E.foll_ev P tT hL hj.1 with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, -, e1, h | ⟨β', p', hp', h4, h5, -⟩⟩
      · rw [e1, e2]
        have := mix_lt b0 b1 (neg_lt_neg j1) (neg_lt_neg j2)
        exact ⟨by linarith, j2⟩
      · rw [e1, h]; exact ⟨j1, j1⟩
      · exfalso
        obtain rfl := own_unique (Led.base hp' D) hb (on_col j) h4.2 hj.2
        obtain rfl := hp'.one hp D
        rw [h5] at h3
        exact absurd (sg_point (col := w.1.col) (Ξ := R) hn D.even hb hj.1 hj.2).1 (not_lt.2 h3)
    · rw [e1] at h1; exact absurd (h1.trans h4) (not_le.2 h2)
    · rw [e1] at h1 ⊢
      have a1 := (sg_point (col := w.1.col) (Ξ := R) hn D.even hb hj.1 hj.2).1
      have uz : u = 0 := by
        by_contra h
        have := mul_neg_of_pos_of_neg (lt_of_le_of_ne u0 (Ne.symm h)) a1
        rw [p1, SevenLastBadInside.ray_offs hb0] at h1; linarith
      have up : u < u' := by
        rw [uz]
        by_contra h
        have : u' = 0 := le_antisymm (not_lt.1 h) u0'
        rw [p2, SevenLastBadInside.ray_offs hb0, this, zero_mul] at h2; exact lt_irrefl _ h2
      have h3 := m0 up
      have jf : j ≠ f := fun h => h3 (by rw [h, ef, row_ff P])
      rw [row_i P hj.1 jf] at h3
      obtain ⟨l1, l2, -⟩ := E.lo j hj.1 jf
      have h4 : R - 3 / 2 < (plc r α c t j).2 := lt_of_le_of_ne (l1.trans l2) (Ne.symm h3)
      have e2 : tgt r α c (t + 1) j = tgt r α c t j := by
        rcases D.one t j with ⟨-, -, -, -, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd (hp.lead D t) (by rw [← SevenNoSink.looks_same h hlo]; exact fun h' => hj.1 (by
            have := (E.team P).not_foll h'
            exact absurd ((fol_iff hn (D.cells t)).1 hj.1).foll this))
      refine ⟨j, hj, jf, h4, ?_⟩
      rw [e2]
      refine lt_of_le_of_ne l1 fun h5 => ?_
      have nt : ¬ Top r α c R j t := fun h => by have := h.2; linarith
      have := ((E.zone β p j hp hj jf nt).2 h4 h5.symm).1
      rw [p1, SevenLastBadInside.ray_snd, uz] at this; linarith

end run

/-! ## The run up to the first last step -/

section turns

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β X R d H : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f i g k p : Fin w.1.n} {s t v T N J m : ℕ} {a : Fin w.1.m}
  {x₀ : Fin w.1.n → ℝ × ℝ}

theorem Led.symm (h : Led b b' l l' β p) : Led b' b l' l β p := Or.symm h

theorem Era.symm (E : Era r α c e b b' l l' f R d t) : Era r α c e b' b l' l f R d t :=
  ⟨E.win.symm, E.aim, E.pl, E.lo, E.low, fun β p h => E.y β p h.symm, fun β p h => E.way β p h.symm, fun β p i h => E.zone β p i h.symm, fun β p h => E.st β p h.symm⟩

section all

variable (P : Parts r α c e b b' l l' f a (R + 3 / 2) d x₀ T)

include P

/-- No leader is outside after an event that is no last step: from outside it would end the start. -/
theorem Era.not_out (E : Era r α c e b b' l l' f R d t) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hL : ¬ LastStep r α c t)
    (hE : r.EpochsBetween (N + 2) (t + 1) T) : offs b' (plc r α c (t + 1) l').1 ≤ 0 := by
  have D := P.O.duo
  have tT : t + 1 ≤ T := epochs_le hE
  have ff := fol_f P
  have dR : d ≤ R - 5 / 2 := E.pl.1.trans E.pl.2
  by_contra h
  obtain ⟨v, v1, v2, v3, v4⟩ := SevenLastInside.first_outside D D.b0' E.win.2 (Nat.le_succ t) (not_le.1 h)
  have hv : v = t + 1 := by
    by_contra h'
    have : v = t := by omega
    exact absurd E.win.2 (not_le.2 (this ▸ v3))
  subst hv
  refine SevenLastDown.out_inv P.O hH hN ⟨v3, v4⟩ (P := fun u => ((plc r α c u f).2 ≤ R - 5 / 2 ∧ (tgt r α c u f).2 ≤ R - 5 / 2) ∧
    ∀ i, Fol e i → i ≠ f → R - 3 / 2 ≤ (plc r α c u i).2 ∧ R - 3 / 2 ≤ (tgt r α c u i).2) ⟨?_, fun i hi fi => ?_⟩ (fun u hu hP => ?_) (fun u hu ho hP => ?_) hE
  · rcases E.foll_ev P (by omega) hL ff with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, -, e1, h | ⟨-, -, -, -, -, -, -, h2⟩⟩
    · rw [e1, e2, E.aim]; exact ⟨mix_le b0 b1 E.pl.2 dR, dR⟩
    · rw [e1, h]; exact ⟨E.pl.2, E.pl.2⟩
    · rw [e1]; exact ⟨E.pl.2, h2.trans E.pl.2⟩
  · obtain ⟨l1, l2, -⟩ := E.lo i hi fi
    rcases E.foll_ev P (by omega) hL hi with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, -, e1, h | ⟨-, -, -, -, -, -, h1, -⟩⟩
    · rw [e1, e2]; exact ⟨mix_ge b0 b1 (l1.trans l2) l1, l1⟩
    · rw [e1, h]; exact ⟨l1.trans l2, l1.trans l2⟩
    · rw [e1]; rw [row_i P hi fi] at h1; exact ⟨l1.trans l2, h1⟩
  · rintro ⟨H, h, -⟩
    obtain ⟨k, -, -, ⟨k1, k2⟩, -⟩ := crowd_eight (t := u) D P.n8 f f
    have kf : k ≠ f := fun h => k1 (by simp [h])
    have h1 := (hP.2 k ((fol_iff D.n5 (D.cells u)).2 k2) kf).1
    have h2 := hP.1.1
    rw [h k k2] at h1
    rw [h f (D.inner u P.hf)] at h2
    linarith
  · have step : ∀ i, Fol e i → (∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ (plc r α c (u + 1) i).2 = (plc r α c u i).2 + γ * ((tgt r α c u i).2 - (plc r α c u i).2) ∧ tgt r α c (u + 1) i = tgt r α c u i) ∨
        plc r α c (u + 1) = plc r α c u ∧ tgt r α c (u + 1) i = plc r α c u i := fun i hi => by
      rcases D.one u i with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
      · exact .inl ⟨γ, b0, b1, by rw [e1, SevenOver.part_snd], e2⟩
      · exact .inr ⟨e1, SevenLastMono.out_stay P.O hu.le ((fol_iff D.n5 (D.cells u)).1 hi) hT (D.lead' u) ho⟩
    refine ⟨?_, fun i hi fi => ?_⟩
    · rcases step f ff with ⟨γ, b0, b1, e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact ⟨mix_le b0 b1 hP.1.1 hP.1.2, hP.1.2⟩
      · rw [e1, e2]; exact ⟨hP.1.1, hP.1.1⟩
    · obtain ⟨p1, p2⟩ := hP.2 i hi fi
      rcases step i hi with ⟨γ, b0, b1, e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact ⟨mix_ge b0 b1 p1 p2, p2⟩
      · rw [e1, e2]; exact ⟨p1, p1⟩

/-- **The invariant holds until the first last step.** -/
theorem Era.until (E : Era r α c e b b' l l' f R d s) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hs : s ≤ t)
    (hL : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (N + 2) t T) : Era r α c e b b' l l' f R d t := by
  induction t, hs using Nat.le_induction with
  | base => exact E
  | succ t ht ih =>
    have E' := ih (fun v h1 h2 => hL v h1 (by omega)) (epochs_earlier (Nat.le_succ t) hE)
    have h := hL t ht (Nat.lt_succ_self t)
    have tT : t + 1 ≤ T := epochs_le hE
    exact E'.next P (by omega) h ⟨E'.symm.not_out P.symm hH.symm hN h hE, E'.not_out P hH hN h hE⟩

/-! ## The state at a last step -/

/-- **At a last step** all followers but `f` are on their rows under `R`, places and targets, and the leaders are on their base columns and do not go inside. -/
theorem Era.last (E : Era r α c e b b' l l' f R d t) (tT : t ≤ T) (hL : LastStep r α c t) :
    (∀ i, Fol e i → i ≠ f → (plc r α c t i).2 = R - 3 / 2 ∧ (tgt r α c t i).2 = R - 3 / 2) ∧ ∀ β p, Led b b' l l' β p → (plc r α c t p).1 = β ∧ 0 ≤ offs β (tgt r α c t p).1 := by
  have D := P.O.duo
  have S := E.scene P
  have key : (∀ i, Fol e i → i ≠ f → (plc r α c t i).2 = R - 3 / 2) ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
    rcases hL with ⟨g, ⟨hg, hl, hne⟩, home⟩ | ⟨β, p, hp, h1, hl, hS, hne, h2⟩
    · rcases S.look (P.O.no_wait tT) S.no_home ((fol_iff D.n5 (D.cells t)).2 hg) (D.look hl).2.2 with h | ⟨-, h⟩ | ⟨β, p, hp, hi, h, -⟩
      · exact absurd h hne
      · exact ⟨h, home⟩
      · exfalso
        have h3 := (sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hp.1 hi.1 hi.2).1
        rw [← h, home β p hp, offs_base (ne_zero D.n5 D.even hp.1)] at h3
        exact lt_irrefl _ h3
    · rcases S.lead (P.O.no_wait tT) S.no_home hp hS (D.look hl).2.2 with h | ⟨home, h, -⟩ | ⟨-, i, hi, u, u', -, -, -, -, p1, p2, -⟩
      · exact absurd h hne
      · exact ⟨h, home⟩
      · exfalso
        have hb0 := ne_zero D.n5 D.even hp.1
        have h3 := (sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hp.1 hi.1 hi.2).1
        have z : ∀ {q : ℝ × ℝ} {v : ℝ}, q = partWay (β, R) (sg e w.1.col β R i) v → q.1 = β → v = 0 := fun {q v} hq h => by
          have h4 := SevenLastBadInside.ray_offs hb0 (R := R) (S := sg e w.1.col β R i) (u := v)
          rw [← hq, h, offs_base hb0] at h4
          exact (mul_eq_zero.1 h4.symm).resolve_right h3.ne
        rw [z p1 h1] at p1
        rw [z p2 h2] at p2
        exact hne (p2.trans p1.symm)
  refine ⟨fun i hi fi => ⟨key.1 i hi fi, ?_⟩, fun β p hp => ⟨key.2 β p (hp.lead D t), ?_⟩⟩
  · have := E.lo i hi fi
    have := key.1 i hi fi
    linarith [(E.lo i hi fi).1, (E.lo i hi fi).2.1]
  · by_contra h
    obtain ⟨i, hi, fi, h1, -⟩ := E.st β p hp (by rw [key.2 β p (hp.lead D t), offs_base (hp.b0 D)]) (not_le.1 h)
    exact h1.ne' (key.1 i hi.1 fi)

/-! ## The invariant and the order of the old targets when the service begins -/

theorem in0 (hi : Fol e i) : Inner w.1.n (plc r α c 0 i).1 := (fol_iff P.O.duo.n5 (P.O.duo.cells 0)).1 hi

theorem below_i (hi : Fol e i) (h : i ≠ f) : SevenSeenService.below w.1.col i = 3 / 2 := by unfold SevenSeenService.below; rw [col_a P hi h, P.ra]; norm_num

theorem below_f : SevenSeenService.below w.1.col f = 5 / 2 := by unfold SevenSeenService.below; rw [P.rf]; norm_num

/-- With a target off `R` a follower is the nearest one of its half, `f` not counted: it was called by the leader of its half. -/
theorem way_only (h0 : x₀ = plc r α c v) (W : Way r α c b b' l l' f (R + 3 / 2) d x₀ s) (hi : Half e β i) (hb : Base w.1.n β) (fi : i ≠ f) (ne : (tgt r α c s i).2 ≠ R)
    (hg : Half e β g) (gf : g ≠ f) : away e β i ≤ away e β g := by
  have D := P.O.duo
  have n6 : 6 ≤ w.1.n := by have := P.n8; omega
  have cx : Settle.Cells x₀ e := h0 ▸ D.cells v
  obtain ⟨-, h4⟩ := (W.fits i fi (in0 P hi.1)).2
  obtain ⟨β', q, hq, C, -⟩ := h4 (by rw [P.row_a fi (in0 P hi.1)]; intro h; exact ne (by linarith))
  have ci := C.2.1
  by_cases ho : Own β' (x₀ i).1
  · rw [at_col D.n5 cx hi.1] at ho
    obtain rfl := own_unique hq.1 hb (on_col i) ho hi.2
    have := C.2.2 g ((fol_iff D.n5 cx).1 hg.1).foll (((col_a P hg.1 gf).trans (col_a P hi.1 fi).symm).trans ci)
    rwa [at_col D.n5 cx hi.1, at_col D.n5 cx hg.1] at this
  · obtain ⟨j, -, jf, -, ij, -, oj, -, -⟩ := SevenLastMono.pair_ex (g := f) P.tm cx D.even n6 hq.1 (.inr P.n8)
    have fj := (fol_iff D.n5 cx).2 ij
    have h6 := C.2.2 j ij.foll (((col_a P fj jf).trans (col_a P hi.1 fi).symm).trans ci)
    exact absurd h6 (not_le.2 (SevenOwnRank.own_closer P.tm D.even hq.1 ij.foll ((fol_iff D.n5 cx).1 hi.1).foll oj ho))

/-- **The invariant holds when the service begins.** -/
theorem era_of_served (h0 : x₀ = plc r α c v) (W : Way r α c b b' l l' f (R + 3 / 2) d x₀ s) (S : Served r α c b b' l l' f R s) : Era r α c e b b' l l' f R d s := by
  have D := P.O.duo
  have hn := D.n5
  have inn : ∀ {i}, Fol e i → Inner w.1.n (plc r α c s i).1 := fun hi => (fol_iff hn (D.cells s)).1 hi
  have pf : (plc r α c s f).2 = R - 5 / 2 := by rw [S.row, row_ff P]
  have ld : ∀ {β p}, Led b b' l l' β p → plc r α c s p = (β, R) ∧ (tgt r α c s p).2 = R ∧ 0 ≤ offs β (tgt r α c s p).1 := fun hp => by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [S.lead, S.lead']
  have cen : ∀ {β : ℝ} {z : ℝ × ℝ}, β ≠ 0 → offs β z.1 = 0 → z.2 = R → Disc e w.1.col β R z := fun h h1 h2 => .inl (by rw [h1, h2]; norm_num)
  refine ⟨⟨by rw [S.lead.1, offs_base D.b0], by rw [S.lead'.1, offs_base D.b0']⟩, W.aim, ⟨W.pl.1, pf.le⟩, fun i hi fi => ?_, fun β i g hb hi fi nt hg gf lt => ?_, fun β p hp => ?_, fun β p hp => ?_,
    fun β p i hp hi fi _ => ?_, fun β p hp _ h => absurd (ld hp).2.2 (not_le.2 h)⟩
  · obtain ⟨h1, h2, h3⟩ := S.foll i fi (inn hi)
    rw [h1]; exact ⟨by linarith, h3, le_rfl⟩
  · exact absurd (way_only P h0 W hi hb fi (fun h => nt ⟨(S.foll i fi (inn hi.1)).1, h⟩) hg gf) (not_le.2 lt)
  · obtain ⟨h1, h2, h3⟩ := ld hp
    have hb0 := hp.b0 D
    refine ⟨by rw [h1, h2]; norm_num, cen hb0 (by rw [h1, offs_base hb0]) (by rw [h1]), ?_⟩
    rcases h3.eq_or_lt with h | h
    · exact .inl (cen hb0 h.symm h2)
    · exact .inr ⟨h, by rw [h1, h2]⟩
  · obtain ⟨h1, h2, h3⟩ := ld hp
    left; rw [h1, h2, offs_base (hp.b0 D)]; exact ⟨le_rfl, h3⟩
  · obtain ⟨h1, h2, h3⟩ := ld hp
    have hb := Led.base hp D
    have z := zone_base (R := R) hn D.even hb (on_col i) hi.2 (foll_far hi.1 hb) (one_card P)
    rw [h1]
    refine ⟨⟨z, z.down hn D.even hb (on_col i) hi.2 (foll_far hi.1 hb) (one_card P) h2.le (by rw [offs_base (hp.b0 D)]; exact h3)⟩, fun _ h => ?_⟩
    have := (S.foll i fi (inn hi.1)).2.1
    linarith

/-- A half when the service begins and `f` rests. -/
theorem half_of_served (h0 : x₀ = plc r α c v) (W : Way r α c b b' l l' f (R + 3 / 2) d x₀ s) (S : Served r α c b b' l l' f R s) (hd : d = R - 5 / 2) : HalfKept r α c b' l' s := by
  have D := P.O.duo
  have n6 : 6 ≤ w.1.n := by have := P.n8; omega
  have tm := (era_of_served P h0 W S).team P
  have hb := (D.lead' s).1
  have pf : (plc r α c s f).2 = R - 5 / 2 := by rw [S.row, row_ff P]
  obtain ⟨ν, a', V, q, hq, qν⟩ := nearest_ex tm (D.cells s) n6 D.even hb
  have H : ∀ {g}, g ∈ SevenSeenService.halfOf (plc r α c s) b' → Half e b' g := fun hg => half_of D.n5 (D.cells s) tm (mem_half.1 hg).1 (mem_half.1 hg).2
  have inn : ∀ {i}, Fol e i → Inner w.1.n (plc r α c s i).1 := fun hi => (fol_iff D.n5 (D.cells s)).1 hi
  have a0 : 0 < a' := by
    have h1 := V.oth q hq qν (rk (palette w.1.col) (w.1.col q)) R (rk_pos (mem_palette w.1.col q)) (rk_le _ _)
    have h2 := (sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hb (H hq).1 (H hq).2).1
    unfold sg at h2
    rw [at_col D.n5 (D.cells s) (H hq).1] at h1
    linarith
  obtain ⟨l1, l2, l3⟩ := S.lead'
  have o0 : offs b' (plc r α c s l').1 = 0 := by rw [l1]; exact offs_base D.b0'
  have o1 : (plc r α c s l').2 = R := by rw [l1]
  by_cases hν : ν = f
  · subst hν
    refine ⟨ν, a', V, .inr ?_⟩
    unfold KeptAt
    rw [o0, o1, l2, below_f P, pf]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have Hν := H V.mem
  obtain ⟨n1, n2, n3⟩ := S.foll ν hν (inn Hν.1)
  have low : SevenLooseHalves.Under (SevenLooseHalves.folls (plc r α c s)) (fun g => (plc r α c s g).2) R := ⟨f, mem_folls.2 (D.inner s P.hf), by show (plc r α c s f).2 + 3 / 4 < R; rw [pf]; linarith⟩
  refine ⟨ν, a', V, .inl ⟨?_, fun g hg gν => ?_⟩⟩
  · obtain ⟨⟨i1, i2, -⟩, -⟩ := SevenLooseCut.sig_num tm D.even hb D.b0' V.mem
    have τ0 := (div_pos i2 i1).le
    unfold FitAt
    rw [o0, o1, l2]
    have m := mul_nonneg l3 τ0
    refine ⟨.inr ⟨le_rfl, by linarith, fun _ => ⟨rfl, low⟩⟩, fun _ h => ?_, fun _ _ _ h => h, fun _ => .inr ⟨R, fun g hg gν => ?_, n1.le, le_rfl, .inl ?_⟩⟩
    · rw [below_i P Hν.1 hν, n1] at h; linarith
    · by_cases gf : g = f
      · subst gf; right
        rw [below_f P]
        exact ⟨pf, by show (plc r α c s g).2 + 3 / 4 < R; rw [pf]; linarith⟩
      · exact .inl (S.foll g gf (inn (H hg).1)).1
    · rw [below_i P Hν.1 hν]; linarith
  · have fst : (tgt r α c s g).1 = (plc r α c s g).1 := by
      have hc' : Settle.Cells (tgt r α c s) e := fun j => ((D.stay s).2 j).2
      rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells s) hc' (inn (H hg).1)), Settle.inner_at D.n5 (D.cells s) (inn (H hg).1)]
    by_cases gf : g = f
    · subst gf
      exact Prod.ext fst (by rw [W.aim, pf, hd])
    · by_contra h
      have h1 : (tgt r α c s g).2 ≠ R := fun h' => h (Prod.ext fst (by rw [h', (S.foll g gf (inn (H hg).1)).1]))
      have h2 := way_only P h0 W (H hg) hb gf h1 Hν hν
      have h3 := V.min g hg gν
      unfold SevenSeenService.far at h3
      rw [at_col D.n5 (D.cells s) Hν.1, at_col D.n5 (D.cells s) (H hg).1] at h3
      exact absurd h2 (not_le.2 h3)

end all

section all

variable (P : Parts r α c e b b' l l' f a (R + 3 / 2) d x₀ T)

include P

/-- A half when `f` has left its row and no other follower rests on `R`: its nearest follower is low, and the leader is not as far inside as a signal point for a farther one. -/
theorem Era.half_low (E : Era r α c e b b' l l' f R d t) (nr : ∀ i, Fol e i → i ≠ f → ¬ Top r α c R i t) : HalfKept r α c b' l' t := by
  have D := P.O.duo
  have n6 : 6 ≤ w.1.n := by have := P.n8; omega
  have tm := E.team P
  have hb := (D.lead' t).1
  have hp : Led b b' l l' b' l' := .inr ⟨rfl, rfl⟩
  obtain ⟨ν, a', V, -⟩ := nearest_ex tm (D.cells t) n6 D.even hb
  have Hν : Half e b' ν := half_of D.n5 (D.cells t) tm (mem_half.1 V.mem).1 (mem_half.1 V.mem).2
  have near : ∀ {g}, Half e b' g → g ≠ ν → away e b' ν < away e b' g := fun {g} hg gν => by
    obtain ⟨g1, g2, g3⟩ := of_half D.n5 (D.cells t) hg
    obtain ⟨-, -, v3⟩ := of_half D.n5 (D.cells t) Hν
    have := V.min g (mem_half.2 ⟨g1.foll, g2⟩) gν
    unfold SevenSeenService.far at this
    rwa [g3, v3] at this
  obtain ⟨k₁, j, h1, hj, -, jf, lt⟩ := (E.scene P).two hb f
  have jν : j ≠ ν := fun h => by
    subst h
    exact lt_asymm lt (near h1 fun h => by rw [h] at lt; exact lt_irrefl _ lt)
  obtain ⟨⟨z1, z2⟩, -⟩ := E.zone b' l' j hp hj jf (nr j hj.1 jf)
  have A : ∀ {z}, Zone w.1.n (palette w.1.col).card b' R (colOf e j) z → -offs b' z.1 < a' := fun {z} hz => by
    obtain ⟨i, -, -, -, h⟩ := SevenLastPairLost.sig_polar D.n5 D.even hb (on_col j) hj.2 (foll_far hj.1 hb) (palette w.1.col).card
    obtain ⟨h2, h3⟩ := h 1
    have h4 := (h3 le_rfl (one_card P) R).1
    obtain ⟨g1, g2, -⟩ := of_half D.n5 (D.cells t) hj
    have h5 := V.oth j (mem_half.2 ⟨g1.foll, g2⟩) jν 1 R le_rfl (one_card P)
    rw [at_col D.n5 (D.cells t) hj.1, h4] at h5
    have h6 := hz.2.2
    rw [h2] at h6
    linarith
  obtain ⟨⟨⟨y1, -⟩, y2, -⟩, -⟩ := E.y b' l' hp
  have low : (plc r α c t ν).2 + SevenSeenService.below w.1.col ν ≤ R := by
    by_cases h : ν = f
    · rw [h, below_f P]; linarith [E.pl.2]
    · rw [E.low b' j ν hb hj jf (nr j hj.1 jf) Hν h (near hj jν), below_i P Hν.1 h]; linarith
  exact ⟨ν, a', V, .inr ⟨by linarith, by linarith, A z1, A z2⟩⟩

/-- `Loose` holds with the invariant. -/
theorem Era.loose (E : Era r α c e b b' l l' f R d t) : SevenLooseReturn.Loose r α c b b' l l' t := by
  have D := P.O.duo
  have way : ∀ {β p}, Led b b' l l' β p → SevenLooseReturn.Stray r α c β p t := fun {β p} hp => by
    obtain ⟨⟨⟨y1, -⟩, y2, -⟩, -⟩ := E.y β p hp
    refine .inl ⟨?_, fun _ => ⟨f, D.inner t P.hf, by linarith [E.pl.2], by linarith [E.pl.2]⟩⟩
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [E.win.1, E.win.2]
  refine ⟨fun g hg => ?_, way (.inl ⟨rfl, rfl⟩), way (.inr ⟨rfl, rfl⟩)⟩
  by_cases h : g = f
  · rw [h, E.aim]; exact E.pl.1
  · exact (E.lo g ((fol_iff D.n5 (D.cells t)).2 hg) h).2.1

theorem order_of_served (h0 : x₀ = plc r α c v) (W : Way r α c b b' l l' f (R + 3 / 2) d x₀ s) (S : Served r α c b b' l l' f R s) (hd : d = R - 5 / 2) : LooseOrder r α c b b' l l' s :=
  ⟨(era_of_served P h0 W S).loose P, half_of_served P.symm h0 W.symm ⟨S.foll, S.row, S.lead', S.lead⟩ hd, half_of_served P h0 W S hd⟩

theorem Era.order (E : Era r α c e b b' l l' f R d t) (nr : ∀ i, Fol e i → i ≠ f → ¬ Top r α c R i t) : LooseOrder r α c b b' l l' t :=
  ⟨E.loose P, E.symm.half_low P.symm nr, E.half_low P nr⟩

end all

/-! ## Handovers with leaders that may have targets outside -/

/-- `SevenHaltSix.over_of_fit` with `Rim` in place of targets on the base columns. -/
theorem over_of_fit_rim {K : ℝ} (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : K + 3 * (palette w.1.col).card + 3 ≤ J * (δ / α)) (hP : Present r α c l l') (tm : Team (plc r α c t) w.1.col e) (h1 : Rim r α c b l t) (h2 : Rim r α c b' l' t)
    (u1 : (tgt r α c t l).2 ≤ R + K) (u2 : (tgt r α c t l').2 ≤ R + K)
    (hf : ∀ i, Inner w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) R i) ∧ Fit w.1.col (plc r α c t) i ((tgt r α c t i).2 - rowOf w.1.col R i))
    (hE : r.EpochsBetween (SevenHaltSix.haltEpochs J N (SevenStartEnds.size δ w.1)) t T) : False := by
  have D := O.duo
  have pres : ∀ i, ∃ g, Foll w.1.n (plc r α c t g).1 ∧ w.1.col g = w.1.col i := fun i => by
    rcases tm.foll_or i with hi | ⟨β, hi⟩
    · exact ⟨i, hi, rfl⟩
    · obtain ⟨g, h1, h2⟩ := hP i ((D.third hi).imp And.right And.right)
      exact ⟨g, (D.inner t h1).foll, h2⟩
  have hcol : ∃ f g, Foll w.1.n (plc r α c t f).1 ∧ Foll w.1.n (plc r α c t g).1 ∧ w.1.col f ≠ w.1.col g := by
    obtain ⟨i, j, hij⟩ := D.two
    obtain ⟨f, f1, f2⟩ := pres i
    obtain ⟨g, g1, g2⟩ := pres j
    exact ⟨f, g, f1, g1, by rw [f2, g2]; exact hij⟩
  have C := SevenHaltSix.hold_of O hn hH hN (SevenHaltSix.held_fit (Ξ := R) tm (D.cells t) hn D.even hcol) hf h1 h2
  refine C.pair_end hP (J + J) J J t rfl le_rfl (by linarith) (by linarith) (epochs_fewer hE ?_)
  unfold SevenHaltSix.haltEpochs
  nlinarith

/-- `SevenLastPlain.over_of_nearOld` with `Rim` in place of targets on the base columns. -/
theorem over_of_near_rim (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 7 * (palette w.1.col).card + 9 ≤ J * (δ / α)) (tm : Team (plc r α c t) w.1.col e) (h1 : Rim r α c b l t) (h2 : Rim r α c b' l' t) (hf : Inner w.1.n (plc r α c t f).1)
    (hK : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → SevenLastFalls.Calm w.1.col (plc r α c t) f i (gap w.1.col (plc r α c t) R i) ∧
      SevenLastFalls.Calm w.1.col (plc r α c t) f i ((tgt r α c t i).2 - rowOf w.1.col R i))
    (place : |gap w.1.col (plc r α c t) R f| < 3 / 4) (old : |(tgt r α c t f).2 - rowOf w.1.col R f| < 3 / 4)
    (bad : ¬ Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col R f)) (hE : r.EpochsBetween (J + N + 6) t T) : False := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  have A : SevenLastPlain.Knot r α c e b b' l l' f ((tgt r α c t f).2 - rowOf w.1.col R f) (plc r α c t) (H + 4 * (palette w.1.col).card + 5) N T :=
    ⟨O, hn, hB, hR, by linarith, tm, D.cells t, D.inner 0 hf, old, bad⟩
  have S : SevenLastPlain.Snagged r α c b b' l l' f R ((tgt r α c t f).2 - rowOf w.1.col R f) (plc r α c t) t := ⟨hK, rfl, place, ⟨h1.1, h1.2.1⟩, h2.1, h2.2.1⟩
  rw [show J + N + 6 = 2 + (J + (N + 2 + 1) + 1) by ring] at hE
  obtain ⟨u, hE₁, hE₂⟩ := epochs_add 2 hE
  have Z := A.stiff_of S hE₁ (epochs_le hE₂)
  rcases A.blind_or Z with h | h
  · exact A.blind_end Z h (by linarith) hE₂
  · exact A.symm.blind_end Z.symm h (by linarith) hE₂

/-- `SevenLastPending.over_of_far` for one follower that is `Aside`, with `Rim` in place of targets on the base columns. -/
theorem over_of_far_rim (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 7 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (tm : Team (plc r α c t) w.1.col e) (h1 : Rim r α c b l t) (h2 : Rim r α c b' l' t) (hf : Inner w.1.n (plc r α c t f).1)
    (hK : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) R i = 0 ∧ (tgt r α c t i).2 - rowOf w.1.col R i = 0)
    (bar : SevenLastPending.Aside r α c f {f} R (plc r α c t) t) (far : 3 / 4 ≤ |(tgt r α c t f).2 - rowOf w.1.col R f|) (hD : |(tgt r α c t f).2 - rowOf w.1.col R f| ≤ 2)
    (low : (plc r α c t f).2 < R - 1 / 4 ∧ (tgt r α c t f).2 < R - 1 / 4) (hE : r.EpochsBetween (J + N + 5) t T) : False := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  have hn : 6 ≤ w.1.n := by omega
  have sing : ∀ {Q : Fin w.1.n → Prop}, Q f → ∀ g ∈ ({f} : Finset (Fin w.1.n)), Q g := fun h g hg => by rw [Finset.mem_singleton.1 hg]; exact h
  have C : SevenLastPending.Crowd {f} (plc r α c t) := by simpa using crowd_eight (t := t) D n8 f f
  have A : SevenLastPending.Ring r α c e b b' l l' f {f} (fun f => (tgt r α c t f).2 - rowOf w.1.col R f) (plc r α c t) (H + 4 * (palette w.1.col).card + 5) 2 N T :=
    ⟨O, hn, hB, hR, by linarith, tm, sing (D.inner 0 hf), Finset.mem_singleton_self f, far, sing hD, C, D.cells t⟩
  have zero : ∀ {i v}, v = 0 → SevenLastPending.Tame {f} w.1.col (plc r α c t) i v := fun h => ⟨by rw [h, abs_zero]; norm_num, fun h' => absurd h h'⟩
  have S : SevenLastPending.Scatter r α c b b' l l' {f} R (fun f => (tgt r α c t f).2 - rowOf w.1.col R f) (plc r α c t) t :=
    ⟨fun i hi h => ⟨zero (hK i (fun h => hi (Finset.mem_singleton.2 h)) h).1, zero (hK i (fun h => hi (Finset.mem_singleton.2 h)) h).2⟩, fun _ _ => .inl rfl, sing low, h1, h2,
      .inr (.inr ⟨f, Finset.mem_singleton_self f, bar⟩)⟩
  obtain ⟨u, E, hE⟩ := hE
  have hu : u ≤ T := epochs_le hE
  have tu : t ≤ u := epochs_le (a := 1) ⟨u, E, le_rfl⟩
  refine A.falls_end J u (A.keeps S u tu hu) (fun g hg => ?_) ?_ (epochs_fewer hE (by omega))
  · obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E g
    exact A.lost_keeps (A.keeps S v v1 (by omega)) hg (.inl (by unfold gap; rw [v3])) u v2.le hu
  obtain ⟨g, hgf, hg⟩ := A.one
  have h1 := ((hR u hu).2 g (hg u)).2.1
  have h2 := (abs_le.1 ((A.keeps S u tu hu).tame g hgf (hg u)).1.1).2
  have h3 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := Nat.cast_nonneg _
  rw [gap_eq] at h2
  linarith

/-! ## From a last step to the end or to the next service -/

section close

variable (P : Parts r α c e b b' l l' f a (R + 3 / 2) d x₀ T)

include P

/-- **A last step with the target of `f` less than `4` under `R`** ends the start. -/
theorem Era.closes (E : Era r α c e b b' l l' f R d t) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hL : LastStep r α c t) (hd : R - 4 < d)
    (hE : r.EpochsBetween (SevenHaltSix.haltEpochs J N (SevenStartEnds.size δ w.1) + (J + N + 6)) t T) : False := by
  have D := P.O.duo
  have tT := epochs_le hE
  have n6 : 6 ≤ w.1.n := by have := P.n8; omega
  have tm := E.team P
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast P.k2
  rw [hκ] at hJ
  obtain ⟨F, L⟩ := E.last P tT hL
  have rim : ∀ {β p}, Led b b' l l' β p → 0 ≤ offs β (plc r α c t p).1 ∧ 0 ≤ offs β (tgt r α c t p).1 ∧ (0 < offs β (plc r α c t p).1 → 0 < offs β (tgt r α c t p).1) := fun hp => by
    obtain ⟨h1, h2⟩ := L _ _ hp
    rw [h1, offs_base (hp.b0 D)]
    exact ⟨le_rfl, h2, fun h => absurd h (lt_irrefl _)⟩
  have r1 : Rim r α c b l t := rim (.inl ⟨rfl, rfl⟩)
  have r2 : Rim r α c b' l' t := rim (.inr ⟨rfl, rfl⟩)
  have H0 := hH.1
  have hf := D.inner t P.hf
  have G : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) R i = 0 ∧ (tgt r α c t i).2 - rowOf w.1.col R i = 0 := fun i fi hi => by
    have h := (fol_iff D.n5 (D.cells t)).2 hi
    unfold gap
    rw [row_i P h fi, (F i h fi).1, (F i h fi).2]
    exact ⟨sub_self _, sub_self _⟩
  have g1 : gap w.1.col (plc r α c t) R f = (plc r α c t f).2 - (R - 5 / 2) := by unfold gap; rw [row_ff P]
  have g2 : (tgt r α c t f).2 - rowOf w.1.col R f = d - (R - 5 / 2) := by rw [row_ff P, E.aim]
  obtain ⟨p1, p2⟩ := E.pl
  by_cases near : R - 5 / 2 - 3 / 4 < d
  · by_cases fit : Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col R f)
    · refine over_of_fit_rim (R := R) (K := 0) P.O n6 hH hN (by rw [hκ]; linarith) P.pres tm r1 r2 (by linarith [(E.y b l (.inl ⟨rfl, rfl⟩)).1.2.2]) (by linarith [(E.y b' l' (.inr ⟨rfl, rfl⟩)).1.2.2])
        (fun i hi => ?_) (epochs_fewer hE (Nat.le_add_right _ _))
      by_cases fi : i = f
      · subst fi
        refine ⟨?_, fit⟩
        rw [g1]
        rw [g2] at fit
        refine ⟨abs_le.2 ⟨by linarith [(abs_le.1 fit.1).1], by linarith⟩, fun h => ?_⟩
        have n1 : (plc r α c t i).2 - (R - 5 / 2) < 0 := lt_of_le_of_ne (by linarith) h
        obtain ⟨β, q, hq, C, h5⟩ := fit.2 (by intro h'; linarith)
        refine ⟨β, q, hq, C, ?_⟩
        rcases h5 with ⟨-, h5⟩ | ⟨h5, -⟩
        · exact .inl ⟨n1, h5⟩
        · linarith
      · obtain ⟨z1, z2⟩ := G i fi hi
        rw [z1, z2]; exact ⟨Fit.zero, Fit.zero⟩
    · refine over_of_near_rim (R := R) P.O n6 hH hN (by rw [hκ]; linarith) tm r1 r2 hf (fun i fi hi => ?_) ?_ ?_ fit (epochs_fewer hE (Nat.le_add_left _ _))
      · obtain ⟨z1, z2⟩ := G i fi hi
        rw [z1, z2]; exact ⟨SevenLastFalls.Calm.zero, SevenLastFalls.Calm.zero⟩
      · rw [g1]; exact abs_lt.2 ⟨by linarith, by linarith⟩
      · rw [g2]; exact abs_lt.2 ⟨by linarith, by linarith⟩
  · have near := not_lt.1 near
    refine over_of_far_rim (R := R) (J := J) (N := N) P.O P.n8 hH hN (by rw [hκ]; linarith) tm r1 r2 hf G (fun k hk hi => ?_) ?_ ?_ ⟨by linarith, by rw [E.aim]; linarith⟩ (epochs_fewer hE (by omega))
    · have kf : k ≠ f := fun h => hk (Finset.mem_singleton.2 h)
      have e2 : rowOf w.1.col (R - 3 / 2) f = R - 4 := by unfold rowOf row; rw [P.rf]; ring
      rw [row_i P ((fol_iff D.n5 (D.cells t)).2 hi) kf, e2, E.aim]
      exact .inr (.inl ⟨⟨by linarith, by linarith⟩, by linarith, hd⟩)
    · rw [g2, abs_of_neg (by linarith)]; linarith
    · rw [g2, abs_of_neg (by linarith)]; linarith

/-- **A last step with the target of `f` at least `4` under `R`** is a start of case A2.1 for the level `R`. -/
theorem Era.again (E : Era r α c e b b' l l' f R d t) (tT : t ≤ T) (hL : LastStep r α c t) (hd : d ≤ R - 4) :
    Parts r α c e b b' l l' f a (R - 3 / 2 + 3 / 2) d (plc r α c t) T ∧ Way r α c b b' l l' f (R - 3 / 2 + 3 / 2) d (plc r α c t) t := by
  have D := P.O.duo
  obtain ⟨F, L⟩ := E.last P tT hL
  have rim : ∀ {β p}, Led b b' l l' β p → 0 ≤ offs β (plc r α c t p).1 ∧ 0 ≤ offs β (tgt r α c t p).1 ∧ (0 < offs β (plc r α c t p).1 → 0 < offs β (tgt r α c t p).1) := fun hp => by
    obtain ⟨h1, h2⟩ := L _ _ hp
    rw [h1, offs_base (hp.b0 D)]
    exact ⟨le_rfl, h2, fun h => absurd h (lt_irrefl _)⟩
  rw [sub_add_cancel]
  refine ⟨⟨P.O, P.n8, E.team P, P.hf, P.hfa, P.one, P.pres, P.k2, P.ra, P.rf, P.mem, hd⟩, rim (.inl ⟨rfl, rfl⟩), rim (.inr ⟨rfl, rfl⟩), fun i fi hi => ?_, E.aim,
    ⟨E.pl.1, by linarith [E.pl.2]⟩, .inr ?_, .inr ?_⟩
  · have h := (fol_iff D.n5 (D.cells 0)).2 hi
    unfold gap
    rw [row_i P h fi, (F i h fi).1, (F i h fi).2, sub_self]
    exact ⟨Fit.zero, Fit.zero⟩
  · have := (E.y b l (.inl ⟨rfl, rfl⟩)).1; exact ⟨by linarith [this.1.1], by linarith [this.2.1]⟩
  · have := (E.y b' l' (.inr ⟨rfl, rfl⟩)).1; exact ⟨by linarith [this.1.1], by linarith [this.2.1]⟩

end close

/-! ## The service from case A2.1, with the state at its beginning -/

/-- `SevenLastAloneAfter.Way.serves` with the state `Way` at the beginning of the service, and `k` epochs left. -/
theorem serves_way {X : ℝ} {k : ℕ} (P : Parts r α c e b b' l l' f a X d x₀ T) (h0 : x₀ = plc r α c t) (W : Way r α c b b' l l' f X d x₀ t) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (SevenLastAloneAfter.afterEpochs J N (SevenStartEnds.size δ w.1) +
      (SevenLastAloneAfter.darkEpochs J N + SevenLastMono.sunkEpochs J N (SevenStartEnds.size δ w.1) + k)) t T) :
    ∃ s, r.EpochsBetween k s T ∧ Way r α c b b' l l' f X d x₀ s ∧ Served r α c b b' l l' f (X - 3 / 2) s := by
  have D := P.O.duo
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have h1 := epochs_le E₂
  have P₁ : Parts r α c e b b' l l' f a X d x₀ T₁ := ⟨P.O.mono h1, P.n8, P.tm, P.hf, P.hfa, P.one, P.pres, P.k2, P.ra, P.rf, P.mem, P.dB⟩
  obtain ⟨s, s1, s2, S, -⟩ := W.serves P₁ h0 hH hN hJ E₁
  obtain ⟨-, -, E₃⟩ := id (epochs_add _ E₂)
  have keep : ∀ q, t ≤ q → q ≤ s → (∀ τ, t ≤ τ → τ < q → X - 4 < (plc r α c τ f).2 ∨ (¬ Snd w.1.col (plc r α c τ) l ∧ ¬ Snd w.1.col (plc r α c τ) l')) → Way r α c b b' l l' f X d x₀ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => exact fun _ _ => W
    | succ q hq ih => exact fun h h' => (ih (by omega) fun τ h1 h2 => h' τ h1 (by omega)).next P h0 (by omega) (h' q hq (by omega))
  by_cases hx : ∃ τ, t ≤ τ ∧ τ < s ∧ (plc r α c τ f).2 ≤ X - 4 ∧ ∃ p, (p = l ∨ p = l') ∧ Snd w.1.col (plc r α c τ) p
  swap
  · refine ⟨s, epochs_earlier s2 (epochs_fewer E₂ (Nat.le_add_left _ _)), keep s s1 le_rfl fun τ m1 m2 => ?_, S⟩
    by_contra h3
    rw [not_or, not_lt] at h3
    refine hx ⟨τ, m1, m2, h3.1, ?_⟩
    by_contra h4
    exact h3.2 ⟨fun h => h4 ⟨l, .inl rfl, h⟩, fun h => h4 ⟨l', .inr rfl, h⟩⟩
  obtain ⟨q, ⟨q1, q2, q3, p, hp, hS⟩, hm⟩ : ∃ q, (t ≤ q ∧ q < s ∧ (plc r α c q f).2 ≤ X - 4 ∧ ∃ p, (p = l ∨ p = l') ∧ Snd w.1.col (plc r α c q) p) ∧
      ∀ τ, τ < q → ¬ (t ≤ τ ∧ τ < s ∧ (plc r α c τ f).2 ≤ X - 4 ∧ ∃ p, (p = l ∨ p = l') ∧ Snd w.1.col (plc r α c τ) p) := ⟨Nat.find hx, Nat.find_spec hx, fun τ => Nat.find_min hx⟩
  have Wq := keep q q1 q2.le fun τ m1 m2 => by
    by_contra h3
    rw [not_or, not_lt] at h3
    refine hm τ m2 ⟨m1, by omega, h3.1, ?_⟩
    by_contra h4
    exact h3.2 ⟨fun h => h4 ⟨l, .inl rfl, h⟩, fun h => h4 ⟨l', .inr rfl, h⟩⟩
  have qT : q ≤ T₁ := by omega
  have q4 : (plc r α c q f).2 = X - 4 := by
    refine q3.eq_of_not_lt fun h => ?_
    obtain ⟨k', k1, -, k2, k3⟩ := P.free (h0 ▸ P.tm) f
    rw [← h0] at k3
    exact P.no_rest hH hN hJ h (by rw [Wq.aim]; exact Wq.pl.1.trans_lt h) (epochs_earlier qT (epochs_fewer E₂ (by omega))) k' (D.inner q k2) (Wq.free P k1 k2 k3)
  exact ⟨q, epochs_earlier qT (epochs_fewer E₂ (Nat.le_add_left _ _)), Wq, Wq.served P h0 hH hN hJ q4 hp hS (epochs_earlier qT (epochs_fewer E₂ (by omega)))⟩

/-! ## All services, one after the other -/

/-- Epochs from the beginning of a service up to a last step with `k` epochs left. -/
def turnEpochs (n κ : ℕ) (ρ H : ℝ) (J N S k : ℕ) : ℕ :=
  1 + (SevenLastAloneAfter.darkEpochs J N + (SevenLooseInner.boundLast n κ ρ H N + (SevenHaltSix.haltEpochs J N S + (N + 2 + 1) + (N + 2 + k))))

/-- Epochs from a last step up to the beginning of the next service with `k` epochs left. -/
def nextEpochs (J N S k : ℕ) : ℕ := SevenLastAloneAfter.afterEpochs J N S + (SevenLastAloneAfter.darkEpochs J N + SevenLastMono.sunkEpochs J N S + k)

/-- Epochs for at most `m + 1` services. -/
def levelEpochs (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ → ℕ
  | 0 => turnEpochs n κ ρ H J N S (SevenHaltSix.haltEpochs J N S + (J + N + 6))
  | m + 1 => turnEpochs n κ ρ H J N S (SevenHaltSix.haltEpochs J N S + (J + N + 6) + nextEpochs J N S (levelEpochs n κ ρ H J N S m))

/-- **A service has a last step in time**, and the invariant holds there. -/
theorem Era.turn {k : ℕ} (P : Parts r α c e b b' l l' f a (R + 3 / 2) d x₀ T) (E : Era r α c e b b' l l' f R d s) (K : d = R - 5 / 2 → LooseOrder r α c b b' l l' s) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (turnEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) k) s T) :
    ∃ t, LastStep r α c t ∧ Era r α c e b b' l l' f R d t ∧ r.EpochsBetween k t T := by
  have D := P.O.duo
  have n6 : 6 ≤ w.1.n := by have := P.n8; omega
  have H0 := hH.1
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨u, U, E₁⟩ := epochs_add 1 hE
  obtain ⟨u₁, U, hu⟩ := U
  have hu : u₁ ≤ u := hu
  have E₂ := epochs_fewer E₁ (Nat.le_add_left _ _)
  -- from a time with the order of the old targets
  have go : ∀ q, q ≤ u → Era r α c e b b' l l' f R d q → LooseOrder r α c b b' l l' q → ∃ t, LastStep r α c t ∧ Era r α c e b b' l l' f R d t ∧ r.EpochsBetween k t T := fun q hq Eq Kq => by
    rcases SevenLastPending.over_or_first D n6 P.O.frame hH hN (by linarith) Kq (epochs_earlier hq E₂) with ⟨τ, h1, h2⟩ | ⟨t, t1, t2, t3, -, t4⟩
    · exact absurd h2 (P.O.opn τ h1)
    · exact ⟨t, t2, Eq.until P hH hN t1 t3 (epochs_fewer t4 (Nat.le_add_right _ _)), epochs_fewer t4 (Nat.le_add_left _ _)⟩
  have su : s ≤ u := (epochs_le (a := 1) ⟨u₁, U, le_rfl⟩).trans hu
  rcases (E.pl.1.trans E.pl.2).eq_or_lt with hd | hd
  · exact go s su E (K hd)
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D U f
  replace v3 := (congrArg Prod.snd v3).trans E.aim
  replace v4 := (congrArg Prod.snd v4).trans E.aim
  have vu : v ≤ u := by omega
  by_cases hx : ∃ t, s ≤ t ∧ t < v ∧ LastStep r α c t
  · obtain ⟨t, ⟨t1, t2, t3⟩, hm⟩ : ∃ t, (s ≤ t ∧ t < v ∧ LastStep r α c t) ∧ ∀ τ, τ < t → ¬ (s ≤ τ ∧ τ < v ∧ LastStep r α c τ) := ⟨Nat.find hx, Nat.find_spec hx, fun τ => Nat.find_min hx⟩
    have E₃ := epochs_earlier (by omega : t ≤ u) E₂
    exact ⟨t, t3, E.until P hH hN t1 (fun τ m1 m2 h => hm τ m2 ⟨m1, by omega, h⟩) (epochs_fewer E₃ (by omega)), epochs_fewer E₃ (by omega)⟩
  have Ev := E.until P hH hN v1 (fun τ m1 m2 h => hx ⟨τ, m1, m2, h⟩) (epochs_fewer (epochs_earlier vu E₂) (by omega))
  refine go v vu Ev (Ev.order P fun i hi _ h => ?_)
  exact P.no_rest hH hN hJ (by rw [v3]; linarith) (by rw [v4]; linarith) (epochs_earlier vu (epochs_fewer E₁ (Nat.le_add_right _ _))) i ((fol_iff D.n5 (D.cells v)).1 hi)
    ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩

/-- **All services**: every service is over, or the next one is `3/2` lower, and the target of `f` is a floor. -/
theorem Era.ends (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) :
    ∀ (m : ℕ) {R : ℝ} {x₀ : Fin w.1.n → ℝ × ℝ} {s : ℕ}, Parts r α c e b b' l l' f a (R + 3 / 2) d x₀ T → Era r α c e b b' l l' f R d s → (d = R - 5 / 2 → LooseOrder r α c b b' l l' s) →
      R - 5 / 2 - d ≤ 3 / 2 * m → r.EpochsBetween (levelEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) m) s T → False
  | 0, R, x₀, s, P, E, K, hm, hE => by
    obtain ⟨t, hL, Et, E₁⟩ := E.turn P K hH hN hJ hE
    push_cast at hm
    exact Et.closes P hH hN hJ hL (by linarith) E₁
  | m + 1, R, x₀, s, P, E, K, hm, hE => by
    obtain ⟨t, hL, Et, E₁⟩ := E.turn P K hH hN hJ hE
    by_cases hd : R - 4 < d
    · exact Et.closes P hH hN hJ hL hd (epochs_fewer E₁ (Nat.le_add_right _ _))
    obtain ⟨P', W⟩ := Et.again P (epochs_le E₁) hL (not_lt.1 hd)
    obtain ⟨s', E₂, W', S⟩ := serves_way P' rfl W hH hN hJ (epochs_fewer E₁ (Nat.le_add_left _ _))
    rw [show R - 3 / 2 + 3 / 2 - 3 / 2 = R - 3 / 2 by ring] at S
    push_cast at hm
    exact Era.ends hH hN hJ m P' (era_of_served P' rfl W' S) (order_of_served P' rfl W' S) (by linarith) E₂

/-! ## Case A2.1 -/

/-- Epochs for case A2.1.  An old target is at most `H + 4 κ + 5` under a leader, so there are at most `⌈H + 4 κ + 5⌉ + 1` services. -/
def fallEpochs (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ := nextEpochs J N S (levelEpochs n κ ρ H J N S ⌈H + 4 * κ + 5⌉₊)

/-- **From case A2.1 the start ends.** -/
theorem way_ends {X : ℝ} (P : Parts r α c e b b' l l' f a X d x₀ T) (h0 : x₀ = plc r α c t) (W : Way r α c b b' l l' f X d x₀ t) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (fallEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) : False := by
  obtain ⟨s, E₁, Ws, S⟩ := serves_way P h0 W hH hN hJ hE
  obtain ⟨R, rfl⟩ : ∃ R, X = R + 3 / 2 := ⟨X - 3 / 2, by ring⟩
  rw [add_sub_cancel_right] at S
  have E := era_of_served P h0 Ws S
  refine E.ends hH hN hJ _ P (order_of_served P h0 Ws S) ?_ E₁
  have sT := epochs_le E₁
  have h1 := ((P.O.rels hH).2 s sT).1 f (P.O.duo.inner s P.hf)
  have h2 := h1.1.2
  rw [E.aim, S.lead.1] at h2
  have h3 := Nat.le_ceil (H + 4 * ((palette w.1.col).card : ℝ) + 5)
  have h4 : (0 : ℝ) ≤ (⌈H + 4 * ((palette w.1.col).card : ℝ) + 5⌉₊ : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Case A2.1 with the colour of `f` after the colour `a` of the others: the start is over in time**, every even team of at least eight robots.  All followers but `f` rest on their rows under `X`, or up to
`1/4` off as `SevenHaltSix.Fit` allows, and have the colour `a`; `f` is within `1/4` of its row and has an old target at least `3/4` lower, at any depth. -/
theorem over_of_aloneAfter {X : ℝ} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' t)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i)
    (hfa : w.1.col f ≠ a) (one : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → w.1.col i = a)
    (fit : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i))
    (nf : |gap w.1.col (plc r α c t) X f| ≤ 1 / 4) (hP : Present r α c l l')
    (far : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4))
    (hE : r.EpochsBetween (fallEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + (J + N + 5)) t T) : ∃ u ≤ T, Over r α c u := by
  rcases SevenLastAloneHigh.over_or_aloneAfter D n8 hF hH hN hJ K hb hf rest hfa one (fun i h1 h2 => tame_fit (fit i h1 h2)) nf hP far (epochs_fewer hE (Nat.le_add_left _ _)) with h | ⟨lt, cross, -, -⟩
  · exact h
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have oneF : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → w.1.col i = a := fun i h1 h2 => one i h1 (inner_of tm h2)
  have tameF : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → SevenLastPending.Tame {f} w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i) := fun i h1 h2 => tame_fit (fit i h1 (inner_of tm h2))
  obtain ⟨j, hj, -, -, hj'⟩ := SevenHaltSix.foll_ne tm (by omega) D.even f f f
  have ha : a ∈ palette w.1.col := by rw [← oneF j hj hj']; exact mem_palette w.1.col j
  have two : ∀ i, w.1.col i = a ∨ w.1.col i = w.1.col f := fun i => by
    have inn : ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = a ∨ w.1.col k = w.1.col f := fun k hk => by
      by_cases h : k = f
      · exact .inr (by rw [h])
      · exact .inl (one k h hk)
    rcases SevenLastLeft.foll_or_lead D t i with hi | hi
    · exact inn i hi
    · obtain ⟨k, h1, h2⟩ := hP i hi
      rw [← h2]; exact inn k (D.inner t h1)
  obtain ⟨k2, ⟨r1, r2⟩ | ⟨r1, r2⟩⟩ := SevenLastBadInside.ranks hfa two ha
  swap
  · omega
  have ra : (rk (palette w.1.col) a : ℝ) = 1 := by exact_mod_cast r1
  have rf : (rk (palette w.1.col) (w.1.col f) : ℝ) = 2 := by exact_mod_cast r2
  have eR : row X (rk (palette w.1.col) a) = X - 3 / 2 := by unfold row; rw [ra]; ring
  have eB : rowOf w.1.col (row X (rk (palette w.1.col) a)) f = X - 4 := by rw [eR]; unfold rowOf row; rw [rf]; ring
  have eX : rowOf w.1.col X f = X - 5 / 2 := by unfold rowOf row; rw [rf]; ring
  rw [eB] at cross
  have f1 := abs_le.1 nf
  have f2 : gap w.1.col (plc r α c t) X f = (plc r α c t f).2 - rowOf w.1.col X f := rfl
  rw [f2, eX] at f1
  have P : Parts r α c e b b' l l' f a X (tgt r α c t f).2 (plc r α c t) T :=
    ⟨O, n8, tm, D.inner 0 hf, hfa, fun i h1 h2 => one i h1 (D.inner t h2), hP, k2, ra, rf, ha, cross⟩
  have k1 := SevenLastAloneHigh.kept_rows D.symm n8 tm K.half oneF tameF nf rfl
  have k2 := SevenLastAloneHigh.kept_rows D n8 tm K.half' oneF tameF nf rfl
  have W : Way r α c b b' l l' f X (tgt r α c t f).2 (plc r α c t) t := by
    refine ⟨SevenHaltSix.rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2, SevenHaltSix.rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2, fun i h1 h2 => ?_, rfl,
      ⟨by linarith, by linarith⟩, k1.symm.imp And.right fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, k2.symm.imp And.right fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    have h := fit i h1 (D.inner t h2)
    rw [rest i h1 (D.inner t h2)]
    exact ⟨h, h⟩
  exact way_ends P rfl W hH hN hJ (epochs_fewer hE (Nat.le_add_right _ _))

/-- **The reduction without case A2.1**: `SevenLastAloneAfter.over_or_left_after` with its case A2.1 over in time.  Left are A1, B, C and D. -/
theorem over_or_left_served (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : LooseOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastSixAway.leftEpochs6 w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + aloneEpochs J N (SevenStartEnds.size δ w.1) +
      aloneEpochs J N (SevenStartEnds.size δ w.1) +
      (aloneEpochs J N (SevenStartEnds.size δ w.1) + aloneEpochs J N (SevenStartEnds.size δ w.1)) + (J + N + 5) +
      (fallEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + (J + N + 5))) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ SevenLooseReturn.Loose r α c b b' l l' t ∧
      ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → LooseOrder r α c b b' l l' t) ∧ tgt r α c t ≠ plc r α c t ∧
      ((∃ β q X, Leads (plc r α c t) β q ∧ offs β (plc r α c t q).1 < 0 ∧ (tgt r α c t q).1 = β ∧
          (∀ i, Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = 0) ∧
          ∀ i j, Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → tgt r α c t i ≠ plc r α c t i → tgt r α c t j ≠ plc r α c t j → i = j) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        (∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j) ∨
        ∃ g f a X, SevenLooseCut.Called r α c t g ∧ Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧ Views w.1.col (plc r α c t) g a X ∧
          SevenLastSixAway.Remains r α c l l' f g a X t) := by
  obtain ⟨T', E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  rcases SevenLastAloneHigh.over_or_left_high D n8 hF hH hN hJ K E₁ with ⟨u, hu, h⟩ | ⟨t, t1, t2, hL, first, S, LO, h0, h⟩
  · exact .inl ⟨u, hu.trans hT, h⟩
  rcases h with h | ⟨β, p, f, X, a, hp, hl, hb, hf, -, rest, hX, hP, one, lt, cross, high, -⟩ | h
  · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, .inl h⟩
  · have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
    have nf : |gap w.1.col (plc r α c t) X f| ≤ 1 / 4 := by
      obtain ⟨c', -, hX⟩ := hX
      rw [← SevenSeenOver.lev_gap]; exact SevenSeenInside.final_near hX hf (SevenLooseHalt.ne_of tm hf.foll hp)
    have K' := LO fun β p h => by rw [(hb β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
    have far : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4) := by
      by_cases h : (1 : ℝ) ≤ rk (palette w.1.col) a
      · unfold rowOf row at cross ⊢; linarith
      · exfalso
        obtain ⟨j, hj, -, -, hj'⟩ := SevenHaltSix.foll_ne tm (by omega) D.even f f f
        have ha : a ∈ palette w.1.col := by rw [← (one j hj (inner_of tm hj')).1]; exact mem_palette w.1.col j
        exact h (by exact_mod_cast rk_pos ha)
    exact .inl (over_of_aloneAfter D n8 hF hH hN hJ K' hb hf rest (fun h => by rw [h] at lt; exact lt_irrefl _ lt) (fun i h1 h2 => (one i h1 h2).1) (fun i h1 h2 => (one i h1 h2).2) nf hP far
      (epochs_earlier t2 E₂))
  · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, .inr h⟩

end turns

end SevenLastServedAfter

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
