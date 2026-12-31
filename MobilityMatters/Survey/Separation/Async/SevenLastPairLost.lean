module

public import MobilityMatters.Survey.Separation.Async.SevenLastBadInside

@[expose] public section

/-!
# Even teams, after the last pair on the level is lost: all followers go down in time, and the leaders stay high

Hub task 7641, after 7635 (`SevenLastBadInside.lean`), 7577 (`SevenLastInside.lean`) and 7624 (`SevenLastCaseOne.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of
Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or
wrong, and no survey row is booked.  **This does not close the task**: it settles its items (1) and (2) in full; item (3), the end of the start, is not here
(`SevenLastDown`).

Changed by hub task 7657: `Late` allows `g` to go up while place and target are at most `1/4` below `R` (third way of `fall`), and the counts also start from the invariants at one time
(`Entry`, `g_down_of`, `down_high_of`).  The statements from `Sent` are the same as before.

`SevenLastBadInside.pair_lost` follows the run from the state `SevenLastLeft.Sent`, with `l'` strictly inside its base, up to the event after which no two followers of one half rest on `R`.
Here the run is followed past this event, for `n ≥ 8` and both orders of the two ranks.  Nothing is assumed of the stretch.

## Results

1. **The invariant** `Late`, places and targets, without `Pair`.  It holds from `Sent` on (`late_of_sent`), one event keeps it (`late_next`), and so it holds before and after the loss of
   the last pair, whether or not a pair comes back, as long as no leader was outside and some follower was above its row (`late_on`).
2. **The count** (`all_down`): in `2 n (2 N' + 29) + N + 2` epochs after `Sent` with `l'` strictly inside the start is over, or there is a time at which place and target of every follower are
   on its row or lower.
3. **More than item (2) asks** (`down_high`): in `2 n (2 N' + 29)` epochs a leader is outside, place and target; or all followers are on their rows or lower **and both leaders are at most
   `1/3` below `R`**, place and target.

## Why

* As long as `g` is above its row, `k₀` and `k₁` stay at rest on `R` (`stay_top`): a call needs the nearer `g` on its row, and a reading with both leaders at home would need two followers of
  the other half on `R`, and then `SevenLastBadInside.Spot.foll` applies.  So a pair is there, and `SevenLastBadInside.rest_ends` bounds this phase (`g_down`).  Once `g` is on its row or lower,
  it stays so.
* From then on a service that is seen has the level `R`, as long as some follower is above its row (`Site.svc`).  The reason is the zone of a follower that was called (`Zone`): its leader
  stays below the ray of that follower and is not farther in than its signal point, so it is at no signal point for a nearer follower.  A final phase is read only by a follower above its row
  that takes the colour of `g` for its own, and it stays strictly between its row and `R` (`Site.reads_own`).
* So good looks are along rays under `R`, and the count of `SevenLastInside` works again (`Tail`): after a bad look a leader is strictly beyond its ray, and the next good look is for a
  farther follower.
* A leader outside (`out_low`): a follower that looks stays; a homecoming needs all followers on one height, not above the row of `g`, and then all are on their rows or lower.
* The leaders stay high (`Holds`): a bad look sends a leader straight down only if no follower is more than `3/4` lower.  Then none is on its row, so at most the nearest follower of its half
  was called.  On its way down on one column the leader passes a signal point for at most one more (`sig_col`).  Below `R - 1/3` it calls nobody.  For `n ≥ 8` each half has three followers, so
  a leader that aims lower leaves one of them above its row.

## Status

`Cast` (`SevenLastBadInside`): an admitted run of an even team with its two leaders (`Duo`), `n ≥ 8`, `g` the nearest follower of the half of `b` and the only one that has not the colour `a`,
two colours.  `Opn`: the start is not over up to `T`.  `Within`: no leader is outside.  `Twin`: `k₁` and `k₀` are followers of the half of `b` besides `g`, `k₁` the nearer.  `Led`: `p` is the
leader with base `β`.  "Live": some follower is above its row.  "Column": `5 ≤ n`, `n` even, a base, and columns of followers that are in its half.

| Statement | Hypotheses | Status |
|---|---|---|
| `sig_polar`, `angles`, `ang_mem`, `zone_ray`, `zone_not_sig`, `zone_not_near`, `zone_base`, `Zone.down` | Column; the last, `zone_base` and `ang_mem` also `1 ≤ κ`; the others a rank from `1` to `κ` where one is named; `zone_ray`: `\|u - β\| ≤ \|u' - β\|` and a share `0 ≤ s ≤ 1`; `zone_not_sig` and `zone_not_near`: `\|u' - β\| < \|u - β\|` (the nearer column), `zone_not_near` also `0 < s`; `Zone.down` a point of the zone and a move down and outwards | PROVED here, geometry |
| `Zone.mix` | `β ≠ 0`; two points of the zone; a share from `0` to `1` | PROVED here, geometry |
| `Site.rk2`, `mem_two`, `not_g`, `row_a`, `row_g`, `base`, `lead_low`, `others`, `dist_ne`, `trio` | `Site` (not for `row_g`), and the robots named in the statement | PROVED here, one state |
| `Site.reads_le`, `reads_eq`, `exact_ex` | `Site`; `Reads` | PROVED here, one view |
| `Site.reads_down` | `Site`; `Reads`; if `g` looks, it is within `1/4` of a row of the reading | PROVED here, one view |
| `Site.reads_own` | `Site`; `Reads`; the robot that looks is a follower above its row, within `1/4` of the row of a colour, and if off it, the closest one to a base towards which it is off | PROVED here, one view |
| `reach_le`, `reads_final`, `reads_views`, `reads_finish` | a leader reached in a service with followers on columns and colours of the palette; a final phase with all followers but one shown right; `SevenLastFalls.Views`; `Finish` | PROVED here, one view |
| `Site.svc` | `Site`; all followers but the one that looks shown right, colours of the palette; a service | PROVED here, one view |
| `Site.called` | `Site`; all followers but `i` shown right; a service of level `R`; the leader of `i` at a signal point for it under some level, the others of the half on that level or on their rows | PROVED here, one view |
| `Site.foll` | `Site`; live; no `WaitX`, no `HomeX`; one look of a follower | PROVED here, one look |
| `Site.lead` | `Site`; live; `Cells`; `p` leads; a good view for the second part | PROVED here, one look |
| `Led.lead`, `Led.b0`, `Led.one` | `Led`; `Duo` | PROVED here |
| `down_step`, `lo_step`, `fall_step`, `lead_step` | `Late`, `Facts` at `t`; `Cast`; a follower (`down_step`: on its row or lower), or `Led` | PROVED here, one event |
| `card_pos`, `ray_zone` | `Cast`; for `ray_zone` a base, two followers of its half, the second not nearer, a point of its ray | PROVED here |
| `zone_step` | `Facts` at `t`; `Cast`; `Led`; a follower of the half, the nearer ones on their rows or lower; the leader in the zone, place and target, and below `R` if the follower is above its row | PROVED here, one event |
| `late_next` | `Late`, `Facts`, `Within` at `t`; `Cast`; `Twin` | PROVED here, one event |
| `Late.site` | `Late`, `Within` at `t`; `Cast`; `Twin`; `g` on its row or lower | PROVED here, one state |
| `Late.facts` | the same; `Opn`, `t ≤ T`; live | PROVED here, one look |
| `behind_step` | `Late`, `Facts` at `t`; `Cast`; `Led`; `SevenLastInside.Behind` | PROVED here, one event |
| `Tail.mono`, `facts`, `low`, `keeps`, `bad`, `on_ray`, `behind`, `farther`, `returns`, `chain`, `rays` | `Tail` on `[s, T]`: `Cast`, `Opn`, `Twin`, and at every time `Late`, `Within`, live, `g` on its row or lower; and the looks named in the statement | PROVED here, over time |
| `Tail.bad_in` | `Tail`; `26` epochs | PROVED here, over time |
| `Tail.good_in`, `Tail.ends` | `Tail`; `20 + 2 δ/α ≤ N δ/α`; `2 N + 3` epochs, and `n (2 N + 29)` epochs | PROVED here, over time |
| `facts_inv` | `Inv`, `Within` at `t ≤ T`; `Cast`; `Opn`; `Pair` at `t` and `t + 1` | PROVED here, one look |
| `stay_top` | `Inv`, `Late`, `Within` at `t ≤ T`; `Cast`; `Opn`; `g` above its row; `k`, `k'` two followers of the half of `b` besides `g`, `k` at rest on `R`, `k'` on `R` | PROVED here, one event |
| `twin_of`, `Twin.same` | `Cast`; `Nest` and `Team` at `s`; for the second one `Twin` | PROVED here |
| `late_of_sent`, `holds_of_sent` | `Sent` at `s`; `Base8`; `Nest`; `Z` the signal point for `g`; `l'` strictly inside at `s`; for the second one `Led` | PROVED here, one state |
| `entry_of_sent` | the hypotheses of `late_of_sent`: they give `Entry` (`Cast`, `Twin`, and at `s` `Within`, `Inv`, `Late`, `Holds` for both leaders, `k₀` and `k₁` at rest on `R`) | PROVED here, one state |
| `sig_col` | Column, two followers of one half, two ranks | PROVED here, geometry |
| `third` | `Cast`; `Team` at `t`; a base | PROVED here, one state |
| `bad_way` | `Late`, `Within` at `t ≤ T`; `Cast`; `Opn`; `Led`; a bad look | PROVED here, one look |
| `up_step` | `Facts` at `t`; `Cast`; `Led`; a follower of the half with `Up` | PROVED here, one event |
| `holds_next` | `Late`, `Facts`, `Within`, `Holds` at `t ≤ T`; `Cast`; `Opn`; `Led` | PROVED here, one event |
| `Holds.high` | `Holds`, `Within` at `t`; `Cast`; a base; all followers on their rows or lower | PROVED here, one state |
| `late_on` (**item (1)**) | the hypotheses of `late_of_sent`; `s ≤ t ≤ T`; `Within` and live from `s` to `t` | PROVED here, over time |
| `g_down_of`, `down_high_of` | `Entry` at `s`; `Base8`; the sizes and epochs of `g_down` and `down_high` | PROVED here, over time; **no hypothesis on the stretch** |
| `g_down` | the hypotheses of `late_of_sent`; `20 + 2 δ/α ≤ N' δ/α`; `n (2 N' + 29)` epochs from `s` to `T'` and `N + 2` more up to `T` | PROVED here, over time |
| `out_low` | `Opn`; `Low`, the size of `N`; `l'` outside, place and target; `g`, `k₀`, `k₁` followers, `k₁ ≠ g`; all followers but `g` of colour `a`; at `s` the fields `fall`, `kk` and the lower bound of `Late`, and `g` on its row or lower; `N + 2` epochs | PROVED here, over time |
| `down_high` | the hypotheses of `late_of_sent`; `20 + 2 δ/α ≤ N' δ/α`; `2 n (2 N' + 29)` epochs from `s` to `T'` and `N + 2` more up to `T` | PROVED here, over time; **no hypothesis on the stretch** |
| `all_down` (**item (2)**) | the same | PROVED here, over time; **no hypothesis on the stretch** |
| From the end of `down_high`: a leader outside, the start is over in time | | not here; PROVED in `SevenLastDown` |
| From the end of `down_high`: all followers on their rows or lower, with wrong old targets, both leaders high, the start is over in time | | not here; PROVED in `SevenLastDown` |
| `Sent` with `l'` strictly inside: the start is over in a number of epochs that depends only on the parameters (item (3)) | | not here; PROVED in `SevenLastDown` |
| (B) and `Climbing` of `SevenLastCaseOne`; case (i) as a whole | | not here; PROVED in `SevenLastStart` |
| `n = 6`; odd `n`; more than one follower that has not the colour `a`; more than two colours | | not treated |

No simulation and no search was run for this file.  This file excludes no run that is never over.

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

namespace SevenLastPairLost

open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenOver (HomeX WaitX)
open SevenLooseHalt (inner_of)
open SevenLastFalls (look_read)
open SevenLooseBreak (Opn)
open SevenLastMono (team_in no_home_in)
open SevenRowGroups (Fol sg fol_iff at_col)
open SevenSeenService (serve_of foll_look halfOf)
open SevenGoodViews (Half away cross cross_self cross_base cross_mix cross_ray cross_far cross_down cross_down_lt far_of_cross polar ray_lt)
open SevenLastInside (sg_eq half_of of_half nearest mix_le GoodAt BadAt Chain)
open SevenLastBadInside (Shown Two rank_ge sigOf_eq reach_ge svc_foll ranks gate Cast Rays Aims Within Inv Pair ray_offs ray_snd foll_of mix_lt mix_ge TopNear)

/-! ## The zone of a follower: where its leader can be once it was called -/

section zone

variable {n κ q : ℕ} {β R X u u' s γ : ℝ} {z p : ℝ × ℝ}

/-- **The zone of the column `u`** for the leader with base `β`: not above `R`, not above the ray of rank `1` for `u`, and not further inside than the signal point of rank `1`. -/
def Zone (n κ : ℕ) (β R u : ℝ) (z : ℝ × ℝ) : Prop :=
  z.2 ≤ R ∧ 0 ≤ offs β z.1 * Real.sin (ang n κ β u 1) + (R - z.2) * Real.cos (ang n κ β u 1) ∧ -(Real.cos (ang n κ β u 1) / 3) ≤ offs β z.1

/-- The signal points of a column in polar form. -/
theorem sig_polar (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hu : OnCol n u) (o : Own β u) (hf : Foll n u) (κ : ℕ) : ∃ i : ℕ, 1 ≤ i ∧ 2 * i < n ∧ |u - β| = i ∧
    ∀ q, ang n κ β u q = theta n κ i q ∧ (1 ≤ q → q ≤ κ → ∀ X, offs β (sig n κ β X u q).1 = -(Real.cos (theta n κ i q) / 3) ∧
      X - (sig n κ β X u q).2 = Real.sin (theta n κ i q) / 3) := by
  obtain ⟨a, s, ha, ha2, hs, hv⟩ := col_offset hb hu o hf
  have hb0 := SevenRowGroups.ne_zero hn ho hb
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have e1 : |u - β| = a := by
    rw [hv, show β + s * (a : ℝ) - β = s * a by ring]
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_pos ha']
    · rw [neg_one_mul, abs_neg, abs_of_pos ha']
  refine ⟨a, ha, ha2, e1, fun q => ⟨by unfold ang theta; rw [e1], fun q1 q2 X => ?_⟩⟩
  obtain ⟨h1, -⟩ := SevenRowGroups.sig_point (Ξ := X) hn ho hb hu o hf q1 q2
  obtain ⟨t0, t1⟩ := theta_mem ha ha2 q1 q2
  have h4 := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  rw [hv, sig_eval n κ β X q ha hs] at h1 ⊢
  refine ⟨?_, by ring⟩
  rw [SevenReturns.offs_end hb0] at h1 ⊢
  simp only at h1 ⊢
  rcases sign_cases hb0 with h | h <;> rcases hs with rfl | rfl <;> rw [h] at h1 ⊢ <;> first | (exfalso; linarith) | ring

/-- The angles of two columns of one half. -/
theorem angles (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hu : OnCol n u) (o : Own β u) (hf : Foll n u) (hu' : OnCol n u') (o' : Own β u') (hf' : Foll n u')
    (q1 : 1 ≤ q) (q2 : q ≤ κ) : ∃ θ φ : ℝ, ang n κ β u 1 = θ ∧ (0 < θ ∧ θ < Real.pi / 2) ∧ (0 < φ ∧ φ < Real.pi / 2) ∧
      (∀ X, offs β (sig n κ β X u' q).1 = -(Real.cos φ / 3) ∧ X - (sig n κ β X u' q).2 = Real.sin φ / 3) ∧
      (|u - β| ≤ |u' - β| → θ ≤ φ) ∧ (|u' - β| < |u - β| → φ < θ) := by
  obtain ⟨i, i1, i2, i3, i4⟩ := sig_polar hn ho hb hu o hf κ
  obtain ⟨j, j1, j2, j3, j4⟩ := sig_polar hn ho hb hu' o' hf' κ
  refine ⟨theta n κ i 1, theta n κ j q, (i4 1).1, theta_mem i1 i2 le_rfl (q1.trans q2), theta_mem j1 j2 q1 q2, (j4 q).2 q1 q2, fun h => ?_, fun h => ?_⟩
  · rw [i3, j3] at h
    have h : i ≤ j := by exact_mod_cast h
    rcases h.eq_or_lt with rfl | h
    · unfold theta
      have : (1 : ℝ) ≤ q := by exact_mod_cast q1
      push_cast
      gcongr
    · exact (ray_lt (by omega) le_rfl (q1.trans q2) q1 h).le
  · rw [i3, j3] at h
    exact ray_lt (by omega) q1 q2 le_rfl (by exact_mod_cast h)

theorem ang_mem (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hu : OnCol n u) (o : Own β u) (hf : Foll n u) (hκ : 1 ≤ κ) :
    0 < Real.sin (ang n κ β u 1) ∧ 0 < Real.cos (ang n κ β u 1) := by
  obtain ⟨θ, -, e, ⟨h1, h2⟩, -⟩ := angles hn ho hb hu o hf hu o hf le_rfl hκ
  rw [e]
  exact ⟨Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos]), Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩⟩

/-- **The rays of a column and of the farther ones are in its zone**, for every rank. -/
theorem zone_ray (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hu : OnCol n u) (o : Own β u) (hf : Foll n u) (hu' : OnCol n u') (o' : Own β u') (hf' : Foll n u')
    (q1 : 1 ≤ q) (q2 : q ≤ κ) (far : |u - β| ≤ |u' - β|) (s0 : 0 ≤ s) (s1 : s ≤ 1) (z1 : offs β z.1 = s * offs β (sig n κ β R u' q).1)
    (z2 : R - z.2 = s * (R - (sig n κ β R u' q).2)) : Zone n κ β R u z := by
  obtain ⟨θ, φ, e, ⟨t0, t1⟩, ⟨f0, f1⟩, h, h1, -⟩ := angles hn ho hb hu o hf hu' o' hf' q1 q2
  obtain ⟨a1, a2⟩ := h R
  have h1 := h1 far
  rw [a1] at z1
  rw [a2] at z2
  have sf := Real.sin_pos_of_pos_of_lt_pi f0 (by linarith [Real.pi_pos])
  have cf := Real.cos_pos_of_mem_Ioo ⟨by linarith, f1⟩
  have ct := Real.cos_le_cos_of_nonneg_of_le_pi t0.le (by linarith [Real.pi_pos]) h1
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 h1) (by linarith [Real.pi_pos])
  rw [Real.sin_sub] at hs
  refine ⟨by nlinarith, ?_, ?_⟩
  · rw [e, z1, z2]
    have := mul_nonneg s0 hs
    linarith
  · rw [e, z1]; nlinarith

/-- **A signal point for a nearer column is not in the zone**, whatever its level is. -/
theorem zone_not_sig (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hu : OnCol n u) (o : Own β u) (hf : Foll n u) (hu' : OnCol n u') (o' : Own β u') (hf' : Foll n u')
    (q1 : 1 ≤ q) (q2 : q ≤ κ) (lt : |u' - β| < |u - β|) : ¬ Zone n κ β R u (sig n κ β X u' q) := fun ⟨_, _, h3⟩ => by
  obtain ⟨θ, φ, e, ⟨t0, t1⟩, ⟨f0, f1⟩, h, -, h1⟩ := angles hn ho hb hu o hf hu' o' hf' q1 q2
  rw [e, (h X).1] at h3
  have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two f0.le t1.le (h1 lt)
  linarith

/-- **A point on the ray of a nearer column is not in the zone.** -/
theorem zone_not_near (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hu : OnCol n u) (o : Own β u) (hf : Foll n u) (hu' : OnCol n u') (o' : Own β u') (hf' : Foll n u')
    (q1 : 1 ≤ q) (q2 : q ≤ κ) (lt : |u' - β| < |u - β|) (s0 : 0 < s) (z1 : offs β z.1 = s * offs β (sig n κ β R u' q).1)
    (z2 : R - z.2 = s * (R - (sig n κ β R u' q).2)) : ¬ Zone n κ β R u z := fun ⟨_, h2, _⟩ => by
  obtain ⟨θ, φ, e, ⟨t0, t1⟩, ⟨f0, f1⟩, h, -, h1⟩ := angles hn ho hb hu o hf hu' o' hf' q1 q2
  rw [e, z1, z2, (h R).1, (h R).2] at h2
  have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 (h1 lt)) (by linarith [Real.pi_pos])
  rw [Real.sin_sub] at hs
  have := mul_pos s0 hs
  linarith

theorem Zone.mix (hb : β ≠ 0) (hp : Zone n κ β R u p) (hz : Zone n κ β R u z) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : Zone n κ β R u (partWay p z γ) := by
  obtain ⟨p1, p2, p3⟩ := hp
  obtain ⟨z1, z2, z3⟩ := hz
  unfold Zone
  rw [SevenOver.part_snd, SevenOver.part_fst, SevenReturns.offs_mix hb]
  refine ⟨mix_le g0 g1 p1 z1, ?_, mix_ge g0 g1 p3 z3⟩
  have := add_nonneg (mul_nonneg (sub_nonneg.2 g1) p2) (mul_nonneg g0 z2)
  linarith

theorem zone_base (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hu : OnCol n u) (o : Own β u) (hf : Foll n u) (hκ : 1 ≤ κ) : Zone n κ β R u (β, R) := by
  have h := (ang_mem hn ho hb hu o hf hκ).2
  unfold Zone
  rw [SevenRowGroups.offs_base (SevenRowGroups.ne_zero hn ho hb)]
  exact ⟨le_rfl, by simp, by linarith⟩

theorem Zone.down (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hu : OnCol n u) (o : Own β u) (hf : Foll n u) (hκ : 1 ≤ κ) (hp : Zone n κ β R u p)
    (h1 : z.2 ≤ p.2) (h2 : offs β p.1 ≤ offs β z.1) : Zone n κ β R u z := by
  obtain ⟨p1, p2, p3⟩ := hp
  obtain ⟨a1, a2⟩ := ang_mem hn ho hb hu o hf hκ
  refine ⟨h1.trans p1, ?_, p3.trans h2⟩
  have := mul_le_mul_of_nonneg_right h2 a1.le
  have := mul_le_mul_of_nonneg_right (show R - p.2 ≤ R - z.2 by linarith) a2.le
  linarith

end zone

/-! ## Places: which views are sound once `g` is on its row or lower -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β R X v ρ : ℝ} {p k₀ k₁ i j f g l l' : Fin n} {a : Fin m} {z : ℝ × ℝ}
  {c : Fin n → Fin m}

/-- **The places after the last pair on `R` is lost**: two colours, `g` the only follower that has not the colour `a`, and `g` is on its row or lower; all robots at or below `R`, the
followers not below `R - 5/2`.  `kk`: `k₀` is on `R`, or the nearer `k₁` is on its row or lower.  `out`: if a follower `i` other than `g` is neither on `R` nor on its row, the nearer
followers of its half are on their rows or lower, and its leader is in the zone of `i`. -/
structure Site (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' g k₀ k₁ : Fin n) (a : Fin m) (R : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  n8 : 8 ≤ n
  ld : Leads x b l
  ld' : Leads x b' l'
  ne : b ≠ b'
  cg : col g ≠ a
  fg : Foll n (x g).1
  og : Own b (x g).1
  one : ∀ f, Foll n (x f).1 → f ≠ g → col f = a
  two : ∀ j, col j = a ∨ col j = col g
  mem : a ∈ palette col
  first : ∀ f, Foll n (x f).1 → Own b (x f).1 → f ≠ g → |(x g).1 - b| < |(x f).1 - b|
  f0 : Foll n (x k₀).1
  f1 : Foll n (x k₁).1
  o0 : Own b (x k₀).1
  o1 : Own b (x k₁).1
  n0 : k₀ ≠ g
  n1 : k₁ ≠ g
  lt : |(x k₁).1 - b| < |(x k₀).1 - b|
  lo : ∀ f, Foll n (x f).1 → R - 5 / 2 ≤ (x f).2 ∧ (x f).2 ≤ R
  gd : (x g).2 ≤ rowOf col R g
  yl : (x l).2 ≤ R
  yl' : (x l').2 ≤ R
  kk : (x k₀).2 = R ∨ (x k₁).2 ≤ rowOf col R k₁
  out : ∀ β p i, Leads x β p → Foll n (x i).1 → Own β (x i).1 → i ≠ g → (x i).2 ≠ R → (x i).2 ≠ rowOf col R i →
    (∀ f, Foll n (x f).1 → Own β (x f).1 → |(x f).1 - β| < |(x i).1 - β| → (x f).2 ≤ rowOf col R f) ∧ Zone n (palette col).card β R (x i).1 (x p)

/-- **What a reading `X` of a final phase says of all robots but `i`**, if the leaders have the colours `c`. -/
def Reads (x : Fin n → ℝ × ℝ) (col c : Fin n → Fin m) (i : Fin n) (X : ℝ) : Prop :=
  ∀ f, f ≠ i → Foll n (x f).1 → |gap col x X f| ≤ 1 / 4 ∧ (gap col x X f ≠ 0 → ∃ β p, Leads x β p ∧ c p = col f ∧ Towards x β f (gap col x X f) ∧
    ∀ k, k ≠ i → Foll n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β|)

namespace Site

variable (S : Site x col e b b' l l' g k₀ k₁ a R)

include S

theorem rk2 : (palette col).card = 2 ∧ (((rk (palette col) a : ℝ) = 1 ∧ (rk (palette col) (col g) : ℝ) = 2) ∨ ((rk (palette col) a : ℝ) = 2 ∧ (rk (palette col) (col g) : ℝ) = 1)) := by
  obtain ⟨h1, h2⟩ := ranks S.cg S.two S.mem
  exact ⟨h1, by exact_mod_cast h2⟩

theorem mem_two {d : Fin m} (h : d ∈ palette col) : d = a ∨ d = col g := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h; exact S.two j

theorem not_g (hi : Own b' (x i).1) : i ≠ g := fun h => S.ne (own_unique S.ld.1 S.ld'.1 (S.tm.onCol S.fg) S.og (h ▸ hi))

theorem row_a (hf : Foll n (x f).1) (fg : f ≠ g) : rowOf col R f = R - rk (palette col) a - 1 / 2 := by unfold rowOf row; rw [S.one f hf fg]; ring

omit S in
theorem row_g : rowOf col R g = R - rk (palette col) (col g) - 1 / 2 := by unfold rowOf row; ring

theorem base (hb : Base n β) : β = b ∨ β = b' := by
  have h1 := (base_even S.even).1 hb
  have h2 := (base_even S.even).1 S.ld.1
  have h3 := (base_even S.even).1 S.ld'.1
  have h4 := S.ne
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> first
    | exact .inl (h1.trans h2.symm)
    | exact .inr (h1.trans h3.symm)
    | exact absurd (h2.trans h3.symm) h4

theorem lead_low (hp : Leads x β p) : (x p).2 ≤ R := by
  rcases S.base hp.1 with rfl | rfl
  · rw [S.tm.lead_one hp S.ld]; exact S.yl
  · rw [S.tm.lead_one hp S.ld']; exact S.yl'

/-- Two followers of a half besides `i`. -/
theorem others (hb : Base n β) (i : Fin n) : ∃ f f', f ≠ f' ∧ f ≠ i ∧ f' ≠ i ∧ (Foll n (x f).1 ∧ Own β (x f).1) ∧ Foll n (x f').1 ∧ Own β (x f').1 :=
  SevenLastBadInside.others_of S.tm S.even S.n8 hb i

theorem dist_ne (hb : Base n β) (hf : Foll n (x f).1) (hj : Foll n (x j).1) (ne : f ≠ j) : |(x f).1 - β| < |(x j).1 - β| ∨ |(x j).1 - β| < |(x f).1 - β| :=
  lt_or_gt_of_ne fun h => ne (S.tm.foll_inj hf hj (dist_one S.even hb (S.tm.onCol hf) (S.tm.onCol hj) h))

/-- The nearest follower of a half, and two others. -/
theorem trio (hb : Base n β) : ∃ m f f', (Foll n (x m).1 ∧ Own β (x m).1) ∧ (Foll n (x f).1 ∧ Own β (x f).1) ∧ (Foll n (x f').1 ∧ Own β (x f').1) ∧
    f ≠ f' ∧ |(x m).1 - β| < |(x f).1 - β| ∧ |(x m).1 - β| < |(x f').1 - β| := by
  obtain ⟨f₀, -, -, -, -, h0, -⟩ := S.others hb g
  obtain ⟨m, h1, h2⟩ := Finset.exists_min_image (halfOf x β) (fun f => |(x f).1 - β|) ⟨f₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  have hm := (Finset.mem_filter.1 h1).2
  obtain ⟨f, f', ne, n1, n2, h3, h4⟩ := S.others hb m
  have key : ∀ {f}, f ≠ m → Foll n (x f).1 ∧ Own β (x f).1 → |(x m).1 - β| < |(x f).1 - β| := fun {f} h h' =>
    (S.dist_ne hb hm.1 h'.1 h.symm).resolve_right (not_lt.2 (h2 f (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)))
  exact ⟨m, f, f', hm, h3, h4, ne, key n1 h3, key n2 h4⟩

/-- In a reading only the nearest follower of a half that has the colour `a` is off its row, and it is below. -/
theorem reads_le {i₀ : Fin n} (H : Reads x col c i₀ X) (fi : f ≠ i₀) (hf : Foll n (x f).1) (fg : f ≠ g) : gap col x X f ≤ 0 := by
  by_contra h
  obtain ⟨β, p, hp, -, t, cl⟩ := (H f fi hf).2 (by linarith)
  rcases t with ⟨h1, -⟩ | ⟨-, ho⟩
  · linarith
  obtain ⟨j, j', ne, ji, ji', hj, hj'⟩ := S.others hp.1 i₀
  have key : ∀ {k}, k ≠ i₀ → Foll n (x k).1 ∧ Own β (x k).1 → k = g := fun {k} h1 h2 => by
    by_contra kg
    exact absurd (own_closer hp.1 (S.tm.onCol h2.1) h2.2 ho) (not_lt.2 (cl k h1 h2.1 ((S.one k h2.1 kg).trans (S.one f hf fg).symm)))
  exact ne ((key ji hj).trans (key ji' hj').symm)

theorem reads_eq {i₀ k : Fin n} (H : Reads x col c i₀ X) (fi : f ≠ i₀) (hf : Foll n (x f).1) (fg : f ≠ g) (hb : Base n β) (ho : Own β (x f).1) (ki : k ≠ i₀) (hk : Foll n (x k).1)
    (kg : k ≠ g) (lt : |(x k).1 - β| < |(x f).1 - β|) : gap col x X f = 0 := by
  by_contra h
  obtain ⟨β', p, hp, -, t, cl⟩ := (H f fi hf).2 h
  rcases t with ⟨-, h1⟩ | ⟨h1, -⟩
  · obtain rfl := own_unique hp.1 hb (S.tm.onCol hf) h1 ho
    exact absurd lt (not_lt.2 (cl k ki hk ((S.one k hk kg).trans (S.one f hf fg).symm)))
  · exact absurd h1 (not_lt.2 (S.reads_le H fi hf fg))

/-- **In a final phase all followers but the robot that looks are on their rows under `R` or lower.** -/
theorem reads_down {i₀ : Fin n} (H : Reads x col c i₀ X) (own : i₀ = g → ∃ d ∈ palette col, |(x g).2 - row X (rk (palette col) d)| ≤ 1 / 4) (fi : f ≠ i₀) (hf : Foll n (x f).1) :
    (x f).2 ≤ rowOf col R f := by
  by_contra up
  rw [not_le] at up
  have fg : f ≠ g := fun h => by subst h; exact absurd S.gd (not_le.2 up)
  have hr := S.rk2.2
  have ga : ∀ {k}, Foll n (x k).1 → k ≠ g → gap col x X k = (x k).2 + rk (palette col) a + 1 / 2 - X := fun hk kg => by rw [SevenLastFalls.gap_eq, S.one _ hk kg]
  have h1 := S.reads_le H fi hf fg
  rw [ga hf fg] at h1
  rw [S.row_a hf fg] at up
  -- two followers of the half of `b'` are exactly on one height, or `k₀` is
  have yR : X - rk (palette col) a - 1 / 2 ≠ R := fun h => by
    have gd := S.gd
    rw [row_g] at gd
    by_cases gi : i₀ = g
    · obtain ⟨d, hd, h2⟩ := own gi
      have h2 := (abs_le.1 h2).1
      unfold row at h2
      rcases S.mem_two hd with rfl | rfl <;> rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> linarith
    · have h2 := (abs_le.1 (H g (fun h => gi h.symm) S.fg).1).1
      rw [SevenLastFalls.gap_eq] at h2
      rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at h <;> rw [r2] at gd h2 <;> linarith
  have off : ∀ {k}, Foll n (x k).1 → k ≠ g → gap col x X k = 0 → (x k).2 ≠ R ∧ (x k).2 ≠ rowOf col R k ∧ rowOf col R k < (x k).2 := fun {k} hk kg h => by
    rw [ga hk kg] at h
    rw [S.row_a hk kg]
    exact ⟨fun h' => yR (by linarith), fun h' => by linarith, by linarith⟩
  by_cases hi : Foll n (x i₀).1 ∧ Own b' (x i₀).1
  · have ne : ∀ {k}, Own b (x k).1 → k ≠ i₀ := fun {k} ho h => S.ne (own_unique S.ld.1 S.ld'.1 (S.tm.onCol hi.1) (h ▸ ho) hi.2)
    have e0 := S.reads_eq H (ne S.o0) S.f0 S.n0 S.ld.1 S.o0 (ne S.o1) S.f1 S.n1 S.lt
    obtain ⟨o1, o2, o3⟩ := off S.f0 S.n0 e0
    have d1 := (S.out b l k₀ S.ld S.f0 S.o0 S.n0 o1 o2).1 k₁ S.f1 S.o1 S.lt
    rw [ga S.f0 S.n0] at e0
    rw [S.row_a S.f0 S.n0] at o3
    rw [S.row_a S.f1 S.n1] at d1
    have g1 : gap col x X k₁ < 0 := by rw [ga S.f1 S.n1]; linarith
    have g2 : gap col x X g < 0 := by
      have := S.gd
      rw [row_g] at this
      rw [SevenLastFalls.gap_eq]; linarith
    have call : ∀ {k}, Foll n (x k).1 → Own b (x k).1 → gap col x X k < 0 → c l = col k := fun {k} hk ho h => by
      obtain ⟨β, p, hp, h3, t, -⟩ := (H k (ne ho) hk).2 h.ne
      rcases t with ⟨-, h4⟩ | ⟨h4, -⟩
      · obtain rfl := own_unique hp.1 S.ld.1 (S.tm.onCol hk) h4 ho
        rw [S.tm.lead_one S.ld hp]; exact h3
      · linarith
    exact S.cg ((call S.fg S.og g2).symm.trans ((call S.f1 S.o1 g1).trans (S.one k₁ S.f1 S.n1)))
  · obtain ⟨m, j, j', hm, hj, hj', ne, l1, l2⟩ := S.trio S.ld'.1
    have ni : ∀ {k}, Foll n (x k).1 ∧ Own b' (x k).1 → k ≠ i₀ := fun hk h => hi (h ▸ hk)
    have key : ∀ {k}, Foll n (x k).1 ∧ Own b' (x k).1 → |(x m).1 - b'| < |(x k).1 - b'| → gap col x X k = 0 := fun hk lt =>
      S.reads_eq H (ni hk) hk.1 (S.not_g hk.2) S.ld'.1 hk.2 (ni hm) hm.1 (S.not_g hm.2) lt
    have two : ∀ {k k'}, Foll n (x k).1 ∧ Own b' (x k).1 → Foll n (x k').1 ∧ Own b' (x k').1 → |(x m).1 - b'| < |(x k).1 - b'| → |(x m).1 - b'| < |(x k').1 - b'| →
        ¬ |(x k).1 - b'| < |(x k').1 - b'| := fun {k k'} hk hk' m1 m2 lt => by
      obtain ⟨o1, o2, -⟩ := off hk'.1 (S.not_g hk'.2) (key hk' m2)
      exact absurd ((S.out b' l' k' S.ld' hk'.1 hk'.2 (S.not_g hk'.2) o1 o2).1 k hk.1 hk.2 lt) (not_le.2 (off hk.1 (S.not_g hk.2) (key hk m1)).2.2)
    rcases S.dist_ne S.ld'.1 hj.1 hj'.1 ne with h | h
    · exact two hj hj' l1 l2 h
    · exact two hj' hj l2 l1 h

/-- Some follower besides `i` that has the colour `a` is exactly on the height that is read as its row. -/
theorem exact_ex {i₀ : Fin n} (H : Reads x col c i₀ X) : ∃ f, f ≠ i₀ ∧ f ≠ g ∧ Foll n (x f).1 ∧ gap col x X f = 0 := by
  by_cases hi : Foll n (x i₀).1 ∧ Own b' (x i₀).1
  · have ne : ∀ {k}, Own b (x k).1 → k ≠ i₀ := fun {k} ho h => S.ne (own_unique S.ld.1 S.ld'.1 (S.tm.onCol hi.1) (h ▸ ho) hi.2)
    exact ⟨k₀, ne S.o0, S.n0, S.f0, S.reads_eq H (ne S.o0) S.f0 S.n0 S.ld.1 S.o0 (ne S.o1) S.f1 S.n1 S.lt⟩
  · obtain ⟨m, j, -, hm, hj, -, -, l1, -⟩ := S.trio S.ld'.1
    have ni : ∀ {k}, Foll n (x k).1 ∧ Own b' (x k).1 → k ≠ i₀ := fun hk h => hi (h ▸ hk)
    exact ⟨j, ni hj, S.not_g hj.2, hj.1, S.reads_eq H (ni hj) hj.1 (S.not_g hj.2) S.ld'.1 hj.2 (ni hm) hm.1 (S.not_g hm.2) l1⟩

/-- **A follower above its row that reads a final phase** has the greater rank and takes the colour of `g` for its own; the level is `R`. -/
theorem reads_own {i₀ : Fin n} {d : Fin m} (H : Reads x col c i₀ X) (hi : Foll n (x i₀).1) (up : rowOf col R i₀ < (x i₀).2) (hd : d ∈ palette col)
    (h1 : |(x i₀).2 - row X (rk (palette col) d)| ≤ 1 / 4) (h2 : (x i₀).2 - row X (rk (palette col) d) ≠ 0 → ∃ β p, Leads x β p ∧ Towards x β i₀ ((x i₀).2 - row X (rk (palette col) d)) ∧
      ∀ k, k ≠ i₀ → Foll n (x k).1 → col k = d → |(x i₀).1 - β| ≤ |(x k).1 - β|) :
    i₀ ≠ g ∧ d = col g ∧ X = R ∧ (rk (palette col) a : ℝ) = 2 ∧ (rk (palette col) (col g) : ℝ) = 1 := by
  have ig : i₀ ≠ g := fun h => by subst h; exact absurd S.gd (not_le.2 up)
  obtain ⟨f, fi, fg, hf, e1⟩ := S.exact_ex H
  have h3 := S.reads_down H (fun h => absurd h ig) fi hf
  have h4 := (S.lo f hf).1
  rw [S.row_a hf fg] at h3
  rw [SevenLastFalls.gap_eq, S.one f hf fg] at e1
  rw [S.row_a hi ig] at up
  have hr := S.rk2.2
  rcases S.mem_two hd with rfl | rfl
  · exfalso
    unfold row at h2
    obtain ⟨β, p, hp, t, cl⟩ := h2 (by linarith)
    rcases t with ⟨h5, -⟩ | ⟨-, ho⟩
    · linarith
    obtain ⟨j, j', ne, ji, ji', hj, hj'⟩ := S.others hp.1 i₀
    have key : ∀ {k}, k ≠ i₀ → Foll n (x k).1 ∧ Own β (x k).1 → k = g := fun {k} h1 h2 => by
      by_contra kg
      exact absurd (own_closer hp.1 (S.tm.onCol h2.1) h2.2 ho) (not_lt.2 (cl k h1 h2.1 (S.one k h2.1 kg)))
    exact ne ((key ji hj).trans (key ji' hj').symm)
  · have h5 := (abs_le.1 h1).2
    unfold row at h5
    rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at up h3 e1 <;> rw [r2] at h5
    · exfalso; linarith
    · exact ⟨ig, rfl, by linarith, r1, r2⟩

end Site

/-- In a service under `X` no leader is above the level. -/
theorem reach_le {q : ℝ × ℝ} (hb : Base n β) (hR : Reach n (palette col) (Shown x c v) β X q) (hK : ∀ q ∈ Shown x c v, Foll n q.1.1 → OnCol n q.1.1)
    (hm : ∀ j, c j ∈ palette col) : q.2 ≤ X := by
  rcases hR with rfl | ⟨q', hq, fq, oq, ⟨s, s0, s1, -, h2⟩, -⟩
  · exact le_rfl
  · obtain ⟨j, rfl⟩ := Shown.ex hq
    obtain ⟨i, s', i1, i2, hs, hv⟩ := col_offset hb (hK _ hq fq) oq fq
    have h3 : (sigOf n (palette col) β X (((x j).1, (x j).2 - v), c j)).2 ≤ X := by
      show (sig n (palette col).card β X (x j).1 (rk (palette col) (c j))).2 ≤ X
      have hv : (x j).1 = β + s' * i := hv
      rw [hv, sig_eval n _ β X _ i1 hs]
      obtain ⟨t0, t1⟩ := theta_mem i1 i2 (rk_pos (hm j)) (rk_le (palette col) (c j))
      have := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [Real.pi_pos])
      simp only; linarith
    nlinarith

/-- The heights in a final phase, as `Reads`. -/
theorem reads_final {i₀ : Fin n} (hc : ∀ f, f ≠ i₀ → Foll n (x f).1 → c f = col f) (hF : InFinal n (palette col) (Shown x c v) X) : Reads x col c i₀ (X + v) := fun f fi hf => by
  have eo : off (palette col) X (((x f).1, (x f).2 - v), c f) = gap col x (X + v) f := by rw [hc f fi hf, SevenLastFalls.gap_eq]; unfold off row; simp only; ring
  obtain ⟨h1, h2⟩ := hF.1 _ (Shown.mem f) hf
  rw [eo] at h1 h2
  refine ⟨h1, fun h0 => ?_⟩
  obtain ⟨-, ⟨β, q, hq, hw, h3, hB, cl, h4⟩, -⟩ := h2 h0
  obtain ⟨p, rfl⟩ := Shown.ex hq
  rw [eo] at h4
  refine ⟨β, p, ⟨hB, hw⟩, h3.trans (hc f fi hf), h4, fun k ki hk hkf => cl _ (Shown.mem k) hk ?_⟩
  show c k = c f
  rw [hc k ki hk, hc f fi hf, hkf]

theorem reads_views {i₀ : Fin n} {d : Fin m} (V : SevenLastFalls.Views col x i₀ d X) : Reads x col col i₀ X := fun f fi hf => by
  obtain ⟨h1, h2⟩ := V.others f fi hf
  exact ⟨h1, fun h0 => by obtain ⟨β, p, hp, h3, h4, h5, -⟩ := h2 h0; exact ⟨β, p, hp, h3, h4, h5⟩⟩

/-- No robot but the one that looks is off its row under a final reading of an orderly state. -/
theorem reads_finish {y : Fin n → ℝ × ℝ} (F : Finish col x y X) : Reads x col col p X := fun f _ hf => by
  refine ⟨(F.foll f hf).2.1, fun h0 => ?_⟩
  obtain ⟨β', q, hq, hC, t, -⟩ := F.back f hf h0
  exact ⟨β', q, hq, hC.2.1.symm, t, fun k _ hk hkc => hC.2.2 k hk (hkc.trans hC.2.1)⟩

namespace Site

variable (S : Site x col e b b' l l' g k₀ k₁ a R)

include S

/-- **The level of a service**: `R`, or all robots but the one that looks are at or below a level that is not above the row of the colour `a`. -/
theorem svc {i₀ : Fin n} (hc : ∀ f, f ≠ i₀ → Foll n (x f).1 → c f = col f) (hm : ∀ j, c j ∈ palette col) (hI : InService n (palette col) (Shown x c v) X) :
    X + v = R ∨ (X + v ≤ R - rk (palette col) a - 1 / 2 ∧ (∀ f, f ≠ i₀ → Foll n (x f).1 → (x f).2 ≤ X + v) ∧ ∀ β p, Leads x β p → (x p).2 ≤ X + v) := by
  obtain ⟨hK, hr⟩ := S.rk2
  have cg : c g = col g := by
    by_cases gi : g = i₀
    · refine (S.mem_two (hm g)).resolve_left fun h => ?_
      obtain ⟨q, hq, q', hq', f1, f2, ne⟩ := hI.1
      obtain ⟨j, rfl⟩ := Shown.ex hq
      obtain ⟨j', rfl⟩ := Shown.ex hq'
      have key : ∀ {j}, Foll n (x j).1 → c j = a := fun {j} hj => by
        by_cases jg : j = g
        · rw [jg]; exact h
        · rw [hc j (fun h => jg (h.trans gi.symm)) hj]; exact S.one j hj jg
      exact ne ((key f1).trans (key f2).symm)
    · exact hc g gi S.fg
  have lead : ∀ β p, Leads x β p → (x p).2 ≤ X + v := fun β p hp => by
    have := reach_le hp.1 (hI.2.2 β hp.1 _ (Shown.mem p) hp.2) (fun q hq hf => by obtain ⟨j, rfl⟩ := Shown.ex hq; exact S.tm.onCol hf) hm
    have : (x p).2 - v ≤ X := this
    linarith
  have sf : ∀ {f}, c f = col f → Foll n (x f).1 → _ := fun {f} h hf => svc_foll h hf hI
  have hle : ∀ {f}, c f = col f → Foll n (x f).1 → (x f).2 ≤ X + v := fun {f} h hf => by
    have := rowOf_le col (X + v) f
    rcases sf h hf with h1 | h1 | ⟨-, -, -, -, -, -, h1⟩ <;> linarith
  have gd := S.gd
  rw [row_g] at gd
  have glo := (S.lo g S.fg).1
  have eg : rowOf col (X + v) g = X + v - rk (palette col) (col g) - 1 / 2 := by unfold rowOf row; ring
  have ea : ∀ {f}, Foll n (x f).1 → f ≠ g → rowOf col (X + v) f = X + v - rk (palette col) a - 1 / 2 := fun {f} hf fg => by unfold rowOf row; rw [S.one f hf fg]; ring
  have two : ∀ {f f' β}, Base n β → f ≠ f' → Foll n (x f).1 ∧ Own β (x f).1 → Foll n (x f').1 ∧ Own β (x f').1 →
      ¬ ((∃ β p, Leads x β p ∧ Own β (x f).1 ∧ x p = signalFor col x β (X + v) f) ∧ ∃ β p, Leads x β p ∧ Own β (x f').1 ∧ x p = signalFor col x β (X + v) f') := by
    rintro f f' β hb ne h h' ⟨⟨β₁, p₁, hp₁, o₁, e₁⟩, β₂, p₂, hp₂, o₂, e₂⟩
    obtain rfl := own_unique hp₁.1 hb (S.tm.onCol h.1) o₁ h.2
    obtain rfl := own_unique hp₂.1 hb (S.tm.onCol h'.1) o₂ h'.2
    obtain rfl := S.tm.lead_one hp₁ hp₂
    exact ne (S.tm.signal_inj (Ξ := X + v) hb h.1 h.2 h'.1 h'.2 zero_le_one le_rfl (by rw [onWay_one, ← e₁, e₂])).2
  have zon : ∀ {f k}, Foll n (x k).1 ∧ Own b (x k).1 → k ≠ g → (x k).2 ≠ R → (x k).2 ≠ rowOf col R k → Foll n (x f).1 ∧ Own b (x f).1 → |(x f).1 - b| < |(x k).1 - b| →
      ¬ ∃ β p, Leads x β p ∧ Own β (x f).1 ∧ x p = signalFor col x β (X + v) f := by
    rintro f k hk kg k1 k2 hf lt ⟨β, p, hp, o, e1⟩
    obtain rfl := own_unique hp.1 S.ld.1 (S.tm.onCol hf.1) o hf.2
    have h1 := (S.out β p k hp hk.1 hk.2 kg k1 k2).2
    rw [e1] at h1
    exact zone_not_sig S.tm.n5 S.even hp.1 (S.tm.onCol hk.1) hk.2 hk.1 (S.tm.onCol hf.1) hf.2 hf.1 (rk_pos (mem_palette col f)) (rk_le _ _) lt h1
  rcases lt_trichotomy (X + v) R with lt | eq | gt
  · right
    refine ⟨?_, fun f fi hf => hle (hc f fi hf) hf, lead⟩
    rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · -- the colour `a` has the upper row, so `g` is on its own row
      rcases sf cg S.fg with h1 | h1 | ⟨β, p, hp, o, h1, -⟩
      · linarith
      · exfalso; rw [eg] at h1; linarith
      obtain ⟨k, ki, hk, kg⟩ : ∃ k, k ≠ i₀ ∧ (Foll n (x k).1 ∧ Own b (x k).1) ∧ k ≠ g := by
        by_cases h : k₀ = i₀
        · exact ⟨k₁, fun h' => by have := S.lt; rw [h, h'] at this; exact lt_irrefl _ this, ⟨S.f1, S.o1⟩, S.n1⟩
        · exact ⟨k₀, h, ⟨S.f0, S.o0⟩, S.n0⟩
      have hkR : (x k).2 < R := (hle (hc k ki hk.1) hk.1).trans_lt lt
      by_cases h2 : (x k).2 = rowOf col R k
      · rw [S.row_a hk.1 kg] at h2
        rcases sf (hc k ki hk.1) hk.1 with h3 | h3 | ⟨β', p', hp', o', h3, -⟩
        · linarith
        · exfalso; rw [ea hk.1 kg] at h3; linarith
        · exact absurd ⟨⟨β, p, hp, o, h1⟩, β', p', hp', o', h3⟩ (two S.ld.1 kg.symm ⟨S.fg, S.og⟩ hk)
      · exact absurd ⟨β, p, hp, o, h1⟩ (zon hk kg hkR.ne h2 ⟨S.fg, S.og⟩ (S.first k hk.1 hk.2 kg))
    · -- the colour `a` has the lower row
      have low : ∀ {f}, f ≠ i₀ → Foll n (x f).1 → f ≠ g → (x f).2 ≤ rowOf col R f → X + v = R - 5 / 2 ∨ ∃ β p, Leads x β p ∧ Own β (x f).1 ∧ x p = signalFor col x β (X + v) f :=
        fun {f} fi hf fg h => by
          rw [S.row_a hf fg] at h
          have := (S.lo f hf).1
          rcases sf (hc f fi hf) hf with h3 | h3 | ⟨β', p', hp', o', h3, -⟩
          · left; linarith
          · exfalso; rw [ea hf fg] at h3; linarith
          · exact .inr ⟨β', p', hp', o', h3⟩
      suffices X + v = R - 5 / 2 by linarith
      have pair : ∀ {f f' β}, Base n β → f ≠ f' → Foll n (x f).1 ∧ Own β (x f).1 → Foll n (x f').1 ∧ Own β (x f').1 → f ≠ i₀ → f' ≠ i₀ → f ≠ g → f' ≠ g →
          (x f).2 ≤ rowOf col R f → (x f').2 ≤ rowOf col R f' → X + v = R - 5 / 2 := fun hb ne h h' h1 h2 h3 h4 h5 h6 => by
        rcases low h1 h.1 h3 h5 with h7 | h7
        · exact h7
        rcases low h2 h'.1 h4 h6 with h8 | h8
        · exact h8
        exact absurd ⟨h7, h8⟩ (two hb ne h h')
      by_cases hi : Foll n (x i₀).1 ∧ Own b' (x i₀).1
      · have ne : ∀ {k}, Own b (x k).1 → k ≠ i₀ := fun {k} ho h => S.ne (own_unique S.ld.1 S.ld'.1 (S.tm.onCol hi.1) (h ▸ ho) hi.2)
        have h0 : (x k₀).2 < R := (hle (hc k₀ (ne S.o0) S.f0) S.f0).trans_lt lt
        have h1 := S.kk.resolve_left h0.ne
        have ne1 : k₀ ≠ k₁ := fun h => by have := S.lt; rw [h] at this; exact lt_irrefl _ this
        by_cases h2 : (x k₀).2 = rowOf col R k₀
        · exact pair S.ld.1 ne1 ⟨S.f0, S.o0⟩ ⟨S.f1, S.o1⟩ (ne S.o0) (ne S.o1) S.n0 S.n1 h2.le h1
        · exact (low (ne S.o1) S.f1 S.n1 h1).resolve_right (zon ⟨S.f0, S.o0⟩ S.n0 h0.ne h2 ⟨S.f1, S.o1⟩ S.lt)
      · obtain ⟨m, j, j', hm, hj, hj', ne, l1, l2⟩ := S.trio S.ld'.1
        have ni : ∀ {k}, Foll n (x k).1 ∧ Own b' (x k).1 → k ≠ i₀ := fun hk h => hi (h ▸ hk)
        have near : ∀ {k k'}, Foll n (x k).1 ∧ Own b' (x k).1 → Foll n (x k').1 ∧ Own b' (x k').1 → |(x k).1 - b'| < |(x k').1 - b'| → ¬ (x k').2 = rowOf col R k' →
            (x k).2 ≤ rowOf col R k := fun {k k'} hk hk' h h2 =>
          (S.out b' l' k' S.ld' hk'.1 hk'.2 (S.not_g hk'.2) ((hle (hc k' (ni hk') hk'.1) hk'.1).trans_lt lt).ne h2).1 k hk.1 hk.2 h
        have mj : m ≠ j := fun h => by rw [h] at l1; exact lt_irrefl _ l1
        have mj' : m ≠ j' := fun h => by rw [h] at l2; exact lt_irrefl _ l2
        by_cases h1 : (x j).2 = rowOf col R j
        · by_cases h2 : (x j').2 = rowOf col R j'
          · exact pair S.ld'.1 ne hj hj' (ni hj) (ni hj') (S.not_g hj.2) (S.not_g hj'.2) h1.le h2.le
          · exact pair S.ld'.1 mj hm hj (ni hm) (ni hj) (S.not_g hm.2) (S.not_g hj.2) (near hm hj' l2 h2) h1.le
        · have dm := near hm hj l1 h1
          by_cases h2 : (x j').2 = rowOf col R j'
          · exact pair S.ld'.1 mj' hm hj' (ni hm) (ni hj') (S.not_g hm.2) (S.not_g hj'.2) dm h2.le
          · rcases S.dist_ne S.ld'.1 hj.1 hj'.1 ne with h | h
            · exact pair S.ld'.1 mj hm hj (ni hm) (ni hj) (S.not_g hm.2) (S.not_g hj.2) dm (near hj hj' h h2)
            · exact pair S.ld'.1 mj' hm hj' (ni hm) (ni hj') (S.not_g hm.2) (S.not_g hj'.2) dm (near hj' hj h h1)
  · exact .inl eq
  · exfalso
    have := rank_ge col g
    rcases sf cg S.fg with h1 | h1 | ⟨-, -, -, -, -, h1, -⟩
    · linarith
    · rw [eg] at h1; linarith
    · rw [eg] at h1; linarith

/-- **What an obeying follower knows** in a service under `R`: its call is for `R`, and all nearer followers of its half are on their rows. -/
theorem called {Ξ : ℝ} {q : ℕ} (hc : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f) (eX : X + v = R)
    (hI : InService n (palette col) (Shown x c v) X) (hi : Foll n (x i).1) (hp : Leads x β p) (o : Own β (x i).1) (q1 : 1 ≤ q) (q2 : q ≤ (palette col).card)
    (e1 : x p = sig n (palette col).card β Ξ (x i).1 q) (hr : ∀ f, Foll n (x f).1 → Own β (x f).1 → f ≠ i → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f) :
    Ξ = R ∧ ∀ f, Foll n (x f).1 → Own β (x f).1 → |(x f).1 - β| < |(x i).1 - β| → (x f).2 = rowOf col R f := by
  have reach := hI.2.2 β hp.1 _ (Shown.mem p) hp.2
  have h1 : X - 1 / 3 ≤ (x p).2 - v := reach_ge reach
  have h2 := S.lead_low hp
  obtain ⟨-, h3, h4, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) S.tm.n5 S.even hp.1 (S.tm.onCol hi) o hi q1 q2
  rw [← e1] at h3 h4
  have eR : Ξ = R := by
    obtain ⟨f, f', ne, fi, fi', ⟨hf, of⟩, hf', of'⟩ := S.others hp.1 i
    have key : ∀ {f}, f ≠ i → Foll n (x f).1 → Own β (x f).1 → Ξ = R ∨ x p = signalFor col x β R f := fun {f} fi hf ho => by
      have r1 := rank_ge col f
      have r2 := hr f hf ho fi
      have r3 := svc_foll (hc f fi hf) hf hI
      rw [eX] at r3
      unfold rowOf row at r2 r3
      rcases r3 with r3 | r3 | ⟨β', q, hq, oq, h3, -⟩
      · rcases r2 with r2 | r2
        · exact .inl (by linarith)
        · exfalso; linarith
      · rcases r2 with r2 | r2
        · exfalso; linarith
        · exact .inl (by linarith)
      · obtain rfl := own_unique hq.1 hp.1 (S.tm.onCol hf) oq ho
        rw [S.tm.lead_one hp hq]; exact .inr h3
    rcases key fi hf of with h | h
    · exact h
    rcases key fi' hf' of' with h' | h'
    · exact h'
    exact absurd (S.tm.signal_inj (Ξ := R) hp.1 hf of hf' of' zero_le_one le_rfl (by rw [onWay_one, ← h, ← h'])).2 ne
  subst eR
  refine ⟨rfl, ?_⟩
  rcases reach with h | ⟨q', hq, fq, oq, ⟨s, s0, s1, e2, e3⟩, cl⟩
  · have h : (x p).1 = β := by have := congrArg Prod.fst h; exact this
    exact absurd ((congrArg Prod.fst e1).symm.trans h) (SevenMixed.sig_off hp.1 (S.tm.onCol hi) o hi q1 q2)
  obtain ⟨j, rfl⟩ := Shown.ex hq
  have ji : j = i := by
    by_contra ji
    have e4 : x p = onWay β Ξ (signalFor col x β Ξ j) s := by
      have cj := hc j ji fq
      refine Prod.ext ?_ ?_
      · have e2 : (x p).1 - β = s * ((sig n (palette col).card β X (x j).1 (rk (palette col) (c j))).1 - β) := e2
        rw [cj] at e2
        show (x p).1 = β + s * ((sig n (palette col).card β Ξ (x j).1 (rk (palette col) (col j))).1 - β)
        have e5 : (sig n (palette col).card β Ξ (x j).1 (rk (palette col) (col j))).1 = (sig n (palette col).card β X (x j).1 (rk (palette col) (col j))).1 := rfl
        rw [e5]; linarith
      · have e3 : (x p).2 - v - X = s * (X - Real.sin (ang n (palette col).card β (x j).1 (rk (palette col) (c j))) / 3 - X) := e3
        rw [cj] at e3
        show (x p).2 = Ξ + s * (Ξ - Real.sin (ang n (palette col).card β (x j).1 (rk (palette col) (col j))) / 3 - Ξ)
        linear_combination e3 + eX
    exact ji (S.tm.way_decode (Ξ := Ξ) hp.1 fq oq hi o s0 s1 q1 q2 (e4.symm.trans e1)).2.1
  subst ji
  intro f hf of lt
  have fi : f ≠ j := fun h => by rw [h] at lt; exact lt_irrefl _ lt
  have h5 : (x f).2 - v = X - ((rk (palette col) (c f) : ℝ) + 1 / 2) := cl _ (Shown.mem f) hf of lt
  rw [hc f fi hf] at h5
  show (x f).2 = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2)
  linarith

/-- **One look of a follower `i`** while some follower is above its row: it stays; or it is called under `R`, the nearer followers of its half are on their rows, and it goes down, not below
the row of the call; or it is strictly between its row and `R`, and so is its new target. -/
theorem foll (live : ∃ f, Foll n (x f).1 ∧ rowOf col R f < (x f).2) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) :
    z = x i ∨
    (∃ β p, Leads x β p ∧ Own β (x i).1 ∧ ∃ q, 1 ≤ q ∧ q ≤ (palette col).card ∧ x p = sig n (palette col).card β R (x i).1 q ∧
      (∀ f, Foll n (x f).1 → Own β (x f).1 → |(x f).1 - β| < |(x i).1 - β| → (x f).2 = rowOf col R f) ∧ row R q ≤ z.2 ∧ z.2 ≤ (x i).2) ∨
    (i ≠ g ∧ (rowOf col R i < (x i).2 ∧ (x i).2 < R) ∧ rowOf col R i < z.2 ∧ z.2 < R) := by
  rcases gate S.tm hW hH hi hT with h | ⟨c, hm, hc, X, hX⟩
  · exact .inl h
  have alone : (∀ f, f ≠ i → Foll n (x f).1 → (x f).2 ≤ rowOf col R f) → rowOf col R i < (x i).2 := fun h => by
    obtain ⟨f, hf, h1⟩ := live
    by_cases fi : f = i
    · subst fi; exact h1
    · exact absurd (h f fi hf) (not_le.2 h1)
  rcases foll_look S.tm hW hH hi hT with h | home | ⟨β, p, hp, o, Ξ, q, q1, q2, e1, hr, h1, h2, h3⟩
  · exact .inl h
  · rcases look_read S.tm S.even hi hT home with h | ⟨d, X₂, V, γ, s, b0, b1, hz, hs, -⟩
    · exact .inl h
    right; right
    have H := reads_views V
    have up := alone fun f fi hf => S.reads_down H (fun h => ⟨d, V.mem, by rw [← h]; exact V.own.1⟩) fi hf
    obtain ⟨ig, rfl, rfl, r1, r2⟩ := S.reads_own H hi up V.mem V.own.1 fun h => by obtain ⟨β, p, hp, -, t, cl⟩ := V.own.2 h; exact ⟨β, p, hp, t, cl⟩
    have h4 := abs_le.1 V.own.1
    have h5 := abs_le.1 hs
    rw [S.row_a hi ig, r1]
    unfold row at h4 hz
    rw [r2] at h4 hz
    have e1 : z.2 - (X₂ - 3 / 2) = (1 - γ) * ((x i).2 - (X₂ - 3 / 2)) + γ * s := by rw [hz]; ring
    have g1 := mul_nonneg (sub_nonneg.2 b1) (by linarith [h4.1] : 0 ≤ (x i).2 - (X₂ - 3 / 2) + 1 / 4)
    have g2 := mul_nonneg b0 (by linarith [h5.1] : 0 ≤ s + 1 / 4)
    have g3 := mul_nonneg (sub_nonneg.2 b1) (by linarith [h4.2] : 0 ≤ 1 / 4 - ((x i).2 - (X₂ - 3 / 2)))
    have g4 := mul_nonneg b0 (by linarith [h5.2] : 0 ≤ 1 / 4 - s)
    exact ⟨ig, ⟨by linarith [h4.1], by linarith [h4.2]⟩, by linarith, by linarith⟩
  · right; left
    obtain ⟨-, s1, s2, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) S.tm.n5 S.even hp.1 (S.tm.onCol hi) o hi q1 q2
    rw [← e1] at s1 s2
    have r1 := rank_ge col g
    rcases hX with hI | hF
    · rcases S.svc hc hm hI with eX | ⟨h4, h5, h6⟩
      · obtain ⟨rfl, cl⟩ := S.called hc eX hI hi hp o q1 q2 e1 hr
        exact ⟨β, p, hp, o, q, q1, q2, e1, cl, h2, h3⟩
      exfalso
      have hA : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos S.mem
      obtain ⟨f, -, -, fi, -, ⟨hf, of⟩, -⟩ := S.others hp.1 i
      have h7 := h6 β p hp
      have h8 := h5 f fi hf
      have r2 := rank_ge col f
      have h9 : (x i).2 ≤ X + (x i).2 := by
        rcases hr f hf of fi with h | h
        · linarith
        · exfalso
          have := (S.lo f hf).1
          unfold rowOf row at h; linarith
      by_cases ig : i = g
      · obtain ⟨f', hf', h10⟩ := live
        have fi' : f' ≠ i := fun h => by rw [h, ig] at h10; exact absurd S.gd (not_le.2 h10)
        have := h5 f' fi' hf'
        rw [S.row_a hf' (fun h => fi' (h.trans ig.symm))] at h10
        linarith
      · have := alone fun f fi hf => by
          by_cases fg : f = g
          · subst fg; exact S.gd
          · rw [S.row_a hf fg]; exact (h5 f fi hf).trans h4
        rw [S.row_a hi ig] at this
        linarith
    · -- the gate is open for a final phase
      have H := reads_final hc hF
      have own := hF.1 _ (Shown.mem i) hi
      have eo : off (palette col) X (((x i).1, (x i).2 - (x i).2), c i) = (x i).2 - row (X + (x i).2) (rk (palette col) (c i)) := by unfold off row; ring
      rw [eo] at own
      have down : ∀ f, f ≠ i → Foll n (x f).1 → (x f).2 ≤ rowOf col R f := fun f fi hf =>
        S.reads_down H (fun h => ⟨c i, hm i, by rw [← h]; exact own.1⟩) fi hf
      have up := alone down
      obtain ⟨ig, -, eX, r1, r2⟩ := S.reads_own H hi up (hm i) own.1 fun h => by
        obtain ⟨-, ⟨β, q, hq, hw, h3, hB, cl, h4⟩, -⟩ := own.2 h
        obtain ⟨p, rfl⟩ := Shown.ex hq
        rw [eo] at h4
        exact ⟨β, p, ⟨hB, hw⟩, h4, fun k ki hk hkf => cl _ (Shown.mem k) hk ((hc k ki hk).trans hkf)⟩
      have off := SevenMixed.sig_off (Ξ := Ξ) hp.1 (S.tm.onCol hi) o hi q1 q2
      rw [← e1] at off
      have reach : (∀ q ∈ Shown x c (x i).2, Foll n q.1.1 → Right (palette col) X q) ∧ Reach n (palette col) (Shown x c (x i).2) β X ((x p).1, (x p).2 - (x i).2) := by
        rcases hF.2 β hp.1 _ (Shown.mem p) hp.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, h' | ⟨-, h', -⟩⟩
        · exact absurd h off
        · exact absurd (congrArg Prod.fst h) off
        · exact absurd h off
        · exact ⟨h, h'⟩
        · exact absurd h' off
      have h4 : X - 1 / 3 ≤ (x p).2 - (x i).2 := reach_ge reach.2
      have rows : ∀ f, f ≠ i → Foll n (x f).1 → (x f).2 = rowOf col R f := fun f fi hf => by
        have h5 : (x f).2 - (x i).2 = X - ((rk (palette col) (c f) : ℝ) + 1 / 2) := reach.1 _ (Shown.mem f) hf
        rw [hc f fi hf] at h5
        unfold rowOf row; linarith
      have eR : Ξ = R := by
        obtain ⟨f, -, -, fi, -, ⟨hf, of⟩, -⟩ := S.others hp.1 i
        have r3 := rank_ge col f
        have h5 := rows f fi hf
        rcases hr f hf of fi with h | h <;> rw [h5] at h <;> unfold rowOf row at h
        · exfalso; linarith
        · linarith
      subst eR
      exact ⟨β, p, hp, o, q, q1, q2, e1, fun f hf of lt => rows f (fun h => by rw [h] at lt; exact lt_irrefl _ lt) hf, h2, h3⟩

/-- **One look of a leader** while some follower is above its row: no final phase; a good view is a service under `R`, and the leader goes along the ray of one follower. -/
theorem lead (live : ∃ f, Foll n (x f).1 ∧ rowOf col R f < (x f).2) (hc : Settle.Cells x e) (hp : Leads x β p) :
    (¬ ∃ d ∈ palette col, ∃ X, InFinal n (palette col) (SevenSeenInside.seenBy col x p d) X) ∧
    (Snd col x p → (∃ d, InService n (palette col) (SevenSeenInside.seenBy col x p d) R) ∧ Serve col x x R ∧
      ∀ {ρ z}, Turn col x p ρ z → ∃ f, Half e β f ∧ ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧ x p = partWay (β, R) (sg e col β R f) s ∧ z = partWay (β, R) (sg e col β R f) s' ∧
        (s < s' → (x f).2 ≠ rowOf col R f) ∧ (0 < s ∨ 0 < s' → ∀ g, Half e β g → away e β g < away e β f → (x g).2 = rowOf col R g) ∧ (s' < s → (x f).2 = rowOf col R f)) := by
  have ne : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf h => S.tm.not_foll hp (h ▸ hf)
  have eS : ∀ d, SevenSeenInside.seenBy col x p d = Shown x (fun j => if j = p then d else col j) 0 := fun d => by
    unfold Shown
    refine Finset.image_congr fun j _ => ?_
    simp only [sub_zero]
  have hcc : ∀ d f, f ≠ p → Foll n (x f).1 → (if f = p then d else col f) = col f := fun d f hf _ => ite_eq_right hf
  have no : ∀ {c' X}, ¬ Reads x col c' p X := fun H => by
    obtain ⟨f, hf, h1⟩ := live
    exact absurd (S.reads_down H (fun h => absurd S.fg (h ▸ S.tm.not_foll hp)) (ne hf) hf) (not_le.2 h1)
  have nf : ¬ ∃ d ∈ palette col, ∃ X, InFinal n (palette col) (SevenSeenInside.seenBy col x p d) X := by
    rintro ⟨d, hd, X, hF⟩
    rw [eS] at hF
    exact no (reads_final (hcc d) hF)
  refine ⟨nf, fun ⟨d, hd, _, X, hX⟩ => ?_⟩
  rcases hX with hI | hF
  swap
  · exact absurd ⟨d, hd, X, hF⟩ nf
  have hI : InService n (palette col) (SevenSeenInside.seenBy col x p d) X := hI
  have eX : X = R := by
    have h1 := hI
    rw [eS] at h1
    rcases S.svc (hcc d) (fun j => by split_ifs; exacts [hd, mem_palette col j]) h1 with h | ⟨h2, h3, -⟩
    · linarith
    · exfalso
      obtain ⟨f, hf, h4⟩ := live
      have fg : f ≠ g := fun h => by rw [h] at h4; exact absurd S.gd (not_le.2 h4)
      rw [S.row_a hf fg] at h4
      linarith [h3 f (ne hf) hf]
  subst eX
  obtain ⟨h1, h2⟩ := serve_of S.tm hp hI
  refine ⟨⟨d, hI⟩, h1, fun {ρ z} hT => ?_⟩
  have h3 := SevenLastHeld.order_look S.tm (⟨.inl ⟨h1, h2⟩, SevenSeenService.serve_notLow S.tm h1⟩ : Service.InOrder col x x X) hT rfl
  rcases h3.1 with ⟨S', O⟩ | F
  swap
  · exact absurd (reads_finish F) no
  obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', e1, e2, h2, h3⟩ := S'.lead β p hp
  rw [Function.update_self] at e2
  have hn := S.tm.n5
  have hH := half_of hn hc S.tm hf ho
  have es := sg_eq (col := col) (b := β) (R := X) hn hc hH.1
  refine ⟨f, hH, s, s', s0, s1, s0', s1', by rw [e1, es]; rfl, by rw [e2, es]; rfl, h2, fun hpos g hg lt => ?_, h3⟩
  obtain ⟨g1, g2, g3⟩ := of_half hn hc hg
  obtain ⟨O1, O2⟩ := O β p hp
  have lt' : |(x g).1 - β| < |(x f).1 - β| := by rw [g3, (of_half hn hc hH).2.2]; exact lt
  rcases hpos with hs | hs
  · exact O1 f hf ho s hs s1 e1 g g1.foll g2 lt'
  · exact O2 f hf ho s' hs s1' (by rw [Function.update_self]; exact e2) g g1.foll g2 lt'

end Site

end places

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β R : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k k' k₀ k₁ f g i j p : Fin w.1.n} {s t t' T : ℕ}
  {a : Fin w.1.m} {q : ℕ}

/-! ## The run: the invariant after the last pair on `R` is lost -/

/-- The leader `p` with its base `β`. -/
def Led (b b' : ℝ) (l l' : Fin w.1.n) (β : ℝ) (p : Fin w.1.n) : Prop := (β = b ∧ p = l) ∨ (β = b' ∧ p = l')

/-- `k₁` and `k₀` are two followers of the half of `b` besides `g`, and `k₁` is the nearer one. -/
structure Twin (e : Fin w.1.n ≃ Fin w.1.n) (b : ℝ) (g k₀ k₁ : Fin w.1.n) : Prop where
  h0 : Half e b k₀
  h1 : Half e b k₁
  n0 : k₀ ≠ g
  n1 : k₁ ≠ g
  lt : away e b k₁ < away e b k₀

/-- The follower `f` rests on `R` or on its row. -/
def Rests (r : SepERun (axesAt δ) program w.1 w.junk) (α c R : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t f).2 = R ∧ (tgt r α c t f).2 = R) ∨ ((plc r α c t f).2 = rowOf w.1.col R f ∧ (tgt r α c t f).2 = rowOf w.1.col R f)

/-- **The invariant**, places and targets; it does not need two followers on `R`.  `lo`: the band of the followers.  `fall`: a follower goes down, or it is strictly between its row and `R` and stays so.
`y`: the band of the leaders, and where they go.  `kk`: `k₀` rests on `R`, or `k₁` is on its row or lower.  `out`: if a follower `i` other than `g` does not rest on `R` or on its row, then the
nearer followers of its half are on their rows or lower, its leader is in the zone of `i`, and it is strictly below `R` as long as `i` is above its row. -/
structure Late (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g k₀ k₁ : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop where
  lo : ∀ f, Fol e f → (R - 5 / 2 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ R) ∧ R - 5 / 2 ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ R
  fall : ∀ f, Fol e f → (tgt r α c t f).2 ≤ (plc r α c t f).2 ∨
    ((rowOf w.1.col R f < (plc r α c t f).2 ∧ (plc r α c t f).2 < R) ∧ rowOf w.1.col R f < (tgt r α c t f).2 ∧ (tgt r α c t f).2 < R) ∨ (f = g ∧ TopNear r α c R f t)
  y : ∀ β p, Led b b' l l' β p → ((R - 17 / 2 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ R) ∧ R - 17 / 2 ≤ (tgt r α c t p).2 ∧ (tgt r α c t p).2 ≤ R) ∧ Aims r α c e β p R t
  kk : ((plc r α c t k₀).2 = R ∧ (tgt r α c t k₀).2 = R) ∨ ((plc r α c t k₁).2 ≤ rowOf w.1.col R k₁ ∧ (tgt r α c t k₁).2 ≤ rowOf w.1.col R k₁)
  out : ∀ β p, Led b b' l l' β p → ∀ i, Half e β i → i ≠ g → ¬ Rests r α c R i t →
    (∀ f, Half e β f → away e β f < away e β i → (plc r α c t f).2 ≤ rowOf w.1.col R f) ∧
    (Zone w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e i) (plc r α c t p) ∧ Zone w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e i) (tgt r α c t p)) ∧
    (rowOf w.1.col R i < (plc r α c t i).2 → (plc r α c t p).2 < R ∧ (tgt r α c t p).2 < R)

/-- **What the looks of one event read**: a follower stays, or is called under `R`, or stays strictly between its row and `R`; a good view sends a leader along a ray; a bad view sends it down or
outwards. -/
structure Facts (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop where
  foll : ∀ i, Fol e i → r.Looks t i → (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨
    (∃ β p, Led b b' l l' β p ∧ Half e β i ∧ ∃ q, 1 ≤ q ∧ q ≤ (palette w.1.col).card ∧ plc r α c t p = sig w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e i) q ∧
      (∀ f, Half e β f → away e β f < away e β i → (plc r α c t f).2 = rowOf w.1.col R f) ∧ row R q ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) ∨
    (i ≠ g ∧ (rowOf w.1.col R i < (plc r α c t i).2 ∧ (plc r α c t i).2 < R) ∧ rowOf w.1.col R i < (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 < R)
  good : ∀ β p, Led b b' l l' β p → GoodAt r α c p t → (∀ f, Fol e f → rowOf w.1.col R f ≤ (plc r α c t f).2) ∧ ∃ f, Half e β f ∧ ∃ u u' : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ u' ∧ u' ≤ 1 ∧
      plc r α c t p = partWay (β, R) (sg e w.1.col β R f) u ∧ tgt r α c (t + 1) p = partWay (β, R) (sg e w.1.col β R f) u' ∧ (u < u' → (plc r α c t f).2 ≠ rowOf w.1.col R f) ∧
      (0 < u ∨ 0 < u' → ∀ g, Half e β g → away e β g < away e β f → (plc r α c t g).2 = rowOf w.1.col R g) ∧ (u' < u → (plc r α c t f).2 = rowOf w.1.col R f)
  bad : ∀ β p, Led b b' l l' β p → BadAt r α c p t → (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2 ∧ offs β (plc r α c t p).1 ≤ offs β (tgt r α c (t + 1) p).1 ∧
      tgt r α c (t + 1) p ≠ plc r α c t p ∧ R - 17 / 2 ≤ (tgt r α c (t + 1) p).2

theorem Led.lead (hp : Led b b' l l' β p) (D : Duo r α c e b b' l l') (t : ℕ) : Leads (plc r α c t) β p := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact D.lead t
  · exact D.lead' t

theorem Led.b0 (hp : Led b b' l l' β p) (D : Duo r α c e b b' l l') : β ≠ 0 := by
  rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact D.b0
  · exact D.b0'

theorem Led.one (hp : Led b b' l l' β p) (hq : Led b b' l l' β k) (D : Duo r α c e b b' l l') : p = k := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hq with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rfl
  · exact absurd h D.ne
  · exact absurd h.symm D.ne
  · rfl

section step

variable (L : Late r α c e b b' l l' g k₀ k₁ R t) (F : Facts r α c e b b' l l' g R t) (C : Cast r α c e b b' l l' g a)

include L F C

theorem down_step (hf : Fol e f) (h : (plc r α c t f).2 ≤ rowOf w.1.col R f) :
    (plc r α c (t + 1) f).2 ≤ rowOf w.1.col R f ∧ (tgt r α c (t + 1) f).2 ≤ rowOf w.1.col R f := by
  have h1 : (tgt r α c t f).2 ≤ rowOf w.1.col R f := by
    rcases L.fall f hf with h1 | ⟨⟨h1, -⟩, -⟩ | ⟨-, h1, -⟩
    · exact h1.trans h
    · exact absurd h (not_le.2 h1)
    · linarith [rowOf_le w.1.col R f]
  rcases C.D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2]; exact ⟨mix_le b0 b1 h h1, h1⟩
  · rw [e2]; refine ⟨h, ?_⟩
    rcases F.foll f hf hl with h1 | ⟨-, -, -, -, -, -, -, -, -, -, h1⟩ | ⟨-, ⟨h1, -⟩, -⟩
    · exact h1.le.trans h
    · exact h1.trans h
    · exact absurd h (not_le.2 h1)

theorem lo_step (hf : Fol e f) : (R - 5 / 2 ≤ (plc r α c (t + 1) f).2 ∧ (plc r α c (t + 1) f).2 ≤ R) ∧ R - 5 / 2 ≤ (tgt r α c (t + 1) f).2 ∧ (tgt r α c (t + 1) f).2 ≤ R := by
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := L.lo f hf
  rcases C.D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2, SevenOver.part_snd]
    exact ⟨⟨mix_ge b0 b1 l1 l3, mix_le b0 b1 l2 l4⟩, l3, l4⟩
  · rw [e2]
    refine ⟨⟨l1, l2⟩, ?_⟩
    rcases F.foll f hf hl with h1 | ⟨-, -, -, -, q, -, q2, -, -, h0, h1⟩ | ⟨fg, -, h1, h2⟩
    · rw [h1]; exact ⟨l1, l2⟩
    · rw [(ranks C.cg C.two C.mem).1] at q2
      have : (q : ℝ) ≤ 2 := by exact_mod_cast q2
      unfold row at h0
      exact ⟨by linarith, h1.trans l2⟩
    · have h3 : (rk (palette w.1.col) (w.1.col f) : ℝ) ≤ 2 := by exact_mod_cast (ranks C.cg C.two C.mem).1 ▸ rk_le (palette w.1.col) (w.1.col f)
      unfold rowOf row at h1
      exact ⟨by linarith, h2.le⟩

theorem fall_step (hf : Fol e f) : (tgt r α c (t + 1) f).2 ≤ (plc r α c (t + 1) f).2 ∨
    ((rowOf w.1.col R f < (plc r α c (t + 1) f).2 ∧ (plc r α c (t + 1) f).2 < R) ∧ rowOf w.1.col R f < (tgt r α c (t + 1) f).2 ∧ (tgt r α c (t + 1) f).2 < R) ∨
      (f = g ∧ TopNear r α c R f (t + 1)) := by
  rcases C.D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2, SevenOver.part_snd]
    rcases L.fall f hf with h1 | ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨h1, h2, h3⟩
    · exact .inl (mix_ge b0 b1 h1 le_rfl)
    · refine .inr (.inl ⟨⟨?_, mix_lt b0 b1 h2 h4⟩, h3, h4⟩)
      have := mix_lt b0 b1 (neg_lt_neg h1) (neg_lt_neg h3)
      linarith
    · refine .inr (.inr ⟨h1, ?_⟩)
      unfold TopNear
      rw [e1, e2, SevenOver.part_snd]
      exact ⟨mix_ge b0 b1 h2 h3, h3⟩
  · rw [e2]
    rcases F.foll f hf hl with h1 | ⟨-, -, -, -, -, -, -, -, -, -, h1⟩ | ⟨-, h1, h2⟩
    · exact .inl h1.le
    · exact .inl h1
    · exact .inr (.inl ⟨h1, h2⟩)

theorem lead_step (hp : Led b b' l l' β p) : ((R - 17 / 2 ≤ (plc r α c (t + 1) p).2 ∧ (plc r α c (t + 1) p).2 ≤ R) ∧ R - 17 / 2 ≤ (tgt r α c (t + 1) p).2 ∧ (tgt r α c (t + 1) p).2 ≤ R) ∧
    Aims r α c e β p R (t + 1) := by
  have D := C.D
  have hb0 := hp.b0 D
  obtain ⟨Y, A⟩ := L.y β p hp
  rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · refine ⟨by rw [e1, e2, SevenOver.part_snd]; exact ⟨⟨mix_ge b0 b1 Y.1.1 Y.2.1, mix_le b0 b1 Y.1.2 Y.2.2⟩, Y.2⟩, ?_⟩
    rcases A with ⟨h1, h2⟩ | ⟨f, hf, u, u', u0, u1, u0', u1', p1, p2, q⟩
    · left
      rw [e1, e2, SevenOver.part_snd, SevenOver.part_fst, SevenReturns.offs_mix hb0]
      exact ⟨mix_ge b0 b1 h1 le_rfl, mix_le b0 b1 h2 le_rfl⟩
    · refine .inr ⟨f, hf, u + γ * (u' - u), u', mix_ge b0 b1 u0 u0', mix_le b0 b1 u1 u1', u0', u1', ?_, by rw [e2, p2], fun h => (down_step L F C hf.1 (q ?_)).1⟩
      · rw [e1, p1, p2]; unfold partWay
        exact Prod.ext (by simp only; ring) (by simp only; ring)
      · by_contra h'
        have := mix_le b0 b1 (not_lt.1 h') le_rfl
        linarith
  · unfold Aims Rays
    rw [e2]
    by_cases hS : Snd w.1.col (plc r α c t) p
    · obtain ⟨-, f, hf, u, u', u0, u1, u0', u1', p1, p2, -, -, q⟩ := F.good β p hp ⟨hl, hS⟩
      obtain ⟨-, a2, a3, -⟩ := SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even (hp.lead D t).1 hf.1 hf.2
      refine ⟨⟨Y.1, ?_⟩, .inr ⟨f, hf, u, u', u0, u1, u0', u1', p1, p2, fun h => (q h).le⟩⟩
      rw [p2, ray_snd]
      constructor <;> nlinarith
    · obtain ⟨h1, h2, -, h3⟩ := F.bad β p hp ⟨hl, hS⟩
      exact ⟨⟨Y.1, h3, h1.trans Y.1.2⟩, .inl ⟨h1, h2⟩⟩

omit L F in
theorem card_pos : 1 ≤ (palette w.1.col).card := by rw [(ranks C.cg C.two C.mem).1]; norm_num

omit L F in
/-- The points of the rays of a follower and of the farther ones are in its zone. -/
theorem ray_zone {u : ℝ} {z : ℝ × ℝ} (hb : Base w.1.n β) (hi : Half e β i) (hf : Half e β f) (far : away e β i ≤ away e β f) (u0 : 0 ≤ u) (u1 : u ≤ 1) (hz : z = partWay (β, R) (sg e w.1.col β R f) u) :
    Zone w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e i) z := by
  have D := C.D
  have hb0 := SevenRowGroups.ne_zero D.n5 D.even hb
  exact zone_ray D.n5 D.even hb (SevenRowGroups.on_col i) hi.2 (SevenRowGroups.foll_far hi.1 hb) (SevenRowGroups.on_col f) hf.2 (SevenRowGroups.foll_far hf.1 hb)
    (rk_pos (mem_palette w.1.col f)) (rk_le _ _) far u0 u1 (by rw [hz, ray_offs hb0]; rfl) (by rw [hz, ray_snd]; unfold sg; ring)

omit L in
/-- **The leader of a follower that was called stays in its zone**, one event for the leader. -/
theorem zone_step (hp : Led b b' l l' β p) (hi : Half e β i) (near : ∀ f, Half e β f → away e β f < away e β i → (plc r α c t f).2 ≤ rowOf w.1.col R f)
    (z1 : Zone w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e i) (plc r α c t p)) (z2 : Zone w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e i) (tgt r α c t p))
    (y : rowOf w.1.col R i < (plc r α c t i).2 → (plc r α c t p).2 < R ∧ (tgt r α c t p).2 < R) :
    (Zone w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e i) (plc r α c (t + 1) p) ∧ Zone w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e i) (tgt r α c (t + 1) p)) ∧
      (rowOf w.1.col R i < (plc r α c t i).2 → (plc r α c (t + 1) p).2 < R ∧ (tgt r α c (t + 1) p).2 < R) := by
  have D := C.D
  have hb := (hp.lead D t).1
  have hb0 := hp.b0 D
  have fi := SevenRowGroups.foll_far hi.1 hb
  have oi := SevenRowGroups.on_col (e := e) i
  rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2]
    exact ⟨⟨z1.mix hb0 z2 b0 b1, z2⟩, fun h => ⟨mix_lt b0 b1 (y h).1 (y h).2, (y h).2⟩⟩
  rw [e2]
  by_cases hS : Snd w.1.col (plc r α c t) p
  swap
  · obtain ⟨h1, h2, -⟩ := F.bad β p hp ⟨hl, hS⟩
    exact ⟨⟨z1, z1.down D.n5 D.even hb oi hi.2 fi (card_pos C) h1 h2⟩, fun h => ⟨(y h).1, h1.trans_lt (y h).1⟩⟩
  obtain ⟨rl, f, hf, u, u', u0, u1, u0', u1', p1, p2, m0, m1, m2⟩ := F.good β p hp ⟨hl, hS⟩
  have a2 := (SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hb hf.1 hf.2).2.1
  have up : rowOf w.1.col R i < (plc r α c t i).2 → 0 < u := fun h => by
    rcases u0.eq_or_lt with h0 | h0
    · have := (y h).1
      rw [p1, ray_snd, ← h0] at this; linarith
    · exact h0
  rcases lt_or_ge (away e β f) (away e β i) with lt | ge
  · have uz : u = 0 := by
      by_contra h
      exact zone_not_near D.n5 D.even hb oi hi.2 fi (SevenRowGroups.on_col f) hf.2 (SevenRowGroups.foll_far hf.1 hb) (rk_pos (mem_palette w.1.col f)) (rk_le _ _) lt
        (lt_of_le_of_ne u0 (Ne.symm h)) (by rw [p1, ray_offs hb0]; rfl) (by rw [p1, ray_snd]; unfold sg; ring) z1
    have uz' : u' = 0 := by
      by_contra h
      exact m0 (by rw [uz]; exact lt_of_le_of_ne u0' (Ne.symm h)) (le_antisymm (near f hf lt) (rl f hf.1))
    refine ⟨⟨z1, ?_⟩, fun h => absurd (up h) (by rw [uz]; exact lt_irrefl _)⟩
    have e3 : tgt r α c (t + 1) p = (β, R) := by rw [p2, uz']; unfold partWay; exact Prod.ext (by simp) (by simp)
    rw [e3]; exact zone_base D.n5 D.even hb oi hi.2 fi (card_pos C)
  · refine ⟨⟨z1, ray_zone C hb hi hf ge u0' u1' p2⟩, fun h => ⟨(y h).1, ?_⟩⟩
    rcases u0'.eq_or_lt with h0 | h0
    · exfalso
      have hr := m2 (by rw [← h0]; exact up h)
      rcases ge.eq_or_lt with h1 | h1
      · have : i = f := SevenRowGroups.dist_inj D.n5 D.even hb h1
        subst this; exact h.ne' hr
      · exact h.ne' (m1 (.inl (up h)) i hi h1)
    · rw [p2, ray_snd]; nlinarith

/-- **One event keeps the invariant.** -/
theorem late_next (W : Within r α c b b' l l' t) (K : Twin e b g k₀ k₁) : Late r α c e b b' l l' g k₀ k₁ R (t + 1) := by
  have D := C.D
  have tm := team_in D W.1 W.2
  refine ⟨fun f hf => lo_step L F C hf, fun f hf => fall_step L F C hf, fun β p hp => lead_step L F C hp, ?_, fun β p hp i hi ig nr => ?_⟩
  · rcases L.kk with ⟨h1, h2⟩ | ⟨h1, -⟩
    swap
    · exact .inr (down_step L F C K.h1.1 h1)
    rcases D.one t k₀ with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · left; rw [e1, e2, SevenOver.part_snd, h1, h2]; exact ⟨by ring, rfl⟩
    rcases F.foll k₀ K.h0.1 hl with h3 | ⟨β, p, hp, h3, q, -, -, -, cl, -⟩ | ⟨-, ⟨-, h3⟩, -⟩
    · left; rw [e2]; exact ⟨h1, h3.trans h1⟩
    · right
      obtain rfl := own_unique (hp.lead D t).1 (D.lead t).1 (SevenRowGroups.on_col k₀) h3.2 K.h0.2
      exact down_step L F C K.h1.1 (cl k₁ K.h1 K.lt).le
    · exact absurd h1 h3.ne
  have hb := (hp.lead D t).1
  have hb0 := hp.b0 D
  have oi := SevenRowGroups.on_col (e := e) i
  have fi := SevenRowGroups.foll_far hi.1 hb
  obtain ⟨near, ⟨z1, z2⟩, y⟩ : (∀ f, Half e β f → away e β f < away e β i → (plc r α c t f).2 ≤ rowOf w.1.col R f) ∧
      (Zone w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e i) (plc r α c t p) ∧ Zone w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e i) (tgt r α c t p)) ∧
      (rowOf w.1.col R i < (plc r α c t i).2 → (plc r α c t p).2 < R ∧ (tgt r α c t p).2 < R) := by
    by_cases h0 : Rests r α c R i t
    swap
    · exact L.out β p hp i hi ig h0
    rcases D.one t i with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · refine absurd ?_ nr
      unfold Rests
      rw [e1, e2, SevenOver.part_snd]
      rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact .inl ⟨by ring, rfl⟩
      · exact .inr ⟨by ring, rfl⟩
    rcases F.foll i hi.1 hl with h3 | ⟨β', p', hp', h3, q, q1, q2, e3, cl, -⟩ | ⟨-, ⟨h3, h4⟩, -⟩
    · refine absurd ?_ nr
      unfold Rests
      rw [e2, h3]
      exact h0.imp (fun h => ⟨h.1, h.1⟩) fun h => ⟨h.1, h.1⟩
    swap
    · rcases h0 with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd h1 h4.ne
      · exact absurd h1 h3.ne'
    obtain rfl := own_unique (hp'.lead D t).1 hb oi h3.2 hi.2
    obtain rfl := hp'.one hp D
    obtain ⟨a1, a2, -⟩ := SevenRowGroups.sig_point (Ξ := R) D.n5 D.even hb oi hi.2 fi q1 q2
    rw [← e3] at a1 a2
    have z1 : Zone w.1.n (palette w.1.col).card β' R (SevenRowGroups.colOf e i) (plc r α c t p') :=
      zone_ray D.n5 D.even hb oi hi.2 fi oi hi.2 fi q1 q2 le_rfl zero_le_one le_rfl (by rw [e3, one_mul]) (by rw [e3, one_mul])
    refine ⟨fun f hf lt => (cl f hf lt).le, ?_⟩
    rcases (L.y β' p' hp).2 with ⟨h1, h2⟩ | ⟨f, hf, u, u', u0, u1, u0', u1', p1, p2, hq⟩
    · exact ⟨⟨z1, z1.down D.n5 D.even hb oi hi.2 fi (card_pos C) h1 h2⟩, fun _ => ⟨a2, h1.trans_lt a2⟩⟩
    · obtain ⟨f1, f2, -⟩ := of_half D.n5 (D.cells t) hf
      obtain ⟨i1, i2, -⟩ := of_half D.n5 (D.cells t) hi
      obtain ⟨rfl, rfl, -⟩ := tm.way_decode (Ξ := R) (s := u) hb f1.foll f2 i1.foll i2 u0 u1 q1 q2 (by
        rw [sg_eq D.n5 (D.cells t) hf.1, at_col D.n5 (D.cells t) hi.1, ← e3, p1]; rfl)
      refine ⟨⟨z1, ray_zone C hb hi hi le_rfl u0' u1' p2⟩, fun h => ⟨a2, ?_⟩⟩
      have : u' = 1 := le_antisymm u1' (by
        by_contra h'
        exact absurd (hq (not_le.1 h')) (not_le.2 h))
      subst this
      rw [p2, ← p1]; exact a2
  obtain ⟨n1, n2⟩ := zone_step F C hp hi near z1 z2 y
  refine ⟨fun f hf lt => (down_step L F C hf.1 (near f hf lt)).1, n1, fun h => n2 ?_⟩
  by_contra h'
  exact absurd (down_step L F C hi.1 (not_lt.1 h')).1 (not_le.2 h)

end step

/-- The places of the invariant, with `g` on its row or lower. -/
theorem Late.site (L : Late r α c e b b' l l' g k₀ k₁ R t) (C : Cast r α c e b b' l l' g a) (W : Within r α c b b' l l' t) (K : Twin e b g k₀ k₁)
    (gd : (plc r α c t g).2 ≤ rowOf w.1.col R g) : Site (plc r α c t) w.1.col e b b' l l' g k₀ k₁ a R := by
  have D := C.D
  have tm := team_in D W.1 W.2
  have ff : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Fol e f := fun hf => (fol_iff D.n5 (D.cells t)).2 (inner_of tm hf)
  have hh : ∀ {f β}, Foll w.1.n (plc r α c t f).1 → Own β (plc r α c t f).1 → Half e β f := fun hf ho => half_of D.n5 (D.cells t) tm hf ho
  have aw : ∀ {f β}, Half e β f → |(plc r α c t f).1 - β| = away e β f := fun hf => (of_half D.n5 (D.cells t) hf).2.2
  obtain ⟨g1, g2, -⟩ := of_half D.n5 (D.cells t) C.hg
  obtain ⟨a1, a2, a3⟩ := of_half D.n5 (D.cells t) K.h0
  obtain ⟨b1, b2, b3⟩ := of_half D.n5 (D.cells t) K.h1
  refine ⟨tm, D.even, C.n8, D.lead t, D.lead' t, D.ne, C.cg, g1.foll, g2, fun f hf => C.one f (ff hf), C.two, C.mem, fun f hf ho fg => ?_, a1.foll, b1.foll, a2, b2, K.n0, K.n1, ?_,
    fun f hf => (L.lo f (ff hf)).1, gd, (L.y b l (.inl ⟨rfl, rfl⟩)).1.1.2, (L.y b' l' (.inr ⟨rfl, rfl⟩)).1.1.2, L.kk.imp And.left And.left, fun β p i hp hf ho ig h1 h2 => ?_⟩
  · rw [aw C.hg, aw (hh hf ho)]; exact C.first f (hh hf ho) fg
  · rw [a3, b3]; exact K.lt
  · obtain ⟨n1, ⟨z1, -⟩, -⟩ := L.out β p (D.third hp) i (hh hf ho) ig fun h => h.elim (fun h => h1 h.1) fun h => h2 h.1
    refine ⟨fun f hf' ho' lt => n1 f (hh hf' ho') ?_, by rw [at_col D.n5 (D.cells t) (ff hf)]; exact z1⟩
    rwa [aw (hh hf' ho'), aw (hh hf ho)] at lt

/-- **The looks after the last pair is lost**, as long as some follower is above its row. -/
theorem Late.facts (L : Late r α c e b b' l l' g k₀ k₁ R t) (C : Cast r α c e b b' l l' g a) (O : Opn r α c e b b' l l' T) (W : Within r α c b b' l l' t) (tT : t ≤ T) (K : Twin e b g k₀ k₁)
    (gd : (plc r α c t g).2 ≤ rowOf w.1.col R g) (live : ∃ f, Fol e f ∧ rowOf w.1.col R f < (plc r α c t f).2) : Facts r α c e b b' l l' g R t := by
  have D := C.D
  have S := L.site C W K gd
  have live' : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ rowOf w.1.col R f < (plc r α c t f).2 := by obtain ⟨f, hf, h⟩ := live; exact ⟨f, (foll_of C hf t).foll, h⟩
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast (ranks C.cg C.two C.mem).1
  refine ⟨fun i hi hl => ?_, fun β p hp hG => ?_, fun β p hp hB => ?_⟩
  · have ii := foll_of C hi t
    rcases S.foll live' (O.no_wait tT) (no_home_in D W.1 W.2) ii.foll (D.look hl).2.2 with h | ⟨β, p, hp, o, q, q1, q2, e1, h1, h2, h3⟩ | h
    · exact .inl (by rw [h])
    · have hh := half_of D.n5 (D.cells t) S.tm ii.foll o
      refine .inr (.inl ⟨β, p, D.third hp, hh, q, q1, q2, by rw [← at_col D.n5 (D.cells t) hi]; exact e1, fun f hf lt => ?_, h2, h3⟩)
      obtain ⟨j1, j2, j3⟩ := of_half D.n5 (D.cells t) hf
      refine h1 f j1.foll j2 ?_
      rw [j3, (of_half D.n5 (D.cells t) hh).2.2]; exact lt
    · exact .inr (.inr h)
  · obtain ⟨-, S1, S2⟩ := (S.lead live' (D.cells t) (hp.lead D t)).2 hG.2
    refine ⟨fun f hf => ?_, S2 (D.look hG.1).2.2⟩
    rcases (S1.foll f (foll_of C hf t).foll).2 with ⟨-, h3 | h3⟩ | ⟨h3, -⟩
    · rw [h3]; exact (rowOf_le w.1.col R f).trans (by linarith)
    · exact h3.ge
    · exact h3
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact SevenLastBadInside.low_bad O.symm hκ (fun f hf => (L.lo f hf).1) W.2 W.1 tT hB (L.y _ _ (.inl ⟨rfl, rfl⟩)).1.1.1
    · exact SevenLastBadInside.low_bad O hκ (fun f hf => (L.lo f hf).1) W.1 W.2 tT hB (L.y _ _ (.inr ⟨rfl, rfl⟩)).1.1.1

/-! ## Few returns, without two followers on `R` -/

/-- **A stretch from `s` to `T`** on which the invariant holds, no leader is outside, `g` is on its row or lower, and some follower is above its row. -/
structure Tail (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g k₀ k₁ : Fin w.1.n) (a : Fin w.1.m) (R : ℝ) (s T : ℕ) : Prop where
  C : Cast r α c e b b' l l' g a
  O : Opn r α c e b b' l l' T
  K : Twin e b g k₀ k₁
  late : ∀ t, s ≤ t → t ≤ T → Late r α c e b b' l l' g k₀ k₁ R t
  win : ∀ t, s ≤ t → t ≤ T → Within r α c b b' l l' t
  gd : ∀ t, s ≤ t → t ≤ T → (plc r α c t g).2 ≤ rowOf w.1.col R g
  live : ∀ t, s ≤ t → t ≤ T → ∃ f, Fol e f ∧ rowOf w.1.col R f < (plc r α c t f).2

/-- **One event keeps a leader behind the ray of `f`.** -/
theorem behind_step (L : Late r α c e b b' l l' g k₀ k₁ R t) (F : Facts r α c e b b' l l' g R t) (C : Cast r α c e b b' l l' g a) (hp : Led b b' l l' β p)
    (B : SevenLastInside.Behind r α c β e p R f t) : SevenLastInside.Behind r α c β e p R f (t + 1) := by
  have D := C.D
  have hb0 := hp.b0 D
  have hb := (hp.lead D t).1
  have Y := (lead_step L F C hp).1
  refine ⟨B.half, ⟨Y.1.2, Y.2.2⟩, ?_, fun g hg lt => down_step L F C hg.1 (B.near g hg lt).1⟩
  rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2, cross_mix hb0]
    exact ⟨by nlinarith [mul_nonneg b0 B.ray.2, mul_nonneg (sub_nonneg.2 b1) B.ray.1], B.ray.2⟩
  rw [e2]; refine ⟨B.ray.1, ?_⟩
  by_cases hG : Snd w.1.col (plc r α c t) p
  swap
  · obtain ⟨h1, h2, -⟩ := F.bad β p hp ⟨hl, hG⟩
    exact cross_down D.n5 D.even hb B.half B.low.1 B.ray.1 ((min_le_right _ _).trans h2) h1
  obtain ⟨rl, h, hh, u, u', u0, -, u0', -, p1, p2, m0, -, -⟩ := F.good β p hp ⟨hl, hG⟩
  rw [p2, cross_ray hb0]
  rcases u0'.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  refine mul_nonneg u0' (SevenGoodViews.cross_notNear D.n5 D.even hb B.half hh fun lt => ?_)
  have q0 := B.ray.1
  rw [p1, cross_ray hb0] at q0
  have q1 := cross_far (col := w.1.col) (Ξ := R) D.n5 D.even hb hh B.half lt
  rw [SevenGoodViews.cross_swap] at q1
  have uz : u = 0 := by
    rcases u0.eq_or_lt with h | h
    · exact h.symm
    · nlinarith [mul_pos h (neg_pos.2 (neg_pos.1 q1))]
  exact m0 (by rw [uz]; exact h0) (le_antisymm (B.near h hh lt).1 (rl h hh.1))

namespace Tail

variable (H : Tail r α c e b b' l l' g k₀ k₁ a R s T)

include H

theorem mono {s' T' : ℕ} (h : s ≤ s') (h' : T' ≤ T) : Tail r α c e b b' l l' g k₀ k₁ a R s' T' :=
  ⟨H.C, SevenLastInside.opn_mono H.O h', H.K, fun t h1 h2 => H.late t (h.trans h1) (h2.trans h'), fun t h1 h2 => H.win t (h.trans h1) (h2.trans h'),
    fun t h1 h2 => H.gd t (h.trans h1) (h2.trans h'), fun t h1 h2 => H.live t (h.trans h1) (h2.trans h')⟩

theorem facts (h1 : s ≤ t) (h2 : t ≤ T) : Facts r α c e b b' l l' g R t := (H.late t h1 h2).facts H.C H.O (H.win t h1 h2) h2 H.K (H.gd t h1 h2) (H.live t h1 h2)

theorem low (hp : Led b b' l l' β p) (h1 : s ≤ t) (h2 : t ≤ T) : (plc r α c t p).2 ≤ R ∧ (tgt r α c t p).2 ≤ R := by
  have := ((H.late t h1 h2).y β p hp).1
  exact ⟨this.1.2, this.2.2⟩

theorem keeps (hp : Led b b' l l' β p) (B : SevenLastInside.Behind r α c β e p R f t) (h1 : s ≤ t) (h : t ≤ t') (h2 : t' ≤ T) : SevenLastInside.Behind r α c β e p R f t' := by
  induction t', h using Nat.le_induction with
  | base => exact B
  | succ q hq ih => exact behind_step (H.late q (by omega) (by omega)) (H.facts (by omega) (by omega)) H.C hp (ih (by omega))

/-- **A bad look sends a leader strictly beyond the ray.** -/
theorem bad (hp : Led b b' l l' β p) (B : SevenLastInside.Behind r α c β e p R f t) (h1 : s ≤ t) (h2 : t ≤ T) (hb : BadAt r α c p t) :
    0 < cross e w.1.col β R f (tgt r α c (t + 1) p) := by
  obtain ⟨m1, m2, m3, -⟩ := (H.facts h1 h2).bad β p hp hb
  exact cross_down_lt H.C.D.n5 H.C.D.even (hp.lead H.C.D t).1 B.half B.low.1 B.ray.1 ((min_le_right _ _).trans m2) m1 fun _ => m3

/-- At a good look a leader is behind the ray on which it is. -/
theorem on_ray {u : ℝ} (hp : Led b b' l l' β p) (h1 : s ≤ t) (h2 : t ≤ T) (hG : GoodAt r α c p t) (hf : Half e β f)
    (e1 : plc r α c t p = partWay (β, R) (sg e w.1.col β R f) u) (hr : ∀ g, Half e β g → away e β g < away e β f → (plc r α c t g).2 = rowOf w.1.col R g) :
    SevenLastInside.Behind r α c β e p R f t := by
  refine ⟨hf, H.low hp h1 h2, ?_, fun g hg lt => ⟨(hr g hg lt).le, ?_⟩⟩
  · rw [(H.C.D.look hG.1).1, e1, cross_ray (hp.b0 H.C.D), cross_self, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  · rcases (H.late t h1 h2).fall g hg.1 with h | ⟨⟨h, -⟩, -⟩ | ⟨-, h, -⟩
    · exact h.trans (hr g hg lt).le
    · exact absurd (hr g hg lt) h.ne'
    · linarith [hr g hg lt, rowOf_le w.1.col R g]

/-- **From every good look on** a leader is not above the ray of some follower. -/
theorem behind (hp : Led b b' l l' β p) (h1 : s ≤ t) (h2 : t ≤ T) (hG : GoodAt r α c p t) : ∃ f, SevenLastInside.Behind r α c β e p R f t := by
  have D := H.C.D
  obtain ⟨-, f, hf, u, _, u0, -, _, -, p1, _, -, m2, -⟩ := (H.facts h1 h2).good β p hp hG
  rcases u0.eq_or_lt with h0 | h0
  · obtain ⟨f₀, h3, h4⟩ := nearest (by have := H.C.n8; omega) D.even (D.cells t) (team_in D (H.win t h1 h2).1 (H.win t h1 h2).2) (hp.lead D t).1
    refine ⟨f₀, h3, H.low hp h1 h2, ?_, fun g hg lt => absurd lt (h4 g hg)⟩
    rw [(D.look hG.1).1, p1, ← h0, cross_ray (hp.b0 D), zero_mul]; exact ⟨le_rfl, le_rfl⟩
  · exact ⟨f, H.on_ray hp h1 h2 hG hf p1 (m2 (.inl h0))⟩

/-- **The return is strictly farther.** -/
theorem farther (hp : Led b b' l l' β p) (B : SevenLastInside.Behind r α c β e p R f t) (h1 : s ≤ t) (hb : BadAt r α c p t) (lt : t < t') (h2 : t' ≤ T)
    (hG : GoodAt r α c p t') : ∃ f' v, away e β f < away e β f' ∧ v ≤ t' ∧ t < v ∧ SevenLastInside.Behind r α c β e p R f' v := by
  have D := H.C.D
  have hex : ∃ v, t < v ∧ v ≤ t' ∧ GoodAt r α c p v := ⟨t', lt, le_rfl, hG⟩
  obtain ⟨⟨v1, v2, v3⟩, hmin⟩ := And.intro (Nat.find_spec hex) (fun q (hq : q < Nat.find hex) => Nat.find_min hex hq)
  generalize Nat.find hex = v at v1 v2 v3 hmin
  have all : ∀ q, t + 1 ≤ q → q ≤ v → 0 < cross e w.1.col β R f (tgt r α c q p) := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => exact fun _ => H.bad hp B h1 (by omega) hb
    | succ q hq ih =>
      intro h
      rcases D.one q p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, -, -⟩
      · rw [e2]; exact ih (by omega)
      · exact H.bad hp (H.keeps hp B h1 (by omega) (by omega)) (by omega) (by omega) ⟨hl, fun h' => hmin q (by omega) ⟨by omega, by omega, hl, h'⟩⟩
  have hv := all v v1 le_rfl
  have sv : s ≤ v := by omega
  have vT : v ≤ T := by omega
  obtain ⟨-, f', hf', u, _, u0, -, _, -, p1, _, -, m2, -⟩ := (H.facts sv vT).good β p hp v3
  rw [(D.look v3.1).1, p1, cross_ray (hp.b0 D)] at hv
  have up : 0 < u := lt_of_le_of_ne u0 fun h => by rw [← h, zero_mul] at hv; exact lt_irrefl _ hv
  exact ⟨f', v, far_of_cross D.n5 D.even (hp.lead D v).1 B.half hf' (pos_of_mul_pos_right hv u0), v2, v1, H.on_ray hp sv vT v3 hf' p1 (m2 (.inl up))⟩

/-- **The number of returns is bounded**: good looks, with a bad look between any two that follow each other, are fewer than `n / 2`. -/
theorem returns (hp : Led b b' l l' β p) {u : ℕ → ℕ} {m : ℕ} (hu : ∀ i ≤ m, s ≤ u i ∧ u i ≤ T ∧ GoodAt r α c p (u i))
    (hb : ∀ i < m, ∃ q, u i ≤ q ∧ q < u (i + 1) ∧ BadAt r α c p q) : 2 * (m + 1) < w.1.n := by
  have D := H.C.D
  have hB := (hp.lead D 0).1
  have key : ∀ i ≤ m, ∃ f, SevenLastInside.Behind r α c β e p R f (u i) ∧ (i : ℝ) + 1 ≤ away e β f := by
    intro i
    induction i with
    | zero =>
      intro h
      obtain ⟨a1, a2, a3⟩ := hu 0 h
      obtain ⟨f, B⟩ := H.behind hp a1 a2 a3
      obtain ⟨k, k1, -, k2, -⟩ := polar (col := w.1.col) (Ξ := R) D.n5 D.even hB B.half
      exact ⟨f, B, by rw [k2]; have : (1 : ℝ) ≤ k := by exact_mod_cast k1
                      push_cast; linarith⟩
    | succ i ih =>
      intro h
      obtain ⟨f, B, hf⟩ := ih (by omega)
      obtain ⟨q, q1, q2, q3⟩ := hb i (by omega)
      obtain ⟨a1, -, -⟩ := hu i (by omega)
      obtain ⟨c1, c2, c3⟩ := hu (i + 1) h
      obtain ⟨f', v, lt, v2, v1, B'⟩ := H.farther hp (H.keeps hp B a1 q1 (by omega)) (by omega) q3 q2 c2 c3
      obtain ⟨k, -, -, k2, -⟩ := polar (col := w.1.col) (Ξ := R) D.n5 D.even hB B.half
      obtain ⟨k', -, -, k2', -⟩ := polar (col := w.1.col) (Ξ := R) D.n5 D.even hB B'.half
      refine ⟨f', H.keeps hp B' (by omega) v2 c2, ?_⟩
      rw [k2, k2'] at lt
      rw [k2] at hf
      rw [k2']
      have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast lt
      push_cast; linarith
  obtain ⟨f, B, hf⟩ := key m le_rfl
  obtain ⟨k, -, k1, k2, -⟩ := polar (col := w.1.col) (Ξ := R) D.n5 D.even hB B.half
  rw [k2] at hf
  have : m + 1 ≤ k := by exact_mod_cast hf
  omega

theorem chain (hp : Led b b' l l' β p) {m : ℕ} (h : Chain r α c p s m T) : 2 * m < w.1.n := by
  obtain ⟨u, h1, h2, -⟩ := h
  cases m with
  | zero => have := H.C.n8; omega
  | succ m => exact H.returns hp (fun i hi => h1 i (by omega)) fun i hi => h2 i (by omega)

/-- After a look of a leader, all of whose looks are good, it goes along a ray. -/
theorem rays (hp : Led b b' l l' β p) (hS : ∀ t, s ≤ t → t ≤ T → r.Looks t p → Snd w.1.col (plc r α c t) p) {v : ℕ} (sv : s ≤ v) (hl : r.Looks v p) :
    ∀ t, v + 1 ≤ t → t ≤ T → Rays r α c e β p R t := by
  have D := H.C.D
  have go : ∀ q, s ≤ q → q + 1 ≤ T → r.Looks q p → Rays r α c e β p R (q + 1) := fun q h1 h2 hq => by
    obtain ⟨-, f, hf, u, u', u0, u1, u0', u1', p1, p2, -, -, m⟩ := (H.facts h1 (by omega)).good β p hp ⟨hq, hS q h1 (by omega) hq⟩
    have e2 := (D.look hq).2.1
    refine ⟨f, hf, u, u', u0, u1, u0', u1', by rw [e2]; exact p1, p2, fun h => by rw [e2]; exact (m h).le⟩
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun h => go v sv h hl
  | succ q hq ih =>
    intro h
    rcases D.one q p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl', -⟩
    swap
    · exact go q (by omega) h hl'
    obtain ⟨f, hf, u, u', u0, u1, u0', u1', p1, p2, m⟩ := ih (by omega)
    refine ⟨f, hf, u + γ * (u' - u), u', mix_ge b0 b1 u0 u0', mix_le b0 b1 u1 u1', u0', u1', ?_, by rw [e2, p2], fun h' =>
      (down_step (H.late q (by omega) (by omega)) (H.facts (by omega) (by omega)) H.C hf.1 (m ?_)).1⟩
    · rw [e1, p1, p2]; unfold partWay
      exact Prod.ext (by simp only; ring) (by simp only; ring)
    · by_contra h''
      have := mix_le b0 b1 (not_lt.1 h'') le_rfl
      linarith

/-- **In 26 epochs a leader has a bad look**: else all is a service, and 25 epochs of a service end in a clean state. -/
theorem bad_in (hE : r.EpochsBetween (25 + 1) s T) : ∃ q p, s ≤ q ∧ q ≤ T ∧ (p = l ∨ p = l') ∧ BadAt r α c p q := by
  by_contra hno
  have hS : ∀ p, p = l ∨ p = l' → ∀ t, s ≤ t → t ≤ T → r.Looks t p → Snd w.1.col (plc r α c t) p := fun p hp t h1 h2 hl =>
    by_contra fun hb => hno ⟨t, p, h1, h2, hp, hl, hb⟩
  have D := H.C.D
  obtain ⟨u, E, hE⟩ := hE
  have uT := epochs_le hE
  have ray : ∀ {β p}, Led b b' l l' β p → ∀ t, u ≤ t → t ≤ T → Rays r α c e β p R t := fun {β p} hp t h1 h2 => by
    obtain ⟨v, v1, v2, hl⟩ := SevenSeenService.Sys.look_in E p
    exact H.rays hp (hS p (hp.imp And.right And.right)) v1 hl t (by omega) h2
  have su := E.1
  have B : SevenSeenService.Busy r α c e b b' l l' u T := by
    refine ⟨D, by have := H.C.n8; omega, fun t h1 h2 β p hp => ?_, fun t h1 h2 => ?_, fun t h1 h2 β p hp hl => ?_, fun t h1 h2 i => ?_⟩
    · have hq := D.third hp
      obtain ⟨f, hf, v, v', v0, v1, v0', v1', p1, p2, -⟩ := ray hq t h1 h2
      have tm := team_in D (H.win t (by omega) h2).1 (H.win t (by omega) h2).2
      obtain ⟨f1, f2, -⟩ := of_half D.n5 (D.cells t) hf
      have k1 := tm.way_facts (col := w.1.col) (Ξ := R) hp.1 f1.foll f2 v0 v1
      have k2 := tm.way_facts (col := w.1.col) (Ξ := R) hp.1 f1.foll f2 v0' v1'
      rw [sg_eq D.n5 (D.cells t) hf.1] at k1 k2
      rw [p1, p2]
      exact ⟨⟨k1.1, k2.1⟩, k1.2.1⟩
    · exact ⟨H.O.no_wait h2, no_home_in D (H.win t (by omega) h2).1 (H.win t (by omega) h2).2⟩
    · have S := (H.late t (by omega) h2.le).site H.C (H.win t (by omega) h2.le) H.K (H.gd t (by omega) h2.le)
      obtain ⟨f, hf, h⟩ := H.live t (by omega) h2.le
      obtain ⟨h3, h4⟩ := S.lead ⟨f, (foll_of H.C hf t).foll, h⟩ (D.cells t) hp
      obtain ⟨⟨d, hd⟩, -⟩ := h4 (hS p ((D.third hp).imp And.right And.right) t (by omega) h2.le hl)
      exact ⟨⟨d, R, hd⟩, h3⟩
    · rintro ⟨hi, ⟨hl, hne⟩, home⟩
      have L := H.late t (by omega) h2.le
      have W := H.win t (by omega) h2.le
      have ii := inner_of (team_in D W.1 W.2) hi
      have fi := (fol_iff D.n5 (D.cells t)).2 ii
      rcases (H.facts (by omega) h2.le).foll i fi hl with h | ⟨β, p, hp, oi, q, q1, q2, e1, -⟩ | ⟨ig, ⟨h3, h4⟩, -⟩
      · refine hne (Prod.ext ?_ h)
        have hc : Settle.Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
        exact (at_col D.n5 hc fi).trans (at_col D.n5 (D.cells t) fi).symm
      · have h3 := home β p (hp.lead D t)
        rw [e1] at h3
        exact SevenMixed.sig_off (hp.lead D t).1 (SevenRowGroups.on_col i) oi.2 (SevenRowGroups.foll_far fi (hp.lead D t).1) q1 q2 h3
      · obtain ⟨β, p, hp, oi⟩ : ∃ β p, Led b b' l l' β p ∧ Half e β i := by
          by_cases o : Own b (SevenRowGroups.colOf e i)
          · exact ⟨b, l, .inl ⟨rfl, rfl⟩, fi, o⟩
          · exact ⟨b', l', .inr ⟨rfl, rfl⟩, fi, by_contra fun o' => D.ne (not_own_one (D.lead t).1 (D.lead' t).1 o o')⟩
        have y := ((L.out β p hp i oi ig fun h => h.elim (fun h => h4.ne h.1) fun h => h3.ne' h.1).2.2 h3).1
        obtain ⟨f, hf, v, v', v0, v1, -, -, p1, -, -⟩ := ray hp t h1 h2.le
        have h5 : offs β (plc r α c t p).1 = 0 := by rw [home β p (hp.lead D t)]; exact SevenRowGroups.offs_base (hp.b0 D)
        rw [p1, ray_offs (hp.b0 D)] at h5
        have a1 := (SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even (hp.lead D t).1 hf.1 hf.2).1
        rw [p1, ray_snd, (mul_eq_zero.1 h5).resolve_right a1.ne] at y
        linarith
  obtain ⟨t, h1, h2⟩ := B.clean le_rfl hE
  exact H.O.opn t h1 (.inl h2)

/-- **In `2 N + 3` epochs each leader has a good look.** -/
theorem good_in {N : ℕ} (hN : 20 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + (N + 2) + 1) s T) (hp : Led b b' l l' β p) :
    ∃ t, s ≤ t ∧ t < T ∧ GoodAt r α c p t := by
  have D := H.C.D
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast (ranks H.C.cg H.C.two H.C.mem).1
  have Dv : SevenCalls.Even r α c e := ⟨D.pos, D.adm, D.n5, D.two, D.even, D.stay⟩
  have h5 : ∀ t, s ≤ t → t ≤ T → ∀ f, Fol e f → R - 5 / 2 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ R - 5 / 2 + (palette w.1.col).card + 1 := fun t h1 h2 f hf => by
    obtain ⟨⟨h3, h4⟩, -⟩ := (H.late t h1 h2).lo f hf
    rw [hκ]
    exact ⟨h3, h4.trans (by linarith)⟩
  have h6 : ∀ t, s ≤ t → t ≤ T → ∀ i, |(plc r α c t i).2 - (R - 5 / 2)| ≤ 6 := fun t h1 h2 i => by
    have L := H.late t h1 h2
    have key : R - 17 / 2 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ R := by
      by_cases hi : Inner w.1.n (plc r α c t i).1
      · obtain ⟨⟨h3, h4⟩, -⟩ := L.lo i ((fol_iff D.n5 (D.cells t)).2 hi)
        exact ⟨by linarith, h4⟩
      · unfold Inner at hi
        push Not at hi
        obtain ⟨β', hb, hw⟩ := hi
        exact (L.y β' i (D.third (t := t) ⟨hb, hw⟩)).1.1
    exact abs_le.2 ⟨by linarith [key.1], by linarith [key.2]⟩
  rcases SevenRowsReach.look_or_over (V := R - 5 / 2) (R := 6) Dv H.O.frame ⟨g, H.C.hg.1⟩ h5 h6 (by rw [hκ]; linarith) hE (hp.lead D s) with
    ⟨t, h1, h⟩ | ⟨t, h1, h2, h⟩ | ⟨t, h1, h2, h3, h4⟩
  · exact (H.O.opn t h1 h).elim
  · exact (no_home_in D (H.win t h1 h2).1 (H.win t h1 h2).2 h).elim
  · exact ⟨t, h1, h2, h3, h4⟩

/-- **Such a stretch ends in time.** -/
theorem ends {N : ℕ} (hN : 20 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (w.1.n * ((N + (N + 2) + 1) + (25 + 1))) s T) : False :=
  SevenLastBadInside.ends_of (Q := fun s₀ T₀ => Tail r α c e b b' l l' g k₀ k₁ a R s₀ T₀) H (fun _ _ _ _ h1 h2 H' => H'.mono h1 h2) (fun _ _ H' E => H'.bad_in E)
    (fun _ _ H' E p hp => by rcases hp with rfl | rfl; exacts [H'.good_in (β := b) hN E (.inl ⟨rfl, rfl⟩), H'.good_in (β := b') hN E (.inr ⟨rfl, rfl⟩)])
    (fun p hp m h => by rcases hp with rfl | rfl; exacts [H.chain (β := b) (.inl ⟨rfl, rfl⟩) h, H.chain (β := b') (.inr ⟨rfl, rfl⟩) h]) hE

end Tail

variable {H : ℝ} {u : Fin w.1.n} {T' N N' J q' : ℕ} {x₀ : Fin w.1.n → ℝ × ℝ} {Z : ℝ × ℝ}

/-! ## From `Sent` to the first time when `g` is on its row or lower -/

/-- **While two followers of one half rest on `R`** the looks are as in `Facts` too. -/
theorem facts_inv (I : Inv r α c e b b' l l' g a R t) (C : Cast r α c e b b' l l' g a) (O : Opn r α c e b b' l l' T) (W : Within r α c b b' l l' t) (tT : t ≤ T)
    (P : Pair r α c e R t) (P' : Pair r α c e R (t + 1)) : Facts r α c e b b' l l' g R t := by
  have D := C.D
  refine ⟨fun i hi hl => ?_, fun β p hp hG => ?_, fun β p hp hB => I.bad_low C O W tT hp hB⟩
  · rcases I.foll C O W tT P' hi hl with h | ⟨β, p, hp, hh, q, q1, q2, e1, h1, h2, h3⟩ | ⟨-, ig, -, r1, h2, h3⟩
    · exact .inl h
    · exact .inr (.inl ⟨β, p, D.third hp, hh, q, q1, q2, by rw [← at_col D.n5 (D.cells t) hi]; exact e1, h1, h2, h3⟩)
    · have er : rowOf w.1.col R i = R - 3 / 2 := by unfold rowOf row; rw [C.one i hi ig, r1]; push_cast; ring
      rw [er]
      exact .inr (.inr ⟨ig, ⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith [h3.1], by linarith [h3.2]⟩)
  · have hL := hp.lead D t
    refine ⟨(I.good C W P hL hG).1, ?_⟩
    have S := I.spot C W
    obtain ⟨k, k', W2, ca⟩ := P.two C
    obtain ⟨-, -, S2⟩ := (S.lead W2 ca hL).2 hG.2
    obtain ⟨f, hf, u, u', u0, u0', e1, e2, -, u1, u1', m, n, q⟩ := SevenLastInside.good_ray D.n5 (D.cells t) S.tm hL S2 W2.fk W2.rk (D.look hG.1).2.2
    exact ⟨f, hf, u, u', u0, u1, u0', u1', e1, e2, m, n, q⟩

/-- **A follower of the half of `b` that rests on `R` stays there** as long as `g` is above its row and another follower `k'` of that half is on `R`. -/
theorem stay_top (I : Inv r α c e b b' l l' g a R t) (C : Cast r α c e b b' l l' g a) (O : Opn r α c e b b' l l' T) (W : Within r α c b b' l l' t) (tT : t ≤ T)
    (L : Late r α c e b b' l l' g k₀ k₁ R t) (gu : rowOf w.1.col R g < (plc r α c t g).2) (hk : Half e b k) (kg : k ≠ g) (hk' : Half e b k') (kg' : k' ≠ g) (ne : k' ≠ k)
    (r0 : (plc r α c t k).2 = R ∧ (tgt r α c t k).2 = R) (r1 : (plc r α c t k').2 = R) : (plc r α c (t + 1) k).2 = R ∧ (tgt r α c (t + 1) k).2 = R := by
  have D := C.D
  have S := I.spot C W
  rcases D.one t k with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, hT⟩
  · rw [e1, e2, SevenOver.part_snd, r0.1, r0.2]; exact ⟨by ring, rfl⟩
  rw [e2]; refine ⟨r0.1, ?_⟩
  suffices h : tgt r α c (t + 1) k = plc r α c t k by rw [h]; exact r0.1
  obtain ⟨g1, g2, g3⟩ := of_half D.n5 (D.cells t) C.hg
  obtain ⟨a1, a2, a3⟩ := of_half D.n5 (D.cells t) hk
  obtain ⟨b1, b2, b3⟩ := of_half D.n5 (D.cells t) hk'
  have gk : g ≠ k := kg.symm
  -- a call would need `g` on its row
  have nocall : ∀ {β p}, Leads (plc r α c t) β p → Own β (plc r α c t k).1 →
      (∀ f, Foll w.1.n (plc r α c t f).1 → Own β (plc r α c t f).1 → |(plc r α c t f).1 - β| < |(plc r α c t k).1 - β| → (plc r α c t f).2 = rowOf w.1.col R f) → False :=
    fun {β p} hp o cl => by
      obtain rfl := own_unique hp.1 (D.lead t).1 (S.tm.onCol a1.foll) o a2
      exact gu.ne' (cl g g1.foll g2 (by rw [g3, a3]; exact C.first k hk kg))
  rcases foll_look S.tm (O.no_wait tT) (no_home_in D W.1 W.2) a1.foll hT with h | home | ⟨β, p, hp, o, Ξ, q, q1, q2, e1, hr, h1, h2, h3⟩
  · exact h
  · rcases look_read S.tm D.even a1.foll hT home with h | ⟨d, X, V, -⟩
    · exact h
    -- the view fits to heights near `R` only, so two followers of the other half rest on `R`
    have v1 := (abs_le.1 (V.others k' ne b1.foll).1)
    rw [SevenLastFalls.gap_eq, r1, C.one k' hk'.1 kg'] at v1
    have hB' := (D.lead' t).1
    have up : ∀ {f}, Half e b' f → R - 1 / 2 ≤ (plc r α c t f).2 := fun {f} hf => by
      obtain ⟨f1, f2, -⟩ := of_half D.n5 (D.cells t) hf
      have fk : f ≠ k := fun h => D.ne (own_unique (D.lead t).1 hB' (SevenRowGroups.on_col k) hk.2 (h ▸ hf.2))
      have fg : f ≠ g := fun h => D.ne (own_unique (D.lead t).1 hB' (SevenRowGroups.on_col g) C.hg.2 (h ▸ hf.2))
      have := (abs_le.1 (V.others f fk f1.foll).1)
      rw [SevenLastFalls.gap_eq, C.one f hf.1 fg] at this
      linarith [this.1, v1.2]
    obtain ⟨m, hm, m1⟩ := nearest (by have := C.n8; omega) D.even (D.cells t) S.tm hB'
    have mu := up hm
    have mr := rowOf_le w.1.col R m
    obtain ⟨f, f', ff', fm, fm', ⟨f1, f2⟩, f3, f4⟩ := S.others hB' m
    have top : ∀ {f}, f ≠ m → Half e b' f → (plc r α c t f).2 = R := fun {f} fm hf => by
      by_contra h
      have fg : f ≠ g := fun h => D.ne (own_unique (D.lead t).1 hB' (SevenRowGroups.on_col g) C.hg.2 (h ▸ hf.2))
      have h5 := up hf
      have h6 := rowOf_le w.1.col R f
      have lt : away e b' m < away e b' f := lt_of_le_of_ne (not_lt.1 (m1 f hf)) fun h => fm (SevenRowGroups.dist_inj D.n5 D.even hB' h).symm
      have := (L.out b' l' (.inr ⟨rfl, rfl⟩) f hf fg fun h' => h'.elim (fun h' => h h'.1) fun h' => by linarith [h'.1]).1 m hm lt
      linarith
    have hf := half_of D.n5 (D.cells t) S.tm f1 f2
    have hf' := half_of D.n5 (D.cells t) S.tm f3 f4
    have nk : ∀ {f}, Half e b' f → f ≠ k := fun {f} hf h => D.ne (own_unique (D.lead t).1 hB' (SevenRowGroups.on_col k) hk.2 (h ▸ hf.2))
    have W2 : Two (plc r α c t) R f f' := ⟨ff', f1, f3, ⟨b', hB', f2, f4⟩, top fm hf, top fm' hf'⟩
    have ng : ∀ {f}, Half e b' f → f ≠ g := fun {f} hf h => D.ne (own_unique (D.lead t).1 hB' (SevenRowGroups.on_col g) C.hg.2 (h ▸ hf.2))
    rcases S.foll W2 ⟨C.one f hf.1 (ng hf), C.one f' hf'.1 (ng hf')⟩ (nk hf) (nk hf') (O.no_wait tT) (no_home_in D W.1 W.2) a1.foll hT with h | ⟨β, p, hp, o, q, -, -, -, h1, -⟩ | ⟨-, -, h3, -⟩
    · exact h
    · exact (nocall hp o h1).elim
    · exact absurd (own_unique (D.lead t).1 hB' (S.tm.onCol a1.foll) a2 h3) D.ne
  · by_contra hstay'
    have hstay : tgt r α c (t + 1) k = plc r α c t k → False := hstay'
    obtain ⟨-, s1, s2, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (S.tm.onCol a1.foll) o a1.foll q1 q2
    rw [← e1] at s1 s2
    have hb := own_unique hp.1 (D.lead t).1 (S.tm.onCol a1.foll) o a2
    subst hb
    have yl := S.lead_low hp
    have r3 := rank_ge w.1.col k'
    have eR : Ξ = R := by
      rcases hr k' b1.foll b2 ne with h | h
      · exact h.symm.trans r1
      · exfalso; rw [r1] at h; unfold rowOf row at h; linarith
    subst eR
    rcases hr g g1.foll g2 gk with h | h
    · -- `g` is on `R` too: two others on `R` show the level, and a call needs `g` on its row
      have W2 : Two (plc r α c t) Ξ k' g := ⟨kg', b1.foll, g1.foll, ⟨β, hp.1, b2, g2⟩, r1, h⟩
      rcases SevenLastBadInside.gate S.tm (O.no_wait tT) (no_home_in D W.1 W.2) a1.foll hT with h4 | ⟨c', -, hc, X, hX⟩
      · exact hstay h4
      rcases hX with hI | hF
      · exact nocall hp o (S.called W2 ne gk hc hI a1.foll hp o q1 q2 e1 hr).2
      · have h5 := abs_le.1 (hF.1 _ (SevenLastBadInside.Shown.mem k') b1.foll).1
        have h6 := abs_le.1 (hF.1 _ (SevenLastBadInside.Shown.mem g) g1.foll).1
        have h5' := h5.1
        have h5'' := h5.2
        have h6' := h6.1
        have h6'' := h6.2
        unfold off row at h5' h5'' h6' h6''
        rw [hc k' ne b1.foll, C.one k' hk'.1 kg'] at h5' h5''
        rw [hc g gk g1.foll] at h6' h6''
        simp only at h5' h5'' h6' h6''
        rcases (ranks C.cg C.two C.mem).2 with ⟨r4, r5⟩ | ⟨r4, r5⟩ <;> rw [r4] at h5' h5'' <;> rw [r5] at h6' h6'' <;> push_cast at h5' h5'' h6' h6'' <;> linarith
    · exact gu.ne' h

/-- `k₀` and `k₁` have the colour `a`. -/
theorem Twin.same (Q : Twin e b g k₀ k₁) (C : Cast r α c e b b' l l' g a) : w.1.col k₀ = w.1.col k₁ := (C.one k₀ Q.h0.1 Q.n0).trans (C.one k₁ Q.h1.1 Q.n1).symm

theorem twin_of (C : Cast r α c e b b' l l' g a) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (tm : Team (plc r α c s) w.1.col e) : Twin e b g k₀ k₁ := by
  have D := C.D
  have h0 := half_of D.n5 (D.cells s) tm (M.f0 s).foll (M.o0 s)
  have h1 := half_of D.n5 (D.cells s) tm (M.f1 s).foll (M.o1 s)
  refine ⟨h0, h1, M.n0, M.n1, ?_⟩
  rw [← (of_half D.n5 (D.cells s) h0).2.2, ← (of_half D.n5 (D.cells s) h1).2.2]
  exact M.lt s

/-- **`Sent` with `l'` strictly inside gives the invariant `Late`**: a follower that does not rest is `g`, or its leader `l'` is at rest at its signal point. -/
theorem late_of_sent (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (hZ : Z = signalFor w.1.col (plc r α c s) b R g)
    (h0 : offs b' (plc r α c s l').1 < 0) : Late r α c e b b' l l' g k₀ k₁ R s := by
  obtain ⟨W, C, V, P⟩ := SevenLastBadInside.inv_of_sent I K M hZ h0
  have D := C.D
  have ll := SevenLastSent.leaders_ne D
  have hB := (D.lead s).1
  have hB' := (D.lead' s).1
  have tm := team_in D W.1 W.2
  refine ⟨V.lo, fun f hf => ?_, fun β p hp => ?_, .inl ⟨I.r0.1, by rw [I.r0.2]; exact I.r0.1⟩, fun β p hp i hi ig nr => ?_⟩
  · rcases V.fall f hf with h | ⟨hh, h1, h2⟩ | h
    · exact .inl h
    · have := rowOf_le w.1.col R f
      exact .inr (.inl ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩)
    · exact .inr (.inr h)
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨V.yl, V.way⟩
    · exact ⟨V.yl', V.way'⟩
  -- the serve of the state with `l` at its goal
  obtain ⟨tm2, h2⟩ := I.ord
  obtain ⟨S, Od⟩ : Serve w.1.col (Function.update (plc r α c s) l Z) (Function.update (tgt r α c s) l Z) R ∧ Ord w.1.col (Function.update (plc r α c s) l Z) (Function.update (tgt r α c s) l Z) R := by
    rcases h2.1 with h | F
    · exact h
    exfalso
    have k0 := (SevenLastSent.foll_ne_lead D (M.f0 s)).1
    have h3 := (abs_le.1 (F.foll k₀ (by rw [Function.update_of_ne k0]; exact (M.f0 s).foll)).2.1).2
    unfold gap at h3
    rw [Function.update_of_ne k0, I.r0.1] at h3
    linarith [rowOf_le w.1.col R k₀]
  have nl : ∀ {f}, Fol e f → f ≠ l := fun hf => (SevenLastSent.foll_ne_lead D ((fol_iff D.n5 (D.cells s)).1 hf)).1
  have hl' : Leads (Function.update (plc r α c s) l Z) b' l' := ⟨hB', by rw [Function.update_of_ne ll]; exact (D.lead' s).2⟩
  have sf : ∀ {β f}, Fol e f → signalFor w.1.col (Function.update (plc r α c s) l Z) β R f = sg e w.1.col β R f := fun {β f} hf => by
    unfold signalFor; rw [Function.update_of_ne (nl hf), at_col D.n5 (D.cells s) hf]; rfl
  have fl : ∀ {j}, Fol e j → Foll w.1.n (Function.update (plc r α c s) l Z j).1 := fun {j} hj => by
    rw [Function.update_of_ne (nl hj)]; exact ((fol_iff D.n5 (D.cells s)).1 hj).foll
  have uc : ∀ {j}, Fol e j → (Function.update (plc r α c s) l Z j).1 = SevenRowGroups.colOf e j := fun {j} hj => by
    rw [Function.update_of_ne (nl hj), at_col D.n5 (D.cells s) hj]
  have h3 := (S.foll i (fl hi.1)).2
  rw [Function.update_of_ne (nl hi.1), Function.update_of_ne (nl hi.1)] at h3
  rcases h3 with ⟨h3, h4⟩ | ⟨-, -, -, β₁, p₁, hp₁, o, h6, h7⟩
  · refine absurd ?_ nr
    unfold Rests
    rw [h3]
    exact h4.imp (fun h => ⟨h, h⟩) fun h => ⟨h, h⟩
  rw [at_col D.n5 (D.cells s) hi.1] at o
  rw [sf hi.1] at h6
  have pl : p₁ ≠ l := by
    rintro rfl
    have hβ : β₁ = b := by
      have hc : Settle.Cells (tgt r α c s) e := fun j => ((D.stay s).2 j).2
      have h8 := (Settle.same_lead D.n5 (D.cells s) hc (D.lead s)).2
      rw [I.aim] at h8
      have h9 := hp₁.2
      rw [Function.update_self] at h9
      exact wide_unique D.n5 hp₁.1 hB h9 h8
    subst hβ
    rw [Function.update_self, hZ, sg_eq D.n5 (D.cells s) C.hg.1] at h6
    exact ig (SevenLastBadInside.sg_inj D hB C.hg ⟨hi.1, o⟩ h6).symm
  have h9 := hp₁.2
  rw [Function.update_of_ne pl] at h9 h6 h7
  rw [Function.update_of_ne pl] at h7
  obtain ⟨rfl, rfl⟩ := (D.third (t := s) ⟨hp₁.1, h9⟩).resolve_left fun h => pl h.2
  obtain rfl := own_unique (hp.lead D s).1 hB' (SevenRowGroups.on_col i) hi.2 o
  obtain rfl := hp.one (.inr ⟨rfl, rfl⟩) D
  obtain ⟨-, d2, -⟩ := SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hB' hi.1 hi.2
  have z : Zone w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e i) (sg e w.1.col β R i) :=
    ray_zone C hB' hi hi le_rfl zero_le_one le_rfl (by unfold partWay; exact Prod.ext (by simp only; ring) (by simp only; ring))
  rw [h7, h6]
  refine ⟨fun j hj lt => ?_, ⟨z, z⟩, fun _ => ⟨d2, d2⟩⟩
  have cl := (Od β p hl').1 i (fl hi.1) (by rw [uc hi.1]; exact hi.2) 1 one_pos le_rfl (by rw [onWay_one, sf hi.1, Function.update_of_ne ll]; exact h6)
    j (fl hj.1) (by rw [uc hj.1]; exact hj.2) (by rw [uc hj.1, uc hi.1]; exact lt)
  rw [Function.update_of_ne (nl hj.1)] at cl
  exact cl.le

/-! ## The leaders stay high: no fall to a lower level -/

/-- **Signal points for two followers of one half are on two columns**, whatever the ranks are. -/
theorem sig_col {n κ : ℕ} {e : Fin n ≃ Fin n} {i f : Fin n} (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hi : Half e β i) (hf : Half e β f) (q1 : 1 ≤ q) (q2 : q ≤ κ) (q1' : 1 ≤ q') (q2' : q' ≤ κ)
    (h : (sig n κ β R (SevenRowGroups.colOf e i) q).1 = (sig n κ β R (SevenRowGroups.colOf e f) q').1) : i = f := by
  obtain ⟨j, s, j1, j2, hs, hv⟩ := col_offset hb (SevenRowGroups.on_col i) hi.2 (SevenRowGroups.foll_far hi.1 hb)
  obtain ⟨j', s', j1', j2', hs', hv'⟩ := col_offset hb (SevenRowGroups.on_col f) hf.2 (SevenRowGroups.foll_far hf.1 hb)
  rw [hv, hv', sig_eval n κ β R q j1 hs, sig_eval n κ β R q' j1' hs'] at h
  simp only at h
  obtain ⟨t0, t1⟩ := theta_mem j1 j2 q1 q2
  obtain ⟨t0', t1'⟩ := theta_mem j1' j2' q1' q2'
  have c1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], t1⟩
  have c2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], t1'⟩
  have key : Real.cos (theta n κ j q) = Real.cos (theta n κ j' q') → s = s' → i = f := fun h1 h2 => by
    have h3 := Real.injOn_cos ⟨t0.le, by linarith [Real.pi_pos]⟩ ⟨t0'.le, by linarith [Real.pi_pos]⟩ h1
    have h4 := (theta_inj j1 j1' (by omega) q1 q2 q1' q2' h3).1
    exact SevenRowGroups.dist_inj hn ho hb (by rw [hv, hv', h2, h4])
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
  · exact key (by linarith) rfl
  · exfalso; linarith
  · exfalso; linarith
  · exact key (by linarith) rfl

/-- Place and target of `f` are above its row: nobody has called it down. -/
def Up (r : SepERun (axesAt δ) program w.1 w.junk) (α c R : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop :=
  rowOf w.1.col R f < (plc r α c t f).2 ∧ rowOf w.1.col R f < (tgt r α c t f).2

/-- **How a leader can aim below `R - 1/3`**: while at most two followers of its half were called.  Either place and target are at most `1/3` below `R`; or only the nearest follower was called;
or only two, one of them down, and the leader goes straight down on the column of a signal point for the other one; or the leader is too low for a call and some follower was not called. -/
def Holds (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (β : ℝ) (p : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  ((R - 1 / 3 ≤ (plc r α c t p).2 ∧ R - 1 / 3 ≤ (tgt r α c t p).2) ∨
    (∃ i, Half e β i ∧ ∀ f, Half e β f → f ≠ i → away e β i < away e β f ∧ Up r α c R f t) ∨
    (∃ i f, Half e β i ∧ Half e β f ∧ (plc r α c t i).2 ≤ rowOf w.1.col R i ∧ (tgt r α c t p).1 = (plc r α c t p).1 ∧
      (∃ q, 1 ≤ q ∧ q ≤ (palette w.1.col).card ∧ (plc r α c t p).1 = (sig w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e f) q).1) ∧
      ∀ j, Half e β j → j ≠ i → j ≠ f → Up r α c R j t) ∨
    (((plc r α c t p).2 < R - 1 / 3 ∧ (tgt r α c t p).2 < R - 1 / 3) ∧ ∃ f, Half e β f ∧ Up r α c R f t)) ∧
  (R - 1 / 3 ≤ (tgt r α c t p).2 ∨ (tgt r α c t p).1 = (plc r α c t p).1 ∨ ((plc r α c t p).2 < R - 1 / 3 ∧ (tgt r α c t p).2 < R - 1 / 3))

/-- A third follower of a half. -/
theorem third (C : Cast r α c e b b' l l' g a) (tm : Team (plc r α c t) w.1.col e) (hb : Base w.1.n β) (i f : Fin w.1.n) : ∃ j, Half e β j ∧ j ≠ i ∧ j ≠ f := by
  have D := C.D
  have h3 := SevenLateSignals.half_three tm D.even C.n8 hb
  have h2 : 0 < (((halfOf (plc r α c t) β).erase i).erase f).card := by
    have h4 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) β) (a := i)
    have h5 := Finset.pred_card_le_card_erase (s := (halfOf (plc r α c t) β).erase i) (a := f)
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.1 h2
  obtain ⟨jf, hj⟩ := Finset.mem_erase.1 hj
  obtain ⟨ji, hj⟩ := Finset.mem_erase.1 hj
  obtain ⟨-, h6, h7⟩ := Finset.mem_filter.1 hj
  exact ⟨j, half_of D.n5 (D.cells t) tm h6 h7, ji, jf⟩

/-- **Where a bad look sends a leader**: it is far below; or level; or straight down, and then no follower is more than `3/4` lower. -/
theorem bad_way (L : Late r α c e b b' l l' g k₀ k₁ R t) (C : Cast r α c e b b' l l' g a) (O : Opn r α c e b b' l l' T) (W : Within r α c b b' l l' t) (tT : t ≤ T)
    (hp : Led b b' l l' β p) (hB : BadAt r α c p t) : (plc r α c t p).2 ≤ R - 6 ∨ (tgt r α c (t + 1) p).2 = (plc r α c t p).2 ∨
      ((tgt r α c (t + 1) p).1 = (plc r α c t p).1 ∧ ∀ f, Fol e f → (plc r α c t p).2 - 3 / 4 ≤ (plc r α c t f).2) := by
  have D := C.D
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast (ranks C.cg C.two C.mem).1
  have wp : offs β (plc r α c t p).1 ≤ 0 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [W.1, W.2]
  obtain ⟨V, ⟨⟨g₀, i0, e0⟩, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (hp.lead D t) (hp.b0 D) (D.look hB.1).2.2 (by linarith) (no_home_in D W.1 W.2) (O.no_wait tT) hB.2
  rcases h with h | ⟨h1, -, -⟩ | ⟨h1, -, h2⟩
  · left; rw [hκ] at h
    have := (L.lo g₀ ((fol_iff D.n5 (D.cells t)).2 i0)).1.2
    linarith
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨h1, fun f hf => h2.trans (hm f (foll_of C hf t))⟩)

/-- **A follower that was not called stays so**, or it is called now. -/
theorem up_step (F : Facts r α c e b b' l l' g R t) (C : Cast r α c e b b' l l' g a) (hp : Led b b' l l' β p) (hf : Half e β f) (h : Up r α c R f t) :
    Up r α c R f (t + 1) ∨ ((∃ q, 1 ≤ q ∧ q ≤ (palette w.1.col).card ∧ plc r α c t p = sig w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e f) q) ∧
      ∀ j, Half e β j → away e β j < away e β f → (plc r α c t j).2 = rowOf w.1.col R j) := by
  have D := C.D
  unfold Up
  rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · left; rw [e1, e2, SevenOver.part_snd]
    have := mix_lt b0 b1 (neg_lt_neg h.1) (neg_lt_neg h.2)
    exact ⟨by linarith, h.2⟩
  rw [e2]
  rcases F.foll f hf.1 hl with h1 | ⟨β', p', hp', hh, q, q1, q2, e3, cl, -⟩ | ⟨-, -, h1, -⟩
  · left; rw [h1]; exact ⟨h.1, h.1⟩
  · right
    obtain rfl := own_unique (hp'.lead D t).1 (hp.lead D t).1 (SevenRowGroups.on_col f) hh.2 hf.2
    obtain rfl := hp'.one hp D
    exact ⟨⟨q, q1, q2, e3⟩, cl⟩
  · exact .inl ⟨h.1, h1⟩

/-- **One event keeps this.** -/
theorem holds_next (L : Late r α c e b b' l l' g k₀ k₁ R t) (F : Facts r α c e b b' l l' g R t) (C : Cast r α c e b b' l l' g a) (O : Opn r α c e b b' l l' T)
    (W : Within r α c b b' l l' t) (tT : t ≤ T) (hp : Led b b' l l' β p) (A : Holds r α c e β p R t) : Holds r α c e β p R (t + 1) := by
  have D := C.D
  have tm := team_in D W.1 W.2
  have hb := (hp.lead D t).1
  obtain ⟨A, V⟩ := A
  -- a call needs a height above `R - 1/3`
  have high : ∀ {f q}, Half e β f → 1 ≤ q → q ≤ (palette w.1.col).card → plc r α c t p = sig w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e f) q → R - 1 / 3 ≤ (plc r α c t p).2 :=
    fun {f q} hf q1 q2 h => by
      rw [h]; exact (SevenRowGroups.sig_point (Ξ := R) D.n5 D.even hb (SevenRowGroups.on_col f) hf.2 (SevenRowGroups.foll_far hf.1 hb) q1 q2).2.2.1
  have upd : (plc r α c t p).2 < R - 1 / 3 → ∀ {f}, Half e β f → Up r α c R f t → Up r α c R f (t + 1) := fun h {f} hf hu => by
    rcases up_step F C hp hf hu with h1 | ⟨⟨q, q1, q2, h1⟩, -⟩
    · exact h1
    · exact absurd (high hf q1 q2 h1) (not_le.2 h)
  have rowle : ∀ f, rowOf w.1.col R f ≤ R - 3 / 2 := fun f => rowOf_le w.1.col R f
  rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · -- a move of the leader
    have x1 : (plc r α c (t + 1) p).1 = (plc r α c t p).1 + γ * ((tgt r α c t p).1 - (plc r α c t p).1) := by rw [e1, SevenOver.part_fst]
    have y1 : (plc r α c (t + 1) p).2 = (plc r α c t p).2 + γ * ((tgt r α c t p).2 - (plc r α c t p).2) := by rw [e1, SevenOver.part_snd]
    have V' : R - 1 / 3 ≤ (tgt r α c (t + 1) p).2 ∨ (tgt r α c (t + 1) p).1 = (plc r α c (t + 1) p).1 ∨ ((plc r α c (t + 1) p).2 < R - 1 / 3 ∧ (tgt r α c (t + 1) p).2 < R - 1 / 3) := by
      rw [e2]
      rcases V with h | h | h
      · exact .inl h
      · exact .inr (.inl (by rw [x1, h]; ring))
      · exact .inr (.inr ⟨by rw [y1]; exact mix_lt b0 b1 h.1 h.2, h.2⟩)
    refine ⟨?_, V'⟩
    rcases A with ⟨h1, h2⟩ | ⟨i, hi, hu⟩ | ⟨i, f, hi, hf, dn, h1, ⟨q, q1, q2, h2⟩, hu⟩ | ⟨⟨h1, h2⟩, f, hf, hu⟩
    · left; rw [y1, e2]; exact ⟨mix_ge b0 b1 h1 h2, h2⟩
    · by_cases h : ∀ f, Half e β f → f ≠ i → Up r α c R f (t + 1)
      · exact .inr (.inl ⟨i, hi, fun f hf fi => ⟨(hu f hf fi).1, h f hf fi⟩⟩)
      push Not at h
      obtain ⟨f, hf, fi, nu⟩ := h
      obtain ⟨⟨q, q1, q2, h1⟩, cl⟩ := (up_step F C hp hf (hu f hf fi).2).resolve_left nu
      have hh := high hf q1 q2 h1
      rcases V with h2 | h2 | h2
      · left; rw [y1, e2]; exact ⟨mix_ge b0 b1 hh h2, h2⟩
      swap
      · exact absurd hh (not_le.2 h2.1)
      refine .inr (.inr (.inl ⟨i, f, hi, hf, (down_step L F C hi.1 (cl i hi (hu f hf fi).1).le).1, by rw [e2, x1, h2]; ring, ⟨q, q1, q2, by rw [x1, h2, h1]; ring⟩, fun j hj ji jf => ?_⟩))
      refine (up_step F C hp hj (hu j hj ji).2).resolve_right ?_
      rintro ⟨⟨q', q1', q2', h3⟩, -⟩
      exact jf (sig_col D.n5 D.even hb hj hf q1' q2' q1 q2 (by rw [← h3, ← h1]))
    · refine .inr (.inr (.inl ⟨i, f, hi, hf, (down_step L F C hi.1 dn).1, by rw [e2, x1, h1]; ring, ⟨q, q1, q2, by rw [x1, h1, ← h2]; ring⟩, fun j hj ji jf => ?_⟩))
      refine (up_step F C hp hj (hu j hj ji jf)).resolve_right ?_
      rintro ⟨⟨q', q1', q2', h3⟩, -⟩
      exact jf (sig_col D.n5 D.even hb hj hf q1' q2' q1 q2 (by rw [← h3, ← h2]))
    · exact .inr (.inr (.inr ⟨⟨by rw [y1]; exact mix_lt b0 b1 h1 h2, by rw [e2]; exact h2⟩, f, hf, upd h1 hf hu⟩))
  -- a look of the leader
  unfold Holds
  rw [e2]
  by_cases hS : Snd w.1.col (plc r α c t) p
  · obtain ⟨-, f, hf, v, v', v0, v1, v0', v1', p1, p2, -⟩ := F.good β p hp ⟨hl, hS⟩
    obtain ⟨-, a2, a3, -⟩ := SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hb hf.1 hf.2
    have h1 : R - 1 / 3 ≤ (plc r α c t p).2 := by rw [p1, ray_snd]; nlinarith
    have h2 : R - 1 / 3 ≤ (tgt r α c (t + 1) p).2 := by rw [p2, ray_snd]; nlinarith
    exact ⟨.inl ⟨h1, h2⟩, .inl h2⟩
  have hB : BadAt r α c p t := ⟨hl, hS⟩
  rcases lt_or_ge (plc r α c t p).2 (R - 1 / 3) with lt | ge
  · -- too low for ever
    have h2 := (F.bad β p hp hB).1.trans_lt lt
    refine ⟨.inr (.inr (.inr ⟨⟨lt, h2⟩, ?_⟩)), .inr (.inr ⟨lt, h2⟩)⟩
    rcases A with ⟨h1, -⟩ | ⟨i, -, hu⟩ | ⟨i, f, -, -, -, -, -, hu⟩ | ⟨-, f, hf, hu⟩
    · exact absurd h1 (not_le.2 lt)
    · obtain ⟨j, hj, ji, -⟩ := third C tm hb i i
      exact ⟨j, hj, upd lt hj (hu j hj ji).2⟩
    · obtain ⟨j, hj, ji, jf⟩ := third C tm hb i f
      exact ⟨j, hj, upd lt hj (hu j hj ji jf)⟩
    · exact ⟨f, hf, upd lt hf hu⟩
  rcases bad_way L C O W tT hp hB with h | h | ⟨h, hh⟩
  · linarith
  · rw [h]; exact ⟨.inl ⟨ge, ge⟩, .inl ge⟩
  -- straight down: no follower is on its row, so only the nearest one can have been called
  refine ⟨.inr (.inl ?_), .inr (.inl h)⟩
  have above : ∀ f, Fol e f → rowOf w.1.col R f < (plc r α c t f).2 := fun f hf => by linarith [hh f hf, rowle f]
  obtain ⟨i, hi, hm⟩ := nearest (by have := C.n8; omega) D.even (D.cells t) tm hb
  refine ⟨i, hi, fun f hf fi => ?_⟩
  have lt : away e β i < away e β f := lt_of_le_of_ne (not_lt.1 (hm f hf)) fun h => fi (SevenRowGroups.dist_inj D.n5 D.even hb h).symm
  refine ⟨lt, ?_⟩
  have fg : f ≠ g := by
    rintro rfl
    obtain rfl | hne := eq_or_ne β b
    · exact absurd (C.first i hi fi.symm) (not_lt.2 lt.le)
    · exact hne (own_unique hb (D.lead t).1 (SevenRowGroups.on_col f) hf.2 C.hg.2)
  have hu : Up r α c R f t := by
    refine ⟨above f hf.1, ?_⟩
    by_contra h2
    refine absurd ((L.out β p hp f hf fg fun h3 => ?_).1 i hi lt) (not_le.2 (above i hi.1))
    rcases h3 with ⟨-, h3⟩ | ⟨h3, -⟩
    · rw [h3] at h2; linarith [rowle f]
    · exact (above f hf.1).ne' h3
  refine (up_step F C hp hf hu).resolve_right ?_
  rintro ⟨-, cl⟩
  exact (above i hi.1).ne' (cl i hi lt)

/-- **When all followers are on their rows or lower, both leaders are at most `1/3` below `R`**, place and target. -/
theorem Holds.high (A : Holds r α c e β p R t) (C : Cast r α c e b b' l l' g a) (W : Within r α c b b' l l' t) (hb : Base w.1.n β)
    (dn : ∀ f, Fol e f → (plc r α c t f).2 ≤ rowOf w.1.col R f) : R - 1 / 3 ≤ (plc r α c t p).2 ∧ R - 1 / 3 ≤ (tgt r α c t p).2 := by
  have tm := team_in C.D W.1 W.2
  have no : ∀ {f}, Half e β f → ¬ Up r α c R f t := fun {f} hf h => absurd (dn f hf.1) (not_le.2 h.1)
  rcases A.1 with h | ⟨i, -, hu⟩ | ⟨i, f, -, -, -, -, -, hu⟩ | ⟨-, f, hf, hu⟩
  · exact h
  · obtain ⟨j, hj, ji, -⟩ := third C tm hb i i
    exact absurd (hu j hj ji).2 (no hj)
  · obtain ⟨j, hj, ji, jf⟩ := third C tm hb i f
    exact absurd (hu j hj ji jf) (no hj)
  · exact absurd hu (no hf)
/-- `Holds` at the time of `Sent`: both leaders are on rays under `R`, place and target. -/
theorem holds_of_sent (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (hZ : Z = signalFor w.1.col (plc r α c s) b R g)
    (h0 : offs b' (plc r α c s l').1 < 0) (hp : Led b b' l l' β p) : Holds r α c e β p R s := by
  obtain ⟨W, C, -, -⟩ := SevenLastBadInside.inv_of_sent I K M hZ h0
  have D := C.D
  have ll := SevenLastSent.leaders_ne D
  have hB' := (D.lead' s).1
  suffices h : R - 1 / 3 ≤ (plc r α c s p).2 ∧ R - 1 / 3 ≤ (tgt r α c s p).2 from ⟨.inl h, .inl h.2⟩
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨v, v0, v1, ev⟩ := I.ray
    have eZ : Z = sg e w.1.col β R g := by rw [hZ, sg_eq D.n5 (D.cells s) C.hg.1]
    obtain ⟨-, z2, z3, -⟩ := SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even (D.lead s).1 C.hg.1 C.hg.2
    have e2 : (plc r α c s p).2 = R + v * ((sg e w.1.col β R g).2 - R) := by rw [ev, eZ]; rfl
    rw [I.aim, eZ, e2]
    exact ⟨by nlinarith, z3⟩
  obtain ⟨tm2, h2⟩ := I.ord
  have S : Serve w.1.col (Function.update (plc r α c s) l Z) (Function.update (tgt r α c s) l Z) R := by
    rcases h2.1 with h | F
    · exact h.1
    exfalso
    have k0 := (SevenLastSent.foll_ne_lead D (M.f0 s)).1
    have h3 := (abs_le.1 (F.foll k₀ (by rw [Function.update_of_ne k0]; exact (M.f0 s).foll)).2.1).2
    unfold gap at h3
    rw [Function.update_of_ne k0, I.r0.1] at h3
    linarith [rowOf_le w.1.col R k₀]
  have hl' : Leads (Function.update (plc r α c s) l Z) β p := ⟨hB', by rw [Function.update_of_ne ll]; exact (D.lead' s).2⟩
  obtain ⟨f, hf, ho, q, q', q0, q1, q0', q1', e1, e2, -⟩ := S.lead β p hl'
  obtain ⟨-, a2, a3, -⟩ := SevenRowGroups.sig_point (Ξ := R) D.n5 D.even hB' (tm2.onCol hf) ho hf (rk_pos (mem_palette w.1.col f)) (rk_le (palette w.1.col) (w.1.col f))
  rw [Function.update_of_ne ll] at e1 e2
  have e1 := congrArg Prod.snd e1
  have e2 := congrArg Prod.snd e2
  have e1 : (plc r α c s p).2 = R + q * ((signalFor w.1.col (Function.update (plc r α c s) l Z) β R f).2 - R) := e1
  have e2 : (tgt r α c s p).2 = R + q' * ((signalFor w.1.col (Function.update (plc r α c s) l Z) β R f).2 - R) := e2
  have a2 : (signalFor w.1.col (Function.update (plc r α c s) l Z) β R f).2 < R := a2
  have a3 : R - 1 / 3 ≤ (signalFor w.1.col (Function.update (plc r α c s) l Z) β R f).2 := a3
  rw [e1, e2]
  constructor <;> nlinarith

/-- **The invariant holds from `Sent` on, before and after the last pair is lost**, whether or not a pair comes back: as long as no leader was outside and some follower was above its row,
`Late` holds; and at each time two followers of one half rest on `R`, or `g` is on its row or lower.  So right after the event of `SevenLastBadInside.pair_lost` the second one holds. -/
theorem late_on (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (hZ : Z = signalFor w.1.col (plc r α c s) b R g)
    (h0 : offs b' (plc r α c s l').1 < 0) (h1 : s ≤ t) (h2 : t ≤ T)
    (H : ∀ q, s ≤ q → q ≤ t → Within r α c b b' l l' q ∧ ∃ f, Fol e f ∧ rowOf w.1.col R f < (plc r α c q f).2) :
    Late r α c e b b' l l' g k₀ k₁ R t ∧ (Pair r α c e R t ∨ (plc r α c t g).2 ≤ rowOf w.1.col R g) := by
  obtain ⟨W₀, C, V, P⟩ := SevenLastBadInside.inv_of_sent I K M hZ h0
  have L0 := late_of_sent I K M hZ h0
  have D := C.D
  have Q := twin_of C M (team_in D W₀.1 W₀.2)
  have ne : k₁ ≠ k₀ := fun h => by have := Q.lt; rw [h] at this; exact lt_irrefl _ this
  suffices h : Late r α c e b b' l l' g k₀ k₁ R t ∧ ((Inv r α c e b b' l l' g a R t ∧ ((plc r α c t k₀).2 = R ∧ (tgt r α c t k₀).2 = R) ∧ (plc r α c t k₁).2 = R ∧ (tgt r α c t k₁).2 = R) ∨
      (plc r α c t g).2 ≤ rowOf w.1.col R g) from
    ⟨h.1, h.2.imp (fun h => ⟨b, k₀, k₁, (D.lead 0).1, ⟨ne.symm, Q.same C⟩, Q.h0, Q.h1, h.2.1, h.2.2⟩) id⟩
  induction t, h1 using Nat.le_induction with
  | base => exact ⟨L0, .inl ⟨V, ⟨I.r0.1, by rw [I.r0.2]; exact I.r0.1⟩, I.r1.1, by rw [I.r1.2]; exact I.r1.1⟩⟩
  | succ q hq ih =>
    obtain ⟨L, h⟩ := ih (by omega) fun v v1 v2 => H v v1 (by omega)
    obtain ⟨W, live⟩ := H q hq (by omega)
    have qT : q ≤ T := by omega
    by_cases gd : (plc r α c q g).2 ≤ rowOf w.1.col R g
    · have F := L.facts C K.O W qT Q gd live
      exact ⟨late_next L F C W Q, .inr (down_step L F C C.hg.1 gd).1⟩
    obtain ⟨V, r0, r1⟩ := h.resolve_right gd
    have r0' := stay_top V C K.O W qT L (not_le.1 gd) Q.h0 Q.n0 Q.h1 Q.n1 ne r0 r1.1
    have r1' := stay_top V C K.O W qT L (not_le.1 gd) Q.h1 Q.n1 Q.h0 Q.n0 ne.symm r1 r0.1
    have P : Pair r α c e R q := ⟨b, k₀, k₁, (D.lead 0).1, ⟨ne.symm, Q.same C⟩, Q.h0, Q.h1, r0, r1⟩
    have P' : Pair r α c e R (q + 1) := ⟨b, k₀, k₁, (D.lead 0).1, ⟨ne.symm, Q.same C⟩, Q.h0, Q.h1, r0', r1'⟩
    exact ⟨late_next L (facts_inv V C K.O W qT P P') C W Q, .inl ⟨SevenLastBadInside.inv_next V C K.O W qT P P', r0', r1'⟩⟩

/-- **What the count needs of one time**: no leader is outside, `k₀` and `k₁` rest on `R`, and the invariants.  `g` may be on `R`, or on its way up to it. -/
structure Entry (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g k₀ k₁ : Fin w.1.n) (a : Fin w.1.m) (R : ℝ) (t : ℕ) : Prop where
  cast : Cast r α c e b b' l l' g a
  twin : Twin e b g k₀ k₁
  win : Within r α c b b' l l' t
  inv : Inv r α c e b b' l l' g a R t
  late : Late r α c e b b' l l' g k₀ k₁ R t
  holds : ∀ β p, Led b b' l l' β p → Holds r α c e β p R t
  r0 : (plc r α c t k₀).2 = R ∧ (tgt r α c t k₀).2 = R
  r1 : (plc r α c t k₁).2 = R ∧ (tgt r α c t k₁).2 = R

/-- `Entry` at the time of `Sent`. -/
theorem entry_of_sent (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (hZ : Z = signalFor w.1.col (plc r α c s) b R g)
    (h0 : offs b' (plc r α c s l').1 < 0) : Entry r α c e b b' l l' g k₀ k₁ a R s := by
  obtain ⟨W, C, V, -⟩ := SevenLastBadInside.inv_of_sent I K M hZ h0
  exact ⟨C, twin_of C M (team_in C.D W.1 W.2), W, V, late_of_sent I K M hZ h0, fun β p hp => holds_of_sent I K M hZ h0 hp, ⟨I.r0.1, by rw [I.r0.2]; exact I.r0.1⟩, I.r1.1, by rw [I.r1.2]; exact I.r1.1⟩

/-- **`g` gets to its row or lower** in `n (2 N' + 29)` epochs after `Entry`: until then `k₀` and `k₁` rest on `R`, and `SevenLastBadInside.pair_lost_of` bounds this. -/
theorem g_down_of (E : Entry r α c e b b' l l' g k₀ k₁ a R s) (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (hN : 20 + 2 * (δ / α) ≤ N' * (δ / α))
    (hE : r.EpochsBetween (w.1.n * ((N' + (N' + 2) + 1) + (25 + 1))) s T') (hE' : r.EpochsBetween (N + 2) T' T) :
    ∃ t, s ≤ t ∧ t ≤ T' ∧ Within r α c b b' l l' t ∧ Late r α c e b b' l l' g k₀ k₁ R t ∧ (plc r α c t g).2 ≤ rowOf w.1.col R g ∧ ∀ β p, Led b b' l l' β p → Holds r α c e β p R t := by
  obtain ⟨C, Q, W, V, L0, A0, r0, r1⟩ := E
  have D := C.D
  have ne : k₁ ≠ k₀ := fun h => by have := Q.lt; rw [h] at this; exact lt_irrefl _ this
  have TT := epochs_le hE'
  by_contra hno
  have key : ∀ t, s ≤ t → t ≤ T' → (Within r α c b b' l l' t ∧ Inv r α c e b b' l l' g a R t ∧ Late r α c e b b' l l' g k₀ k₁ R t ∧ ∀ β p, Led b b' l l' β p → Holds r α c e β p R t) ∧
      ((plc r α c t k₀).2 = R ∧ (tgt r α c t k₀).2 = R) ∧ (plc r α c t k₁).2 = R ∧ (tgt r α c t k₁).2 = R := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨⟨W, V, L0, A0⟩, r0, r1⟩
    | succ q hq ih =>
      intro h
      obtain ⟨⟨W, V, L, A⟩, r0, r1⟩ := ih (by omega)
      have gu : rowOf w.1.col R g < (plc r α c q g).2 := by
        by_contra h'
        exact hno ⟨q, hq, by omega, W, L, not_lt.1 h', A⟩
      have qT : q ≤ T := by omega
      have r0' := stay_top V C K.O W qT L gu Q.h0 Q.n0 Q.h1 Q.n1 ne r0 r1.1
      have r1' := stay_top V C K.O W qT L gu Q.h1 Q.n1 Q.h0 Q.n0 ne.symm r1 r0.1
      have P : Pair r α c e R q := ⟨b, k₀, k₁, (D.lead 0).1, ⟨ne.symm, Q.same C⟩, Q.h0, Q.h1, r0, r1⟩
      have P' : Pair r α c e R (q + 1) := ⟨b, k₀, k₁, (D.lead 0).1, ⟨ne.symm, Q.same C⟩, Q.h0, Q.h1, r0', r1'⟩
      have F := facts_inv V C K.O W qT P P'
      have V' := SevenLastBadInside.inv_next V C K.O W qT P P'
      exact ⟨⟨SevenLastBadInside.win_next C K.O K.low K.hN W V' P' (epochs_earlier h hE'), V', late_next L F C W Q, fun β p hp => holds_next L F C K.O W qT hp (A β p hp)⟩, r0', r1'⟩
  obtain ⟨t, t1, t2, -, -, -, h⟩ := SevenLastBadInside.pair_lost_of K W C V ⟨b, k₀, k₁, (D.lead 0).1, ⟨ne.symm, Q.same C⟩, Q.h0, Q.h1, r0, r1⟩ hN hE hE'
  exact h ⟨b, k₀, k₁, (D.lead 0).1, ⟨ne.symm, Q.same C⟩, Q.h0, Q.h1, (key (t + 1) (by omega) (by omega)).2⟩

/-- **`g` gets to its row or lower** in `n (2 N' + 29)` epochs after `Sent`: until then `k₀` and `k₁` rest on `R`, and `SevenLastBadInside.rest_ends` bounds this. -/
theorem g_down (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (hZ : Z = signalFor w.1.col (plc r α c s) b R g)
    (h0 : offs b' (plc r α c s l').1 < 0) (hN : 20 + 2 * (δ / α) ≤ N' * (δ / α)) (hE : r.EpochsBetween (w.1.n * ((N' + (N' + 2) + 1) + (25 + 1))) s T')
    (hE' : r.EpochsBetween (N + 2) T' T) :
    ∃ t, s ≤ t ∧ t ≤ T' ∧ Within r α c b b' l l' t ∧ Late r α c e b b' l l' g k₀ k₁ R t ∧ (plc r α c t g).2 ≤ rowOf w.1.col R g ∧ ∀ β p, Led b b' l l' β p → Holds r α c e β p R t := by
  exact g_down_of (entry_of_sent I K M hZ h0) K hN hE hE'

/-- **A leader outside**, place and target, when `g` is on its row or lower: in `N + 2` epochs there is a time when all followers are on their rows or lower.  While a leader is outside, a
follower that looks stays where it is; and a height for a homecoming would need all followers at one height, not above the row of `g`. -/
theorem out_low (O : Opn r α c e b b' l l' T) (hH : SevenLooseBreak.Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (h : 0 < offs b' (plc r α c s l').1 ∧ 0 < offs b' (tgt r α c s l').1) (hg : Fol e g) (h0 : Fol e k₀) (h1 : Fol e k₁) (n1 : k₁ ≠ g) (one : ∀ f, Fol e f → f ≠ g → w.1.col f = a)
    (fall : ∀ f, Fol e f → (tgt r α c s f).2 ≤ (plc r α c s f).2 ∨
      ((rowOf w.1.col R f < (plc r α c s f).2 ∧ (plc r α c s f).2 < R) ∧ rowOf w.1.col R f < (tgt r α c s f).2 ∧ (tgt r α c s f).2 < R))
    (lo : ∀ f, Fol e f → R - 5 / 2 ≤ (plc r α c s f).2 ∧ R - 5 / 2 ≤ (tgt r α c s f).2)
    (kk : ((plc r α c s k₀).2 = R ∧ (tgt r α c s k₀).2 = R) ∨ ((plc r α c s k₁).2 ≤ rowOf w.1.col R k₁ ∧ (tgt r α c s k₁).2 ≤ rowOf w.1.col R k₁))
    (gd : (plc r α c s g).2 ≤ rowOf w.1.col R g) (hE : r.EpochsBetween (N + 2) s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ ∀ f, Fol e f → ((plc r α c t f).2 ≤ rowOf w.1.col R f ∧ (tgt r α c t f).2 ≤ rowOf w.1.col R f) ∧ R - 5 / 2 ≤ (plc r α c t f).2 ∧ R - 5 / 2 ≤ (tgt r α c t f).2 := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  by_contra hno
  -- what is kept
  let Kp : ℕ → Prop := fun t => (0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1) ∧
    (∀ f, Fol e f → ((tgt r α c t f).2 ≤ (plc r α c t f).2 ∨
      ((rowOf w.1.col R f < (plc r α c t f).2 ∧ (plc r α c t f).2 < R) ∧ rowOf w.1.col R f < (tgt r α c t f).2 ∧ (tgt r α c t f).2 < R)) ∧
      R - 5 / 2 ≤ (plc r α c t f).2 ∧ R - 5 / 2 ≤ (tgt r α c t f).2) ∧
    (((plc r α c t k₀).2 = R ∧ (tgt r α c t k₀).2 = R) ∨ ((plc r α c t k₁).2 ≤ rowOf w.1.col R k₁ ∧ (tgt r α c t k₁).2 ≤ rowOf w.1.col R k₁)) ∧ (plc r α c t g).2 ≤ rowOf w.1.col R g
  have tgd : ∀ {t f}, Kp t → Fol e f → (plc r α c t f).2 ≤ rowOf w.1.col R f → (tgt r α c t f).2 ≤ rowOf w.1.col R f := fun {t f} hK hf h => by
    rcases (hK.2.1 f hf).1 with h1 | ⟨⟨h1, -⟩, -⟩
    · exact h1.trans h
    · exact absurd h (not_le.2 h1)
  have nohome : ∀ t, s ≤ t → t ≤ T → Kp t → ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro t t1 t2 hK ⟨H', hH'⟩
    have hh : ∀ f, Fol e f → (plc r α c t f).2 = H' := fun f hf => hH'.1 f ((fol_iff D.n5 (D.cells t)).1 hf)
    have g1 := hK.2.2.2
    rw [hh g hg] at g1
    have g2 := rowOf_le w.1.col R g
    have k1 : H' ≤ rowOf w.1.col R k₁ := by
      rcases hK.2.2.1 with ⟨h2, -⟩ | ⟨h2, -⟩
      · rw [hh k₀ h0] at h2; linarith
      · rwa [hh k₁ h1] at h2
    refine hno ⟨t, t1, t2, fun f hf => ?_⟩
    have h3 : (plc r α c t f).2 ≤ rowOf w.1.col R f := by
      rw [hh f hf]
      by_cases fg : f = g
      · rw [fg]; exact g1
      · unfold rowOf at k1 ⊢; rw [one f hf fg]; rwa [one k₁ h1 n1] at k1
    exact ⟨⟨h3, tgd hK hf h3⟩, (hK.2.1 f hf).2⟩
  have key : ∀ t, s ≤ t → t ≤ T → Kp t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨h, fun f hf => ⟨fall f hf, lo f hf⟩, kk, gd⟩
    | succ t ht ih =>
      intro hT
      have hK := ih (by omega)
      have hK' := hK
      obtain ⟨⟨i1, i2⟩, i3, i4, i5⟩ := hK'
      -- a follower: a part of its way, or it stays
      have step : ∀ f, Fol e f → (∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ (plc r α c (t + 1) f).2 = (plc r α c t f).2 + γ * ((tgt r α c t f).2 - (plc r α c t f).2) ∧
          (tgt r α c (t + 1) f).2 = (tgt r α c t f).2) ∨ ((plc r α c (t + 1) f).2 = (plc r α c t f).2 ∧ (tgt r α c (t + 1) f).2 = (plc r α c t f).2) := fun f hf => by
        rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT'⟩
        · exact .inl ⟨γ, b0, b1, by rw [e1]; rfl, by rw [e2]⟩
        · exact .inr ⟨by rw [e2], by rw [SevenLastMono.out_stay O (by omega) ((fol_iff D.n5 (D.cells t)).1 hf) hT' (D.lead' t) i1]⟩
      have down : ∀ f, Fol e f → (plc r α c t f).2 ≤ rowOf w.1.col R f → (plc r α c (t + 1) f).2 ≤ rowOf w.1.col R f ∧ (tgt r α c (t + 1) f).2 ≤ rowOf w.1.col R f := fun f hf h => by
        have h' := tgd hK hf h
        rcases step f hf with ⟨γ, b0, b1, e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]; exact ⟨mix_le b0 b1 h h', h'⟩
        · rw [e1, e2]; exact ⟨h, h⟩
      refine ⟨?_, fun f hf => ?_, ?_, (down g hg i5).1⟩
      · rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
        · rw [e2, e1, SevenOver.part_fst, SevenReturns.offs_mix D.b0']
          have := mix_lt b0 b1 (neg_neg_of_pos i1) (neg_neg_of_pos i2)
          exact ⟨by linarith, i2⟩
        · rw [e2]
          exact ⟨i1, (lt_min (by norm_num) i1).trans_le (D.bad_mono hl ⟨nohome t ht (by omega) hK, SevenMixed.out_not_snd (D.lead' t) i1 D.b0' l'⟩).1⟩
      · obtain ⟨q1, q2, q3⟩ := i3 f hf
        rcases step f hf with ⟨γ, b0, b1, e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]
          refine ⟨?_, mix_ge b0 b1 q2 q3, q3⟩
          rcases q1 with q1 | ⟨⟨c1, c2⟩, c3, c4⟩
          · exact .inl (mix_ge b0 b1 q1 le_rfl)
          · have := mix_lt b0 b1 (neg_lt_neg c1) (neg_lt_neg c3)
            exact .inr ⟨⟨by linarith, mix_lt b0 b1 c2 c4⟩, c3, c4⟩
        · rw [e1, e2]; exact ⟨.inl le_rfl, q2, q2⟩
      · rcases i4 with ⟨c1, c2⟩ | ⟨c1, -⟩
        · left
          rcases step k₀ h0 with ⟨γ, b0, b1, e1, e2⟩ | ⟨e1, e2⟩
          · rw [e1, e2, c1, c2]; exact ⟨by ring, rfl⟩
          · rw [e1, e2]; exact ⟨c1, c1⟩
        · exact .inr (down k₁ h1 c1)
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  exact O.outside_end hB hR (N := N) h (fun t h1 h2 => nohome t h1 h2 (key t h1 h2)) (by linarith) hE

/-- **All followers down and the leaders high, or a leader outside.**  In `2 n (2 N' + 29)` epochs after `Entry` there is a time `t` of one of two kinds.  Either no
leader is outside, place and target of every follower are on its row or lower and at most `5/2` below `R`, and place and target of both leaders are from `R - 1/3` to `R`; or a leader is
outside, place and target, `Late` holds and `g` is on its row or lower.  No hypothesis on the stretch. -/
theorem down_high_of (E : Entry r α c e b b' l l' g k₀ k₁ a R s) (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (hN : 20 + 2 * (δ / α) ≤ N' * (δ / α))
    (hE : r.EpochsBetween (w.1.n * ((N' + (N' + 2) + 1) + (25 + 1)) + w.1.n * ((N' + (N' + 2) + 1) + (25 + 1))) s T') (hE' : r.EpochsBetween (N + 2) T' T) :
    ∃ t, s ≤ t ∧ t ≤ T' ∧ ((Within r α c b b' l l' t ∧
        (∀ f, Fol e f → ((plc r α c t f).2 ≤ rowOf w.1.col R f ∧ (tgt r α c t f).2 ≤ rowOf w.1.col R f) ∧ R - 5 / 2 ≤ (plc r α c t f).2 ∧ R - 5 / 2 ≤ (tgt r α c t f).2) ∧
        ∀ p, p = l ∨ p = l' → (R - 1 / 3 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ R) ∧ R - 1 / 3 ≤ (tgt r α c t p).2 ∧ (tgt r α c t p).2 ≤ R) ∨
      (((0 < offs b (plc r α c t l).1 ∧ 0 < offs b (tgt r α c t l).1) ∨ (0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1)) ∧
        Late r α c e b b' l l' g k₀ k₁ R t ∧ (plc r α c t g).2 ≤ rowOf w.1.col R g)) := by
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have l1 := epochs_le E₁
  have l2 := epochs_le E₂
  have l3 := epochs_le hE'
  obtain ⟨t₀, s1, s2, W₀, L₀, gd₀, A₀⟩ := g_down_of E K hN E₁ (epochs_earlier l2 hE')
  have C := E.cast
  have D := C.D
  have Q := E.twin
  by_contra hno
  have live : ∀ {t}, s ≤ t → t ≤ T' → Within r α c b b' l l' t → Late r α c e b b' l l' g k₀ k₁ R t → (∀ β p, Led b b' l l' β p → Holds r α c e β p R t) →
      ∃ f, Fol e f ∧ rowOf w.1.col R f < (plc r α c t f).2 := fun {t} t1 t2 W L A => by
    by_contra h
    have dn : ∀ f, Fol e f → (plc r α c t f).2 ≤ rowOf w.1.col R f := fun f hf => not_lt.1 fun h' => h ⟨f, hf, h'⟩
    have hi : ∀ β p, Led b b' l l' β p → (R - 1 / 3 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ R) ∧ R - 1 / 3 ≤ (tgt r α c t p).2 ∧ (tgt r α c t p).2 ≤ R := fun β p hp => by
      obtain ⟨h1, h2⟩ := (A β p hp).high C W (hp.lead D t).1 dn
      have y := (L.y β p hp).1
      exact ⟨⟨h1, y.1.2⟩, h2, y.2.2⟩
    refine hno ⟨t, t1, t2, .inl ⟨W, fun f hf => ?_, fun p hp => ?_⟩⟩
    · have h2 := L.lo f hf
      refine ⟨⟨dn f hf, ?_⟩, h2.1.1, h2.2.1⟩
      rcases L.fall f hf with h3 | ⟨⟨h3, -⟩, -⟩ | ⟨-, h3, -⟩
      · exact h3.trans (dn f hf)
      · exact absurd (dn f hf) (not_le.2 h3)
      · linarith [dn f hf, rowOf_le w.1.col R f]
    · rcases hp with rfl | rfl
      · exact hi b p (.inl ⟨rfl, rfl⟩)
      · exact hi b' p (.inr ⟨rfl, rfl⟩)
  have key : ∀ t, t₀ ≤ t → t ≤ T' → Within r α c b b' l l' t ∧ Late r α c e b b' l l' g k₀ k₁ R t ∧ (plc r α c t g).2 ≤ rowOf w.1.col R g ∧ ∀ β p, Led b b' l l' β p → Holds r α c e β p R t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨W₀, L₀, gd₀, A₀⟩
    | succ q hq ih =>
      intro h
      obtain ⟨W, L, gd, A⟩ := ih (by omega)
      have qT : q ≤ T := by omega
      have F := L.facts C K.O W qT Q gd (live (by omega) (by omega) W L A)
      have L' := late_next L F C W Q
      have gd' := (down_step L F C C.hg.1 gd).1
      have out : ∀ {β p}, Led b b' l l' β p → offs β (plc r α c q p).1 ≤ 0 → ¬ offs β (plc r α c (q + 1) p).1 ≤ 0 →
          0 < offs β (plc r α c (q + 1) p).1 ∧ 0 < offs β (tgt r α c (q + 1) p).1 := fun {β p} hp h1 h2 => by
        obtain ⟨v, v1, v2, v3⟩ := SevenLastInside.first_outside (s := q) D (hp.b0 D) h1 (Nat.le_succ q) (not_le.1 h2)
        obtain rfl : v = q + 1 := by
          rcases Nat.lt_or_ge v (q + 1) with h | h
          · obtain rfl : v = q := by omega
            exact absurd v3.1 (not_lt.2 h1)
          · omega
        exact v3
      refine ⟨⟨?_, ?_⟩, L', gd', fun β p hp => holds_next L F C K.O W qT hp (A β p hp)⟩
      · by_contra hn
        exact hno ⟨q + 1, by omega, h, .inr ⟨.inl (out (.inl ⟨rfl, rfl⟩) W.1 hn), L', gd'⟩⟩
      · by_contra hn
        exact hno ⟨q + 1, by omega, h, .inr ⟨.inr (out (.inr ⟨rfl, rfl⟩) W.2 hn), L', gd'⟩⟩
  exact Tail.ends (a := a) (s := T₁) (T := T') ⟨C, SevenLastInside.opn_mono K.O l3, Q, fun t h1 h2 => (key t (by omega) h2).2.1, fun t h1 h2 => (key t (by omega) h2).1,
    fun t h1 h2 => (key t (by omega) h2).2.2.1, fun t h1 h2 => by obtain ⟨W, L, -, A⟩ := key t (by omega) h2; exact live (by omega) h2 W L A⟩ hN E₂

/-- **All followers down and the leaders high, or a leader outside**, after `Sent` with `l'` strictly inside: `down_high_of`.  No hypothesis on the stretch. -/
theorem down_high (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (hZ : Z = signalFor w.1.col (plc r α c s) b R g)
    (h0 : offs b' (plc r α c s l').1 < 0) (hN : 20 + 2 * (δ / α) ≤ N' * (δ / α))
    (hE : r.EpochsBetween (w.1.n * ((N' + (N' + 2) + 1) + (25 + 1)) + w.1.n * ((N' + (N' + 2) + 1) + (25 + 1))) s T') (hE' : r.EpochsBetween (N + 2) T' T) :
    ∃ t, s ≤ t ∧ t ≤ T' ∧ ((Within r α c b b' l l' t ∧
        (∀ f, Fol e f → ((plc r α c t f).2 ≤ rowOf w.1.col R f ∧ (tgt r α c t f).2 ≤ rowOf w.1.col R f) ∧ R - 5 / 2 ≤ (plc r α c t f).2 ∧ R - 5 / 2 ≤ (tgt r α c t f).2) ∧
        ∀ p, p = l ∨ p = l' → (R - 1 / 3 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ R) ∧ R - 1 / 3 ≤ (tgt r α c t p).2 ∧ (tgt r α c t p).2 ≤ R) ∨
      (((0 < offs b (plc r α c t l).1 ∧ 0 < offs b (tgt r α c t l).1) ∨ (0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1)) ∧
        Late r α c e b b' l l' g k₀ k₁ R t ∧ (plc r α c t g).2 ≤ rowOf w.1.col R g)) := by
  exact down_high_of (entry_of_sent I K M hZ h0) K hN hE hE'

/-- **After `Sent` with `l'` strictly inside all followers get to their rows or lower, or the start is over.**  In `2 n (2 N' + 29) + N + 2` epochs after `s`, if the run is still open,
there is a time at which place and target of every follower are on its row or lower, and at most `5/2` below `R`.  No hypothesis on the stretch. -/
theorem all_down (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (hZ : Z = signalFor w.1.col (plc r α c s) b R g)
    (h0 : offs b' (plc r α c s l').1 < 0) (hN : 20 + 2 * (δ / α) ≤ N' * (δ / α))
    (hE : r.EpochsBetween (w.1.n * ((N' + (N' + 2) + 1) + (25 + 1)) + w.1.n * ((N' + (N' + 2) + 1) + (25 + 1))) s T') (hE' : r.EpochsBetween (N + 2) T' T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ ∀ f, Fol e f → ((plc r α c t f).2 ≤ rowOf w.1.col R f ∧ (tgt r α c t f).2 ≤ rowOf w.1.col R f) ∧ R - 5 / 2 ≤ (plc r α c t f).2 ∧ R - 5 / 2 ≤ (tgt r α c t f).2 := by
  obtain ⟨-, C, -, -⟩ := SevenLastBadInside.inv_of_sent I K M hZ h0
  have D := C.D
  have l3 := epochs_le hE'
  obtain ⟨t, t1, t2, ⟨-, h, -⟩ | ⟨ho, L, gd⟩⟩ := down_high I K M hZ h0 hN hE hE'
  · exact ⟨t, t1, by omega, h⟩
  have Q := twin_of C M (team_in D (SevenLastBadInside.inv_of_sent I K M hZ h0).1.1 (SevenLastBadInside.inv_of_sent I K M hZ h0).1.2)
  have hE₃ : r.EpochsBetween (N + 2) t T := epochs_earlier t2 hE'
  have lo : ∀ f, Fol e f → R - 5 / 2 ≤ (plc r α c t f).2 ∧ R - 5 / 2 ≤ (tgt r α c t f).2 := fun f hf => ⟨(L.lo f hf).1.1, (L.lo f hf).2.1⟩
  have fl : ∀ f, Fol e f → (tgt r α c t f).2 ≤ (plc r α c t f).2 ∨
      ((rowOf w.1.col R f < (plc r α c t f).2 ∧ (plc r α c t f).2 < R) ∧ rowOf w.1.col R f < (tgt r α c t f).2 ∧ (tgt r α c t f).2 < R) := fun f hf => by
    rcases L.fall f hf with h | h | ⟨rfl, h, -⟩
    · exact .inl h
    · exact .inr h
    · linarith [rowOf_le w.1.col R f]
  rcases ho with ho | ho
  · obtain ⟨v, v1, v2, h⟩ := out_low K.O.symm K.low.symm K.hN ho C.hg.1 Q.h0.1 Q.h1.1 Q.n1 C.one fl lo L.kk gd hE₃
    exact ⟨v, by omega, v2, h⟩
  · obtain ⟨v, v1, v2, h⟩ := out_low K.O K.low K.hN ho C.hg.1 Q.h0.1 Q.h1.1 Q.n1 C.one fl lo L.kk gd hE₃
    exact ⟨v, by omega, v2, h⟩

end SevenLastPairLost
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
