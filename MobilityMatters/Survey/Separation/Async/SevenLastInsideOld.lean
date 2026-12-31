module

public import MobilityMatters.Survey.Separation.Async.SevenLastCrossOld
public import MobilityMatters.Survey.Separation.Async.SevenLastAloneHigh

@[expose] public section

/-!
# Even teams, a last step while a leader is strictly inside: case A1 is closed

Hub task 7728, after 7723 (`SevenLastCrossOld.lean`) and `SevenLastAloneHigh.lean`.  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for
robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  Even teams with `n ≥ 8`; `n = 6` is not
treated.

At the first last step `t`, `SevenLastAloneHigh.over_or_left_high` leaves the cases A1, A2.1, B, C and D, and `SevenLastCrossOld.over_or_left_old` leaves A, B and C.  **Case A1**: some leader is strictly inside, with
its target on its base column, and at most one follower has an old target.

## Results

1. **Case A1: the start is over in time** (`over_of_inside`), from `LooseOrder` at `t` alone.  `OldRooted` is not needed.
2. **A last step with a leader `l'` strictly inside is `Midway`** (`midway_of_step`), in A1 and in B: all followers are exactly on their rows, no follower has the colour of a leader, `l'` is on a signal ray of the same
   level, and no follower is called at `t` (`Midway.no_call`).
3. **The reduction** (`over_or_left_inside`): from `OldRooted` the start is over in time, or the first last step is `OldLeft` and A2.1, B, or a state with two old follower targets.  A1 and D are gone.
4. **Which old targets `OldRooted` allows** (`call_of_old`, more than `SevenLastCrossOld.look_of_old`): each old target of a follower at `t` was given by a call after the root, at a time when some leader was off its base
   column.  By itself this excludes nothing in A1 or B; A1 is closed without it, and B stays open.

## Why

* **The view is final.**  A leader `l` that gets a new target on its base column sees a final phase (`SevenLastAlone.final_of_step`).  If `l'` is strictly inside, the final phase allows this only on a signal ray, with all
  followers exactly on their rows.  Then `l` moves only if some leader has a colour that no follower has, and then no follower has the colour of a leader (`SevenHaltSix.absent_both`).
* **The way home calls nobody.**  `l'` is in the disc of radius `1/3` about `(b', X)`, and `HalfKept` puts its target at `X - 1/3` or higher.  So the way stays inside the circle of the signal points
  (`calm_to`).  The level is fixed by another follower of the same half, which needs `n ≥ 8` (`stay_inside`).
* **Meanwhile the other leader does not go inside** (`Landing.rim_next`): a good view while `l'` is strictly inside is final (`final_inside`).
* **After the landing** (`over_of_landed`) no leader is inside, all followers but `f` rest on their rows, and `f` has an old target below its row or none.  No target: `SevenLastAloneRest.over_of_quietRows`.  Less than `3/4` below:
  `SevenLastPlain.Knot`.  Further below, with two colours beside `f`: `SevenLastFalls.Around`; with one colour: `SevenLastAloneRest.Ward`.  These cores need the leaders on their base columns or outside only.

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders.  *Bounds* are `hF : IsFrame`, `hH : Low` (in the frame each leader is at most `H` above each follower), `hN` and `hJ`
(lower bounds for `N`, `J`).  *Open* is `O : Opn` (`D`, a frame, not over up to `T`), `hB0`, `hR` (`Rel` with `B` up to `T`), and `hN` for `B`.  *Epochs* is `hE`.
*View* is `h : Team`, `hc : Cells`, `ho` (`n` even) for one configuration `x`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_inside`** | `D`, `8 ≤ n`, Bounds, `K : LooseOrder` at `t`, `St : LastStep` at `t`, `hq`, `hin`, `home` (a leader is strictly inside, its target on its base column), `one` (at most one old follower target), Epochs: `1 + aloneEpochs` from `t` | PROVED, over time |
| `over_of_insideStep` | the same, for the leader `l'` | PROVED, over time |
| **`over_or_left_inside`** | `D`, `8 ≤ n`, Bounds, `K : OldRooted` at `s`, Epochs: `insideEpochs` from `s` | PROVED, over time; what is left is OPEN |
| **`start_left_inside`** | `D`, `8 ≤ n`, Bounds, `W` (no leader outside at time 0), Epochs from 0 | PROVED, over time; the same is left |
| **`midway_of_step`** | `D`, `6 ≤ n`, `St : LastStep` at `t`, `hin` (`l'` strictly inside at `t`) | PROVED, one step |
| `Midway.no_call`, `Midway.high` | `M : Midway`; for `no_call` also `D`, `8 ≤ n`, `hin` | PROVED, one step |
| `call_of_old` | `D`, `K : OldRooted` at `s`, `first` (no last step from `s` to `t`, `t` not counted), `s ≤ t`, `hi` (`i` is a follower), `old` (its target is not its place at `t`) | PROVED, over time |
| `over_of_landed` | `D`, `6 ≤ n`, Bounds, `ab : Absent`, `tm` (`Team` at some time `s`), `R`, `R'` (`Rim` for both leaders), `L : Loose`, `hf` (`f` is a follower), `rest` (the others rest on their rows under `X`), `low` (`f` is not above its row), `dp` (its target is at most `κ + 1/2` below its row), Epochs: `aloneEpochs` from `t` | PROVED, over time |
| `Landing.lands` | Open, `8 ≤ n`, `E` (an epoch from `t` to `u`), `hE` (`N + 3` epochs from `u`), `rows` (the places `x₀` are on the rows), `hf`, `hz`, `hz2` (the target `z` is on the base column, at `X - 1/3` or higher), `S : Landing` at `t` | PROVED, over time |
| `Landing.next` | Open, `8 ≤ n`, `hE` (`N + 3` epochs from `t + 1`), `rows`, `hf`, `hz`, `hz2`, `S : Landing`, `hin` | PROVED, one step |
| `Landing.rim_next` | `O : Opn`, `8 ≤ n`, `t ≤ T`, `rows`, `S : Landing`, `hin` | PROVED, one step |
| `out_still` | `O : Opn`, `t ≤ T`, `hi` (`i` is a follower), `hT` (its look), `hp`, `h3` (a leader is outside) | PROVED, one step |
| `high_of_half` | `b' ≠ 0`, `K : HalfKept`, `rows` (all followers on their rows), `hin`, `high` (the place of `l'` is at `X - 1/3` or higher), `home` | PROVED, one state |
| `tgt_fst` | `D`, `hi` (`i` is a follower) | PROVED, one state |
| `final_inside` | View, `8 ≤ n`, `hp`, `h0` (`p` on its base column), `hq`, `hin` (`q` strictly inside), `high`, `rows` (the followers beside `f` on their rows), `low` (`f` not above its row), `hS : Snd` | PROVED, one view |
| `stay_inside` | View, `8 ≤ n`, `hW` (no `WaitX`), `hq`, `hin`, `high`, `quiet`, `out` (no other leader inside), `rows`, `low`, `hi`, `hT` (the look of the follower `i`) | PROVED, one view |
| `ray_of_final`, `ray_of_reach` | View, `hp`, `hq`, `hin`, and `hI : InFinal` or `R : Reach` | PROVED, one view |
| `lone_of_step` | View, `6 ≤ n`, `hp`, `h0`, `hin` (no leader outside), `rows` (all followers on their rows), `ha`, `hI : InFinal`, `hT` (the look), `hz` (a new target) | PROVED, one view |
| `calm_to` | `b ≠ 0`, `hq` (a quiet point), `hin`, `disc` (in the disc), `hz`, `hy` (the end is on the base column, at `X - 1/3` or higher) | PROVED, geometry |
| `row_under` | none | PROVED |
| `Midway`, `Landing`, `InsideLeft`, `insideEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **Case B**: a leader has its target off its base column at the last step.  If one leader is strictly inside, `Midway` holds, but its target can be another point inside, or outside, and several followers can
  have old targets.  If both are on their base columns or outside, nothing new is proved.  No run is given that is not over.
* **Case A2.1** (hub task 7727) and **case C** (hub task 7713).  In the third case of `over_or_left_inside` the two old targets can also belong to a last step of a leader (case A of `OldLeft`), also with a leader strictly inside.
* A `LooseOrder` that is not `OldRooted`: `over_of_inside` covers its case A1, but `over_or_left_inside` does not apply.
* After a last step: nothing is said about a run that goes on from a case that is left.
* A start with a leader outside, and a first frame reached with old targets of the rules that act before a frame.
* `n = 6`; odd teams; the correctness of the whole program and the headline row.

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

namespace SevenLastInsideOld

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Duo Turn Snd)
open SevenReturns (offs_mix)
open SevenRowGroups (ne_zero offs_base sg Fol colOf at_col fol_iff quiet_ray sig_point part_zero)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn Rel)
open SevenLoosePending (team_le HalfKept)
open SevenLooseInner (LastStep LooseOrder row_ex)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseReturn (Loose LastRise)
open SevenOver (HomeX WaitX part_fst part_snd)
open SevenLastFalls (gap_eq TwoBeside)
open SevenHaltSix (Rim rim_base base_of_offs reads_of_final reads_eq foll_ne)
open SevenLastPending (Present)
open SevenLastAlone (Absent absentEpochs aloneEpochs)
open SevenLastAloneRest (look_first same_fst over_of_quietRows)
open SevenLastAloneHigh (over_or_left_high)
open SevenLastCross (half_other)
open SevenLastCrossOld (OldRooted OldLeft over_or_left_old)
open SevenSeenService (halfOf mem_half)

/-! ## One view -/

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β ρ X : ℝ} {p q f i : Fin n} {z : ℝ × ℝ}

theorem row_under (X : ℝ) (col : Fin n → Fin m) (i : Fin n) : rowOf col X i ≤ X - 3 / 2 := by
  have h : (1 : ℝ) ≤ rk (palette col) (col i) := by exact_mod_cast rk_pos (mem_palette col i)
  show X - ((rk (palette col) (col i) : ℝ) + 1 / 2) ≤ _
  linarith

/-- **The way onto the base column stays among the quiet points**: it starts in the closed disc of radius `1/3` about `(b, X)`, inside and not above `X`, at a quiet point, and ends on the base
column not lower than `X - 1/3`. -/
theorem calm_to (hb : b ≠ 0) {y : ℝ × ℝ} (hq : SevenRowGroups.Quiet e col b X y) (hin : offs b y.1 < 0) (disc : (offs b y.1) ^ 2 + (X - y.2) ^ 2 ≤ 1 / 9)
    (hz : z.1 = b) (hy : X - 1 / 3 ≤ z.2) : SevenRowGroups.Calm e col b X y z := by
  intro γ g0 g1
  rcases g0.eq_or_lt with rfl | g0
  · rw [part_zero]; exact hq
  have e1 : offs b (partWay y z γ).1 = (1 - γ) * offs b y.1 := by
    rw [part_fst, offs_mix hb, hz, offs_base hb]; ring
  rcases g1.eq_or_lt with rfl | g1
  · exact .inl (by rw [e1]; simp)
  by_cases h : X < (partWay y z γ).2
  · exact .inr (.inl h)
  refine .inr (.inr (.inr (.inl ?_)))
  rw [e1]
  rw [part_snd] at h ⊢
  rw [not_lt] at h
  have h1 : X - (y.2 + γ * (z.2 - y.2)) ≤ (1 - γ) * (X - y.2) + γ * (1 / 3) := by nlinarith
  have h2 : (X - (y.2 + γ * (z.2 - y.2))) ^ 2 ≤ ((1 - γ) * (X - y.2) + γ * (1 / 3)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h3 : 0 < γ * (1 - γ) * ((offs b y.1) ^ 2 + (X - y.2 - 1 / 3) ^ 2) :=
    mul_pos (mul_pos g0 (by linarith)) (by have := sq_pos_of_neg hin; positivity)
  have h4 : ((1 - γ) * offs b y.1) ^ 2 + ((1 - γ) * (X - y.2) + γ * (1 / 3)) ^ 2 =
      (1 - γ) * ((offs b y.1) ^ 2 + (X - y.2) ^ 2) + γ / 9 - γ * (1 - γ) * ((offs b y.1) ^ 2 + (X - y.2 - 1 / 3) ^ 2) := by ring
  have h5 := mul_le_mul_of_nonneg_left disc (by linarith : (0 : ℝ) ≤ 1 - γ)
  linarith

/-- **A leader strictly inside that is seen in a final view, or in a service, is on a signal ray.** -/
theorem ray_of_reach (h : Team x col e) (hc : Cells x e) (ho : ¬ Odd n) (hq : Leads x b' q) (hin : offs b' (x q).1 < 0) {a : Fin m} (hp : Leads x b p)
    (R : Reach n (palette col) (seenBy col x p a) b' X (x q)) :
    SevenRowGroups.Quiet e col b' X (x q) ∧ (offs b' (x q).1) ^ 2 + (X - (x q).2) ^ 2 ≤ 1 / 9 ∧ (x q).2 ≤ X := by
  have hb0 := ne_zero h.n5 ho hq.1
  rcases R with R | ⟨z, hz, hzF, hzO, ⟨s, s0, s1, e1, e2⟩, -⟩
  · rw [R, offs_base hb0] at hin; exact absurd hin (lt_irrefl _)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
  have hzF : Foll n (x j).1 := hzF
  have hzO : Own b' (x j).1 := hzO
  have hj := (fol_iff h.n5 hc).2 (inner_of h hzF)
  have ec := at_col h.n5 hc hj
  have es : sigOf n (palette col) b' X (x j, if j = p then a else col j) = sg e col b' X j := by
    rw [ite_eq_right (ne_of h hzF hp)]
    show sig n _ b' X (x j).1 _ = _
    rw [ec]; rfl
  rw [es] at e1 e2
  rw [ec] at hzO
  have ew : x q = partWay (b', X) (sg e col b' X j) s := Prod.ext (by rw [part_fst]; linarith) (by rw [part_snd]; linarith)
  obtain ⟨k1, k2⟩ := quiet_ray (col := col) (Ξ := X) h.n5 ho hq.1 hj hzO s0 s1
  obtain ⟨-, k3, -, -⟩ := SevenRowGroups.sg_point (col := col) (Ξ := X) h.n5 ho hq.1 hj hzO
  rw [← ew] at k1 k2
  refine ⟨k1, by rw [k2]; nlinarith, ?_⟩
  nlinarith [mul_nonneg s0 (sub_nonneg.2 k3.le)]

/-- **A good view of the leader `p` on its base column while the other leader `q` is strictly inside is a final view.**  The followers beside `f` are on their rows under `X`, `f` is on its row or
lower, and `q` is not lower than `X - 1/3`. -/
theorem final_inside (h : Team x col e) (hc : Cells x e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hp : Leads x b p) (h0 : (x p).1 = b) (hq : Leads x b' q) (hin : offs b' (x q).1 < 0)
    (high : X - 1 / 3 ≤ (x q).2) (rows : ∀ i, i ≠ f → Foll n (x i).1 → gap col x X i = 0) (low : Foll n (x f).1 → gap col x X f ≤ 0) (hS : Snd col x p) :
    ∃ a ∈ palette col, ∃ X', InFinal n (palette col) (seenBy col x p a) X' := by
  obtain ⟨a, ha, -, X', hX | hX⟩ := id hS
  swap
  · exact ⟨a, ha, X', hX⟩
  refine ⟨a, ha, X', ?_⟩
  have mem : ∀ j, (x j, if j = p then a else col j) ∈ seenBy col x p a := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hqX := (ray_of_reach h hc ho hq hin hp (hX.2.2 b' hq.1 _ (mem q) hq.2)).2.2
  have le : ∀ j, Foll n (x j).1 → (x j).2 ≤ rowOf col X j := fun j hj => by
    have : gap col x X j ≤ 0 := by
      by_cases hjf : j = f
      · rw [hjf]; exact low (hjf ▸ hj)
      · exact (rows j hjf hj).le
    unfold gap at this; linarith
  have rr : ∀ Y j, rowOf col Y j = Y - (rk (palette col) (col j) + 1 / 2) := fun _ _ => rfl
  -- a follower of the half of `p` fixes the level
  obtain ⟨j, hj, jf, -⟩ := half_other h ho n8 hp.1 f f
  obtain ⟨j1, j2⟩ := mem_half.1 hj
  have eX : X' = X := by
    have g0 : (x j).2 - rowOf col X j = 0 := rows j jf j1
    have hlow := row_under X col j
    rcases hX.2.1 _ (mem j) j1 with (h1 | h1) | ⟨β, hβ, hβo, -, z, hz, hzw, hzs⟩
    · have h1 : (x j).2 = X' := h1
      linarith
    · have h1 : (x j).2 = row X' (rk (palette col) (if j = p then a else col j)) := h1
      rw [ite_eq_right (ne_of h j1 hp)] at h1
      have h1 : (x j).2 = rowOf col X' j := h1
      rw [rr] at h1 g0; linarith
    · exfalso
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      have hβo : Own β (x j).1 := hβo
      obtain rfl := own_unique hβ hp.1 (h.onCol j1) hβo j2
      obtain rfl := Settle.lead_one h.n5 hc ⟨hβ, hzw⟩ hp
      have k := (sig_point (κ := (palette col).card) (Ξ := X') (k := rk (palette col) (if j = i then a else col j)) h.n5 ho hβ (h.onCol j1) hβo j1
        (rk_pos (by rw [ite_eq_right (ne_of h j1 hp)]; exact mem_palette col j)) (rk_le _ _)).1
      have hzs : x i = sig n (palette col).card β X' (x j).1 (rk (palette col) (if j = i then a else col j)) := hzs
      rw [← hzs, h0, offs_base (ne_zero h.n5 ho hβ)] at k
      exact lt_irrefl _ k
  subst eX
  have right : ∀ z ∈ seenBy col x p a, Foll n z.1.1 → Right (palette col) X' z := by
    intro z hz hF
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    have hF : Foll n (x i).1 := hF
    have l1 := le i hF
    have l2 := row_under X' col i
    rcases hX.2.1 _ (mem i) hF with (h1 | h1) | ⟨-, -, -, ⟨h1, h2⟩, -⟩
    · have h1 : (x i).2 = X' := h1
      linarith
    · exact h1
    · have h1 : row X' (rk (palette col) (if i = p then a else col i)) < (x i).2 := h1
      rw [ite_eq_right (ne_of h hF hp)] at h1
      exact absurd l1 (not_le.2 h1)
  have zero : ∀ z ∈ seenBy col x p a, Foll n z.1.1 → off (palette col) X' z = 0 := fun z hz hF => sub_eq_zero.2 (right z hz hF)
  exact ⟨fun z hz hF => ⟨by rw [zero z hz hF, abs_zero]; norm_num, fun h1 => absurd (zero z hz hF) h1⟩,
    fun β hβ z hz hw => .inr (.inr (.inr ⟨right, .inl (hX.2.2 β hβ z hz hw)⟩))⟩

/-- **Nobody is called while the leader `q` passes**: it is strictly inside at a quiet point under `X`, not lower than `X - 1/3`; the other leader is on its base column or outside; the followers beside
`f` are on their rows under `X`, and `f` is on its row or lower. -/
theorem stay_inside (h : Team x col e) (hc : Cells x e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hW : ¬ ∃ H, WaitX x H) (hq : Leads x b' q) (hin : offs b' (x q).1 < 0)
    (high : X - 1 / 3 ≤ (x q).2) (quiet : SevenRowGroups.Quiet e col b' X (x q)) (out : ∀ β p, Leads x β p → p ≠ q → 0 ≤ offs β (x p).1)
    (rows : ∀ i, i ≠ f → Foll n (x i).1 → gap col x X i = 0) (low : Foll n (x f).1 → gap col x X f ≤ 0) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) :
    z.2 = (x i).2 := by
  have hH : ¬ ∃ H, HomeX x H := fun ⟨H, _, hH, _⟩ => absurd (hH b' q hq).1.1 (not_le.2 hin)
  rcases SevenSeenService.foll_look h hW hH hi hT with rfl | home | ⟨β, l, hl, hio, Y, k, k1, k2, hs, hg, -, z1, z2⟩
  · rfl
  · rw [home b' q hq, offs_base (ne_zero h.n5 ho hq.1)] at hin; exact absurd hin (lt_irrefl _)
  obtain ⟨s1, s2, -, -⟩ := sig_point (κ := (palette col).card) (Ξ := Y) h.n5 ho hl.1 (h.onCol hi) hio hi k1 k2
  rw [← hs] at s1 s2
  obtain rfl : l = q := by_contra fun hne => absurd (out β l hl hne) (not_le.2 s1)
  obtain rfl : β = b' := wide_unique h.n5 hl.1 hq.1 hl.2 hq.2
  have hj := (fol_iff h.n5 hc).2 (inner_of h hi)
  have ec := at_col h.n5 hc hj
  obtain ⟨j, hj', ji, jf⟩ := half_other h ho n8 hq.1 i f
  obtain ⟨j1, j2⟩ := mem_half.1 hj'
  have g0 : (x j).2 - rowOf col X j = 0 := rows j jf j1
  have eY : Y = X := by
    rcases hg j j1 j2 ji with h1 | h1
    · have := row_under X col j
      linarith
    · have e1 : rowOf col Y j = Y - (rk (palette col) (col j) + 1 / 2) := rfl
      have e2 : rowOf col X j = X - (rk (palette col) (col j) + 1 / 2) := rfl
      linarith
  subst eY
  rw [hs, ec] at quiet
  rw [ec] at hio
  have ek := quiet.right h.n5 ho hq.1 hj hio k1 k2
  subst ek
  have z1 : rowOf col Y i ≤ z.2 := z1
  have : gap col x Y i ≤ 0 := by
    by_cases hif : i = f
    · rw [hif]; exact low (hif ▸ hi)
    · exact (rows i hif hi).le
  unfold gap at this
  linarith

end view

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' ρ X Y : ℝ} {p q : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **A final view with the leader `q` strictly inside**: all followers are exactly on their rows, and `q` is on a signal ray of the level. -/
theorem ray_of_final (h : Team x col e) (hc : Cells x e) (ho : ¬ Odd n) (hp : Leads x b p) (hq : Leads x b' q) (hin : offs b' (x q).1 < 0)
    (hI : InFinal n (palette col) (seenBy col x p a) X) :
    (∀ i, Foll n (x i).1 → gap col x X i = 0) ∧ SevenRowGroups.Quiet e col b' X (x q) ∧ (offs b' (x q).1) ^ 2 + (X - (x q).2) ^ 2 ≤ 1 / 9 ∧ (x q).2 ≤ X := by
  have hne : (x q).1 ≠ b' := fun h1 => by rw [h1, offs_base (ne_zero h.n5 ho hq.1)] at hin; exact lt_irrefl _ hin
  rcases hI.2 b' hq.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)) hq.2 with h1 | h1 | h1 | ⟨h2, h1 | h1⟩
  · exact absurd h1.2.1 hne
  · exact absurd (congrArg Prod.fst h1) hne
  · exact absurd h1.1 hne
  · refine ⟨fun i hi => ?_, ray_of_reach h hc ho hq hin hp h1⟩
    have h3 := h2 _ (Finset.mem_image_of_mem (fun i => (x i, if i = p then a else col i)) (Finset.mem_univ i)) hi
    unfold Right at h3
    simp only [ite_eq_right (ne_of h hi hp)] at h3
    exact sub_eq_zero.2 h3
  · exact absurd h1.2.1 hne

/-- **A leader on its base column that gets a new target on it while all followers are on their rows**: some leader has a colour that no follower has. -/
theorem lone_of_step (h : Team x col e) (hc : Cells x e) (ho : ¬ Odd n) (n6 : 6 ≤ n) (hp : Leads x b p) (h0 : (x p).1 = b) (hin : ∀ β q, Leads x β q → offs β (x q).1 ≤ 0)
    (rows : ∀ i, Foll n (x i).1 → gap col x Y i = 0) (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x p a) Y) (hT : Turn col x p ρ z) (hz : z ≠ x p) :
    ∃ β q, Leads x β q ∧ ∀ f, Foll n (x f).1 → col f ≠ col q := by
  have hout : ∀ β q, Leads x β q → ¬ Outside β (x q).1 := fun β q hq => SevenHaltSix.not_outside (ne_zero h.n5 ho hq.1) (hin β q hq)
  have fne : ∀ f, Foll n (x f).1 → f ≠ p := fun f hf => ne_of h hf hp
  obtain ⟨zt, β, -, -, e1, -, h1⟩ := SevenSeenOver.lead_go h ho hp hT (SevenLooseOver.no_home hin ho h.n5) (SevenLooseOver.no_wait hp hin) hout ha hI (row_ex h hc n6 ho hp hI)
  rcases h1 with ⟨h1 | ⟨b1, l1, h1, -, h2⟩, -⟩ | ⟨-, z1, ⟨f, hf, hF, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨z2, h2⟩⟩⟩
  · exact absurd h0 h1
  · exact ⟨b1, l1, h1, h2⟩
  · have := rows f hf
    rcases hF with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [this] at h1 <;> norm_num at h1
  · rw [h1] at e1; exact absurd (e1.trans (SevenGoodForever.part_same)) hz
  · rcases SevenSeenOver.home_place h fne hI hp h0 with ⟨h3, -⟩ | h3 | ⟨-, -, f, hf, -, -, h3⟩ | ⟨h3, -⟩
    · rw [ite_eq_left rfl] at h3
      exact absurd h3 (h2 _ (rk_pos ha) (rk_le _ _))
    · have : zt = x p := Prod.ext (z1.trans h0.symm) (z2.trans h3.symm)
      rw [this] at e1; exact absurd (e1.trans SevenGoodForever.part_same) hz
    · rw [ite_eq_right (fne f hf)] at h3
      have h4 : off (palette col) Y (x f, col f) = 0 := rows f hf
      rw [h4] at h3; norm_num at h3
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 ha
      have h4 : ∀ f, Foll n (x f).1 → col f ≠ col j := fun f hf => by
        have := h3 f hf
        rw [ite_eq_right (fne f hf), ite_eq_left rfl] at this
        rwa [hj]
      rcases h.foll_or j with hf | ⟨β, hq⟩
      · exact absurd rfl (h4 j hf)
      · exact ⟨β, j, hq, h4⟩

end view

/-! ## The run while the inside leader comes home -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X B : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f : Fin w.1.n} {s t u T N J : ℕ}
  {y z : ℝ × ℝ} {x₀ : Fin w.1.n → ℝ × ℝ}

theorem tgt_fst (D : Duo r α c e b b' l l') {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c t i).1) : (tgt r α c t i).1 = (plc r α c t i).1 := by
  have hc' : Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
  rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells t) hc' hi), Settle.inner_at D.n5 (D.cells t) hi]

/-- `HalfKept` when the followers are on their rows, the place of the leader is not lower than `X - 1/3` and its target is on its base column: the target is not lower than `X - 1/3` either. -/
theorem high_of_half (hb : b' ≠ 0) (K : HalfKept r α c b' l' t) (rows : ∀ i, Foll w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = 0)
    (hin : offs b' (plc r α c t l').1 < 0) (high : X - 1 / 3 ≤ (plc r α c t l').2) (home : (tgt r α c t l').1 = b') : X - 1 / 3 ≤ (tgt r α c t l').2 := by
  obtain ⟨ν, y, hN, hK⟩ := K
  have r0 := rows ν (mem_half.1 hN.mem).1
  have r1 : (plc r α c t ν).2 + SevenSeenService.below w.1.col ν = X := by rw [gap_eq] at r0; unfold SevenSeenService.below; linarith
  rcases hK with ⟨F, -⟩ | ⟨-, h3, -⟩
  · rcases F.leg with ⟨-, h3, -⟩ | ⟨-, -, h3⟩
    · linarith
    · rw [(h3 (by rw [home, offs_base hb]; linarith)).1]; exact high
  · linarith

/-- **The state while the leader `l'` comes home** to `z`: the followers beside `f` rest at `x₀`, `f` keeps its target and is on its row or lower, `l` is on its base column or outside, `Loose` holds, and
as long as `l'` is strictly inside, its way is `Calm` and not lower than `X - 1/3`. -/
structure Landing (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' f : Fin w.1.n) (X : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (y z : ℝ × ℝ)
    (t : ℕ) : Prop where
  rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → plc r α c t i = x₀ i ∧ tgt r α c t i = x₀ i
  aim : tgt r α c t f = y
  low : Inner w.1.n (plc r α c t f).1 → gap w.1.col (plc r α c t) X f ≤ 0
  rim : Rim r α c b l t
  loose : Loose r α c b b' l l' t
  goal : tgt r α c t l' = z
  inn : offs b' (plc r α c t l').1 ≤ 0
  calm : offs b' (plc r α c t l').1 < 0 → SevenRowGroups.Calm e w.1.col b' X (plc r α c t l') z ∧ X - 1 / 3 ≤ (plc r α c t l').2

/-- A follower that looks while a leader is outside stays. -/
theorem out_still (O : Opn r α c e b b' l l' T) (ht : t ≤ T) {i p : Fin w.1.n} {β : ℝ} (hi : Inner w.1.n (plc r α c t i).1)
    (hT : Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i)) (hp : Leads (plc r α c t) β p) (h3 : 0 < offs β (plc r α c t p).1) :
    tgt r α c (t + 1) i = plc r α c t i := by
  have D := O.duo
  have hb := ne_zero D.n5 D.even hp.1
  rcases SevenMixed.rule_foll D.n5 (D.cells t) hi hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
  · exact h
  · exact absurd ⟨h, h'⟩ (O.no_wait ht)
  · exact h
  · refine absurd ?_ (h.1 β p hp).1
    unfold Outside
    rw [ite_eq_right hb, ← SevenReturns.offs_end hb]; exact h3

/-- The other leader stays on its base column or outside. -/
theorem Landing.rim_next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hT : t ≤ T)
    (rows : ∀ i, i ≠ f → Inner w.1.n (plc r α c 0 i).1 → (x₀ i).2 - rowOf w.1.col X i = 0)
    (S : Landing r α c e b b' l l' f X x₀ y z t) (hin : offs b' (plc r α c t l').1 < 0) : Rim r α c b l (t + 1) := by
  have D := O.duo
  have no := S.loose.no_home D
  by_cases hS : Snd w.1.col (plc r α c t) l
  swap
  · exact SevenLastMono.rim_quiet D.symm S.rim ⟨no, hS⟩
  have hins := SevenLooseHalt.inside_of D hS
  have z1 : offs b (plc r α c t l).1 = 0 := le_antisymm (hins b l (D.lead t)) S.rim.1
  have h0 := base_of_offs D.b0 z1
  have tm := team_le D hins
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hTn⟩
  · have e3 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by
      rw [e1]; exact offs_mix D.b0 _ _ _
    unfold Rim
    rw [e2, e3, z1, sub_zero, zero_add]
    exact ⟨mul_nonneg b0 S.rim.2.1, S.rim.2.1, fun h => (mul_pos_iff_of_pos_left (lt_of_le_of_ne b0 fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h)).1 h⟩
  · obtain ⟨a, ha, Y, hI⟩ := final_inside (X := X) (f := f) tm (D.cells t) D.even n8 (D.lead t) h0 (D.lead' t) hin (S.calm hin).2 (fun i hi hi' => by
      have := rows i hi (D.inner 0 (inner_of tm hi'))
      unfold gap; rwa [(S.rest i hi (inner_of tm hi')).1]) (fun h => S.low (inner_of tm h)) hS
    have hout : ∀ β q, Leads (plc r α c t) β q → ¬ Outside β (plc r α c t q).1 := fun β q hq => SevenHaltSix.not_outside (ne_zero D.n5 D.even hq.1) (hins β q hq)
    obtain ⟨zt, β, -, -, e3, -, h1⟩ := SevenSeenOver.lead_go tm D.even (D.lead t) hTn no (O.no_wait hT) hout ha hI (row_ex tm (D.cells t) (by omega) D.even (D.lead t) hI)
    have h2 : zt.1 = b := by rcases h1 with ⟨-, h1⟩ | ⟨-, h1, -⟩; exacts [congrArg Prod.fst h1, h1]
    have h3 : (tgt r α c (t + 1) l).1 = b := by rw [e3, part_fst, h2, h0]; ring
    unfold Rim
    rw [e2, h3, z1, offs_base D.b0]
    exact ⟨le_rfl, le_rfl, id⟩

theorem Landing.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T)
    (rows : ∀ i, i ≠ f → Inner w.1.n (plc r α c 0 i).1 → (x₀ i).2 - rowOf w.1.col X i = 0) (hf : Inner w.1.n (plc r α c 0 f).1) (hz : z.1 = b') (hz2 : X - 1 / 3 ≤ z.2)
    (S : Landing r α c e b b' l l' f X x₀ y z t) (hin : offs b' (plc r α c t l').1 < 0) : Landing r α c e b b' l l' f X x₀ y z (t + 1) := by
  have D := O.duo
  have hT : t ≤ T := by have := epochs_le hE; omega
  have ob := offs_base D.b0'
  obtain ⟨cm, high⟩ := S.calm hin
  have no := S.loose.no_home D
  have nw := O.no_wait hT
  have rows' : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = 0 := fun i hi _ hi' => by
    have := rows i hi (D.inner 0 hi')
    unfold gap; rwa [(S.rest i hi hi').1]
  have nr : ¬ LastRise r α c t := fun ⟨_, _, _, _, h⟩ => by rw [h b' l' (D.lead' t), ob] at hin; exact lt_irrefl _ hin
  -- the followers do not get new targets
  have still : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → tgt r α c (t + 1) i = plc r α c t i := fun i hi hl => by
    refine Prod.ext (same_fst D hi) ?_
    by_cases hp : offs b (plc r α c t l).1 ≤ 0
    · have tm := team_le D (t := t) fun β p hp' => by
        rcases D.third hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hp, S.inn]
      refine stay_inside (f := f) tm (D.cells t) D.even n8 nw (D.lead' t) hin high cm.start (fun β p h1 h2 => ?_) (fun j h1 h2 => rows' j h1 h2 (inner_of tm h2))
        (fun h => S.low (inner_of tm h)) hi.foll (D.look hl).2.2
      rcases D.third h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [S.rim.1, absurd rfl h2]
    · exact congrArg Prod.snd ((out_still O hT hi (D.look hl).2.2 (D.lead t)) (not_le.1 hp))
  have mv : ∀ i, (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i) ∨
      (r.Looks t i ∧ tgt r α c t i = plc r α c t i ∧ plc r α c (t + 1) = plc r α c t) := fun i => (D.one t i).imp_right fun h => ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨fun i hi hi' => ?_, ?_, fun hf => ?_, S.rim_next O n8 hT rows hin, SevenLooseReturn.loose_step O hB0 hR hN hE S.loose nr, ?_, ?_, ?_⟩
  · have hi0 := D.inner t hi'
    obtain ⟨h1, h2⟩ := S.rest i hi hi0
    rcases mv i with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e2⟩
    · rw [e1, e2, h1, h2]; exact ⟨SevenGoodForever.part_same, rfl⟩
    · rw [still i hi0 hl, e2]; exact ⟨h1, h1⟩
  · rcases mv f with ⟨β, -, -, -, e2⟩ | ⟨hl, h1, e2⟩
    · rw [e2, S.aim]
    · rw [still f (D.inner t hf) hl, ← h1, S.aim]
  · have hf0 := D.inner t hf
    have h0 := S.low hf0
    rcases mv f with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2⟩
    · have h1 := S.loose.sink f hf0
      unfold gap at h0 ⊢
      rw [e1, part_snd]
      nlinarith
    · unfold gap; rw [e2]; exact h0
  · rcases mv l' with ⟨β, -, -, -, e2⟩ | ⟨-, h1, -⟩
    · rw [e2, S.goal]
    · rw [← h1, S.goal, hz, ob] at hin; exact absurd hin (lt_irrefl _)
  · rcases mv l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2⟩
    · rw [e1, S.goal, part_fst, offs_mix D.b0', hz, ob]; nlinarith
    · rw [e2]; exact S.inn
  · intro _
    rcases mv l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2⟩
    · rw [e1, S.goal]
      exact ⟨cm.move b0 b1, by rw [part_snd]; nlinarith⟩
    · rw [e2]; exact ⟨cm, high⟩

/-- **The inside leader comes onto its base column within one epoch.** -/
theorem Landing.lands (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (E : r.Epoch t u) (hE : r.EpochsBetween (N + 2 + 1) u T)
    (rows : ∀ i, i ≠ f → Inner w.1.n (plc r α c 0 i).1 → (x₀ i).2 - rowOf w.1.col X i = 0) (hf : Inner w.1.n (plc r α c 0 f).1) (hz : z.1 = b') (hz2 : X - 1 / 3 ≤ z.2)
    (S : Landing r α c e b b' l l' f X x₀ y z t) : ∃ v, t ≤ v ∧ v ≤ u ∧ Landing r α c e b b' l l' f X x₀ y z v ∧ Rim r α c b' l' v := by
  have D := O.duo
  have ob := offs_base D.b0'
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
  have key : ∀ τ, t ≤ τ → τ ≤ v → Landing r α c e b b' l l' f X x₀ y z τ ∨ ∃ v₀, t ≤ v₀ ∧ v₀ ≤ τ ∧ Landing r α c e b b' l l' f X x₀ y z v₀ ∧ offs b' (plc r α c v₀ l').1 = 0 := by
    intro τ h
    induction τ, h using Nat.le_induction with
    | base => exact fun _ => .inl S
    | succ τ h ih =>
      intro h2
      rcases ih (by omega) with K | ⟨v₀, g1, g2, g3⟩
      · rcases K.inn.lt_or_eq with hin | h0
        · exact .inl (K.next O n8 hB0 hR hN (epochs_earlier (by omega) hE) rows hf hz hz2 hin)
        · exact .inr ⟨τ, h, by omega, K, h0⟩
      · exact .inr ⟨v₀, g1, by omega, g3⟩
  have : ∃ v₀, t ≤ v₀ ∧ v₀ ≤ v ∧ Landing r α c e b b' l l' f X x₀ y z v₀ ∧ offs b' (plc r α c v₀ l').1 = 0 := by
    rcases key v v1 le_rfl with K | h
    · exact ⟨v, v1, le_rfl, K, by rw [v3, S.goal, hz, ob]⟩
    · exact h
  obtain ⟨v₀, g1, g2, K, h0⟩ := this
  refine ⟨v₀, g1, by omega, K, h0.ge, ?_, fun h => absurd h (by rw [h0]; exact lt_irrefl _)⟩
  rw [K.goal, hz, ob]

/-! ## After the landing -/

/-- **One follower is pending, nobody is inside, and no follower has the colour of a leader: the start is over in time.**  The followers beside `f` rest on their rows under `X`; `f` is on its row or
lower, with any old target at most `κ + 1/2` below its row; both leaders are on their base columns or outside, with any targets that are not inside. -/
theorem over_of_landed (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (ab : SevenLastAlone.Absent r α c l l')
    (tm : Team (plc r α c s) w.1.col e) (R : Rim r α c b l t) (R' : Rim r α c b' l' t) (L : Loose r α c b b' l l' t) (hf : Inner w.1.n (plc r α c 0 f).1)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i ∧ gap w.1.col (plc r α c t) X i = 0) (low : gap w.1.col (plc r α c t) X f ≤ 0)
    (dp : -((palette w.1.col).card + 1 / 2) ≤ (tgt r α c t f).2 - rowOf w.1.col X f) (hE : r.EpochsBetween (aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    ∃ u ≤ T, Over r α c u := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hJ7 : H + 7 * (palette w.1.col).card + 8 ≤ J * (δ / α) := by linarith
  have hf' := D.inner t hf
  have sk := L.sink f hf'
  have low' : (plc r α c t f).2 - rowOf w.1.col X f ≤ 0 := low
  have rl := row_under X w.1.col f
  by_cases d0 : (tgt r α c t f).2 - rowOf w.1.col X f = 0
  · refine over_of_quietRows (X := X) D hn hF hH hN hJ7 ab ⟨fun i hi => ?_, L, R, R'⟩ (epochs_fewer hE (by unfold aloneEpochs; omega))
    by_cases hif : i = f
    · subst hif
      exact ⟨Prod.ext (tgt_fst D hi) (by linarith), by unfold gap; linarith⟩
    · exact rest i hif hi
  have dn : (tgt r α c t f).2 - rowOf w.1.col X f < 0 := lt_of_le_of_ne (by linarith) d0
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have cz : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → SevenLastFalls.Calm w.1.col (plc r α c s) f i (gap w.1.col (plc r α c t) X i) ∧
      SevenLastFalls.Calm w.1.col (plc r α c s) f i ((tgt r α c t i).2 - rowOf w.1.col X i) := fun i hi hi' => by
    obtain ⟨h1, h2⟩ := rest i hi hi'
    have h3 : (tgt r α c t i).2 - rowOf w.1.col X i = 0 := by rw [h1]; exact h2
    rw [h2, h3]; exact ⟨SevenLastFalls.Calm.zero, SevenLastFalls.Calm.zero⟩
  by_cases far : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)
  swap
  · -- near its row: `SevenLastPlain`
    rw [not_le] at far
    have bad : ¬ SevenHaltSix.Fit w.1.col (plc r α c s) f ((tgt r α c t f).2 - rowOf w.1.col X f) := fun h => by
      obtain ⟨β, p, hp, hc, -⟩ := h.2 d0
      exact ab f hf p ((D.third hp).imp And.right And.right) hc.2.1
    have A : SevenLastPlain.Knot r α c e b b' l l' f ((tgt r α c t f).2 - rowOf w.1.col X f) (plc r α c s) (H + 4 * (palette w.1.col).card + 5) N T :=
      ⟨O, hn, hB, hR, by linarith, tm, D.cells s, hf, by rw [abs_of_neg dn]; linarith, bad⟩
    have S : SevenLastPlain.Snagged r α c b b' l l' f X ((tgt r α c t f).2 - rowOf w.1.col X f) (plc r α c s) t :=
      ⟨cz, rfl, by rw [abs_of_nonpos low]; unfold gap; linarith, ⟨R.1, R.2.1⟩, R'.1, R'.2.1⟩
    have hE := epochs_fewer hE (show 2 + (J + (N + 2 + 1) + 1) ≤ _ by unfold aloneEpochs; omega)
    obtain ⟨u, hE₁, hE₂⟩ := epochs_add 2 hE
    have Z := A.stiff_of S hE₁ (epochs_le hE₂)
    rcases A.blind_or Z with h | h
    · exact A.blind_end Z h (by linarith) hE₂
    · exact A.symm.blind_end Z.symm h (by linarith) hE₂
  have hE := epochs_fewer hE (show J + (N + 2 + 1) + 1 + 1 ≤ _ by unfold aloneEpochs; omega)
  obtain ⟨u, E, hE⟩ := hE
  have hE : r.EpochsBetween (J + (N + 2 + 1) + 1) u T := hE
  by_cases two : TwoBeside r α c f
  · -- far below, two colours beside `f`: `SevenLastFalls`
    have A : SevenLastFalls.Around r α c e b b' l l' f ((tgt r α c t f).2 - rowOf w.1.col X f) (plc r α c s) (H + 4 * (palette w.1.col).card + 5) N T :=
      ⟨O, hn, hB, hR, by linarith, tm, hf, by rw [abs_of_neg dn]; linarith, two⟩
    have S : SevenLastFalls.Stray r α c b b' l l' f X ((tgt r α c t f).2 - rowOf w.1.col X f) (plc r α c s) t :=
      ⟨cz, .inl rfl, ⟨by linarith, by linarith⟩, R, R'⟩
    obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E f
    have hv : v ≤ T := by have := epochs_le hE; omega
    refine A.falls_end (D₀ := (palette w.1.col).card + 1 / 2) (by rw [abs_of_neg dn]; linarith) J v (A.keeps S v v1 hv) (.inl (by unfold gap; rw [v3])) ?_ (epochs_earlier v2.le hE)
    obtain ⟨g, -, hgf, -, hg, -⟩ := two
    have h1 := ((hR v hv).2 g (D.inner v hg)).2.1
    have h2 := (abs_le.1 ((A.keeps S v v1 hv).calm g hgf (D.inner v hg)).1.1).2
    have h3 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := Nat.cast_nonneg _
    rw [gap_eq] at h2
    linarith
  -- far below, all followers of one colour: `SevenLastAloneRest.Ward`
  have same : ∀ i, i ≠ f → Inner w.1.n (plc r α c 0 i).1 → w.1.col i = w.1.col f := by
    obtain ⟨j, hj, hc⟩ := tm.twice f
    have hj' : Inner w.1.n (plc r α c 0 j).1 := by
      rcases tm.foll_or j with h | ⟨β, h⟩
      · exact D.inner 0 (inner_of tm h)
      · exact absurd hc.symm (ab f hf j ((D.third h).imp And.right And.right))
    intro i hi hi'
    by_contra h
    exact two ⟨i, j, hi, hj, hi', hj', fun h' => h (h'.trans hc)⟩
  have one0 : ∀ i j, Inner w.1.n (plc r α c 0 i).1 → Inner w.1.n (plc r α c 0 j).1 → w.1.col i = w.1.col j := fun i j hi hj => by
    have k : ∀ i, Inner w.1.n (plc r α c 0 i).1 → w.1.col i = w.1.col f := fun i hi => by
      by_cases h : i = f
      · rw [h]
      · exact same i h hi
    rw [k i hi, k j hj]
  obtain ⟨k, kf, -, -, hk⟩ := foll_ne tm hn D.even f f f
  obtain ⟨j, jk, jf, -, hj⟩ := foll_ne tm hn D.even k f f
  have hk := D.inner 0 (inner_of tm hk)
  have A : SevenLastAloneRest.Ward r α c e b b' l l' f k j X (H + 4 * (palette w.1.col).card + 5) (plc r α c t) N T :=
    ⟨O, hn, ab, hB, hR, by linarith, hf, hk, D.inner 0 (inner_of tm hj), kf, jf, jk, fun i hi hi' => by
      have : (plc r α c t i).2 - rowOf w.1.col X i = 0 := (rest i hi (D.inner t hi')).2
      rw [this, abs_zero]; norm_num, (rest k kf (D.inner t hk)).2⟩
  have S : SevenLastAloneRest.Hushed r α c b b' l l' f (plc r α c t) t := ⟨fun i hi hi' => ⟨rfl, (rest i hi hi').1⟩, R, R'⟩
  obtain ⟨v, v1, v2, hl, nl⟩ := look_first D E f
  have hE' := epochs_earlier v2.le hE
  have hv := epochs_le hE'
  obtain ⟨S', -, e1, -⟩ := A.early S L nl (epochs_fewer hE' (by omega)) (.inl one0) v v1 le_rfl
  have e0 := (D.look hl).1
  have pv : plc r α c v f = tgt r α c t f := e0.symm.trans e1
  have G := A.late (D₀ := (palette w.1.col).card + 1 / 2) S' one0 le_rfl e0 (by unfold gap; rw [pv]; exact far) (by rw [pv]; linarith) (by unfold gap; rw [pv]; linarith)
  refine SevenLastMono.blind_end (F := X - (palette w.1.col).card - 1 / 2 - ((palette w.1.col).card + 1 / 2)) (y := rowOf w.1.col X k) O hB hR (by linarith) A.hk J v S'.rim'
    (fun τ h1 h2 => ?_) (fun τ h1 h2 i hi => ?_) (fun τ h1 h2 => ?_) ?_ hE'
  · obtain ⟨no, bl⟩ := A.blind (G τ h1 h2).1 one0 (G τ h1 h2).2.1.1
    exact ⟨no, bl b' l' (D.lead' τ)⟩
  · have h4 : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    by_cases hif : i = f
    · subst hif
      have h3 := (G τ h1 h2).2.1.2.2
      rw [gap_eq] at h3; linarith
    · have h3 := (abs_le.1 (A.near i hif (D.inner 0 hi))).1
      rw [((G τ h1 h2).1.rest i hif hi).1]
      have re' : rowOf w.1.col X i = X - (rk (palette w.1.col) (w.1.col i) + 1 / 2) := rfl
      linarith
  · obtain ⟨h3, h4⟩ := (G τ h1 h2).1.rest k kf (D.inner τ A.hk)
    have h5 : (plc r α c t k).2 - rowOf w.1.col X k = 0 := A.zero
    rw [h3, h4, h5, abs_zero]; norm_num
  · have h1 := ((hR v hv).2 k (D.inner v A.hk)).2.1
    have h3 : (plc r α c v k).2 = rowOf w.1.col X k := by rw [(S'.rest k kf (D.inner v A.hk)).1]; exact sub_eq_zero.1 A.zero
    have h4 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col k) := Nat.cast_nonneg _
    have re' : rowOf w.1.col X k = X - (rk (palette w.1.col) (w.1.col k) + 1 / 2) := rfl
    linarith

/-! ## A last step while a leader is strictly inside -/

/-- **The state of a last step at `t` with the leader `l'` strictly inside**: `l` looks on its base column and all followers are exactly on their rows under `X`; no follower has the colour of a leader; and
`l'` is on a signal ray under `X`.  Old targets of `l'` and of the followers are not restricted. -/
structure Midway (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  home : (plc r α c t l).1 = b
  still : tgt r α c t l = plc r α c t l
  team : Team (plc r α c t) w.1.col e
  rows : ∀ i, Foll w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = 0
  absent : SevenLastAlone.Absent r α c l l'
  quiet : SevenRowGroups.Quiet e w.1.col b' X (plc r α c t l')
  disc : (offs b' (plc r α c t l').1) ^ 2 + (X - (plc r α c t l').2) ^ 2 ≤ 1 / 9
  below : (plc r α c t l').2 ≤ X

/-- **A last step with a leader strictly inside is `Midway`** (cases A1 and B). -/
theorem midway_of_step (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (St : LastStep r α c t) (hin : offs b' (plc r α c t l').1 < 0) : ∃ X, Midway r α c e b b' l l' X t := by
  have ne : (plc r α c t l').1 ≠ b' := fun h => by rw [h, offs_base D.b0'] at hin; exact lt_irrefl _ hin
  rcases St with ⟨g, -, h⟩ | ⟨β, p, hp, h0, hl, hS, hne, hb⟩
  · exact absurd (h b' l' (D.lead' t)) ne
  obtain ⟨rfl, rfl⟩ : b = β ∧ l = p := ((D.third hp).resolve_right fun h => ne (by rw [← h.1, ← h.2]; exact h0)).imp Eq.symm Eq.symm
  have hins := SevenLooseHalt.inside_of D hS
  have tm := team_le D hins
  obtain ⟨e0, -, hT⟩ := D.look hl
  obtain ⟨a, ha, Y, hI⟩ := SevenLastAlone.final_of_step tm hn D.even hp D.b0 hT hS h0 hne hb
  obtain ⟨rows, quiet, disc, low⟩ := ray_of_final tm (D.cells t) D.even hp (D.lead' t) hin hI
  refine ⟨Y, h0, e0, tm, rows, ?_, quiet, disc, low⟩
  obtain ⟨β', q, hq, hc⟩ := lone_of_step tm (D.cells t) D.even hn hp h0 hins rows ha hI hT hne
  have := SevenHaltSix.absent_both D tm (t := t) fun h => by
    obtain ⟨f, h1, h2⟩ := h q ((D.third hq).imp And.right And.right)
    exact hc f (D.inner t h1).foll h2
  intro i hi q hq
  rcases hq with rfl | rfl
  · exact this _ _ (D.lead t) i (D.inner t hi).foll
  · exact this _ _ (D.lead' t) i (D.inner t hi).foll

theorem Midway.high (M : Midway r α c e b b' l l' X t) : X - 1 / 3 ≤ (plc r α c t l').2 := by
  have := M.disc
  nlinarith [sq_nonneg (offs b' (plc r α c t l').1)]

/-- **No follower is called at such a step.** -/
theorem Midway.no_call (M : Midway r α c e b b' l l' X t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hin : offs b' (plc r α c t l').1 < 0) (g : Fin w.1.n) :
    ¬ SevenLooseCut.Called r α c t g := fun ⟨hg, hl, hne⟩ => by
  have hins : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [M.home, offs_base D.b0]
    · exact hin.le
  refine hne (Prod.ext (same_fst D hg) ?_)
  refine stay_inside (f := g) M.team (D.cells t) D.even n8 (SevenLooseOver.no_wait (D.lead t) hins) (D.lead' t) hin M.high M.quiet (fun β p h1 h2 => ?_) (fun j _ h2 => M.rows j h2)
    (fun h => (M.rows g h).le) hg.foll (D.look hl).2.2
  rcases D.third h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [M.home, offs_base D.b0]
  · exact absurd rfl h2

/-! ## Case A1 -/

/-- **Case A1: the start is over in time.**  At the last step `t` the leader `l'` is strictly inside with its target on its base column, and at most one follower has an old target. -/
theorem over_of_insideStep (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' t)
    (St : LastStep r α c t) (hin : offs b' (plc r α c t l').1 < 0) (home : (tgt r α c t l').1 = b')
    (one : ∀ i j, Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → tgt r α c t i ≠ plc r α c t i → tgt r α c t j ≠ plc r α c t j → i = j)
    (hE : r.EpochsBetween (1 + aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨X, M⟩ := midway_of_step D (by omega) St hin
  have tm := M.team
  have rows : ∀ i, Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = 0 := fun i hi => M.rows i hi.foll
  obtain ⟨f, hf, rest⟩ : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i := by
    by_cases h : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ tgt r α c t f ≠ plc r α c t f
    · obtain ⟨f, h1, h2⟩ := h
      exact ⟨f, h1, fun i hi hi' => by_contra fun h3 => hi (one i f hi' h1 h3 h2)⟩
    · obtain ⟨f, -, -, -, hf⟩ := foll_ne tm (by omega) D.even l l l
      exact ⟨f, inner_of tm hf, fun i _ hi' => by_contra fun h3 => h ⟨i, hi', h3⟩⟩
  have hz2 := high_of_half D.b0' K.half' M.rows hin M.high home
  have S : Landing r α c e b b' l l' f X (plc r α c t) (tgt r α c t f) (tgt r α c t l') t :=
    ⟨fun i hi hi' => ⟨rfl, rest i hi hi'⟩, rfl, fun h => (rows f h).le, rim_base D.b0 M.home (by rw [M.still]; exact M.home), K.loose, rfl, hin.le,
      fun _ => ⟨calm_to D.b0' M.quiet hin M.disc home hz2, M.high⟩⟩
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have tT := epochs_le hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hE := epochs_earlier hu hE
  obtain ⟨v, v1, v2, S', R'⟩ := S.lands (N := N) O n8 hB hR (by linarith) E (epochs_fewer hE (by unfold aloneEpochs; omega)) (fun i _ hi' => rows i (D.inner t hi')) (D.inner 0 hf) home hz2
  refine hO (over_of_landed (X := X) (f := f) D (by omega) hF hH hN hJ M.absent tm S'.rim R' S'.loose (D.inner 0 hf) (fun i hi hi' => ?_) (S'.low (D.inner v hf)) ?_ (epochs_earlier v2 hE))
  · obtain ⟨h1, h2⟩ := S'.rest i hi hi'
    exact ⟨h2.trans h1.symm, by unfold gap; rw [h1]; exact rows i (D.inner t hi')⟩
  · have h1 := SevenLastPending.depth O (D.inner 0 hf) t tT
    have h2 : (plc r α c t f).2 - rowOf w.1.col X f = 0 := rows f hf
    rw [S'.aim]; linarith

/-- **Case A1 of `SevenLastAloneHigh.over_or_left_high`, for either leader.** -/
theorem over_of_inside (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' t)
    (St : LastStep r α c t) {β : ℝ} {q : Fin w.1.n} (hq : Leads (plc r α c t) β q) (hin : offs β (plc r α c t q).1 < 0) (home : (tgt r α c t q).1 = β)
    (one : ∀ i j, Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → tgt r α c t i ≠ plc r α c t i → tgt r α c t j ≠ plc r α c t j → i = j)
    (hE : r.EpochsBetween (1 + aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact over_of_insideStep D.symm n8 hF hH.symm hN hJ K.symm St hin home one hE
  · exact over_of_insideStep D n8 hF hH hN hJ K St hin home one hE

/-! ## What is left from `OldRooted` -/

/-- **Which old targets `OldRooted` allows** at `t`, up to the first last step after `s`: an old target of a follower was given by a call at some `v` before `t`, after the root `s₀`, and then some leader was
not on its base column. -/
theorem call_of_old (D : Duo r α c e b b' l l') (K : OldRooted r α c b b' l l' s) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (st : s ≤ t) {i : Fin w.1.n}
    (hi : Inner w.1.n (plc r α c t i).1) (old : tgt r α c t i ≠ plc r α c t i) :
    ∃ v < t, SevenLooseCut.Called r α c v i ∧ tgt r α c t i = tgt r α c (v + 1) i ∧ ∃ β p, Leads (plc r α c v) β p ∧ (plc r α c v p).1 ≠ β := by
  obtain ⟨s₀, h1, -, h3, h4⟩ := K
  have key : ∀ τ, s₀ ≤ τ → tgt r α c τ i = plc r α c τ i ∨ ∃ v, s₀ ≤ v ∧ v < τ ∧ SevenLooseCut.Called r α c v i ∧ tgt r α c τ i = tgt r α c (v + 1) i := by
    intro τ h
    induction τ, h using Nat.le_induction with
    | base => exact .inl (h3 i (D.inner s₀ hi))
    | succ τ h ih =>
      rcases D.one τ i with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · rcases ih with e0 | ⟨v, v1, v2, v3, v4⟩
        · exact .inl (by rw [e1, e2, e0]; exact SevenGoodForever.part_same.symm)
        · exact .inr ⟨v, v1, by omega, v3, e2.trans v4⟩
      · by_cases h5 : tgt r α c (τ + 1) i = plc r α c τ i
        · exact .inl (by rw [h5, e2])
        · exact .inr ⟨τ, h, by omega, ⟨D.inner τ hi, hl, h5⟩, rfl⟩
  rcases key t (h1.trans st) with h | ⟨v, v1, v2, v3, v4⟩
  · exact absurd h old
  refine ⟨v, v2, v3, v4, ?_⟩
  have no : ¬ LastStep r α c v := by
    by_cases h5 : v < s
    · exact h4 v v1 h5
    · exact first v (not_lt.1 h5) v2
  by_contra h5
  push Not at h5
  exact no (.inl ⟨i, v3, h5⟩)

/-- The number of epochs of `over_or_left_inside`. -/
def insideEpochs (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ :=
  SevenLastPending.leftEpochs n κ ρ H J N S + (SevenLastSixAway.leftEpochs6 n κ ρ H J N S + aloneEpochs J N S + aloneEpochs J N S + (aloneEpochs J N S + aloneEpochs J N S) + (J + N + 5)) +
    (1 + aloneEpochs J N S)

/-- **What is left at the first last step `t` after `s`**: `OldLeft` holds (its `t` is the same, the first last step after `s`), and one of these is true at `t`.
* (A2.1) of `SevenLastAloneHigh.over_or_left_high`: all leaders are on their base columns with their targets, and one follower `f` is pending.
* (B) Some leader has its target off its base column.
* (T) Two followers have old targets.

If a leader is strictly inside at `t`, `Midway` holds. -/
def InsideLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  OldLeft r α c b b' l l' s T ∧ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ Loose r α c b b' l l' t ∧
      ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → LooseOrder r α c b b' l l' t) ∧
      ((offs b' (plc r α c t l').1 < 0 → ∃ X, Midway r α c e b b' l l' X t) ∧ (offs b (plc r α c t l).1 < 0 → ∃ X, Midway r α c e b' b l' l X t)) ∧
      ((∃ β p f X a, Leads (plc r α c t) β p ∧ r.Looks t p ∧ (∀ β q, Leads (plc r α c t) β q → (plc r α c t q).1 = β ∧ (tgt r α c t q).1 = β) ∧
          Inner w.1.n (plc r α c t f).1 ∧ tgt r α c t f ≠ plc r α c t f ∧ (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) ∧
          (∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) ∧ Present r α c l l' ∧
          (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → w.1.col i = a ∧ SevenHaltSix.Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i)) ∧
          rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col f) ∧ (tgt r α c t f).2 ≤ rowOf w.1.col (row X (rk (palette w.1.col) a)) f ∧
          (∃ β q, Leads (plc r α c t) β q ∧ Own β (plc r α c t f).1 ∧ row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t q).2 ∧
            row X (rk (palette w.1.col) a) + 3 / 4 < (tgt r α c t q).2) ∧
          ∀ β q, Leads (plc r α c t) β q → row X (rk (palette w.1.col) a) ≤ (plc r α c t q).2) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        ∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j)

/-- **From `OldRooted`, without case A1 and without case D**, every even `n ≥ 8`: in time the start is over, or `InsideLeft` at the first last step after `s`. -/
theorem over_or_left_inside (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : OldRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (insideEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ InsideLeft r α c e b b' l l' s T := by
  have old := fun T' => over_or_left_old D n8 hF hH hN hJ K (T := T')
  obtain ⟨s₀, h1, h2, -, h4⟩ := K
  have high := fun T' => over_or_left_high D n8 hF hH hN hJ h2 (T := T')
  have ends := fun t T' => over_of_inside (t := t) (T := T') D n8 hF hH hN hJ
  unfold insideEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE old
  generalize SevenLastSixAway.leftEpochs6 w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + aloneEpochs J N (SevenStartEnds.size δ w.1) +
      aloneEpochs J N (SevenStartEnds.size δ w.1) +
      (aloneEpochs J N (SevenStartEnds.size δ w.1) + aloneEpochs J N (SevenStartEnds.size δ w.1)) + (J + N + 5) = L₂ at hE high
  generalize 1 + aloneEpochs J N (SevenStartEnds.size δ w.1) = L₃ at hE ends
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add (L₁ + L₂) hE
  have T1 := epochs_le hE₂
  rcases old T (epochs_fewer hE (by omega)) with h | hOld
  · exact .inl h
  rcases high T₁ (epochs_earlier h1 (epochs_fewer hE₁ (by omega))) with ⟨u, hu, h⟩ | ⟨t, t1, tT, hL, first, S, LO, -, h⟩
  · exact .inl ⟨u, hu.trans T1, h⟩
  obtain ⟨t', t1', -, hL', first', -, -, h'⟩ := id hOld
  have st : s ≤ t := not_lt.1 fun h5 => h4 t t1 h5 hL
  obtain rfl : t' = t := by
    rcases Nat.lt_trichotomy t' t with h5 | h5 | h5
    · exact absurd hL' (first t' (h1.trans t1') h5)
    · exact h5
    · exact absurd hL (first' t st h5)
  have mid : (offs b' (plc r α c t' l').1 < 0 → ∃ X, Midway r α c e b b' l l' X t') ∧ (offs b (plc r α c t' l).1 < 0 → ∃ X, Midway r α c e b' b l' l X t') :=
    ⟨midway_of_step D (by omega) hL, midway_of_step D.symm (by omega) hL⟩
  refine Or.imp_right (fun P => ⟨hOld, t', st, tT.trans T1, hL, fun v h5 => first v (h1.trans h5), S, LO, mid, P⟩) (?_ : (∃ u ≤ T, Over r α c u) ∨ _)
  rcases h with ⟨β, q, X, hq, hin, hb, -, one⟩ | h | h | h | ⟨g, f, a, X, hc, -⟩
  · -- A1
    refine .inl (ends t' T (LO fun β' p hp => ?_) hL hq hin hb one (epochs_earlier tT hE₂))
    by_cases hpq : p = q
    · subst hpq
      obtain rfl := wide_unique D.n5 hp.1 hq.1 hp.2 hq.2
      rw [hb, offs_base (ne_zero D.n5 D.even hp.1)]
    · have : ∀ {b b' l l'}, Duo r α c e b b' l l' → offs b' (plc r α c t' l').1 < 0 → offs b (tgt r α c t' l).1 ≤ 0 := fun D hin => by
        obtain ⟨X, M⟩ := midway_of_step D (by omega) hL hin
        rw [M.still, M.home, offs_base D.b0]
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hpq
      · exact this D hin
      · exact this D.symm hin
      · exact absurd rfl hpq
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · -- D
    rcases h' with h' | h' | ⟨-, -, -, -, i, j, -, ij, hi, hj, oi, oj, -⟩
    · exfalso
      rcases hL with h5 | ⟨β, p, -, -, -, hS, -⟩
      · exact h' h5
      have hins := SevenLooseHalt.inside_of D hS
      rcases (hins b l (D.lead t')).lt_or_eq with z1 | z1
      · obtain ⟨X, M⟩ := mid.2 z1
        exact M.no_call D.symm n8 z1 g hc
      rcases (hins b' l' (D.lead' t')).lt_or_eq with z2 | z2
      · obtain ⟨X, M⟩ := mid.1 z2
        exact M.no_call D n8 z2 g hc
      exact h' ⟨g, hc, (SevenLastAlone.home_of D z1 z2).2⟩
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr ⟨i, j, ij, hi, hj, oi, oj⟩))

/-- **From the start of a run** in a frame with no leader outside: the start is over in time, or A2.1, B, or two old follower targets, at the first last step. -/
theorem start_left_inside (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (insideEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ InsideLeft r α c e b b' l l' 0 T := by
  have left := over_or_left_inside D n8 hF hH hN hJ (SevenLastCrossOld.rooted_start D (by omega) hF W) (T := T)
  generalize insideEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end SevenLastInsideOld

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
