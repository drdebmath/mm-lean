module

public import MobilityMatters.Survey.Separation.Async.SevenOddExact

/-!
# Seventh revision, odd teams, two colours: one pending follower and a leader of the last rank

`SevenOddExact` ends a run after one wrong call if the leader has the colour of the called follower `a`.  This file treats the other colour: two colours, `a` has
rank `1`, the leader has the last rank `2`.  At the start one follower `a` has a target more than `1/4` below its right row, all others rest.

**Result** (`held_last`): within fourteen epochs the start is over or all robots rest, near the old row, if two followers have the colour of the leader and either

* `n = 5`, and these two are **not equally far** from the middle column, or
* `n` is any odd number `≥ 7`.

`held_two` puts this together with `SevenOddExact.held_mate` and `SevenOddServed.held` for two colours and any odd `n ≥ 5`.  The exception is left in two cases only: exactly
one follower has the colour of the leader, or `n = 5` and its two followers of this colour are equally far out.  `SevenOddSingle` proves the first case; the second one stays open.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is
our seventh revision (`RevisedSeven`), not the program of the paper.  The states, the numbers of epochs and the case distinction are ours and are not in the paper.

## Why

Call a follower **fixed** (`Fd`) if it is not `a`, and it has rank `1` or some follower of rank `2` is nearer to the middle column.  A fixed follower never gives the last
signal.  `Crew` lists what is used of the team; its part `Crew0` also holds if only one follower has the rank `2`.  The rest of `Crew` is used only for `Lev`: every view beside the
middle column has the level `v` (`St0.lev`).  The steps and `st_short` take `Lev` as a hypothesis, so that `SevenOddSingle` can use them.
`St` is the state that every event keeps (`St.move`, `St.foll_look`, `St.lead_look`).  It is `St0` with a target of `a` more than `1/4` below its row; events keep `St0` too, and
`SevenOddShort` uses it.  The state has two phases.

* **Only `a` is called.**  All fixed followers rest on their rows under `v`, and there are at least two of them.  So every view has the level `v`.  The leader is on the middle
  column, or it goes outwards from there, or it goes home on a ray of `v`.
* **A second follower `b` is called.**  This happens only when the leader is at the signal point of `b` for the wrong rank `2`, on the circle of radius `1/3` about `(0, v)`.  From
  then on the leader has no good view and only goes outwards (`Bd`), so no third follower is called.

In the second phase `n = 5` has only one more fixed follower `g`, the farther one of rank `2`, in column `±2`.  It is not called: its signal points are at the angles `54°` and `72°`,
those of a follower in column `±1` on the same side are at `18°` and `36°`, so they are farther from the middle column (`five_lt`), and the leader is already
there.  This is the place where "not equally far out" is used.  For odd `n ≥ 7` a third fixed follower is there (`crew_seven`).

So the hint of `SevenOddLast`, "the farther one gives no signal and fixes the level", is right but not the whole proof: one has to exclude that the farther one is itself called while
`b` moves.

From `St` fewer than eight epochs are left (`st_short`): one until `a` is low; one until the leader does not come home any more; one until it is beside the middle column or
low; one until all others rest for ever; one until the leader has a target beyond the place of the call; one until it is there; one for the last move of `a`; one more *Look* of the
leader.  Six epochs come before (`SevenOddPending.short`).

## Status

| statement | status | hypotheses |
|---|---|---|
| `St0.lev`: `Lev` | PROVED | `Crew`, the state `St0` (so also `St`) |
| `St.foll_look`, `St.lead_look`, `St.move`: one event keeps `St` | PROVED | `Fix`, `Crew0`; for a *Look*: `Lev`, no complete break |
| `st_short` | PROVED | `0 < δ`, admitted run, odd `n ≥ 5`, a frame and a leader `l` from `s` on (`Going`), `Crew0`, the state `St` at `s`; no state `St` before `T` is at rest or a complete break, and each has `Lev`; then fewer than eight epochs from `s` to `T` |
| `pending_last` | PROVED | those of `SevenOddServed.pending` (`0 < δ`, admitted run, odd `n ≥ 5`, two colours or more, a frame at `s`, `l` leads, the places of a service under `v`, `v ≤ ρ ≤ v + 1/4`, all but `a` rest, lowest row `≤` target of `a` `≤` its place, target more than `1/4` below its right row, fourteen epochs) **and** `Crew` at `s`; no alternative in the conclusion |
| `crew_seven`: `Crew` | PROVED | odd `n ≥ 7`, a frame, `l` leads, exactly two colours, `a ≠ l` has rank `1`, `l` has rank `2`, two followers of rank `2` |
| `crew_five`: `Crew` | PROVED | the same with `n = 5`, and the two followers of rank `2` are not equally far out |
| `held_last` | PROVED | those of `SevenOddServed.held` (`0 < δ`, admitted run, odd `n ≥ 5`, a frame at `s`, `Held`, `s ≤ t₁`, at `t₁` the places of a service under `v`, all but `a ≠ l` rest, lowest row `≤` target of `a`, target more than `1/4` below its right row, fourteen epochs from `t₁`), exactly two colours, the leader does not have the colour of `a`, two followers `f ≠ g` of the leader's colour, **and** `n ≥ 7` or `f`, `g` not equally far out at `t₁` |
| `held_two` | PROVED | those of `SevenOddServed.held`, exactly two colours; **an alternative of the conclusion**: the leader does not have the colour of `a`, at some time `Served` with `a` exactly on its right row, and (at most one follower has the leader's colour, or `n = 5` and all followers of this colour are equally far out) |
| `n = 5`, the two followers of the last rank equally far out | OPEN | |
| exactly one follower has the colour of the leader (rank `2`), any odd `n ≥ 5` | not here; PROVED in `SevenOddSingle.held_single` | |
| three colours or more, the leader of the last rank | OPEN, no attempt here | |
| target of `a` at most `1/4` below its right row | not here; PROVED in `SevenOddShort` (`last`, `single`), with more epochs | |
| rule W: after an `Entry` no state has old targets below the rows for both followers of one colour | OPEN, no attempt here, no search | |
| `SevenOddExact.LooseAny`, `SevenOddHeld.LooseEnds`, also for `n = 5` | OPEN | |

Limits.  "All robots rest" is said of one moment.  In `held_last` and `held_two` the conclusion counts from the time `s` of the frame, and "near the row" is said for a height
`ρ'` with `ρ - 1/4 ≤ ρ' ≤ ρ`.  Nothing here says that a run reaches the hypotheses.  The endless sequence `SevenOddLast.endless` starts with **two** old targets, so it does not
contradict this file.  No new search was run; the one of `SevenOddExact` has starts of this kind, and all of them ended over or at rest.

Import closure: 123 library modules.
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

namespace SevenOddMate

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Srv Out foll_iff sig_facts own_mid offs_mid mix_abs on_col)
open SevenSpanMid (rr row_eq rr_one Gd Pat Mv nat_near foll_zero)
open SevenMixed (Snd Turn)
open SevenOddHeld (Brk Fix rad lead_see out_step rad_ge way_ray)
open SevenOddPending (Pe Served)
open SevenOddServed (mv_lt)
open SevenOddExact (Go Hm)

/-! ## Three facts about one *Look* -/

section looks

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l : Fin n} {z : ℝ × ℝ} {ρ : ℝ}

/-- **Where the leader stands in a good view on the middle column**: at the level of a service, or not below the lowest row of a final phase, and not below
the row of a follower that is off its row. -/
theorem place (C : Fix col x y e l) (h0 : (x l).1 = 0) (h : Snd col x l) :
    (∀ j, j ≠ l → Gd col x (x l).2 j) ∨ ∃ Ξ : ℝ, (∀ j, j ≠ l → Ξ - rr col j - 3 / 4 ≤ (x j).2 ∧ (x j).2 ≤ Ξ - rr col j - 1 / 2) ∧
      Ξ - (palette col).card - 1 / 2 ≤ (x l).2 ∧ ∀ j, j ≠ l → (x j).2 ≠ Ξ - rr col j - 1 / 2 → Ξ - rr col j - 1 / 2 ≤ (x l).2 := by
  obtain ⟨c, hcK, -, Ξ, hS⟩ := h
  have hin : ∀ {j}, j ≠ l → (x j, col j) ∈ Finset.univ.image fun j => (x j, if j = l then c else col j) := fun {j} hj =>
    Finset.mem_image.2 ⟨j, Finset.mem_univ _, by rw [ite_eq_right hj]⟩
  have hlS : (x l, c) ∈ Finset.univ.image fun j => (x j, if j = l then c else col j) :=
    Finset.mem_image.2 ⟨l, Finset.mem_univ _, by rw [ite_eq_left rfl]⟩
  have back : ∀ q ∈ Finset.univ.image (fun j => (x j, if j = l then c else col j)), Foll n q.1.1 → ∃ j, j ≠ l ∧ q = (x j, col j) := by
    intro q hq hf
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    by_cases hj : j = l
    · subst hj; exact absurd (by rw [h0]; unfold Near; norm_num) (hf 0 C.hl.1)
    · exact ⟨j, hj, by rw [ite_eq_right hj]⟩
  have one : ∀ q ∈ Finset.univ.image (fun j => (x j, if j = l then c else col j)), ∀ b, Wide q.1.1 b → Base n b → q = (x l, c) := by
    intro q hq b hw hb
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    by_cases hj : j = l
    · subst hj; rw [ite_eq_left rfl]
    · exact absurd hw (C.inn hj b hb)
  have ray : ∀ {q : (ℝ × ℝ) × Fin m}, q ∈ Finset.univ.image (fun j => (x j, if j = l then c else col j)) → Foll n q.1.1 → ∀ {s : ℝ},
      (x l).1 - 0 = s * ((sigOf n (palette col) 0 Ξ q).1 - 0) → (x l).2 - Ξ = s * ((sigOf n (palette col) 0 Ξ q).2 - Ξ) → (x l).2 = Ξ := by
    intro q hq hf s s1 s2
    obtain ⟨j, hj, rfl⟩ := back q hq hf
    have hne := (sig_facts C.ho (C.onc hj) (C.fol hj) (rk_pos (mem_palette col j)) (rk_le (palette col) _) Ξ).2.2.2.1
    rw [h0, sub_zero, sub_zero] at s1
    have s0 : s = 0 := (mul_eq_zero.1 s1.symm).resolve_right hne
    rw [s0, zero_mul] at s2; linarith
  rcases hS with ⟨-, hg, hR⟩ | ⟨hg, hL⟩
  · left
    have hΞ : (x l).2 = Ξ := by
      rcases hR 0 C.hl.1 _ hlS C.hl.2 with h | ⟨q, hq, hf, -, ⟨s, -, -, s1, s2⟩, -⟩
      · exact congrArg Prod.snd h
      · exact ray hq hf s1 s2
    intro j hj
    rw [hΞ]
    rcases hg _ (hin hj) (C.fol hj) with h | ⟨b, hb, -, -, q', hq', hw, e'⟩
    · exact h
    exfalso
    obtain rfl := one q' hq' b hw hb
    obtain rfl := (base_odd C.ho).1 hb
    exact (sig_facts C.ho (C.onc hj) (C.fol hj) (rk_pos (mem_palette col j)) (rk_le _ _) Ξ).2.2.2.1 ((congrArg Prod.fst e').symm.trans h0)
  · right
    have eo : ∀ j, off (palette col) Ξ (x j, col j) = (x j).2 - (Ξ - rr col j - 1 / 2) := fun j => by unfold off row; simp only; ring
    have hc1 : ((rk (palette col) c : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    have own : ∀ j, j ≠ l → (x j).2 ≠ Ξ - rr col j - 1 / 2 → c = col j := fun j hj hne => by
      obtain ⟨-, ⟨b, q', hq', hw, hcq, hb, -⟩, -⟩ := (hg _ (hin hj) (C.fol hj)).2 (by rw [eo]; exact sub_ne_zero.2 hne)
      obtain rfl := one q' hq' b hw hb
      exact hcq
    have hrow : (x l).2 = Ξ ∨ Ξ - (rk (palette col) c : ℕ) - 1 / 2 ≤ (x l).2 ∨
        (∀ j, j ≠ l → (x j).2 = Ξ - rr col j - 1 / 2) ∧ Ξ - (palette col).card - 1 / 2 ≤ (x l).2 := by
      rcases hL 0 C.hl.1 _ hlS C.hl.2 with ⟨-, -, h⟩ | h | ⟨-, h, -⟩ | ⟨hR, h | ⟨-, -, h, -⟩⟩
      · have h : (x l).2 = row Ξ (rk (palette col) c) := h
        unfold row at h; exact .inr (.inl (by linarith))
      · exact .inl (congrArg Prod.snd h)
      · have h : row Ξ (rk (palette col) c) ≤ (x l).2 := h
        unfold row at h; exact .inr (.inl (by linarith))
      · left
        rcases h with h | ⟨q, hq, hf, -, ⟨s, -, -, s1, s2⟩, -⟩
        · exact congrArg Prod.snd h
        · exact ray hq hf s1 s2
      · have h : row Ξ (palette col).card ≤ (x l).2 := h
        unfold row at h
        refine .inr (.inr ⟨fun j hj => ?_, by linarith⟩)
        have : (x j).2 = row Ξ (rk (palette col) (col j)) := hR _ (hin hj) (C.fol hj)
        rw [this]; unfold row; ring
    have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    refine ⟨Ξ, fun j hj => ?_, ?_, fun j hj hne => ?_⟩
    · obtain ⟨h1, h3⟩ := hg _ (hin hj) (C.fol hj)
      rw [eo] at h1 h3
      refine ⟨by linarith [(abs_le.1 h1).1], ?_⟩
      by_cases h : (x j).2 - (Ξ - rr col j - 1 / 2) = 0
      · linarith
      obtain ⟨-, ⟨b, l', -, -, -, hb, -, h5⟩, -⟩ := h3 h
      obtain rfl := (base_odd C.ho).1 hb
      have := (h5.resolve_right fun h => h.2 (own_mid _)).1
      rw [eo] at this; linarith
    · rcases hrow with h | h | h
      · linarith
      · linarith
      · exact h.2
    · have := rr_one col j
      rcases hrow with h | h | h
      · linarith
      · rw [own j hj hne] at h; exact h
      · exact absurd (h.1 j hj) hne

/-- `mid_good`, and all followers that are off their rows in the pattern have one colour. -/
theorem mid_kin (C : Fix col x y e l) (h0 : (x l).1 = 0) (hS' : Snd col x l) (hL : Look col x l z) :
    z = x l ∨ (∃ Ξ, (∀ j, j ≠ l → Gd col x Ξ j) ∧ ∃ j, j ≠ l ∧ (x j).2 ≠ rowOf col Ξ j) ∨
      (z.1 = 0 ∧ ∃ M, Pat col x (fun j => j ≠ l) M ∧
        (∀ j g, j ≠ l → g ≠ l → (x j).2 ≠ M - rr col j → (x g).2 ≠ M - rr col g → col j = col g) ∧ ∃ β T, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x l).2 + β * (T - (x l).2) ∧
        ((T = M + 1 / 2 ∧ (x l).2 ≠ M - (palette col).card) ∨ T = (x l).2 ∨ ∃ j, j ≠ l ∧ (x j).2 = M - rr col j - 1 / 4 ∧ T = M - rr col j)) := by
  have ho := C.ho
  have hn := C.hn
  have hc := C.hc
  have hl := C.hl
  have hpl := place C h0 hS'
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have e1 : (partWay (x l) (t.1, t.2 + (x l).2) β).1 = β * t.1 := by unfold partWay; simp only; rw [h0]; ring
  have e2 : (partWay (x l) (t.1, t.2 + (x l).2) β).2 = (x l).2 + β * t.2 := by unfold partWay; simp only; ring
  rcases hs with ⟨-, H, hH, -⟩ | ⟨-, ⟨⟨h, hW⟩, -⟩ | ⟨-, hs⟩⟩
  · exfalso
    obtain ⟨b, j, hj, hne⟩ := ((SevenSpan.home_iff hA).1 hH).2.2
    obtain ⟨rfl, rfl⟩ := C.ld hj
    exact hne h0
  · exfalso
    have := (((SevenSpan.wait_iff hA).1 hW).1 0 l hl).1
    rw [offs_mid, h0, abs_zero] at this
    norm_num at this
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd ho).1 hb'
  rcases hs with ⟨⟨c, -, hS⟩, hT⟩ | ⟨hno, -⟩
  swap
  · exfalso
    obtain ⟨c, hcK, hS⟩ := hS'
    refine hno ⟨c, hcK, ?_⟩
    rw [Length.sight_insert _ hQ rfl]
    exact Length.sound_down _ hS
  have hO : ¬ Outside 0 (x l).1 := by unfold Outside; rw [ite_eq_left rfl, h0, abs_zero]; norm_num
  obtain ⟨-, Ξ₀, hS⟩ := hS
  have hgood : ∃ Ξ₀, InFinal n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) Ξ₀ ∨ ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ₀ q := by
    rcases hS with ⟨-, hg, -⟩ | h
    · refine ⟨Ξ₀, .inr fun q hq hf => (hg q (Finset.mem_insert_of_mem hq) hf).resolve_right ?_⟩
      rintro ⟨b, hb, -, -, q', hq', hw, e'⟩
      obtain rfl := (base_odd ho).1 hb
      obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      rcases Finset.mem_insert.1 hq' with rfl | hq'
      · exact (sig_facts ho (C.onc hj) (inn hj).foll (rk_pos (mem_palette col j)) (rk_le _ _) Ξ₀).2.2.2.1
          ((congrArg Prod.fst e').symm.trans h0)
      · obtain ⟨g, hg, rfl⟩ := (hQ q').1 hq'
        exact inn hg 0 hl.1 hw
    · exact ⟨Ξ₀, .inl h⟩
  rcases SevenSpanMid.sound_step ho hn hc hl hQ hO hgood hT with ht | ⟨Ξ, hP, ht⟩ | ⟨Ξ, hSv, -⟩
  · left; rw [ht]; exact SevenSpan.way_self (x l) β
  · right; right
    have hPt := SevenSpanMid.pat_of ho (F := fun j => j ≠ l) (v := (x l).2) (fun j hj => hQ.mem hj) (fun j hj => (inn hj).foll) hP
    have hne : ∀ {j}, (x j).2 ≠ Ξ + (x l).2 - 1 / 2 - rr col j → off (palette col) Ξ (lower (x l).2 x j, col j) ≠ 0 := fun {j} h => by
      have : off (palette col) Ξ (lower (x l).2 x j, col j) = (x j).2 - (Ξ + (x l).2 - 1 / 2 - rr col j) := by
        unfold off row lower; simp only; ring
      rw [this]; exact sub_ne_zero.2 h
    have hco := fun j g (hj : j ≠ l) (hg : g ≠ l) (h : (x j).2 ≠ Ξ + (x l).2 - 1 / 2 - rr col j) (h' : (x g).2 ≠ Ξ + (x l).2 - 1 / 2 - rr col g) =>
      hP.2 _ (hQ.mem hj) _ (hQ.mem hg) (inn hj).foll (inn hg).foll (hne h) (hne h')
    rcases ht with ⟨h | ⟨b, hb, hne, -⟩, -⟩ | ⟨-, ⟨-, k, ⟨q, hq, hf, hk, hcl⟩, ht⟩ | ⟨-, ⟨⟨-, hrow⟩, ht⟩ | ⟨-, ht⟩⟩⟩
    · exact absurd h0 h
    · exact absurd ((base_odd ho).1 hb) hne
    · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      have h3 : off (palette col) Ξ (lower (x l).2 x j, col j) = -(1 / 4) := by
        rcases hcl with h | h
        · exact h.2
        · exact absurd (own_mid _) h.1
      have h4 : (x j).2 - (x l).2 - row Ξ (rk (palette col) (col j)) = -(1 / 4) := h3
      have hk : rr col j = k := hk
      unfold row at h4
      refine ⟨by rw [e1, ht]; ring, _, hPt, hco, β, row Ξ k + (x l).2, b0, b1, by rw [e2, ht]; ring, .inr (.inr ⟨j, hj, ?_, ?_⟩)⟩
      · linarith
      · rw [hk]; unfold row; ring
    · refine ⟨by rw [e1, ht]; ring, _, hPt, hco, β, Ξ + (x l).2, b0, b1, by rw [e2, ht]; ring, .inl ⟨by ring, fun h => ?_⟩⟩
      refine hrow (palette col).card ((rk_pos (mem_palette col l)).trans (rk_le _ _)) le_rfl ?_
      unfold row; linarith
    · exact ⟨by rw [e1, ht, h0]; ring, _, hPt, hco, β, (x l).2, b0, b1, by rw [e2, ht]; ring, .inr (.inl rfl)⟩
  · exact .inr (.inl ⟨_, SevenSpanMid.serves ho hn hc hl hQ hSv⟩)

/-- **A good view of the leader on the middle column**: it stays on this column; it does not go up to the level if it is on the lowest row. -/
theorem mid_good (C : Fix col x y e l) (h0 : (x l).1 = 0) (hS' : Snd col x l) (hL : Look col x l z) :
    z = x l ∨ (∃ Ξ, (∀ j, j ≠ l → Gd col x Ξ j) ∧ ∃ j, j ≠ l ∧ (x j).2 ≠ rowOf col Ξ j) ∨
      (z.1 = 0 ∧ ∃ M, Pat col x (fun j => j ≠ l) M ∧ ∃ β T, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x l).2 + β * (T - (x l).2) ∧
        ((T = M + 1 / 2 ∧ (x l).2 ≠ M - (palette col).card) ∨ T = (x l).2 ∨ ∃ j, j ≠ l ∧ (x j).2 = M - rr col j - 1 / 4 ∧ T = M - rr col j)) :=
  (mid_kin C h0 hS' hL).imp_right (Or.imp_right fun ⟨z1, M, hP, _, h⟩ => ⟨z1, M, hP, h⟩)

/-- **A last signal and the place of the leader**: a follower that reads the rank `k` goes up only if this is not the rank of the leader, or the leader is
on this row; it goes down only if the leader is at the level or on another row. -/
theorem last_place (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (h0 : (x l).1 = 0) (hi : i ≠ l)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hL : Look col x i z) (hz : z.2 ≠ (x i).2) :
    ∃ (M : ℝ) (k : ℕ), 1 ≤ k ∧ k ≤ (palette col).card ∧ (M - k - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ M - k) ∧ Pat col x (fun j => j ≠ l ∧ j ≠ i) M ∧
      ((x i).2 < z.2 → (x i).2 < M - k ∧ (k = rr col l → (x l).2 = M - k)) ∧
      (z.2 < (x i).2 → (x l).2 = M + 1 / 2 ∨ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ ≤ (palette col).card ∧ k₀ ≠ k ∧ (x l).2 = M - k₀) := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have ez : (partWay (x i) (t.1, t.2 + (x i).2) β).2 = (x i).2 + β * t.2 := by unfold partWay; simp only; ring
  rw [ez] at hz ⊢
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [h]; ring)
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd ht stay
  · exact absurd (inn hi) hu
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd (inn hi) hu
  rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, l', hl', hnear, Ξ, k, ⟨hsig, k1, k2, -, hfo, -⟩, -⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c', hc', Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain rfl := (base_odd ho).1 hb
    obtain ⟨j, -, rfl⟩ := (hQ l').1 hl'
    obtain rfl : j = l := SevenSpan.lead_one hn hc ⟨hb0, wide_of_near hnear⟩ hl
    exact (sig_facts ho (on_col hc (inn hi)) hfo k1 k2 Ξ).2.2.2.1 ((congrArg Prod.fst hsig).symm.trans h0)
  · exact absurd ht stay
  · exact absurd ht stay
  swap
  · exact absurd ht stay
  have hself : (((x i).1, (0 : ℝ)), c') ∈ insert (((x i).1, (0 : ℝ)), c') Q := Finset.mem_insert_self _ _
  have hot : ∀ {j}, j ≠ i → (lower (x i).2 x j, col j) ∈ insert (((x i).1, (0 : ℝ)), c') Q := fun hj =>
    Finset.mem_insert_of_mem (hQ.mem hj)
  have hOne := hR.1
  have hpat := SevenSpanMid.pat_of ho (F := fun j => j ≠ l ∧ j ≠ i) (v := (x i).2) (fun j hj => hot hj.2) (fun j hj => (inn hj.1).foll) hOne
  obtain ⟨own1, own2⟩ := hOne.1.2.1 _ hself (inn hi).foll
  have eo : off (palette col) Ξ (((x i).1, (0 : ℝ)), c') = -(row Ξ (rk (palette col) c')) := by unfold off; simp only; ring
  rw [eo] at own1 own2
  have own3 : -(row Ξ (rk (palette col) c')) ≠ 0 → Closest n (insert (((x i).1, (0 : ℝ)), c') Q) (((x i).1, (0 : ℝ)), c') 0 ∧
      0 < row Ξ (rk (palette col) c') := fun h => by
    obtain ⟨b, hb, hcl, h3⟩ := own2 h
    obtain rfl := (base_odd ho).1 hb
    have := (h3.resolve_right fun h => h.2 (own_mid _)).1
    rw [eo] at this
    exact ⟨hcl, by linarith⟩
  have r0 : 0 ≤ row Ξ (rk (palette col) c') := by
    by_contra hneg
    rw [not_le] at hneg
    linarith [(own3 (by linarith)).2]
  have r1 : row Ξ (rk (palette col) c') ≤ 1 / 4 := by linarith [(abs_le.1 own1).1]
  have er : row Ξ (rk (palette col) c') = Ξ + (x i).2 - 1 / 2 - (rk (palette col) c' : ℕ) - (x i).2 := by unfold row; ring
  -- the place of the leader in the view
  have lone : ∀ q ∈ insert (((x i).1, (0 : ℝ)), c') Q, Near q.1.1 0 → q = (lower (x i).2 x l, col l) := fun q hq hw => by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact absurd hw ((inn hi).foll 0 hb0)
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      by_cases hj : j = l
      · rw [hj]
      · exact absurd hw ((inn hj).foll 0 hb0)
  have near : Near (lower (x i).2 x l).1 0 := by
    show |(x l).1 - 0| < 1 / 3; rw [h0]; norm_num
  have hlQ : (lower (x i).2 x l, col l) ∈ insert (((x i).1, (0 : ℝ)), c') Q := hot (Ne.symm hi)
  refine ⟨Ξ + (x i).2 - 1 / 2, rk (palette col) c', rk_pos hc', rk_le _ _, ⟨by linarith, by linarith⟩, hpat, fun hup => ?_, fun hdn => ?_⟩
  · have tpos : 0 < t.2 := by
      by_contra h
      have := mul_nonneg b0 (neg_nonneg.2 (not_lt.1 h))
      linarith
    have key : t = ((x i).1, row Ξ (rk (palette col) c')) ∧ ¬ ((∃ b, Needs n (palette col) (insert (((x i).1, (0 : ℝ)), c') Q) Ξ (x i).1 c' b) ∧
        ¬ LowerOff n (palette col) (insert (((x i).1, (0 : ℝ)), c') Q) Ξ c') := by
      rcases hRep with ⟨h, -⟩ | ⟨-, ⟨hN, ⟨hSt, ⟨-, ht⟩ | ⟨hno, -⟩⟩ | ⟨-, ht⟩⟩ | ⟨hN, ht⟩⟩
      · exact absurd ho h.1
      · rw [ht] at tpos; simp only at tpos; linarith
      · obtain ⟨⟨b, hN⟩, -⟩ := hN
        exact (hno ⟨b, hN, by rw [(base_odd ho).1 hN.1]; exact own_mid _⟩).elim
      · exact absurd ht stay
      · exact ⟨ht, hN⟩
    obtain ⟨ht, hN⟩ := key
    rw [ht] at tpos
    have tpos : 0 < row Ξ (rk (palette col) c') := tpos
    refine ⟨by linarith, fun hk => ?_⟩
    have hcl : c' = col l := rk_inj hc' (mem_palette col l) hk
    by_contra hne
    refine hN ⟨⟨0, hb0, (own3 (by linarith)).1, _, hlQ, h0, hcl.symm, fun h => hne ?_⟩, ?_⟩
    · have h : (x l).2 - (x i).2 = row Ξ (rk (palette col) c') := h
      linarith
    · rintro ⟨b, hb, q, hq, hw, hlt, -⟩
      obtain rfl := (base_odd ho).1 hb
      rw [lone q hq hw, hcl] at hlt
      exact lt_irrefl _ hlt
  · have tneg : t.2 < 0 := by
      by_contra h
      have := mul_nonneg b0 (not_lt.1 h)
      linarith
    obtain ⟨⟨b, hb, -, q, hq, q1, q2, q3⟩, hSt⟩ : (∃ b, Needs n (palette col) (insert (((x i).1, (0 : ℝ)), c') Q) Ξ (x i).1 c' b) ∧
        Three.Settled n (palette col) (insert (((x i).1, (0 : ℝ)), c') Q) Ξ c' := by
      rcases hRep with ⟨h, -⟩ | ⟨-, ⟨hN, ⟨hSt, ⟨-, ht⟩ | ⟨hno, -⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
      · exact absurd ho h.1
      · exact ⟨hN.1, hSt⟩
      · obtain ⟨⟨b, hN⟩, -⟩ := hN
        exact (hno ⟨b, hN, by rw [(base_odd ho).1 hN.1]; exact own_mid _⟩).elim
      · exact absurd ht stay
      · rw [ht] at tneg; exact absurd tneg (not_lt.2 r0)
    obtain rfl := (base_odd ho).1 hb
    obtain rfl := lone q hq (by rw [q1]; unfold Near; norm_num)
    have q3 : (x l).2 - (x i).2 ≠ row Ξ (rk (palette col) c') := q3
    rcases (hSt.1 0 hb0 _ hlQ near).2 with h | ⟨k₀, a1, a2, a3⟩
    · have h : (x l).2 - (x i).2 = Ξ := h
      left; linarith
    · have a3 : (x l).2 - (x i).2 = row Ξ k₀ := a3
      refine .inr ⟨k₀, a1, a2, fun h => q3 (by rw [a3, h]), ?_⟩
      unfold row at a3; linarith

/-- **The rule of the break, with the lowest follower**: as `SevenOddExact.breaks_home`, and `w` is the height of a follower above the leader. -/
theorem breaks_low (C : Fix col x y e l) (hS : ¬ Snd col x l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hH : ∀ H, ¬ SevenOver.HomeX x H) (hT : Turn col x l ρ z) :
    ∃ (β s w : ℝ) (t : ℝ × ℝ), (0 ≤ β ∧ β ≤ 1) ∧ (s = 1 ∨ s = -1) ∧ ((∃ j, j ≠ l ∧ (x j).2 - (x l).2 = w) ∧ ∀ j, j ≠ l → w ≤ (x j).2 - (x l).2) ∧
      (z.1 = (x l).1 + β * (t.1 - (x l).1) ∧ z.2 = (x l).2 + β * t.2) ∧ (0 < ρ → 0 < β) ∧
      Sel (|(x l).1| = 2 / 5) (t.2 = 0)
        (Sel (2 * ((palette col).card : ℝ) + 2 ≤ w) (t = (0 + s * (2 / 5), 0))
          (Sel (|(x l).1| < 2 / 5 ∧ w + 3 / 4 < 0) (t = (0 + s / 2, 0)) (t = ((x l).1, w - 2 * (palette col).card - 2)))) := by
  have hl := C.hl
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hTq : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact absurd hw (C.inn hj b hb)
  have e1 : z.1 = (x l).1 + β * (t.1 - (x l).1) := by rw [hz]; rfl
  have e2 : z.2 = (x l).2 + β * t.2 := by rw [hz]; unfold partWay; simp only; ring
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd ((SevenOver.homeAt_iff hA).1 hH') (hH _)
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x l).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd C.ho).1 hb'
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, hBot, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x l).2) hS'
    have back : ∀ S : GridView m, Length.down (-(x l).2) (Length.down (x l).2 S) = S := fun S => by
      unfold Length.down
      rw [Finset.image_image]
      refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
      show (((q.1.1, q.1.2 - (x l).2 - -(x l).2), q.2) : (ℝ × ℝ) × Fin m) = q
      rw [sub_neg_eq_add, sub_add_cancel]
    rwa [back] at h
  rw [hTq] at hBot
  have hs1 : outward σ 0 (x l).1 = 1 ∨ outward σ 0 (x l).1 = -1 := by
    unfold outward
    rw [ite_eq_left rfl]
    by_cases h0 : (x l).1 = 0
    · rw [ite_eq_left h0]; exact hσ
    · rw [ite_eq_right h0]
      rcases lt_or_gt_of_ne h0 with h | h
      · exact .inr (Real.sign_of_neg h)
      · exact .inl (Real.sign_of_pos h)
  refine ⟨β, outward σ 0 (x l).1, w, t, ⟨b0, b1⟩, hs1, ⟨?_, fun j hj => hBot.2 _ (hQ.mem hj) (C.fol hj)⟩, ⟨e1, e2⟩, fun hρ => ?_, ?_⟩
  · obtain ⟨⟨q, hq, -, hqw⟩, -⟩ := hBot
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact ⟨j, hj, hqw⟩
  · refine lt_of_le_of_ne b0 fun h => ?_
    rcases hd with hd | hd
    · rw [← h] at hd; norm_num at hd
    · have : z = x l := by rw [hz, ← h]; unfold partWay; simp
      rw [this] at hd
      unfold Service.sqDist at hd
      nlinarith
  · unfold BreakAt at hB
    rw [offs_mid] at hB
    rcases hB with ⟨h, ⟨-, l', hl', ⟨b, hb, hne, -⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩ | h
    · exact absurd ((base_odd C.ho).1 hb) hne
    · exact .inl ⟨h, by rw [ht]⟩
    · exact .inl ⟨h, by rw [ht]⟩
    · exact .inr h

end looks

/-! ## The states -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a b b' : Fin n} {u : Fin n → ℝ} {z : ℝ × ℝ}
  {v Ξ M ρ : ℝ} {k : ℕ}

/-- **Follower `j` is fixed**: it is not `a`, and it has the first rank, or a follower of the last rank is nearer to the middle.  `u` are the abscissae. -/
def Fd (col : Fin n → Fin m) (u : Fin n → ℝ) (l a j : Fin n) : Prop :=
  j ≠ l ∧ j ≠ a ∧ (rr col j = 1 ∨ ∃ i, i ≠ l ∧ rr col i = 2 ∧ |u i| < |u j|)

/-- **What the team must satisfy in every proof below**: two colours, `a` of the first and the leader of the last rank, a follower of the last rank, two
fixed followers. -/
structure Crew0 (col : Fin n → Fin m) (u : Fin n → ℝ) (l a : Fin n) : Prop where
  k2 : (palette col).card = 2
  al : a ≠ l
  ra : rr col a = 1
  rl : rr col l = 2
  h1 : ∃ h, h ≠ l ∧ rr col h = 2
  e1 : ∀ i, ∃ p, Fd col u l a p ∧ p ≠ i

/-- **The teams of this file**: moreover two followers of the last rank; and if all fixed followers are `i` and `b`, the signal points for `i` are nearer to
the middle column than those for `b` on the same side.  Only `St0.lev` uses this. -/
structure Crew (col : Fin n → Fin m) (u : Fin n → ℝ) (l a : Fin n) : Prop extends Crew0 col u l a where
  h2 : ∀ i, ∃ h, h ≠ l ∧ h ≠ i ∧ rr col h = 2
  e2 : ∀ i b, i ≠ l → Fd col u l a b → rr col b = 1 → i ≠ b → (∃ p, Fd col u l a p ∧ p ≠ i ∧ p ≠ b) ∨
    ∀ k k', 1 ≤ k → k ≤ 2 → 1 ≤ k' → k' ≤ 2 → 0 < (sig n 2 0 0 (u i) k).1 * (sig n 2 0 0 (u b) k').1 →
      |(sig n 2 0 0 (u i) k).1| < |(sig n 2 0 0 (u b) k').1|

/-- **The level of a view beside the middle column is `v`**, if all followers but `i` are good and the leader is on a signal point for `i`. -/
def Lev (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (b : Fin n) : Prop :=
  ∀ ⦃i Ξ⦄, (x l).1 ≠ 0 → i ≠ l → Ξ - 1 / 3 ≤ (x l).2 → (x l).2 < Ξ → |(x l).1| ≤ 1 / 3 → (∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) →
    (i = b ∨ ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ (x l).1 = (sig n 2 0 0 (u i) k).1) → Ξ = v

/-- **Heights of a leader that is beside the middle column or goes there**, while it is at most `2/5` from the middle: near the level; or horizontally, with a
follower more than `3/4` below; or far below all followers. -/
def Hh (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop :=
  ((x l).1 ≠ 0 ∨ (y l).1 ≠ 0) → (|(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5) →
    (v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2) ∨
      ((y l).2 = (x l).2 ∧ v - 2 < (x l).2 ∧ ∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 3 / 4 ∧ (y j).2 < (x l).2 - 3 / 4) ∨
      ((x l).2 ≤ v - 13 / 4 ∧ (y l).2 ≤ v - 13 / 4 ∧ (|(x l).1| ≤ 2 / 5 → |(y l).1| ≤ 2 / 5))

/-- `p` is on the side of `P`, not nearer to the middle, and not higher while it is less than `2/5` from the middle. -/
def Bd (P p : ℝ × ℝ) : Prop := 0 < P.1 * p.1 ∧ |P.1| ≤ |p.1| ∧ (|p.1| < 2 / 5 → p.2 ≤ P.2)

/-- **`a` is on its right row or below it, and the leader has the last rank.**  All fixed followers but `b` rest on their rows under `v`.  Either `b` is `a`,
or `b` has been called for the wrong rank, and since then the leader goes outwards from the signal point of this call.
If a follower goes up, the leader is on the lowest row or below it, or the follower is `a`, less than `1/4` below its right row. -/
structure St0 (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (a b : Fin n) : Prop where
  ab : ∀ j, j ≠ l → (x j).1 = u j
  dn : ∀ j, Fd col u l a j → j ≠ b → y j = x j ∧ (x j).2 = v - rr col j - 1 / 2
  fx : ∀ j, j ≠ l → v - 11 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v - rr col j - 1 / 2
  fy : ∀ j, j ≠ l → v - 11 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - rr col j - 1 / 2
  xl : v - 35 / 4 ≤ (x l).2 ∧ (x l).2 ≤ v
  yl : v - 35 / 4 ≤ (y l).2 ∧ (y l).2 ≤ v
  hh : Hh x y l v
  up : (x l).1 = 0 → (y l).2 ≤ (x l).2 ∨ v - 5 / 2 < (x l).2
  rs0 : ∀ j, j ≠ l → (x j).2 < (y j).2 → ((x l).2 ≤ v - 5 / 2 ∧ (y l).2 ≤ v - 5 / 2) ∨ (j = a ∧ v - 7 / 4 ≤ (x a).2)
  ld : (b = a ∧ (Go x y l ∨ Hm col x y l v)) ∨
    (Fd col u l a b ∧ rr col b = 1 ∧ (x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x ∧ Bd (sig n 2 0 v (u b) 2) (x l))

/-- **`St0`, and the target of `a` is more than `1/4` below its right row.** -/
structure St (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (a b : Fin n) : Prop extends St0 col x y u l v a b where
  ya : (y a).2 < v - 7 / 4

/-- In the state `St` a follower goes up only if the leader is on the lowest row or below it. -/
theorem St.rs (I : St col x y u l v a b) (j : Fin n) (hj : j ≠ l) (h : (x j).2 < (y j).2) : (x l).2 ≤ v - 5 / 2 ∧ (y l).2 ≤ v - 5 / 2 :=
  (I.rs0 j hj h).resolve_right fun ⟨h1, h3⟩ => by rw [h1] at h; linarith [I.ya]

/-- The leader is on the only place where `a` can still be called. -/
def Spot (v : ℝ) (p : ℝ × ℝ) : Prop := (p.1 ≠ 0 ∧ rad v p = 1 / 9) ∨ (p.1 = 0 ∧ p.2 = v - 5 / 2)

/-- The leader has passed this place. -/
def Past (v : ℝ) (p : ℝ × ℝ) : Prop := (p.1 ≠ 0 ∧ 1 / 9 < rad v p) ∨ (p.1 = 0 ∧ p.2 < v - 5 / 2)

/-- The leader is beside the middle column or low. -/
def Low (v : ℝ) (p : ℝ × ℝ) : Prop := p.1 ≠ 0 ∨ p.2 ≤ v - 7 / 4

theorem Bd.out {P p z : ℝ × ℝ} {F : Fin n → Prop} (h : Bd P p) (hP : |P.1| < 1 / 3) (o : Out p z F x) : Bd P z := by
  obtain ⟨h1, h3, h4⟩ := h
  have hs : 0 < P.1 * z.1 := by
    by_contra hn
    have e1 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p.1) (not_lt.1 hn)
    have e2 := mul_pos h1 o.side
    have e3 : P.1 * p.1 * (p.1 * z.1) = p.1 ^ 2 * (P.1 * z.1) := by ring
    linarith
  refine ⟨hs, ?_, fun hz => ?_⟩
  · by_cases hp : |p.1| < 2 / 5
    · exact h3.trans (o.near hp).1
    · linarith [o.far (not_lt.1 hp)]
  · have hp : |p.1| < 2 / 5 := by
      by_contra hp
      linarith [o.far (not_lt.1 hp)]
    exact (o.near hp).2.1.trans (h4 hp)

/-- On the circle there is only the signal point itself. -/
theorem Bd.eq {P p : ℝ × ℝ} (h : Bd P p) (hP : rad v P = 1 / 9) (hv : P.2 < v) (hp : rad v p ≤ 1 / 9) (h3 : |p.1| ≤ 1 / 3) : p = P := by
  obtain ⟨h1, h4, h5⟩ := h
  have h5 := h5 (by linarith)
  have q1 := sq_le_sq.2 h4
  unfold rad at hP hp
  have q3 : (P.2 - v) ^ 2 ≤ (p.2 - v) ^ 2 := by nlinarith
  have e1 : p.1 ^ 2 = P.1 ^ 2 := by linarith
  have e2 : (p.2 - v) ^ 2 = (P.2 - v) ^ 2 := by linarith
  refine Prod.ext ?_ ?_
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with h | h
    · exact h
    · rw [h] at h1; nlinarith [sq_nonneg P.1]
  · nlinarith

namespace Crew0

variable (K : Crew0 col u l a)
include K

theorem kc : ((palette col).card : ℝ) = 2 := by rw [K.k2]; norm_num

theorem num (j : Fin n) : (rr col j = 1 ∧ ((rr col j : ℕ) : ℝ) = 1) ∨ (rr col j = 2 ∧ ((rr col j : ℕ) : ℝ) = 2) := by
  have h1 : 1 ≤ rr col j := rk_pos (mem_palette col j)
  have h3 : rr col j ≤ 2 := by rw [← K.k2]; exact rk_le _ _
  have : rr col j = 1 ∨ rr col j = 2 := by omega
  rcases this with h | h
  · exact .inl ⟨h, by rw [h]; norm_num⟩
  · exact .inr ⟨h, by rw [h]; norm_num⟩

theorem mate (C : Fix col x y e l) : ∃ p, Fd col u l a p ∧ rr col p = 1 := by
  obtain ⟨p, h1, h3⟩ := C.tw a
  have h : rr col p = 1 := by rw [← K.ra]; unfold rr; rw [h3]
  exact ⟨p, ⟨fun h' => by rw [h', K.rl] at h; omega, h1, .inl h⟩, h⟩

end Crew0

namespace St0

variable (I : St0 col x y u l v a b) (K : Crew0 col u l a) (C : Fix col x y e l)
include I

theorem mid (h0 : (x l).1 = 0) : b = a := I.ld.elim (fun h => h.1) fun h => absurd h0 h.2.2.1

/-- For the teams of this file the level is `v`. -/
theorem lev (K : Crew col u l a) : Lev col x u l v b := by
  intro i Ξ h0 hi r1 r2 hlt hG hS
  obtain ⟨h, h1, h2, h3⟩ := K.h2 i
  obtain ⟨hx1, hx2⟩ : v - 11 / 4 ≤ (x h).2 ∧ (x h).2 ≤ v - 5 / 2 := by
    have hx := I.fx h h1
    rw [h3] at hx; push_cast at hx
    exact ⟨hx.1, by linarith⟩
  have hg := hG h h1 h2
  simp only [Gd, row_eq] at hg
  rw [h3] at hg; push_cast at hg
  have hi' : v - 2 < (x l).2 := by
    rcases I.hh (.inl h0) (.inl (by linarith)) with ⟨p, -⟩ | ⟨-, p, -⟩ | ⟨p, -, -⟩
    · linarith
    · exact p
    · rcases hg with hg | hg <;> linarith
  have key : ∀ p, Fd col u l a p → p ≠ i → p ≠ b → Ξ = v := fun p hp p1 p2 => by
    have hx := (I.dn p hp p2).2
    have hq := hG p hp.1 p1
    simp only [Gd, row_eq] at hq
    rcases K.num p with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hx hq
    · rcases hq with hq | hq
      · exfalso; rcases hg with hg | hg <;> linarith
      · linarith
    · rcases hq with hq | hq
      · exfalso; linarith
      · linarith
  rcases I.ld with ⟨hba, -⟩ | ⟨hb, hb1, -, -, p1, p2, -⟩
  · obtain ⟨p, hp, hpi⟩ := K.e1 i
    exact key p hp hpi (by rw [hba]; exact hp.2.1)
  · by_cases hib : i = b
    · obtain ⟨p, hp, hpi⟩ := K.e1 i
      exact key p hp hpi (by rw [← hib]; exact hpi)
    · rcases K.e2 i b hi hb hb1 hib with ⟨p, hp, q1, q2⟩ | h
      · exact key p hp q1 q2
      · exfalso
        obtain ⟨k, k1, k2, hk⟩ := hS.resolve_left hib
        have eP : (sig n 2 0 v (u b) 2).1 = (sig n 2 0 0 (u b) 2).1 := rfl
        rw [hk, eP] at p1 p2
        have := h k 2 k1 k2 one_le_two le_rfl (by rw [mul_comm]; exact p1)
        linarith

include K

/-- A follower of the last rank. -/
theorem last : ∃ h, h ≠ l ∧ rr col h = 2 ∧ v - 11 / 4 ≤ (x h).2 ∧ (x h).2 ≤ v - 5 / 2 := by
  obtain ⟨h, h1, h4⟩ := K.h1
  have hx := I.fx h h1
  rw [h4] at hx; push_cast at hx
  exact ⟨h, h1, h4, hx.1, by linarith⟩

/-- If all followers are good for one level and the leader is on the middle column, this is `v`, and all are on their rows. -/
theorem lev_mid (C : Fix col x y e l) (h0 : (x l).1 = 0) (hG : ∀ j, j ≠ l → Gd col x Ξ j) : Ξ = v ∧ ∀ j, j ≠ l → (x j).2 = v - rr col j - 1 / 2 := by
  obtain ⟨h, h1, h3, hx1, hx2⟩ := I.last K
  obtain ⟨p, hp, hp1⟩ := K.mate C
  have hx := (I.dn p hp (by rw [I.mid h0]; exact hp.2.1)).2
  have hg := hG h h1
  have hq := hG p hp.1
  simp only [Gd, row_eq] at hg hq
  rw [h3] at hg; rw [hp1] at hx hq; push_cast at hg hx hq
  have hv : Ξ = v := by rcases hq with hq | hq <;> rcases hg with hg | hg <;> linarith
  subst hv
  refine ⟨rfl, fun j hj => ?_⟩
  have := (I.fx j hj).2
  have := rr_one col j
  rcases hG j hj with h | h
  · linarith
  · rw [row_eq] at h; exact h

/-- **A pattern of last signals is that of `v`.** -/
theorem pin (C : Fix col x y e l) (h0 : (x l).1 = 0) (hi : i ≠ l) (h : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) : M = v - 1 / 2 := by
  obtain ⟨p, hp, hpi⟩ := K.e1 i
  have hx := (I.dn p hp (by rw [I.mid h0]; exact hp.2.1)).2
  have h1 := (h.1 p ⟨hp.1, hpi⟩).2
  obtain ⟨g, g1, g2, g3⟩ := h.exact C.ho C.hn C.hc C.hl hi
  have := (I.fx g g1).2
  linarith

include C

/-- **A good view beside the middle column**: nobody has been called, all followers are on their rows, and the leader is on a ray of the signals of `v`. -/
theorem snd_off (L : Lev col x u l v b) (h0 : (x l).1 ≠ 0) (h : Snd col x l) : b = a ∧ (∀ j, j ≠ l → (x j).2 = v - rr col j - 1 / 2) ∧
    ∃ q, q ≠ l ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t := by
  obtain ⟨-, Ξ, q, hq, ⟨t, t0, t1, ht⟩, -, hf⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 h
  obtain ⟨r0, r1, r2, r3⟩ := C.ray hq t0 t1 ht
  have r2 : (x l).2 < Ξ := by
    obtain ⟨-, d2, -, -, -⟩ := C.facts (p := signalFor col x 0 Ξ q) (Ξ := Ξ) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl
    refine lt_of_le_of_ne r2 fun h => h0 ?_
    have e2 : (x l).2 = Ξ + t * ((signalFor col x 0 Ξ q).2 - Ξ) := by rw [ht]; rfl
    have e3 : t * ((signalFor col x 0 Ξ q).2 - Ξ) = 0 := by linarith
    have e4 : t = 0 := (mul_eq_zero.1 e3).resolve_right fun h => by linarith
    rw [ht, e4]; unfold onWay; simp
  have hv : Ξ = v := by
    by_cases hj : ∃ j, j ≠ l ∧ ¬ Gd col x Ξ j
    · obtain ⟨j, j1, j2⟩ := hj
      have hs := ((or_assoc.2 (hf j j1)).resolve_left j2).2.2
      refine L h0 j1 r1 r2 r3 (fun i i1 i2 => ?_) (.inr ⟨rr col j, rk_pos (mem_palette col j), by rw [← K.k2]; exact rk_le _ _, ?_⟩)
      · rcases or_assoc.2 (hf i i1) with h | ⟨-, -, h⟩
        · exact h
        · exact absurd (C.dec i1 j1 (rk_pos (mem_palette col i)) (rk_le _ _) (rk_pos (mem_palette col j)) (rk_le _ _) h hs).1 i2
      · rw [hs]; unfold signalFor; rw [I.ab j j1, K.k2]; rfl
    · push Not at hj
      have hb : b ≠ l := I.ld.elim (fun h => by rw [h.1]; exact K.al) fun h => h.1.1
      exact L h0 hb r1 r2 r3 (fun i i1 _ => hj i i1) (.inl rfl)
  subst hv
  have hE : ∀ j, j ≠ l → (x j).2 = Ξ - rr col j - 1 / 2 := fun j hj => by
    have h3 := (I.fx j hj).2
    have := rr_one col j
    rcases hf j hj with h | h | ⟨h, -⟩
    · linarith
    · rw [row_eq] at h; exact h
    · rw [row_eq] at h; linarith
  refine ⟨?_, hE, q, hq, t, t0, t1, ht⟩
  rcases I.ld with ⟨h, -⟩ | ⟨hb, hb1, -, -, hB⟩
  · exact h
  exfalso
  obtain ⟨c1, c2, -, -, -⟩ := C.facts (p := sig n 2 0 Ξ (u b) 2) (Ξ := Ξ) (j := b) (k := 2) hb.1 one_le_two K.k2.ge (by rw [I.ab b hb.1, K.k2])
  have hr := (C.ray hq t0 t1 ht).1
  have e1 := hB.eq c1 c2 (by rw [hr]; nlinarith) r3
  have : t = 1 := by
    rw [e1, c1] at hr
    nlinarith
  have ht' : x l = signalFor col x 0 Ξ q := by rw [ht, this]; unfold onWay; ext <;> simp
  have := C.dec hq hb.1 (rk_pos (mem_palette col q)) (rk_le _ _) one_le_two K.k2.ge ht' (by rw [e1, I.ab b hb.1, K.k2])
  obtain ⟨h5, h6⟩ := this
  rw [h5] at h6
  have : rr col b = 2 := h6
  omega

/-- **When `a` has passed its row by more than `1/4`, no view of the leader is good.** -/
theorem no_snd (L : Lev col x u l v b) (hx : (x a).2 < v - 7 / 4) : ¬ Snd col x l := fun h => by
  have ha : ((rr col a : ℕ) : ℝ) = 1 := by rw [K.ra]; norm_num
  by_cases h0 : (x l).1 = 0
  · rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 h with ⟨M, hM⟩ | hG
    · obtain rfl := I.pin K C h0 K.al (hM.mono fun j hj => hj.1)
      linarith [(hM.1 a K.al).1]
    · linarith [(I.lev_mid K C h0 hG).2 a K.al]
  · linarith [(I.snd_off K C L h0 h).2.1 a K.al]

/-- **No homecoming.** -/
theorem no_home (H : ℝ) : ¬ SevenOver.HomeX x H := fun ⟨h1, h2, b', l', hl', hne⟩ => by
  obtain ⟨rfl, rfl⟩ := C.ld hl'
  obtain ⟨h, h3, -, hx1, hx2⟩ := I.last K
  obtain ⟨⟨-, h4⟩, h5⟩ := h2 0 l' C.hl
  rw [offs_mid] at h4 h5
  have hf := h1 h (C.inn h3)
  have := abs_nonneg (x l').1
  rcases I.hh (.inl hne) (.inl h4) with ⟨p, -⟩ | ⟨-, -, j, j1, p, -⟩ | ⟨p, -, -⟩
  · linarith
  · linarith [h1 j (C.inn j1)]
  · linarith

/-- **A complete break is settled.** -/
theorem settled (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  obtain ⟨g, g1, -, g2, g3⟩ := I.last K
  have hg := h3 g (C.inn g1)
  have h0 : (x l).1 ≠ 0 := fun h => by rw [h, abs_zero] at h1; norm_num at h1
  have key : |(y l).1| = 2 / 5 ∧ (x l).2 ≤ v - 13 / 4 := by
    rcases I.hh (.inl h0) (.inl h1.le) with ⟨p, -⟩ | ⟨-, p, -⟩ | ⟨p, -, q⟩
    · linarith
    · linarith
    refine ⟨le_antisymm (q h1.le) ?_, p⟩
    rcases I.ld with ⟨-, (⟨-, o⟩ | ⟨h, -⟩) | ⟨q, hq, t, t', t0, t1, t2, p1, -⟩⟩ | ⟨-, -, -, o, -⟩
    · exact o.far h1.ge
    · exact absurd h h0
    · linarith [(C.ray hq (t0.trans t1) t2 p1).2.2.2]
    · exact o.far h1.ge
  intro b' l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact key.1⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  linarith [(I.fy f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1, key.2]

omit K in
/-- **A move keeps the state.** -/
theorem move (K : Crew0 col u l a) (h : Mv x y x') (C' : Fix col x' y e l) : St0 col x' y u l v a b := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  have sg : ∀ {q}, q ≠ l → signalFor col x' 0 v q = signalFor col x 0 v q := fun hq => by unfold signalFor; rw [C.same C' hq]
  have hm : Hm col x y l v → Hm col x' y l v ∧ v - 1 / 3 ≤ (x' l).2 ∧ v - 1 / 3 ≤ (y l).2 := fun ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩ => by
    have e3 : x' l = onWay 0 v (signalFor col x 0 v q) (t + β * (t' - t)) := by rw [hβ, p1, p2, way_ray]
    have s0 : t' ≤ t + β * (t' - t) := by nlinarith
    have s1 : t + β * (t' - t) ≤ t := by nlinarith
    exact ⟨⟨q, hq, _, t', t0, s0, s1.trans t2, by rw [sg hq]; exact e3, by rw [sg hq]; exact p2⟩,
      (C.ray hq (t0.trans s0) (s1.trans t2) e3).2.1, (C.ray hq t0 (t1.trans t2) p2).2.1⟩
  have hh : (((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x) ∨ (x l).1 = 0) → Hh x' y l v := fun G hne hx => by
    have hne' : (x l).1 ≠ 0 ∨ (y l).1 ≠ 0 := by
      by_contra hno
      push Not at hno
      rcases hne with h | h
      · exact h (by rw [e1, hno.1, hno.2]; ring)
      · exact h hno.2
    have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
      rcases G with ⟨-, h1⟩ | h0
      swap
      · left; rw [h0, abs_zero]; norm_num
      by_contra hno
      push Not at hno
      obtain ⟨n1, n2⟩ := hno
      have hx := hx.resolve_right (not_le.2 n2)
      rw [e1, (mix_abs h1.side b0 b1).1] at hx
      nlinarith [mul_nonneg b0 (sub_nonneg.2 n2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 n1.le)]
    rcases I.hh hne' hx' with ⟨p1, p2⟩ | ⟨p1, p2, j, j1, j2, j3⟩ | ⟨p1, p2, p3⟩
    · exact .inl ⟨h.ge p1 p2, p2⟩
    · have e4 : (x' l).2 = (x l).2 := by rw [e2, p1]; ring
      exact .inr (.inl ⟨by rw [e4]; exact p1, by rw [e4]; exact p2, j, j1, by rw [e4]; exact mv_lt h j2 j3, by rw [e4]; exact j3⟩)
    · refine .inr (.inr ⟨h.le p1 p2, p2, fun h5 => ?_⟩)
      by_contra h6
      rcases G with ⟨-, h1⟩ | h0
      · by_cases h7 : |(x l).1| ≤ 2 / 5
        · exact h6 (p3 h7)
        · rw [not_le] at h6 h7
          rw [e1, (mix_abs h1.side b0 b1).1] at h5
          nlinarith [mul_nonneg b0 (sub_nonneg.2 h6.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h7.le)]
      · exact h6 (p3 (by rw [h0, abs_zero]; norm_num))
  refine ⟨fun j hj => (C.same C' hj).trans (I.ab j hj), fun j hj hb => ?_, fun j hj => ⟨h.ge (I.fx j hj).1 (I.fy j hj).1, h.le (I.fx j hj).2 (I.fy j hj).2⟩,
    I.fy, ⟨h.ge I.xl.1 I.yl.1, h.le I.xl.2 I.yl.2⟩, I.yl, ?_, fun h0 => ?_, fun j hj hlt => ?_, ?_⟩
  · rw [h.fix (I.dn j hj hb).1]; exact I.dn j hj hb
  · rcases I.ld with ⟨-, (G | ⟨h0, -⟩) | H⟩ | ⟨-, -, h0, o, -⟩
    · exact hh (.inl G)
    · exact hh (.inr h0)
    · exact fun _ _ => .inl (hm H).2
    · exact hh (.inl ⟨h0, o⟩)
  · by_cases hx0 : (x l).1 = 0
    · rcases I.up hx0 with h1 | h1
      · exact .inl (by rw [e2]; nlinarith)
      · rcases le_or_gt (y l).2 (x l).2 with h3 | h3
        · exact .inl (by rw [e2]; nlinarith)
        · exact .inr (by rw [e2]; nlinarith)
    · rcases I.ld with ⟨-, (⟨-, o⟩ | ⟨h1, -⟩) | H⟩ | ⟨-, -, -, o, -⟩
      · have := (out_step (x := x) o b0 b1).side
        rw [← hβ, h0, mul_zero] at this; exact absurd this (lt_irrefl _)
      · exact absurd h1 hx0
      · exact .inr (by linarith [(hm H).2.1])
      · have := (out_step (x := x) o b0 b1).side
        rw [← hβ, h0, mul_zero] at this; exact absurd this (lt_irrefl _)
  · have hlt' := not_le.1 fun h' => absurd (h.ge h' le_rfl) (not_le.2 hlt)
    rcases I.rs0 j hj hlt' with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact .inl ⟨h.le h1 h3, h3⟩
    · rw [h1] at hlt'
      exact .inr ⟨h1, h.ge h3 (h3.trans hlt'.le)⟩
  · rcases I.ld with ⟨hb, G⟩ | ⟨hb, hb1, h0, o, hB⟩
    · exact .inl ⟨hb, G.imp (fun G => G.move h) fun H => (hm H).1⟩
    · have hs := out_step (x := x) o b0 b1
      have hm := o.move b0 b1
      rw [← hβ] at hs hm
      have c5 := (C.facts (p := sig n 2 0 v (u b) 2) (Ξ := v) (j := b) (k := 2) hb.1 one_le_two K.k2.ge (by rw [I.ab b hb.1, K.k2])).2.2.2.2
      refine .inr ⟨hb, hb1, fun h' => ?_, hm.mono fun j hj => hj.elim, hB.out c5 hs⟩
      have := hs.side; rw [h', mul_zero] at this; exact lt_irrefl _ this

omit K C in
/-- Follower `i` with a new target; `b'` is the follower that is not fixed after it. -/
theorem put (K : Crew0 col u l a) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (hb : ∀ j, Fd col u l a j → j ≠ i → j ≠ b' → j ≠ b)
    (h1 : v - 11 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ v - rr col i - 1 / 2)
    (h3 : Fd col u l a i → i ≠ b' → y' i = x i ∧ (x i).2 = v - rr col i - 1 / 2)
    (h4 : (y' i).2 ≤ (x i).2 ∨ ((x l).2 ≤ v - 5 / 2 ∧ (y l).2 ≤ v - 5 / 2) ∨ (i = a ∧ v - 7 / 4 ≤ (x a).2))
    (h5 : (b' = a ∧ (Go x y l ∨ Hm col x y l v)) ∨
      (Fd col u l a b' ∧ rr col b' = 1 ∧ (x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x ∧ Bd (sig n 2 0 v (u b') 2) (x l))) :
    St0 col x y' u l v a b' := by
  have hl := hy l hi.symm
  refine ⟨I.ab, fun j hj hjb => ?_, I.fx, fun j hj => ?_, I.xl, by rw [hl]; exact I.yl, fun hne hx => ?_, by rw [hl]; exact I.up, fun j hj hlt => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; exact h3 hj hjb
    · rw [hy j h]; exact I.dn j hj (hb j hj h hjb)
  · by_cases h : j = i
    · subst h; exact h1
    · rw [hy j h]; exact I.fy j hj
  · rw [hl] at hne hx ⊢
    refine (I.hh hne hx).imp_right (Or.imp_left fun ⟨p1, p2, j, j1, j2, j3⟩ => ⟨p1, p2, ?_⟩)
    by_cases h : j = i
    · subst h
      rcases h4 with h4 | ⟨h4, -⟩ | ⟨h4, h4'⟩
      · exact ⟨j, j1, j2, by linarith⟩
      · linarith
      · obtain ⟨g, g1, g2, -, g4⟩ := I.last K
        have g5 := (I.fy g g1).2
        rw [g2] at g5; push_cast at g5
        have hg : g ≠ j := fun h => by have := K.ra; rw [← h4, ← h, g2] at this; omega
        rw [← h4] at h4'
        exact ⟨g, g1, by linarith, by rw [hy g hg]; linarith⟩
    · exact ⟨j, j1, j2, by rw [hy j h]; exact j3⟩
  · rw [hl]
    by_cases h : j = i
    · subst h; exact h4.resolve_left (not_le.2 hlt)
    · rw [hy j h] at hlt; exact I.rs0 j hj hlt
  · unfold Go Hm at h5 ⊢
    rw [hl]; exact h5

/-- **A follower looks.**  The target of `a` stays more than `1/4` below its right row if the place is.  Once `a` is below its right row and the leader is beside the middle column or low, only `a` can get a new target, and only while the leader
is on one place. -/
theorem foll_look (L : Lev col x u l v b) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (_ : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) :
    (∃ b', St0 col x y' u l v a b') ∧ (i = a → (x a).2 < v - 7 / 4 → (y' a).2 < v - 7 / 4) ∧ ((x a).2 < v - 7 / 4 → Low v (x l) → y' i = x i ∨ i = a ∧ Spot v (x l)) := by
  have ha : ((rr col a : ℕ) : ℝ) = 1 := by rw [K.ra]; norm_num
  have hfi := I.fx i hi
  have keep : ∀ j, Fd col u l a j → j ≠ i → j ≠ b → j ≠ b := fun _ _ _ h => h
  have low : y' i = x i → i = a → (x a).2 < v - 7 / 4 → (y' a).2 < v - 7 / 4 := fun h h' h3 => by rw [← h', h, h']; exact h3
  have still : y' i = x i → ∃ b', St0 col x y' u l v a b' := fun h =>
    ⟨b, I.put K hi hy keep (by rw [h]; exact hfi) (fun h1 h3 => ⟨h, (I.dn i h1 h3).2⟩) (.inl (by rw [h])) I.ld⟩
  by_cases h0 : (x l).1 = 0
  · have hba := I.mid h0
    rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨M, k, hs⟩
    · exact ⟨still h, low h, fun _ _ => .inl h⟩
    by_cases hz : (y' i).2 = (x i).2
    · have h := Prod.ext hs.side hz
      exact ⟨still h, low h, fun _ _ => .inl h⟩
    obtain rfl := I.pin K C h0 hi hs.pat
    obtain ⟨M', k', k1, k2, ho, hP, hup, hdn⟩ := last_place C.ho C.hn C.hc C.hl h0 hi hW hL hz
    obtain rfl := I.pin K C h0 hi hP
    obtain ⟨z1, z2⟩ := hs.new
    obtain ⟨o1, o2⟩ := hs.own
    have hk2 := hs.k2
    have hk1 := hs.k1
    rw [K.k2] at k2 hk2
    have two : ∀ {k : ℕ}, 1 ≤ k → k ≤ 2 → (v - 1 / 2 - k - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ v - 1 / 2 - k) → (x i).2 < v - 7 / 4 → k = 2 := by
      intro k k1 k2 ho hlt
      by_contra h
      have : k = 1 := by omega
      rw [this] at ho; push_cast at ho; linarith [ho.1]
    -- a fixed follower does not move
    have nof : ¬ Fd col u l a i := fun hF => by
      have hx := (I.dn i hF (by rw [hba]; exact hF.2.1)).2
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · obtain ⟨d1, d2, -⟩ := hs.down hlt
        rw [K.rl] at d1
        rcases hF.2.2 with h | ⟨g, g1, g2, g3⟩
        · rw [h] at hx; rw [d1] at o2; push_cast at hx o2; linarith
        · have hgi : g ≠ i := fun h => by rw [h] at g3; exact lt_irrefl _ g3
          have := d2 g g1 hgi (by rw [g2, d1])
          rw [I.ab i hi, I.ab g g1] at this
          linarith
      · obtain ⟨h1, -⟩ := hup hgt
        rcases K.num i with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hx
        · have h3 : k' = 1 := by
            by_contra h
            have : k' = 2 := by omega
            rw [this] at ho; push_cast at ho; linarith [ho.2]
          rw [h3] at h1; push_cast at h1; linarith
        · have h3 := two k1 k2 ho (by linarith)
          rw [h3] at h1; push_cast at h1; linarith
    by_cases hlt : (x i).2 < v - 7 / 4
    swap
    · have hia : i = a := by
        by_contra hia
        rcases K.num i with ⟨h, -⟩ | ⟨-, e⟩
        · exact absurd ⟨hi, hia, .inl h⟩ nof
        · rw [e] at hfi; exact hlt (by linarith [hfi.2])
      rw [not_lt] at hlt
      have hk : k = 1 := by
        by_contra h
        have : k = 2 := by omega
        rw [this] at o2; push_cast at o2; linarith
      rw [hk] at z1 z2; push_cast at z1 z2
      have hri : ((rr col i : ℕ) : ℝ) = 1 := by rw [hia]; exact ha
      refine ⟨⟨b, I.put K hi hy keep ⟨by linarith, by linarith⟩ (fun h => absurd h nof) (.inr (.inr ⟨hia, by rw [← hia]; exact hlt⟩)) I.ld⟩,
        fun _ h => ?_, fun h => ?_⟩ <;> · rw [← hia] at h; linarith
    have hk := two hk1 hk2 ⟨o1, o2⟩ hlt
    have hk' := two k1 k2 ho hlt
    rw [hk] at z1 z2; push_cast at z1 z2
    have hri : ((rr col i : ℕ) : ℝ) ≤ 2 := by rcases K.num i with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]; norm_num
    refine ⟨⟨b, I.put K hi hy keep ⟨by linarith, by linarith⟩ (fun h => absurd h nof) ?_ I.ld⟩, fun h _ => by rw [← h]; linarith, fun hx hlow => .inr ⟨?_, .inr ⟨h0, ?_⟩⟩⟩
    · rcases le_or_gt (y' i).2 (x i).2 with h | h
      · exact .inl h
      · right
        have h3 := (hup h).2 (by rw [hk']; exact K.rl.symm)
        rw [hk'] at h3; push_cast at h3
        exact .inl ⟨by linarith, (I.up h0).elim (fun h => by linarith) fun h => by linarith⟩
    · by_contra hia
      linarith [(hP.1 a ⟨K.al, fun h => hia h.symm⟩).1]
    · have hlow : (x l).2 ≤ v - 7 / 4 := hlow.resolve_left fun h => h h0
      rcases lt_or_gt_of_ne hz with h | h
      · exfalso
        rcases hdn h with h | ⟨k₀, a1, a2, a3, a4⟩
        · linarith
        · rw [K.k2] at a2
          have : k₀ = 1 := by omega
          rw [this] at a4; push_cast at a4; linarith
      · have h3 := (hup h).2 (by rw [hk']; exact K.rl.symm)
        rw [hk'] at h3; push_cast at h3; linarith
  · rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
    · exact ⟨still h, low h, fun _ _ => .inl h⟩
    obtain ⟨c1, c2, c3, -, c5⟩ := C.facts hi k1 k2 k3
    have k3' : x l = sig n 2 0 Ξ (u i) k := by rw [k3, I.ab i hi, K.k2]
    obtain rfl := L h0 hi c3.le c2 c5.le hG (.inr ⟨k, k1, by rw [← K.k2]; exact k2, by rw [k3']; rfl⟩)
    have hk : ((k : ℕ) : ℝ) ≤ 2 := by rw [← K.kc]; exact_mod_cast k2
    unfold row at z2 r1
    have h1 : Ξ - 11 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ Ξ - rr col i - 1 / 2 := ⟨by linarith, z3.trans hfi.2⟩
    refine ⟨?_, fun h h' => by rw [← h] at h' ⊢; exact z3.trans_lt h', fun hx _ => .inr ⟨?_, .inl ⟨h0, c1⟩⟩⟩
    swap
    · by_contra hia
      have := (I.fx a K.al).2
      rcases hG a K.al fun h => hia h.symm with h | h
      · linarith
      · rw [row_eq] at h; linarith
    by_cases hF : Fd col u l a i ∧ i ≠ b
    swap
    · exact ⟨b, I.put K hi hy keep h1 (fun h h' => absurd ⟨h, h'⟩ hF) (.inl z3) I.ld⟩
    obtain ⟨hF, hib⟩ := hF
    have hx := (I.dn i hF hib).2
    by_cases hz : y' i = x i
    · exact still hz
    have hlt : (y' i).2 < (x i).2 := lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)
    have hr : rr col i = 1 ∧ k = 2 := by
      have h3 : rr col i < k := by
        have : ((rr col i : ℕ) : ℝ) < k := by linarith
        exact_mod_cast this
      have h4 : 1 ≤ rr col i := rk_pos (mem_palette col i)
      rw [K.k2] at k2
      omega
    obtain ⟨hr1, rfl⟩ := hr
    have hB : Bd (sig n 2 0 Ξ (u i) 2) (x l) := by
      rw [← k3']
      exact ⟨by have := sq_pos_of_ne_zero h0; nlinarith, le_rfl, fun _ => le_rfl⟩
    rcases I.ld with ⟨hba, G⟩ | ⟨hb, hb1, -, -, hB'⟩
    · have hO : Out (x l) (y l) (fun _ : Fin n => False) x := by
        rcases G with (⟨-, o⟩ | ⟨h, -⟩) | ⟨q, hq, t, t', t0, t1, t2, p1, -⟩
        · exact o
        · exact absurd h h0
        · exfalso
          have hr := (C.ray hq (t0.trans t1) t2 p1).1
          have ht : t = 1 := by rw [c1] at hr; nlinarith
          have p1 : x l = signalFor col x 0 Ξ q := by rw [p1, ht]; unfold onWay; ext <;> simp
          obtain ⟨h5, h6⟩ := C.dec hq hi (rk_pos (mem_palette col q)) (rk_le _ _) k1 k2 p1 k3
          rw [h5] at h6
          have : rr col i = 2 := h6
          omega
      exact ⟨i, I.put K hi hy (fun j hj _ _ => by rw [hba]; exact hj.2.1) h1 (fun _ h => absurd rfl h) (.inl z3)
        (.inr ⟨hF, hr1, h0, hO, hB⟩)⟩
    · exfalso
      have e3 : sig n 2 0 Ξ (u b) 2 = sig n (palette col).card 0 Ξ (x b).1 2 := by rw [I.ab b hb.1, K.k2]
      obtain ⟨d1, d2, -, -, -⟩ := C.facts hb.1 one_le_two k2 e3
      have := hB'.eq d1 d2 c1.le c5.le
      exact hib (C.dec hi hb.1 k1 k2 one_le_two k2 k3 (this.trans e3)).1

end St0

namespace St

variable (I : St col x y u l v a b) (K : Crew0 col u l a) (C : Fix col x y e l)
include I

include C in
/-- **A move keeps the state `St`.** -/
theorem move (K : Crew0 col u l a) (h : Mv x y x') (C' : Fix col x' y e l) : St col x' y u l v a b :=
  { toSt0 := I.toSt0.move C K h C', ya := I.ya }

include K C

/-- **A follower looks in the state `St`.** -/
theorem foll_look (L : Lev col x u l v b) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) :
    (∃ b', St col x y' u l v a b') ∧ ((x a).2 < v - 7 / 4 → Low v (x l) → y' i = x i ∨ i = a ∧ Spot v (x l)) := by
  obtain ⟨⟨b', S⟩, h1, h3⟩ := I.toSt0.foll_look K C L hW hi hyi hy hL
  refine ⟨⟨b', { toSt0 := S, ya := ?_ }⟩, h3⟩
  by_cases h : i = a
  · exact h1 h (by rw [← h, ← hyi, h]; exact I.ya)
  · rw [hy a fun h' => h h'.symm]; exact I.ya

end St

end states

section leader

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a b : Fin n} {u : Fin n → ℝ} {v ρ : ℝ}

/-- **The leader goes outwards, or is on the middle column and does not go up.** -/
def Dw (x y : Fin n → ℝ × ℝ) (l : Fin n) : Prop :=
  ((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x) ∨ ((x l).1 = 0 ∧ (y l).2 ≤ (x l).2)

/-- From `p` to `q` the leader does not come nearer to `(0, v)`, or it goes down on the middle column. -/
def Fw (v : ℝ) (p q : ℝ × ℝ) : Prop :=
  (p.1 ≠ 0 → q.1 ≠ 0 ∧ (rad v p ≤ rad v q ∨ 4 / 25 ≤ rad v q)) ∧ (p.1 = 0 → q.2 ≤ p.2)

theorem Fw.low {p q : ℝ × ℝ} (h : Fw v p q) (hp : Low v p) : Low v q := by
  by_cases h0 : p.1 = 0
  · exact .inr ((h.2 h0).trans (hp.resolve_left fun h => h h0))
  · exact .inl (h.1 h0).1

theorem past_of {q : ℝ × ℝ} (h : q.2 < v - 5 / 2) : Past v q := by
  by_cases h0 : q.1 = 0
  · exact .inr ⟨h0, h⟩
  · refine .inl ⟨h0, ?_⟩
    unfold rad; nlinarith [sq_nonneg q.1]

theorem Fw.past {p q : ℝ × ℝ} (h : Fw v p q) (hp : Past v p) : Past v q := by
  rcases hp with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · obtain ⟨h3, h4⟩ := h.1 h0
    exact .inl ⟨h3, h4.elim h1.trans_le fun h => by linarith⟩
  · exact past_of ((h.2 h0).trans_lt h1)

theorem Fw.spot {p q : ℝ × ℝ} (h : Fw v p q) (hp : Spot v p) : Spot v q ∨ Past v q := by
  rcases hp with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · obtain ⟨h3, h4⟩ := h.1 h0
    rcases h4 with h4 | h4
    · rcases h4.eq_or_lt with h5 | h5
      · exact .inl (.inl ⟨h3, by rw [← h5]; exact h1⟩)
      · exact .inr (.inl ⟨h3, by linarith⟩)
    · exact .inr (.inl ⟨h3, by linarith⟩)
  · rcases (h.2 h0).eq_or_lt with h3 | h3
    · by_cases hq : q.1 = 0
      · exact .inl (.inr ⟨hq, by rw [h3]; exact h1⟩)
      · exact .inr (.inl ⟨hq, by unfold rad; rw [h3, h1]; nlinarith [sq_nonneg q.1]⟩)
    · exact .inr (past_of (by linarith))

theorem Dw.fw (h : Dw x y l) (hv : (x l).2 ≤ v) : Fw v (x l) (y l) := by
  rcases h with ⟨h0, o⟩ | ⟨h0, h1⟩
  · exact ⟨fun _ => ⟨fun h' => by have := o.side; rw [h', mul_zero] at this; exact lt_irrefl _ this, rad_ge o hv⟩, fun h => absurd h h0⟩
  · exact ⟨fun h => absurd h0 h, fun _ => h1⟩

/-- A move keeps `Dw`. -/
theorem Dw.move (G : Dw x y l) (h : Mv x y x') (hv : (x l).2 ≤ v) : Dw x' y l ∧ Fw v (x l) (x' l) := by
  have hG : Go x y l := G.imp id fun h => ⟨h.1, .inr h.2⟩
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  rcases G with ⟨h0, o⟩ | ⟨h0, h1⟩
  · have hs := out_step (x := x) o b0 b1
    rw [← hβ] at hs
    have hne : (x' l).1 ≠ 0 := fun h' => by have := hs.side; rw [h', mul_zero] at this; exact lt_irrefl _ this
    exact ⟨(hG.move h).imp id fun h => absurd h.1 hne, fun _ => ⟨hne, rad_ge hs hv⟩, fun h => absurd h h0⟩
  · refine ⟨?_, fun h => absurd h0 h, fun _ => by rw [e2]; nlinarith⟩
    rcases hG.move h with h | ⟨h, -⟩
    · exact .inl h
    · exact .inr ⟨h, by rw [e2]; nlinarith⟩

namespace St0

variable (I : St0 col x y u l v a b) (K : Crew0 col u l a) (C : Fix col x y e l)
include I

/-- The leader with a new target. -/
theorem steer (hy : ∀ j, j ≠ l → y' j = y j) (_ : Crew0 col u l a) (h1 : v - 35 / 4 ≤ (y' l).2 ∧ (y' l).2 ≤ v) (h2 : Hh x y' l v)
    (h3 : (x l).1 = 0 → (y' l).2 ≤ (x l).2 ∨ v - 5 / 2 < (x l).2) (h4 : (x l).2 ≤ v - 5 / 2 → (y' l).2 ≤ v - 5 / 2)
    (h5 : (b = a ∧ (Go x y' l ∨ Hm col x y' l v)) ∨
      (Fd col u l a b ∧ rr col b = 1 ∧ (x l).1 ≠ 0 ∧ Out (x l) (y' l) (fun _ : Fin n => False) x ∧ Bd (sig n 2 0 v (u b) 2) (x l))) :
    St0 col x y' u l v a b :=
  ⟨I.ab, fun j hj hb => by rw [hy j hj.1]; exact I.dn j hj hb, I.fx, fun j hj => by rw [hy j hj]; exact I.fy j hj,
    I.xl, h1, h2, h3, fun j hj hlt => by rw [hy j hj] at hlt; exact (I.rs0 j hj hlt).imp_left fun h => ⟨h.1, h4 h.1⟩, h5⟩

include K C

/-- **The leader looks on the middle column.** -/
theorem lead_mid (L : Lev col x u l v b) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 = 0) (hT : Turn col x l ρ (y' l)) :
    St0 col x y' u l v a b ∧ (0 < ρ → ¬ Snd col x l → (y' l).2 ≤ (x l).2 ∧ Low v (y' l) ∧ ((x l).2 ≤ v - 5 / 2 → Past v (y' l))) := by
  have hba := I.mid h0
  have hL : Look col x l (y' l) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  obtain ⟨X1, X2⟩ := I.xl
  by_cases hS : Snd col x l
  · refine ⟨?_, fun _ hn => absurd hS hn⟩
    -- the leader is not below the lowest row
    have hlow : v - 5 / 2 ≤ (x l).2 ∧ ((x a).2 ≠ v - 3 / 2 → v - 3 / 2 ≤ (x l).2) := by
      rcases place C h0 hS with hG | ⟨Ξ, h1, h2, h3⟩
      · have := (I.lev_mid K C h0 hG).1
        exact ⟨by linarith, fun _ => by linarith⟩
      · obtain ⟨p, hp, hp1⟩ := K.mate C
        have hx := (I.dn p hp (by rw [hba]; exact hp.2.1)).2
        have h5 := (h1 p hp.1).2
        have h6 := h3 a K.al
        have h7 := (h1 a K.al).2
        rw [K.ra] at h6 h7; rw [K.kc] at h2; push_cast at h6 h7
        have hΞ : v ≤ Ξ := by linarith
        refine ⟨by linarith, fun hne => ?_⟩
        by_cases h : (x a).2 = Ξ - 1 - 1 / 2
        · have := (I.fx a K.al).2
          rw [K.ra] at this; push_cast at this
          exact absurd (by linarith) hne
        · linarith [h6 h]
    have fin : (y' l).1 = 0 → v - 5 / 2 ≤ (y' l).2 → (y' l).2 ≤ v → ((y' l).2 ≤ (x l).2 ∨ v - 5 / 2 < (x l).2) → St0 col x y' u l v a b :=
      fun z1 z2 z3 z4 => I.steer hy K ⟨by linarith, z3⟩ (fun h => absurd h (by push Not; exact ⟨h0, z1⟩)) (fun _ => z4)
        (fun h => by rcases z4 with h' | h' <;> linarith) (.inl ⟨hba, .inl (.inr ⟨h0, .inl z1⟩)⟩)
    rcases mid_good C h0 hS hL with h | ⟨Ξ, hG, j, j1, j2⟩ | ⟨z1, M, hP, β, T, b0, b1, hz, hT'⟩
    · exact fin (by rw [h]; exact h0) (by rw [h]; exact hlow.1) (by rw [h]; exact X2) (.inl (by rw [h]))
    · exfalso
      obtain ⟨rfl, h⟩ := I.lev_mid K C h0 hG
      exact j2 (by rw [row_eq]; exact h j j1)
    · obtain rfl := I.pin K C h0 K.al (hP.mono fun j hj => hj.1)
      rw [K.kc] at hT'
      have hT2 : v - 5 / 2 ≤ T ∧ T ≤ v ∧ (T ≤ (x l).2 ∨ v - 5 / 2 < (x l).2) := by
        rcases hT' with ⟨h, h'⟩ | h | ⟨j, j1, j2, h⟩
        · exact ⟨by linarith, by linarith, .inr (lt_of_le_of_ne hlow.1 fun h => h' (by linarith))⟩
        · rw [h]; exact ⟨hlow.1, X2, .inl le_rfl⟩
        · rcases K.num j with ⟨e, e'⟩ | ⟨-, e'⟩
          · have hj : j = a := by
              by_contra hja
              have := (I.dn j ⟨j1, hja, .inl e⟩ (by rw [hba]; exact hja)).2
              linarith
            rw [e'] at h j2
            rw [hj] at j2
            have := hlow.2 (by linarith)
            exact ⟨by linarith, by linarith, .inl (by linarith)⟩
          · rw [e'] at h
            exact ⟨by linarith, by linarith, .inl (by linarith [hlow.1])⟩
      obtain ⟨t1, t2, t3⟩ := hT2
      refine fin z1 (by rw [hz]; nlinarith [hlow.1]) (by rw [hz]; nlinarith) (t3.imp_left fun h => by rw [hz]; nlinarith)
  · obtain ⟨β, s, w, t, ⟨b0, b1⟩, hs, ⟨⟨j, j1, jw⟩, hw⟩, ⟨e1, e2⟩, hβ, hB⟩ := breaks_low C hS hW (I.no_home K C) hT
    obtain ⟨g, g1, -, g2, g3⟩ := I.last K
    have hwg := hw g g1
    have hj := I.fx j j1
    have hjr := rr_one col j
    rw [h0] at e1
    rw [K.kc, h0, abs_zero] at hB
    have as : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs0 : s ≠ 0 := fun h => by rw [h, abs_zero] at as; norm_num at as
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, rfl⟩ | ⟨h, ⟨⟨-, h'⟩, rfl⟩ | ⟨h', rfl⟩⟩⟩
    · norm_num at h
    · -- far below
      simp only at e1 e2
      have z2 : (y' l).2 = (x l).2 := by rw [e2]; ring
      have z1 : (y' l).1 = β * s * (2 / 5) := by rw [e1]; ring
      have za : |(y' l).1| ≤ 2 / 5 := by rw [z1, abs_mul, abs_mul, as, abs_of_nonneg b0, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]; linarith
      refine ⟨I.steer hy K (by rw [z2]; exact I.xl) (fun _ _ => .inr (.inr ⟨by linarith, by linarith, fun _ => za⟩)) (fun _ => .inl z2.le) (fun h => by rw [z2]; exact h)
        (.inl ⟨hba, .inl (.inr ⟨h0, .inr z2.le⟩)⟩), fun hρ _ => ⟨z2.le, .inr (by linarith), fun _ => past_of (by linarith)⟩⟩
    · -- sideways
      simp only at e1 e2
      have z2 : (y' l).2 = (x l).2 := by rw [e2]; ring
      have z1 : (y' l).1 = β * (s / 2) := by rw [e1]; ring
      have hv : v - 2 < (x l).2 := by linarith
      have wit : ∃ g, g ≠ l ∧ (x g).2 < (x l).2 - 3 / 4 ∧ (y g).2 < (x l).2 - 3 / 4 := by
        by_cases hge : (y j).2 < (x l).2 - 3 / 4
        · exact ⟨j, j1, by linarith, hge⟩
        rcases I.rs0 j j1 (by linarith [not_lt.1 hge]) with ⟨h, -⟩ | ⟨h, h3⟩
        · linarith
        · rw [← h] at h3
          obtain ⟨q, q1, q2, -, q4⟩ := I.last K
          have q5 := (I.fy q q1).2
          rw [q2] at q5; push_cast at q5
          exact ⟨q, q1, by linarith, by linarith⟩
      obtain ⟨q, q1, q2, q3⟩ := wit
      refine ⟨I.steer hy K (by rw [z2]; exact I.xl) (fun _ _ => .inr (.inl ⟨z2, hv, q, q1, q2, by rw [hy q q1]; exact q3⟩)) (fun _ => .inl z2.le) (fun h => by rw [z2]; exact h)
        (.inl ⟨hba, .inl (.inr ⟨h0, .inr z2.le⟩)⟩), fun hρ _ => ⟨z2.le, .inl ?_, fun h => by linarith⟩⟩
      rw [z1]; exact mul_ne_zero (hβ hρ).ne' (div_ne_zero hs0 two_ne_zero)
    · -- straight down
      simp only at e1 e2
      have z1 : (y' l).1 = 0 := by rw [e1]; ring
      have hw6 : w < 6 := by linarith [not_le.1 h]
      have hwl : -(3 / 4) ≤ w := by
        by_contra hlt
        exact h' ⟨by norm_num, by linarith [not_le.1 hlt]⟩
      have z2 : (y' l).2 ≤ (x l).2 := by rw [e2]; nlinarith
      have z3 : v - 35 / 4 ≤ (y' l).2 := by rw [e2]; nlinarith
      refine ⟨I.steer hy K ⟨z3, z2.trans X2⟩ (fun h => absurd h (by push Not; exact ⟨h0, z1⟩)) (fun _ => .inl z2) (fun h => z2.trans h)
        (.inl ⟨hba, .inl (.inr ⟨h0, .inr z2⟩)⟩), fun hρ _ => ⟨z2, .inr (by linarith), fun h => past_of ?_⟩⟩
      have := hβ hρ
      rw [e2]; nlinarith

/-- **The leader breaks beside the middle column.** -/
theorem lead_brk (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 ≠ 0) (hS : ¬ Snd col x l)
    (K' : Brk col x l (y' l)) (hT : Turn col x l ρ (y' l)) :
    Out (x l) (y' l) (fun _ : Fin n => False) x ∧ Hh x y' l v ∧ (0 < ρ → rad v (x l) = 1 / 9 → (y' l).2 = (x l).2 ∧ (y' l).1 ≠ (x l).1) := by
  have hO : Out (x l) (y' l) (fun _ : Fin n => False) x := (K'.out h0).mono fun j hj => hj.elim
  obtain ⟨β, s, w, t, ⟨b0, b1⟩, hs, ⟨⟨j, j1, jw⟩, hw⟩, ⟨e1, e2⟩, hβ, hB⟩ := breaks_low C hS hW (I.no_home K C) hT
  obtain ⟨g, g1, -, g2, g3⟩ := I.last K
  have hwg := hw g g1
  have hj := I.fx j j1
  rw [K.kc] at hB
  have as : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- the part near the level
  have side : |(x l).1| < 2 / 5 → w + 3 / 4 < 0 → (y' l).2 = (x l).2 ∧ (y' l).1 = (x l).1 + β * (s / 2 - (x l).1) := fun h1 h3 => by
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h, -⟩⟩⟩
    · exact absurd h h1.ne
    · linarith
    · exact ⟨by rw [e2]; simp, by rw [e1]; simp⟩
    · exact absurd ⟨h1, h3⟩ h
  refine ⟨hO, fun _ hp => ?_, fun hρ hr => ?_⟩
  · by_cases hx : |(x l).1| ≤ 2 / 5
    · have hz2 : |(x l).1| = 2 / 5 → (y' l).2 = (x l).2 := fun h => by
        rcases hB with ⟨-, h'⟩ | ⟨h', -⟩
        · rw [e2, h', mul_zero, add_zero]
        · exact absurd h h'
      have hz : w + 3 / 4 < 0 → (y' l).2 = (x l).2 := fun h => hx.lt_or_eq.elim (fun h' => (side h' h).1) hz2
      rcases I.hh (.inl h0) (.inl hx) with ⟨p1, -⟩ | ⟨-, p2, i, i1, i2, i3⟩ | ⟨p1, -, -⟩
      · exact .inl ⟨p1, by rw [hz (by linarith)]; exact p1⟩
      · exact .inr (.inl ⟨hz (by linarith [hw i i1]), p2, i, i1, i2, by rw [hy i i1]; exact i3⟩)
      · refine .inr (.inr ⟨p1, K'.le.trans p1, fun _ => ?_⟩)
        rcases hB with ⟨h, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨⟨-, h⟩, -⟩ | ⟨-, rfl⟩⟩⟩
        · exfalso
          refine hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b' l' hb => ?_, fun q hq => ?_⟩)
          · obtain ⟨rfl, rfl⟩ := C.ld hb
            exact ⟨by rw [offs_mid]; exact h, rfl⟩
          · linarith [(I.fx q ((foll_iff C.ho C.hn C.hc C.hl).1 hq)).1]
        · have := SevenOddHeld.abs_mix (X := (x l).1) (Y := 0 + s * (2 / 5)) b0 b1
          rw [← e1] at this
          have h5 : |0 + s * (2 / 5)| = 2 / 5 := by rw [zero_add, abs_mul, as, one_mul]; norm_num
          rw [h5] at this
          nlinarith
        · linarith
        · simp only [sub_self, mul_zero, add_zero] at e1
          rw [e1]; exact hx
    · have hz := hp.resolve_left hx
      rw [not_le] at hx
      rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, rfl⟩ | ⟨-, ⟨⟨h, -⟩, -⟩ | ⟨-, rfl⟩⟩⟩
      · linarith
      · have h3 : (y' l).2 = (x l).2 := by rw [e2]; simp
        exact .inr (.inr ⟨by linarith, by linarith, fun h => absurd h (not_le.2 hx)⟩)
      · linarith
      · simp only [sub_self, mul_zero, add_zero] at e1
        rw [e1] at hz; linarith
  · have h3 : |(x l).1| < 2 / 5 := by
      unfold rad at hr
      exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg ((x l).2 - v)]) (by norm_num)
    have h4 : w + 3 / 4 < 0 := by
      rcases I.hh (.inl h0) (.inl h3.le) with ⟨p1, -⟩ | ⟨-, -, i, i1, i2, -⟩ | ⟨p1, -, -⟩
      · linarith
      · linarith [hw i i1]
      · unfold rad at hr; nlinarith [sq_nonneg (x l).1]
    obtain ⟨z2, z1⟩ := side h3 h4
    refine ⟨z2, fun h => ?_⟩
    have h5 : β * (s / 2 - (x l).1) = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact (hβ hρ).ne' h6
    · have : |s / 2| < 2 / 5 := by rw [sub_eq_zero.1 h6]; exact h3
      rw [abs_div, as] at this; norm_num at this

/-- **The leader looks beside the middle column.** -/
theorem lead_off (L : Lev col x u l v b) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 ≠ 0) (hT : Turn col x l ρ (y' l)) :
    St0 col x y' u l v a b ∧ (0 < ρ → ¬ Snd col x l → Out (x l) (y' l) (fun _ : Fin n => False) x ∧
      (1 / 9 ≤ rad v (x l) → 1 / 9 < rad v (y' l))) := by
  obtain ⟨X1, X2⟩ := I.xl
  by_cases hS : Snd col x l
  · refine ⟨?_, fun _ hn => absurd hS hn⟩
    obtain ⟨hba, hE, q, hq, t, t0, t1, ht⟩ := I.snd_off K C L h0 hS
    obtain ⟨r0, r1, r2, r3⟩ := C.ray hq t0 t1 ht
    have hab : ∀ p : ℝ × ℝ, v - 1 / 3 ≤ p.2 → y' l = p → Hh x y' l v := fun p hp h _ _ => .inl ⟨r1, by rw [h]; exact hp⟩
    have fin : v - 1 / 3 ≤ (y' l).2 → (y' l).2 ≤ v → (Go x y' l ∨ Hm col x y' l v) → St0 col x y' u l v a b := fun h1 h2 h3 =>
      I.steer hy K ⟨by linarith, h2⟩ (hab _ h1 rfl) (fun h => absurd h h0) (fun h => by linarith) (.inl ⟨hba, h3⟩)
    have home : ∀ β, 0 ≤ β → β ≤ 1 → y' l = partWay (x l) (0, v) β → St0 col x y' u l v a b := fun β b0 b1 h => by
      have e0 : ((0 : ℝ), v) = onWay 0 v (signalFor col x 0 v q) 0 := by unfold onWay; simp
      have h : y' l = onWay 0 v (signalFor col x 0 v q) (t + β * (0 - t)) := by rw [h, e0]; nth_rw 1 [ht]; rw [way_ray]
      have s0 : 0 ≤ t + β * (0 - t) := by nlinarith
      have s1 : t + β * (0 - t) ≤ t := by nlinarith
      obtain ⟨-, q1, q2, -⟩ := C.ray hq s0 (s1.trans t1) h
      exact fin q1 q2 (.inr ⟨q, hq, t, _, s0, s1, t1, ht, h⟩)
    rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, -, -⟩ | K' | ⟨-, hD⟩
    · exfalso
      obtain ⟨g, g1, g4, -, -⟩ := I.last K
      have e1 := (h1 g g1).symm.trans (hE g g1)
      have e3 := (h1 a K.al).symm.trans (hE a K.al)
      rw [g4] at e1; rw [K.ra] at e3; push_cast at e1 e3; linarith
    · have hO : Out (x l) (y' l) (fun _ : Fin n => False) x := (K'.out h0).mono fun j hj => hj.elim
      obtain ⟨g, g1, -, g2, g3⟩ := I.last K
      have hz : (x l).2 ≤ (y' l).2 := by
        by_contra hlt
        have := K'.dn (by linarith) (not_le.1 hlt) g g1
        linarith
      exact fin (r1.trans hz) (K'.le.trans r2) (.inl (.inl ⟨h0, hO⟩))
    rcases hD with h | ⟨-, ⟨M, hP, h⟩ | ⟨Ξ, hG, β, b0, b1, h⟩⟩
    · exact fin (by rw [h]; exact r1) (by rw [h]; exact r2) (.inl (.inl ⟨h0, by rw [h]; exact Out.self h0⟩))
    · obtain ⟨β, b0, b1, h⟩ := h h0
      have hM : M = v - 1 / 2 := by
        obtain ⟨g, g1, -, g3⟩ := (hP.mono (F' := fun j => j ≠ l ∧ j ≠ a) fun j hj => hj.1).exact C.ho C.hn C.hc C.hl K.al
        linarith [hE g g1]
      exact home β b0 b1 (by rw [h, hM, sub_add_cancel])
    have hv : Ξ = v := by
      obtain ⟨g, g1, g4, -, -⟩ := I.last K
      have e1 := hE g g1
      have e3 := hE a K.al
      have d1 := hG g g1
      have d3 := hG a K.al
      simp only [Gd, row_eq] at d1 d3
      rw [g4] at e1 d1; rw [K.ra] at e3 d3; push_cast at e1 d1 e3 d3
      rcases d1 with d1 | d1 <;> rcases d3 with d3 | d3 <;> linarith
    subst hv
    rcases h with ⟨h, -⟩ | ⟨-, g, hg, s, s0, p1, h⟩ | ⟨-, h⟩
    · exact absurd h h0
    swap
    · exact home β b0 b1 h
    obtain ⟨c1, c2, -, -, c5⟩ := C.facts (p := signalFor col x 0 Ξ g) (Ξ := Ξ) hg (rk_pos (mem_palette col g)) (rk_le _ _) rfl
    have e1 : (x l).1 = s * (signalFor col x 0 Ξ g).1 := by rw [p1]; unfold onWay; simp only; ring
    have e2 : (x l).2 = Ξ + s * ((signalFor col x 0 Ξ g).2 - Ξ) := by rw [p1]; rfl
    have s1 : s ≤ 1 := by
      have : rad Ξ (x l) = s ^ 2 * (1 / 9) := by rw [← c1]; unfold rad; rw [e1, e2]; ring
      rw [r0] at this
      nlinarith
    have h : y' l = onWay 0 Ξ (signalFor col x 0 Ξ g) (s + β * (1 - s)) := by
      rw [h, p1]; unfold partWay onWay; ext <;> simp only <;> ring
    have u0 : s ≤ s + β * (1 - s) := by nlinarith
    have u1 : s + β * (1 - s) ≤ 1 := by nlinarith
    generalize s + β * (1 - s) = w at h u0 u1
    obtain ⟨-, q1, q2, -⟩ := C.ray hg (s0.le.trans u0) u1 h
    have e4 : (y' l).1 = w * (signalFor col x 0 Ξ g).1 := by rw [h]; unfold onWay; simp only; ring
    have e5 : (y' l).2 = Ξ + w * ((signalFor col x 0 Ξ g).2 - Ξ) := by rw [h]; rfl
    refine fin q1 q2 (.inl (.inl ⟨h0, ?_, fun _ => ⟨?_, by rw [e2, e5]; nlinarith, fun _ _ h => h.elim⟩, fun h' => by linarith⟩))
    · have : 0 < (signalFor col x 0 Ξ g).1 ^ 2 := sq_pos_of_ne_zero fun h' => h0 (by rw [e1, h', mul_zero])
      have := mul_pos (mul_pos s0 (s0.trans_le u0)) this
      rw [e1, e4]; linarith
    · rw [e1, e4, abs_mul, abs_mul, abs_of_pos s0, abs_of_pos (s0.trans_le u0)]
      exact mul_le_mul_of_nonneg_right u0 (abs_nonneg _)
  · have K' : Brk col x l (y' l) := by
      rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, h2, h3⟩ | K' | ⟨h, -⟩
      · exfalso
        refine I.no_home K C V ⟨fun f hf => h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), fun b' l' hb => ?_, 0, l, C.hl, h0⟩
        obtain ⟨rfl, rfl⟩ := C.ld hb
        rw [offs_mid]
        exact ⟨⟨abs_nonneg _, h2⟩, h3⟩
      · exact K'
      · exact absurd h hS
    obtain ⟨hO, hh, hne⟩ := I.lead_brk K C hW hy h0 hS K' hT
    refine ⟨I.steer hy K ⟨?_, K'.le.trans X2⟩ hh (fun h => absurd h h0) (fun h => K'.le.trans h) ?_, fun hρ _ => ⟨hO, fun hr => ?_⟩⟩
    · have := K'.ge (v - 11 / 4) (fun j hj => (I.fx j hj).1) (by rw [K.kc]; linarith)
      rw [K.kc] at this; linarith
    · rcases I.ld with ⟨hba, -⟩ | ⟨hb, hb1, -, -, hB⟩
      · exact .inl ⟨hba, .inl (.inl ⟨h0, hO⟩)⟩
      · exact .inr ⟨hb, hb1, h0, hO, hB⟩
    · rcases hr.eq_or_lt with h | h
      swap
      · exact (rad_ge hO X2).elim h.trans_le fun h => by linarith
      obtain ⟨z2, z1⟩ := hne hρ h.symm
      have hlt : |(x l).1| < 2 / 5 := by
        unfold rad at h
        exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg ((x l).2 - v)]) (by norm_num)
      have h1 := sq_le_sq.2 (hO.near hlt).1
      rw [h]
      unfold rad
      rw [z2]
      have : (x l).1 ^ 2 ≠ (y' l).1 ^ 2 := fun h' => by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h' | h'
        · exact z1 h'.symm
        · have := hO.side; rw [h'] at this; nlinarith [sq_nonneg (y' l).1]
      have := lt_of_le_of_ne h1 this
      linarith

/-- **The leader looks and the view is not good**: it does not come back, and it goes away from the place where `a` can be called. -/
theorem lead_look (L : Lev col x u l v b) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) :
    St0 col x y' u l v a b ∧ (0 < ρ → ¬ Snd col x l → Dw x y' l ∧ Low v (y' l) ∧ (Spot v (x l) ∨ Past v (x l) → Past v (y' l))) := by
  by_cases h0 : (x l).1 = 0
  · obtain ⟨h1, h3⟩ := I.lead_mid K C L hW hy h0 hT
    refine ⟨h1, fun hρ hx => ?_⟩
    obtain ⟨z1, z2, z3⟩ := h3 hρ hx
    refine ⟨.inr ⟨h0, z1⟩, z2, fun h => z3 ?_⟩
    rcases h with (⟨h, -⟩ | ⟨-, h⟩) | ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h0 h
    · exact h.le
    · exact absurd h0 h
    · exact h.le
  · obtain ⟨h1, h3⟩ := I.lead_off K C L hW hy h0 hT
    refine ⟨h1, fun hρ hx => ?_⟩
    obtain ⟨hO, hr⟩ := h3 hρ hx
    have hne : (y' l).1 ≠ 0 := fun h' => by have := hO.side; rw [h', mul_zero] at this; exact lt_irrefl _ this
    refine ⟨.inl ⟨h0, hO⟩, .inl hne, fun h => .inl ⟨hne, hr ?_⟩⟩
    rcases h with (⟨-, h⟩ | ⟨h, -⟩) | ⟨-, h⟩ | ⟨h, -⟩
    · exact h.ge
    · exact absurd h h0
    · exact h.le
    · exact absurd h h0

end St0

/-- **The leader looks when `a` is far below its row**: it does not come back, and it goes away from the place where `a` can be called. -/
theorem St.lead_look (I : St col x y u l v a b) (K : Crew0 col u l a) (C : Fix col x y e l) (L : Lev col x u l v b)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) :
    St col x y' u l v a b ∧ (0 < ρ → (x a).2 < v - 7 / 4 → Dw x y' l ∧ Low v (y' l) ∧ (Spot v (x l) ∨ Past v (x l) → Past v (y' l))) := by
  obtain ⟨h1, h3⟩ := I.toSt0.lead_look K C L hW hy hT
  exact ⟨{ toSt0 := h1, ya := by rw [hy a K.al]; exact I.ya }, fun hρ hx => h3 hρ (I.toSt0.no_snd K C L hx)⟩

end leader

/-! ## Runs -/

section runs

open SevenQuiet (looks_in)
open SevenOddHeld (look_turn event Going)
open SevenOddEnter (Soon NearRow Held rests_of_units near_of_close)
open SevenOddPending (PeAt ServedAt short keeps_pe start_pe held_level)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ v : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {u : Fin w.1.n → ℝ}
  {l i j a b : Fin w.1.n} {s T t t₁ : ℕ}

/-- In the state at time `t`, if it is `St`, the level of every view beside the middle column is `v`. -/
abbrev LevAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (u : Fin w.1.n → ℝ) (l a : Fin w.1.n) (t : ℕ) : Prop :=
  ∀ b, St w.1.col (plc r α c t) (tgt r α c t) u l v a b → Lev w.1.col (plc r α c t) u l v b

/-- The state at time `t` is `St`, for some `b`. -/
abbrev StAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (u : Fin w.1.n → ℝ) (l a : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ b, St w.1.col (plc r α c t) (tgt r α c t) u l v a b

/-- What one event keeps when `a` is far below its row. -/
structure Nx (x y x' y' : Fin w.1.n → ℝ × ℝ) (l a : Fin w.1.n) (v : ℝ) : Prop where
  dw : Dw x' y' l
  fx : Fw v (x l) (x' l)
  fy : y' l = y l ∨ Fw v (y l) (y' l)
  re : Low v (x l) → ∀ i, i ≠ l → y i = x i → y' i = x' i ∨ i = a ∧ Spot v (x l)

/-- **One event keeps the state.** -/
theorem st_step (G : Going r α c v e l (fun j => j ≠ l) s T) (K : Crew0 w.1.col u l a) (ht : s ≤ t)
    (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h) (L : LevAt r α c v u l a t) (I : StAt r α c v u l a t) :
    StAt r α c v u l a (t + 1) ∧ ((plc r α c t a).2 < v - 7 / 4 → (plc r α c (t + 1) a).2 < v - 7 / 4 ∧
      (r.Looks t l → Dw (plc r α c (t + 1)) (tgt r α c (t + 1)) l ∧ Low v (tgt r α c (t + 1) l) ∧
        (Spot v (plc r α c t l) ∨ Past v (plc r α c t l) → Past v (tgt r α c (t + 1) l))) ∧
      (Dw (plc r α c t) (tgt r α c t) l → Nx (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) l a v)) := by
  obtain ⟨b, I⟩ := I
  have L := L b I
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  have hv := I.xl.2
  have back : r.Looks t l → (plc r α c t a).2 < v - 7 / 4 → Dw (plc r α c (t + 1)) (tgt r α c (t + 1)) l ∧ Low v (tgt r α c (t + 1) l) ∧
      (Spot v (plc r α c t l) ∨ Past v (plc r α c t l) → Past v (tgt r α c (t + 1) l)) := fun hq hx => by
    obtain ⟨h1, hT⟩ := look_turn G.pos G.adm G.n5 G.two (G.stay t ht) hq
    have hFr := (G.stay t ht).framed
    have hinj := hFr.inj G.n5
    obtain ⟨z, σ, d, β, O, -, hp, hg, -⟩ := (run_event G.adm (fun a b e => hinj (congrArg (fun q : P => q 0) e))).2 l hq
    have h3 : plc r α c (t + 1) = plc r α c t := by unfold plc; rw [hp]
    have h4 : ∀ j, j ≠ l → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
      unfold tgt shape
      rw [hg, Function.update_of_ne hj]
    rw [h3]
    exact (I.lead_look K C L hW h4 hT).2 hρ hx
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · unfold StAt
    rw [h1] at C' ⊢
    refine ⟨⟨b, I.move C K h3 C'⟩, fun hx => ⟨mv_lt h3 hx I.ya, fun hq => by have := back hq hx; rwa [h1] at this, fun hG => ?_⟩⟩
    obtain ⟨g1, g3⟩ := hG.move h3 hv
    exact ⟨g1, g3, .inl rfl, fun _ i _ hi => .inl (by rw [h3.fix hi, hi])⟩
  · by_cases hi : i = l
    · subst hi
      obtain ⟨g1, g3⟩ := I.lead_look K C L hW h4 hT
      refine ⟨⟨b, by rw [h3]; exact g1⟩, fun hx => ⟨by rw [h3]; exact hx, fun hq => back hq hx, fun hG => ?_⟩⟩
      obtain ⟨d1, -, -⟩ := g3 hρ hx
      rw [h3]
      exact ⟨d1, ⟨fun h => ⟨h, .inl le_rfl⟩, fun _ => le_rfl⟩, .inr (by rw [h1]; exact d1.fw hv), fun _ j hj h => .inl (by rw [h4 j hj]; exact h)⟩
    · obtain ⟨Q, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
      have hL : Look w.1.col (plc r α c t) i (tgt r α c (t + 1) i) := ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩
      obtain ⟨⟨b', g1⟩, g3⟩ := I.foll_look K C L hW hi h1 h4 hL
      refine ⟨⟨b', by rw [h3]; exact g1⟩, fun hx => ⟨by rw [h3]; exact hx, fun hq => back hq hx, fun hG => ?_⟩⟩
      have hl := h4 l (Ne.symm hi)
      rw [h3]
      refine ⟨by unfold Dw at hG ⊢; rw [hl]; exact hG, ⟨fun h => ⟨h, .inl le_rfl⟩, fun _ => le_rfl⟩, .inl hl, fun hlow j hj h => ?_⟩
      by_cases hji : j = i
      · subst hji; exact g3 hx hlow
      · exact .inl (by rw [h4 j hji]; exact h)

theorem spot_past {p : ℝ × ℝ} (h : Spot v p) (h' : Past v p) : False := by
  rcases h with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> rcases h' with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · linarith
  · exact h1 h4
  · exact h4 h1
  · linarith

section after

variable (G : Going r α c v e l (fun j => j ≠ l) s T) (K : Crew0 w.1.col u l a)
  (H : ∀ t, s ≤ t → t ≤ T → StAt r α c v u l a t → tgt r α c t ≠ plc r α c t ∧ (¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h) ∧ LevAt r α c v u l a t)
include G K H

theorem st_run (I : StAt r α c v u l a s) (h1 : s ≤ t) (h3 : t ≤ T) : StAt r α c v u l a t := by
  induction t, h1 using Nat.le_induction with
  | base => exact I
  | succ t h1 ih => have I := ih (by omega); exact (st_step G K h1 (H t h1 (by omega) I).2.1 (H t h1 (by omega) I).2.2 I).1

/-- **From the state `St` such a run has fewer than eight epochs.** -/
theorem st_short (I : StAt r α c v u l a s) (hE : r.EpochsBetween 8 s T) : False := by
  obtain ⟨u1, e1, hE⟩ := epochs_add 1 (b := 7) hE
  obtain ⟨u2, e2, hE⟩ := epochs_add 1 (b := 6) hE
  obtain ⟨u3, e3, hE⟩ := epochs_add 1 (b := 5) hE
  obtain ⟨u4, e4, hE⟩ := epochs_add 1 (b := 4) hE
  obtain ⟨u5, e5, hE⟩ := epochs_add 1 (b := 3) hE
  obtain ⟨u6, e6, hE⟩ := epochs_add 1 (b := 2) hE
  obtain ⟨u7, e7, e8⟩ := epochs_add 1 (b := 1) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have l5 := epochs_le e5
  have l6 := epochs_le e6
  have l7 := epochs_le e7
  have l8 := epochs_le e8
  have look : ∀ {t i}, s ≤ t → r.Looks t i → tgt r α c t i = plc r α c t i := fun ht h =>
    (look_turn G.pos G.adm G.n5 G.two (G.stay _ ht) h).1
  have at_ : ∀ {t}, s ≤ t → t ≤ T → StAt r α c v u l a t := fun h1 h3 => st_run G K H I h1 h3
  have stp : ∀ {t}, s ≤ t → t ≤ T → _ := fun {t} h1 h3 => (st_step G K h1 (H t h1 h3 (at_ h1 h3)).2.1 (H t h1 h3 (at_ h1 h3)).2.2 (at_ h1 h3)).2
  have keep : ∀ (P : ℕ → Prop) {t u}, t ≤ u → P t → (∀ q, t ≤ q → q < u → P q → P (q + 1)) → P u := fun P t u htu h0 hs => by
    induction u, htu using Nat.le_induction with
    | base => exact h0
    | succ u hu ih => exact hs u hu (Nat.lt_succ_self u) (ih fun q q1 q2 => hs q q1 (by omega))
  -- first epoch: `a` has landed
  obtain ⟨t1, a1, b1, c1⟩ := looks_in e1 a
  have land : ∀ {t}, t1 ≤ t → t ≤ T → (plc r α c t a).2 < v - 7 / 4 := fun {t} h1 h3 =>
    keep (fun t => (plc r α c t a).2 < v - 7 / 4) h1 (by rw [← look a1 c1]; obtain ⟨b, J⟩ := at_ (t := t1) a1 (by omega); exact J.ya)
      fun q q1 q2 h => (stp (by omega) (by omega) h).1
  -- second epoch: the leader does not come back any more
  obtain ⟨t2, a2, b2, c2⟩ := looks_in e2 l
  obtain ⟨d2, f2, -⟩ := (stp (t := t2) (by omega) (by omega) (land (by omega) (by omega))).2.1 c2
  have dw : ∀ {t}, t2 + 1 ≤ t → t ≤ T → Dw (plc r α c t) (tgt r α c t) l := fun {t} h1 h3 =>
    keep (fun t => Dw (plc r α c t) (tgt r α c t) l) h1 d2 fun q q1 q2 h => ((stp (by omega) (by omega) (land (by omega) (by omega))).2.2 h).dw
  have nx : ∀ {t}, t2 + 1 ≤ t → t ≤ T → Nx (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) l a v := fun h1 h3 =>
    (stp (by omega) h3 (land (by omega) h3)).2.2 (dw h1 h3)
  -- third epoch: it is beside the middle column or low
  obtain ⟨t3, a3, b3, c3⟩ := looks_in e3 l
  have low : ∀ {t}, t3 ≤ t → t ≤ T → Low v (plc r α c t l) := fun {t} h1 h3 =>
    keep (fun t => Low v (plc r α c t l)) h1
      (by rw [← look (by omega) c3]
          exact keep (fun t => Low v (tgt r α c t l)) (t := t2 + 1) (by omega) f2 fun q q1 q2 h =>
            (nx (by omega) (by omega)).fy.elim (fun h' => by rw [h']; exact h) fun h' => h'.low h)
      fun q q1 q2 h => (nx (by omega) (by omega)).fx.low h
  -- fourth epoch: the others rest for ever, and `a` rests until it is called
  have rest : ∀ i, i ≠ l → i ≠ a → ∀ {t}, u4 ≤ t → t ≤ T → tgt r α c t i = plc r α c t i := fun i hi hia {t} h1 h3 => by
    obtain ⟨q, q1, q2, q3⟩ := looks_in e4 i
    exact keep (fun t => tgt r α c t i = plc r α c t i) (t := q) (by omega) (look (by omega) q3) fun p p1 p2 h =>
      ((nx (by omega) (by omega)).re (low (by omega) (by omega)) i hi h).resolve_right fun h => hia h.1
  obtain ⟨t4, a4, b4, c4⟩ := looks_in e4 a
  have call : ∀ {t}, t4 ≤ t → t ≤ T → tgt r α c t a = plc r α c t a ∨ Spot v (plc r α c t l) ∨ Past v (plc r α c t l) := fun {t} h1 h3 =>
    keep (fun t => tgt r α c t a = plc r α c t a ∨ Spot v (plc r α c t l) ∨ Past v (plc r α c t l)) h1 (.inl (look (by omega) c4)) fun q q1 q2 h => by
      have N := nx (t := q) (by omega) (by omega)
      rcases h with h | h | h
      · exact (N.re (low (by omega) (by omega)) a K.al h).imp_right fun h => N.fx.spot h.2
      · exact .inr (N.fx.spot h)
      · exact .inr (.inr (N.fx.past h))
  have all : ∀ {t}, u4 ≤ t → t ≤ T → r.Looks t l → tgt r α c t a ≠ plc r α c t a := fun {t} h1 h3 hq h => by
    refine (H t (by omega) h3 (at_ (by omega) h3)).1 (funext fun i => ?_)
    by_cases hi : i = l
    · rw [hi]; exact look (by omega) hq
    by_cases hia : i = a
    · rw [hia]; exact h
    · exact rest i hi hia h1 h3
  -- fifth epoch: the leader goes away from the place of the call
  obtain ⟨t5, a5, b5, c5⟩ := looks_in e5 l
  have far5 : Past v (tgt r α c (t5 + 1) l) :=
    ((stp (t := t5) (by omega) (by omega) (land (by omega) (by omega))).2.1 c5).2.2 ((call (by omega) (by omega)).resolve_left (all a5 (by omega) c5))
  -- sixth epoch: it has left
  obtain ⟨t6, a6, b6, c6⟩ := looks_in e6 l
  have far : ∀ {t}, t6 ≤ t → t ≤ T → Past v (plc r α c t l) := fun {t} h1 h3 =>
    keep (fun t => Past v (plc r α c t l)) h1
      (by rw [← look (by omega) c6]
          exact keep (fun t => Past v (tgt r α c t l)) (t := t5 + 1) (by omega) far5 fun q q1 q2 h =>
            (nx (by omega) (by omega)).fy.elim (fun h' => by rw [h']; exact h) fun h' => h'.past h)
      fun q q1 q2 h => (nx (by omega) (by omega)).fx.past h
  -- seventh epoch: `a` rests for ever; eighth: all robots rest
  obtain ⟨t7, a7, b7, c7⟩ := looks_in e7 a
  obtain ⟨t8, a8, b8, c8⟩ := looks_in e8 l
  exact all (by omega) (by omega) c8 (keep (fun t => tgt r α c t a = plc r α c t a) (by omega) (look (by omega) c7) fun q q1 q2 h =>
    ((nx (by omega) (by omega)).re (low (by omega) (by omega)) a K.al h).resolve_right fun h => spot_past h.2 (far (by omega) (by omega)))

end after

/-- **From `Served` to `St0`**, `a` on its right row or below it. -/
theorem st0_of {n m : ℕ} {col : Fin n → Fin m} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {u : Fin n → ℝ} {l a : Fin n} {v : ℝ} (C : Fix col x y e l)
    (K : Crew0 col u l a) (hu : ∀ j, j ≠ l → (x j).1 = u j) {θ : ℝ} (I : Pe col x y l v a θ) (hS : Served col x y l v a) : St0 col x y u l v a a := by
  obtain ⟨h0, hD, hle⟩ := hS
  rw [row_eq] at hle
  obtain ⟨p, hp, -⟩ := K.mate C
  obtain ⟨d1, d3⟩ := I.dp ⟨p, ⟨hp.1, hp.2.1⟩, .inl (hD p hp.1 hp.2.1)⟩ (by rw [h0, abs_zero]; norm_num)
  have fo : ∀ j, j ≠ l → v - 11 / 4 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ v - rr col j - 1 / 2 := fun j hj => by
    have := (I.ba.fo j hj).1
    rw [K.kc] at this
    refine ⟨by linarith, (I.ba.fo j hj).2.1, ?_⟩
    by_cases h : j = a
    · rw [h]; exact hle
    · rw [(hD j hj h).2, row_eq]
  have x1 := I.ba.xl
  have y1 := I.ba.yl
  rw [K.kc] at x1 y1
  refine ⟨hu, fun j hj _ => ?_, fun j hj => ⟨(fo j hj).1.trans (fo j hj).2.1, (fo j hj).2.2⟩, fun j hj => ⟨(fo j hj).1, (fo j hj).2.1.trans (fo j hj).2.2⟩,
    ⟨by linarith [x1.1], x1.2⟩, ⟨by linarith [y1.1], y1.2⟩, fun _ _ => .inl ⟨d1, d3⟩, fun _ => .inr (by linarith),
    fun j hj hlt => absurd (fo j hj).2.1 (not_le.2 hlt), .inl ⟨rfl, .inl (.inr ⟨h0, ?_⟩)⟩⟩
  · obtain ⟨h1, h3⟩ := hD j hj.1 hj.2.1
    exact ⟨h1, by rw [h3, row_eq]⟩
  · rcases I.ld with ⟨h, -⟩ | ⟨q, hq, t, t', -, -, -, -, h1, -, -⟩ | ⟨-, h⟩
    · exact absurd h0 h
    · right
      obtain ⟨-, -, -, c4, -⟩ := sig_facts C.ho (C.onc hq) (C.inn hq).foll (rk_pos (mem_palette col q)) (rk_le _ _) v
      have e1 : (x l).1 = t * (signalFor col x 0 v q).1 := by rw [h1]; unfold onWay; simp only; ring
      have ht : t = 0 := by
        rw [h0] at e1; exact (mul_eq_zero.1 e1.symm).resolve_right c4
      have e2 : (x l).2 = v := by rw [h1, ht]; unfold onWay; simp
      rw [e2]; exact I.ba.yl.2
    · exact h.imp_right le_of_eq

/-- **From `Served` to `St`**, the target of `a` more than `1/4` below its right row. -/
theorem st_of {n m : ℕ} {col : Fin n → Fin m} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {u : Fin n → ℝ} {l a : Fin n} {v : ℝ} (C : Fix col x y e l)
    (K : Crew0 col u l a) (hu : ∀ j, j ≠ l → (x j).1 = u j) (I : Pe col x y l v a (1 / 4)) (hS : Served col x y l v a) : St col x y u l v a a :=
  { toSt0 := st0_of C K hu I hS
    ya := by
      have hw := I.wr
      rw [row_eq, K.ra] at hw; push_cast at hw
      linarith }

/-- **A state `St0` of a start that is not over soon** is not at rest and no complete break. -/
theorem st0_goes (G : Going r α c v e l (fun j => j ≠ l) t T) (K : Crew0 w.1.col u l a) (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hs : s ≤ t)
    (hno : ¬ Soon r α c (ρ * α) s T) {q : ℕ} (q1 : t ≤ q) (q2 : q ≤ T) (S : St0 w.1.col (plc r α c q) (tgt r α c q) u l v a b) :
    tgt r α c q ≠ plc r α c q ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c q)) h := by
  have hα := (G.stay t le_rfl).1
  have hN : NearRow r α (ρ * α) q := near_of_close (c := c) hα fun i => by
    change |(plc r α c q i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c q i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
    rw [K.kc]
    have key : ∀ {z : ℝ}, v - 35 / 4 ≤ z → z ≤ v → |z - ρ| ≤ 3 * 2 + 3 :=
      fun h1 h3 => abs_le.2 ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
    by_cases hi : i = l
    · rw [hi]; exact ⟨key S.xl.1 S.xl.2, key S.yl.1 S.yl.2⟩
    · have := rr_one w.1.col i
      exact ⟨key (by linarith [(S.fx i hi).1]) (by linarith [(S.fx i hi).2]), key (by linarith [(S.fy i hi).1]) (by linarith [(S.fy i hi).2])⟩
  exact ⟨fun h => hno ⟨q, by omega, q2, .inr (rests_of_units (c := c) G.odd hα h), hN⟩,
    fun h => hno ⟨q, by omega, q2, .inl (.inr (.inl (S.settled K (G.fix q1) h))), hN⟩⟩

/-- **A state `St` of a start that is not over soon** is not at rest and no complete break. -/
theorem st_goes (G : Going r α c v e l (fun j => j ≠ l) t T) (K : Crew0 w.1.col u l a) (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hs : s ≤ t)
    (hno : ¬ Soon r α c (ρ * α) s T) {q : ℕ} (q1 : t ≤ q) (q2 : q ≤ T) (S : St w.1.col (plc r α c q) (tgt r α c q) u l v a b) :
    tgt r α c q ≠ plc r α c q ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c q)) h :=
  st0_goes G K hρ hs hno q1 q2 S.toSt0

/-- **One wrong call is pending, two colours, the leader of the last rank, no exception**, for a team as in `Crew`: within fourteen epochs the start is over or all
robots rest, near the old row. -/
theorem pending_last (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hrest : ∀ j, j ≠ a → tgt r α c s j = plc r α c s j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c s a).2 ∧ (tgt r α c s a).2 ≤ (plc r α c s a).2 ∧
      (tgt r α c s a).2 < rowOf w.1.col v a - 1 / 4) (K : Crew w.1.col (fun j => (plc r α c s j).1) l a)
    (hE : r.EpochsBetween 14 s T) : Soon r α c (ρ * α) s T := by
  by_contra hno
  obtain ⟨u, e1, e2⟩ := epochs_add 6 (b := 8) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  obtain ⟨e, G, I⟩ := start_pe (θ := 1 / 4) hδ hr ho hn h2 hFr hl hSr ⟨hρ.1, by linarith [hρ.2]⟩ K.al hrest (by norm_num) hw hno
  have hS : ∃ t, s ≤ t ∧ t ≤ u ∧ PeAt r α c v (1 / 4) l a t ∧ ServedAt r α c v l a t := by
    by_contra h
    push Not at h
    have G' : Going r α c v e l (fun j => j ≠ l) s u :=
      ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, G.crew, fun t t1 t2 B => G.goes t t1 (by omega) B⟩
    exact short G' (keeps_pe G' h) K.al I e1
  obtain ⟨t, t1, t2, J, hS⟩ := hS
  have G' : Going r α c v e l (fun j => j ≠ l) t T :=
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun q hq => G.stay q (by omega), (G.fix t1).hl, G.crew, fun q q1 q2 B => G.goes q (by omega) q2 B⟩
  exact st_short G' K.toCrew0 (fun q q1 q2 ⟨b, S⟩ => ⟨(st_goes G' K.toCrew0 hρ t1 hno q1 q2 S).1, (st_goes G' K.toCrew0 hρ t1 hno q1 q2 S).2, fun b S => S.lev K⟩)
    ⟨a, st_of (G.fix t1) K.toCrew0 (fun j hj => (G.fix le_rfl).same (G.fix t1) hj) J hS⟩ (epochs_earlier t2 e2)

/-! ## Which teams are meant -/

section teams

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l a f g : Fin n}

/-- **Odd `n ≥ 7`**, two colours: two followers of the leader's colour are enough. -/
theorem crew_seven (C : Fix col x y e l) (h7 : 7 ≤ n) (k2 : (palette col).card = 2) (al : a ≠ l) (ra : rr col a = 1) (rl : rr col l = 2)
    (hf : f ≠ l) (hg : g ≠ l) (hfg : f ≠ g) (rf : rr col f = 2) (rg : rr col g = 2) : Crew col (fun j => (x j).1) l a := by
  have pick : ∀ S : Finset (Fin n), S.card < 7 → ∃ p, p ∉ S := fun S hS => by
    by_contra h
    push Not at h
    have := Finset.card_le_card (Finset.subset_iff.2 fun p _ => h p : Finset.univ ⊆ S)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have many : ∀ i b, ∃ p, Fd col (fun j => (x j).1) l a p ∧ p ≠ i ∧ p ≠ b := fun i b => by
    by_contra hno
    push Not at hno
    have key : ∀ p, p ≠ l → p ≠ a → p ≠ i → p ≠ b → rr col p = 2 ∧ ∀ q, q ≠ l → rr col q = 2 → |(x p).1| ≤ |(x q).1| := fun p p1 p2 p3 p4 => by
      have hn : ¬ Fd col (fun j => (x j).1) l a p := fun h => p4 (hno p h p3)
      have h1 : 1 ≤ rr col p := rk_pos (mem_palette col p)
      have h3 : rr col p ≤ 2 := by rw [← k2]; exact rk_le _ _
      refine ⟨?_, fun q q1 q2 => ?_⟩
      · by_contra h
        exact hn ⟨p1, p2, .inl (by omega)⟩
      · by_contra h
        exact hn ⟨p1, p2, .inr ⟨q, q1, q2, not_le.1 h⟩⟩
    obtain ⟨p, hp⟩ := pick {l, a, i, b} (lt_of_le_of_lt Finset.card_le_four (by norm_num))
    obtain ⟨q, hq⟩ := pick {p, l, a, i, b} (lt_of_le_of_lt Finset.card_le_five (by norm_num))
    obtain ⟨o, ho⟩ := pick {q, p, l, a, i, b} (lt_of_le_of_lt Finset.card_le_six (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq ho
    obtain ⟨p1, p2, p3, p4⟩ := hp
    obtain ⟨q0, q1, q2, q3, q4⟩ := hq
    obtain ⟨o5, o0, o1, o2, o3, o4⟩ := ho
    obtain ⟨kp, kp'⟩ := key p p1 p2 p3 p4
    obtain ⟨kq, kq'⟩ := key q q1 q2 q3 q4
    obtain ⟨ko, ko'⟩ := key o o1 o2 o3 o4
    have h1 := (SevenSpanMid.abs_cases C.ho C.hn C.hc C.hl q1 p1 (le_antisymm (kq' p p1 kp) (kp' q q1 kq))).resolve_left q0
    have h3 := (SevenSpanMid.abs_cases C.ho C.hn C.hc C.hl o1 p1 (le_antisymm (ko' p p1 kp) (kp' o o1 ko))).resolve_left o0
    exact o5 (SevenSpanOdd.same_col C.hc (C.inn o1) (C.inn q1) (h3.trans h1.symm))
  refine ⟨⟨k2, al, ra, rl, ⟨f, hf, rf⟩, fun i => (many i i).imp fun p h => ⟨h.1, h.2.1⟩⟩, fun i => ?_, fun i b _ _ _ _ => .inl (many i b)⟩
  by_cases h : f = i
  · exact ⟨g, hg, fun h' => hfg (h.trans h'.symm), rg⟩
  · exact ⟨f, hf, h, rf⟩

/-- The abscissa of a signal for five robots and two colours. -/
theorem sig_five (t : ℝ) (k : ℕ) : (sig 5 2 0 0 t k).1 = Real.sign t * (Real.cos (((|t| - 1) * 2 + k) * (Real.pi / 10)) / 3) := by
  unfold sig ang
  simp only [sub_zero, zero_add]
  norm_num

/-- The cosines meant here are positive. -/
theorem cos_five {q : ℝ} (h1 : 0 ≤ q) (h3 : q ≤ 4) : 0 < Real.cos (q * (Real.pi / 10)) := by
  have hpi := Real.pi_pos
  have := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ Real.pi / 10)
  have := mul_nonneg h1 (by linarith : 0 ≤ Real.pi / 10)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- The signals of a robot two columns out are nearer to its column than those of a robot one column out. -/
theorem five_lt {t t' : ℝ} {k k' : ℕ} (ht : |t| = 2) (ht' : |t'| = 1) (k1 : 1 ≤ k) (k2 : k ≤ 2) (k2' : k' ≤ 2) :
    |(sig 5 2 0 0 t k).1| < |(sig 5 2 0 0 t' k').1| := by
  have c1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have c2 : (k : ℝ) ≤ 2 := by exact_mod_cast k2
  have c1' : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
  have c2' : (k' : ℝ) ≤ 2 := by exact_mod_cast k2'
  have hpi := Real.pi_pos
  have sg : ∀ {z : ℝ}, z ≠ 0 → |Real.sign z| = 1 := fun {z} hz => by
    rcases Real.sign_apply_eq_of_ne_zero z hz with h | h <;> rw [h] <;> norm_num
  have t0 : t ≠ 0 := fun h => by rw [h, abs_zero] at ht; norm_num at ht
  have t0' : t' ≠ 0 := fun h => by rw [h, abs_zero] at ht'; norm_num at ht'
  have A := cos_five (q := (2 - 1) * 2 + (k : ℝ)) (by linarith) (by linarith)
  have D : Real.cos (((2 - 1) * 2 + (k : ℝ)) * (Real.pi / 10)) < Real.cos (((1 - 1) * 2 + (k' : ℝ)) * (Real.pi / 10)) := by
    refine Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (mul_nonneg (by linarith) (by linarith)) ?_
      (mul_lt_mul_of_pos_right (by linarith) (by linarith))
    have := mul_le_mul_of_nonneg_right (by linarith : (2 - 1) * 2 + (k : ℝ) ≤ 4) (by linarith : 0 ≤ Real.pi / 10)
    linarith
  rw [sig_five, sig_five, ht, ht', abs_mul, abs_mul, sg t0, sg t0', one_mul, one_mul, abs_of_pos (div_pos A three_pos),
    abs_of_pos (div_pos (A.trans D) three_pos)]
  exact div_lt_div_of_pos_right D three_pos

/-- Two robots two columns out on different sides have signals on different sides. -/
theorem five_side {k k' : ℕ} (k2 : k ≤ 2) (k2' : k' ≤ 2) : (sig 5 2 0 0 2 k).1 * (sig 5 2 0 0 (-2) k').1 < 0 := by
  have c1 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have c2 : (k : ℝ) ≤ 2 := by exact_mod_cast k2
  have c1' : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
  have c2' : (k' : ℝ) ≤ 2 := by exact_mod_cast k2'
  have A := cos_five (q := (2 - 1) * 2 + (k : ℝ)) (by linarith) (by linarith)
  have B := cos_five (q := (2 - 1) * 2 + (k' : ℝ)) (by linarith) (by linarith)
  rw [sig_five, sig_five, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2), Real.sign_of_pos (two_pos : (0 : ℝ) < 2),
    Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0)]
  have := mul_pos (div_pos A three_pos) (div_pos B three_pos)
  linarith

/-- **Five robots**, two colours: the two followers of the last rank are not equally far out. -/
theorem crew_five (C : Fix col x y e l) (h5 : n = 5) (k2 : (palette col).card = 2) (al : a ≠ l) (ra : rr col a = 1) (rl : rr col l = 2)
    (hf : f ≠ l) (hg : g ≠ l) (rf : rr col f = 2) (rg : rr col g = 2) (hfg : |(x f).1| < |(x g).1|) : Crew col (fun j => (x j).1) l a := by
  subst h5
  have hne : f ≠ g := fun h => by rw [h] at hfg; exact lt_irrefl _ hfg
  have place : ∀ j, j ≠ l → (x j).1 = -2 ∨ (x j).1 = -1 ∨ (x j).1 = 1 ∨ (x j).1 = 2 := fun j hj => by
    have h1 := SevenSpanOdd.col_at C.hc (C.inn hj)
    have h3 := foll_zero C.ho C.hn C.hc C.hl hj
    have h4 : half 5 = 2 := by unfold half; norm_num
    rw [h4] at h1
    have h5 := (e j).isLt
    generalize ((e j : Fin 5) : ℕ) = c at h1 h5
    interval_cases c <;> norm_num at h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact absurd h1 h3
    · exact .inr (.inr (.inl h1))
    · exact .inr (.inr (.inr h1))
  have hg2 : (x g).1 = -2 ∨ (x g).1 = 2 := by
    rcases place f hf with h | h | h | h <;> rcases place g hg with h' | h' | h' | h' <;> rw [h, h'] at hfg <;> norm_num at hfg
    all_goals first | exact .inl h' | exact .inr h'
  have hFg : Fd col (fun j => (x j).1) l a g := ⟨hg, fun h => by rw [h, ra] at rg; omega, .inr ⟨f, hf, rf, hfg⟩⟩
  obtain ⟨p, p1, p3⟩ := C.tw a
  have hp : rr col p = 1 := by rw [← ra]; unfold rr; rw [p3]
  have hFp : Fd col (fun j => (x j).1) l a p := ⟨fun h => by rw [h, rl] at hp; omega, p1, .inl hp⟩
  refine ⟨⟨k2, al, ra, rl, ⟨f, hf, rf⟩, fun i => ?_⟩, fun i => ?_, fun i b hi hb hb1 hib => ?_⟩
  pick_goal 2
  · by_cases h : f = i
    · exact ⟨g, hg, fun h' => hne (h.trans h'.symm), rg⟩
    · exact ⟨f, hf, h, rf⟩
  · by_cases h : p = i
    · exact ⟨g, hFg, fun h' => by rw [h', ← h, hp] at rg; omega⟩
    · exact ⟨p, hFp, h⟩
  · have hgb : g ≠ b := fun h => by rw [h, hb1] at rg; omega
    by_cases hig : i = g
    swap
    · exact .inl ⟨g, hFg, fun h => hig h.symm, hgb⟩
    right
    subst hig
    intro k k' k1 k2 k1' k2'
    have same : (x b).1 ≠ (x i).1 := fun h => hib (SevenSpanOdd.same_col C.hc (C.inn hb.1) (C.inn hg) h).symm
    have far : |(x i).1| = 2 := by rcases hg2 with h | h <;> rw [h] <;> norm_num
    intro hpos
    rcases place b hb.1 with h' | h' | h' | h'
    · have h := hg2.resolve_left fun h => same (h'.trans h.symm)
      rw [h, h'] at hpos
      exact absurd hpos (not_lt.2 (five_side k2 k2').le)
    · exact five_lt far (by rw [h']; norm_num) k1 k2 k2'
    · exact five_lt far (by rw [h']; norm_num) k1 k2 k2'
    · have h := hg2.resolve_right fun h => same (h'.trans h.symm)
      rw [h, h', mul_comm] at hpos
      exact absurd hpos (not_lt.2 (five_side k2' k2).le)

end teams

/-! ## From a state `Held` -/

/-- **From a state `Held` with exactly one pending follower**, two colours: no exception if the leader has not the colour of `a` and two followers `f`, `g` have
the colour of the leader, and `n ≥ 7` or `f` and `g` are not equally far out. -/
theorem held_last {f g : Fin w.1.n} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2) (hla : w.1.col l ≠ w.1.col a)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a - 1 / 4)
    (hf : f ≠ l) (hg : g ≠ l) (hfg : f ≠ g) (cf : w.1.col f = w.1.col l) (cg : w.1.col g = w.1.col l)
    (hd : 7 ≤ w.1.n ∨ |(plc r α c t₁ f).1| ≠ |(plc r α c t₁ g).1|) (hE : r.EpochsBetween 14 t₁ T) :
    ∃ ρ', ρ - 1 / 4 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T := by
  rcases held_level hδ hr ho hn h2 hFr H hst hSr hal hrest (by linarith [hw.2]) (epochs_le hE) with h | ⟨hl, ⟨h1, h3⟩, hle⟩
  · exact ⟨ρ, by linarith, le_rfl, h⟩
  have k1 : 1 ≤ rr w.1.col a := rk_pos (mem_palette w.1.col a)
  have hlt : rr w.1.col a < 2 := by
    have h1 := hw.1
    have h3 := hw.2
    rw [row_eq] at h3
    unfold row at h1
    rw [hκ] at h1
    push_cast at h1
    have : ((rr w.1.col a : ℕ) : ℝ) < 2 := by linarith
    exact_mod_cast this
  have ra : rr w.1.col a = 1 := by omega
  have rl : rr w.1.col l = 2 := by
    have h1 : 1 ≤ rr w.1.col l := rk_pos (mem_palette w.1.col l)
    have h3 : rr w.1.col l ≤ 2 := by rw [← hκ]; exact rk_le _ _
    have : rr w.1.col l ≠ 1 := fun h => hla (SevenSpanMid.rr_col (h.trans ra.symm))
    omega
  have rf : rr w.1.col f = 2 := by rw [← rl]; unfold rr; rw [cf]
  have rg : rr w.1.col g = 2 := by rw [← rl]; unfold rr; rw [cg]
  have hFr' := p2_frame δ hδ w r hr hn h2 α c s hFr t₁ hst
  obtain ⟨-, e, he⟩ := id hFr'
  have C : Fix w.1.col (plc r α c t₁) (tgt r α c t₁) e l := ⟨ho, hn, h2, w.2.2.2, fun j => (he j).1, fun j => (he j).2, hl⟩
  have K : Crew w.1.col (fun j => (plc r α c t₁ j).1) l a := by
    by_cases h7 : 7 ≤ w.1.n
    · exact crew_seven C h7 hκ hal ra rl hf hg hfg rf rg
    · have h5 : w.1.n = 5 := by obtain ⟨k, hk⟩ := ho; omega
      rcases lt_or_gt_of_ne (hd.resolve_left h7) with h | h
      · exact crew_five C h5 hκ hal ra rl hf hg rf rg h
      · exact crew_five C h5 hκ hal ra rl hg hf rg rf h
  obtain ⟨q, u1, u2, h⟩ := pending_last (ρ := max v (ρ - 1 / 4)) hδ hr ho hn h2 hFr' hl hSr
    ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩ hrest ⟨hw.1, hle, hw.2⟩ K hE
  exact ⟨_, le_max_right _ _, max_le h1 (by linarith), q, by omega, u2, h⟩

/-- **Two colours, any odd `n ≥ 5`**: what is left of the exception of `SevenOddServed.held`.  The leader does not have the colour of `a`, and either only one
follower has the colour of the leader, or `n = 5` and the two followers of this colour are equally far out. -/
theorem held_two (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a - 1 / 4) (hE : r.EpochsBetween 14 t₁ T) :
    (∃ ρ', ρ - 1 / 4 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T) ∨
      (w.1.col l ≠ w.1.col a ∧
        ((∀ f g, f ≠ l → g ≠ l → w.1.col f = w.1.col l → w.1.col g = w.1.col l → f = g) ∨
          w.1.n = 5 ∧ ∀ f g, f ≠ l → g ≠ l → w.1.col f = w.1.col l → w.1.col g = w.1.col l → |(plc r α c t₁ f).1| = |(plc r α c t₁ g).1|) ∧
        ∃ t, t₁ ≤ t ∧ t ≤ T ∧ ServedAt r α c v l a t ∧ (plc r α c t a).2 = rowOf w.1.col v a ∧
          (tgt r α c t a).2 < rowOf w.1.col v a - 1 / 4) := by
  by_cases hla : w.1.col l = w.1.col a
  · exact .inl (SevenOddExact.held_mate hδ hr ho hn h2 hκ hla hFr H hst hSr hal hrest hw hE)
  by_cases hone : ∀ f g, f ≠ l → g ≠ l → w.1.col f = w.1.col l → w.1.col g = w.1.col l → f = g
  · exact (SevenOddServed.held hδ hr ho hn h2 hFr H hst hSr hal hrest hw hE).imp_right fun h => ⟨hla, .inl hone, h⟩
  push Not at hone
  obtain ⟨f, g, hf, hg, cf, cg, hfg⟩ := hone
  by_cases h7 : 7 ≤ w.1.n
  · exact .inl (held_last hδ hr ho hn h2 hκ hla hFr H hst hSr hal hrest hw hf hg hfg cf cg (.inl h7) hE)
  have h5 : w.1.n = 5 := by obtain ⟨k, hk⟩ := ho; omega
  by_cases heq : ∀ f g, f ≠ l → g ≠ l → w.1.col f = w.1.col l → w.1.col g = w.1.col l → |(plc r α c t₁ f).1| = |(plc r α c t₁ g).1|
  · exact (SevenOddServed.held hδ hr ho hn h2 hFr H hst hSr hal hrest hw hE).imp_right fun h => ⟨hla, .inr ⟨h5, heq⟩, h⟩
  push Not at heq
  obtain ⟨f, g, hf, hg, cf, cg, hfg⟩ := heq
  exact .inl (held_last hδ hr ho hn h2 hκ hla hFr H hst hSr hal hrest hw hf hg (fun h => hfg (by rw [h])) cf cg (.inr hfg) hE)

end runs


end SevenOddMate

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
