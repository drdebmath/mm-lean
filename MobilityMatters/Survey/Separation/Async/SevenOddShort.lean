module

public import MobilityMatters.Survey.Separation.Async.SevenOddSingle

/-!
# Seventh revision, odd teams, two colours: one pending follower with its target anywhere below its right row

`SevenOddMate.held_last` and `SevenOddSingle.held_single` end a run after one wrong call if the target of the called follower `a` is **more than** `1/4` below its right row.
This file removes that condition: the target may be at most `1/4` below the row, or exactly `1/4`.

**Result** (`last`, `single`): the other hypotheses of `held_last` and `held_single`, a target of `a` below its right row and not below the lowest row.  Then the start is
over or all robots rest, near the old row, within `time n (δ / α)` epochs, where `time n ρ = 6 + 4 (n (⌊5 / (4 ρ)⌋ + 4) + 1)`.  `pair` puts both together: for a leader without the colour
of `a`, the only case left is `n = 5` with two followers of the leader's colour equally far out.

**The number of epochs is not fourteen.**  It grows with `α / δ`, the spacing over the least move.  It fits the budget of `SevenOddExact.LooseAny`: `time_le` gives
`time n (δ / α) ≤ 30 * epochs δ w` for a spacing as after an entry (`Entry.size`).  By hand, **not proved and not searched**: for `n ≥ 7` no bound without `δ` can hold.  Two followers of the
last rank, nearest and equally far out, can both give a last signal and go down `1/4` in overlapping moves of length `δ`; the leader at home sees no complete signal and stays, so for about
`α / (4 δ)` epochs there is no moment at which all robots rest.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is
our seventh revision (`RevisedSeven`), not the program of the paper.  The counting argument, the invariant, and the numbers of epochs are ours and are not in the paper.

## Why

With a target at most `1/4` below its row `a` can go up again by a last signal, so the eight steps of `SevenOddMate.st_short` do not apply.  Instead the **new targets of the followers are counted**.

* A new target is at least `ρ = δ / α` away, or it is the destination, and this is one of four heights `ends v` (`goal`, `turn_cases`).  So a follower that only goes down, or only goes up, between
  `v - 11/4` and `v - 3/2` gets at most `cap ρ = ⌊5 / (4 ρ)⌋ + 4` new targets (`dnc_lt`, `upc_lt`).
* If no follower gets a new target for two epochs, all robots rest at one time (`quiet`).  So a run that is never at rest and in which every follower keeps its direction has fewer than
  `2 (n cap + 1)` epochs (`count`).
* The run has at most two parts in which the directions are fixed (`short0`).  First `a` only goes up and the followers of the last rank only go down.  This ends, if at all, when the leader is on the lowest row or
  below it (`Down`: from then on all followers only go up), or when a follower of the first rank, possibly `a`, is called for the last rank (`Off`: from then on the leader has no good view and all
  followers only go down).  Neither state is ever left (`step`).

If the target of `a` is more than `1/4` below the row when the leader is served, `SevenOddMate.st_short` is used (`done`).

All this needs that every view beside the middle column has the level `v` (`SevenOddMate.Lev`).  For the teams of `SevenOddMate.Crew` this is `St0.lev`.  For a single follower `h` of the leader's colour
the invariant `SevenOddSingle.Ext` is lost when `a` comes back to its row.  `Ep` replaces it: `rest` and `lead` say what holds then (`a` has moved and rests on its row, or is below it), and `ok` lists the
places of the leader; `Ep.lev`, `Ep.move`, `Ep.foll`, `Ep.lead_look`.

`SevenOddMate.St` was split for this file: `St0` is `St` without the condition that the target of `a` is more than `1/4` below its row, and `a` may go up.

## Status

| statement | status | hypotheses |
|---|---|---|
| `turn_cases`: the new target of a follower | PROVED | `Fix` (odd `n ≥ 5`, two colours or more, a frame, `l` leads), `Crew0`, the state `St0`, `Lev`, no complete break, `0 < ρ` |
| `count` | PROVED | `Going` (admitted run, odd `n ≥ 5`, a frame and a leader from `s` on), never at rest up to `T`, every new target of a follower makes its number smaller |
| `short0` | PROVED | `Going`, `Crew0`, `St0` at `s`, place and target of `a` at most `1/4` below its right row, every state `St0` up to `T` is `Fine` (not at rest, no complete break, `Lev`) |
| `Ep.lev`, `Ep.move`, `Ep.foll`, `Ep.lead_look` | PROVED | `St0`, `Crew0`, `Fix` (not for `Ep.lev`), `One` (`h` is the only follower of rank `2`); for a *Look*: no complete break, `0 < ρ` |
| `pending` | PROVED | `0 < δ`, admitted run, odd `n ≥ 5`, two colours or more, a frame at `s`, `l` leads, the places of a service under `v`, `v ≤ ρ ≤ v + 1/4`, all but `a` rest, lowest row `≤` target of `a` `≤` its place, target below its right row, `Crew0`, and `Crew` or `One`, `time n (δ / α)` epochs from `s` |
| `held_of` | PROVED | those of `last` without `f`, `g`; the team satisfies `Crew` or `One` |
| `last` | PROVED | those of `SevenOddMate.held_last` (`0 < δ`, admitted run, odd `n ≥ 5`, a frame at `s`, `Held`, `s ≤ t₁`, at `t₁` the places of a service under `v`, all but `a ≠ l` rest, lowest row `≤` target of `a`, exactly two colours, the leader does not have the colour of `a`, two followers `f ≠ g` of the leader's colour, `n ≥ 7` or `f`, `g` not equally far out), but the target of `a` is only **below** its right row; `time n (δ / α)` epochs from `t₁` |
| `single` | PROVED | those of `SevenOddSingle.held_single` with the same two changes: no two different followers have the colour of the leader |
| `pair` | PROVED | those common to `last` and `single`; **an alternative of the conclusion**: `n = 5`, two different followers of the leader's colour are equally far out |
| `time_le` | PROVED | `0 < δ`, `0 < α`, `n ≥ 5`, `2 α half n ≤ width + 2 height` |
| no bound without `δ` for `n ≥ 7` | by hand only, not proved | |
| `n = 5`, the two followers of the leader's colour equally far out | OPEN; searched, see below | |
| the leader has the colour of `a` and the target of `a` is at most `1/4` below its right row | OPEN, not treated here | |
| rule W: after an `Entry`, no state with the leader at home, all followers on their rows, and both followers of one colour with old targets more than `1/4` below | OPEN, no attempt here | |
| three colours or more, the leader of the last rank | OPEN, no attempt here | |
| `SevenOddExact.LooseAny`, `SevenOddHeld.LooseEnds`, also for `n = 5` | OPEN | |

Limits.  "All robots rest" is said of one moment.  The conclusion of `last`, `single` and `pair` counts from the time `s` of the frame, and "near the row" is said for a height `ρ'` with
`ρ - 1/4 ≤ ρ' ≤ ρ`.  Nothing here says that a run reaches the hypotheses.  For `n = 5` with two followers of the leader's colour equally far out not only `Crew` fails but also `Crew0`: only one follower
is fixed.

## The second wrong call, followed to its end (evidence, not a proof)

The search of `SevenOddSingle` found, for `n = 5` and the colours `2, 1, 2, 1, 2` of the columns, a second wrong call while the first is pending.  The same C++ port (long double, tolerance `1e-11`,
**not exact arithmetic**) was run again and every state just after a second wrong call was continued by `2000` random schedules.  The least move `δ` is not enforced.  The runs took 50 CPU-seconds for each
of the seeds 3, 4, 5.  The runs stop by CPU time, so the counts differ a little from the table there (35 for seed 3).

| `n`, colours, seed | walks with a second wrong call | different states | continuations | ended by rule W | ended at rest | not ended |
|---|---|---|---|---|---|---|
| 5, 2, 3 | 37 | 17 | 74000 | 24101 | 49899 | 0 |
| 5, 2, 4 | 0 | | | | | |
| 5, 2, 5 | 0 | | | | | |

Every continuation ended within one epoch.  So this run does not lead to a state that is not over, and no Lean run was made from it.  All hits come from one seed and are of one kind, so this says little
about other second calls.

Import closure: 125 library modules.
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

namespace SevenOddShort

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out foll_iff sig_facts own_mid offs_mid mix_abs Srv)
open SevenSpanMid (rr row_eq rr_one Gd Pat Mv)
open SevenMixed (Snd Turn)
open SevenOddHeld (Brk Fix rad lead_see way_ray out_step)
open SevenOddPending (Pe Served)
open SevenOddServed (mv_lt)
open SevenOddExact (Go Hm)
open SevenOddMate (Fd Crew0 Crew Lev St0 Bd Dw mid_kin last_place breaks_low)
open SevenOddSingle (One Tp Ext Ray)

/-! ## The exact destination of a follower -/

section looks

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i l : Fin n} {z : ℝ × ℝ} {ρ : ℝ}

/-- **One *Look* of a follower with the exact destination**: a last signal, with the leader on the middle column, or a call.  The new target is the destination, or
at least `ρ` away; and if a follower off its row gives a last signal, all others that are off their rows have the rank that it reads. -/
theorem goal (C : Fix col x y e l) (hi : i ≠ l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x i ρ z) (hz : z ≠ x i) :
    ((x l).1 = 0 ∧ ∃ (M : ℝ) (k : ℕ), 1 ≤ k ∧ k ≤ (palette col).card ∧ Pat col x (fun j => j ≠ l ∧ j ≠ i) M ∧
        (M - k - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ M - k) ∧ ((x i).2 ≠ M - k → ∀ j, j ≠ l → j ≠ i → (x j).2 ≠ M - rr col j → rr col j = k) ∧
        (z.2 = M - k ∨ z.2 = M - k - 1 / 4 ∨ ρ ^ 2 ≤ (z.2 - (x i).2) ^ 2)) ∨
      ((x l).1 ≠ 0 ∧ ∃ (Ξ : ℝ) (k : ℕ), 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 Ξ (x i).1 k ∧
        (z.2 = row Ξ k ∨ ρ ^ 2 ≤ (z.2 - (x i).2) ^ 2)) := by
  have ho := C.ho
  have hn := C.hn
  have hc := C.hc
  have hl := C.hl
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, rfl, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [h]; exact SevenSpan.way_self (x i) β)
  -- the new target is the destination, or at least `ρ` away
  have ex : ∀ {τ : ℝ}, t = ((x i).1, τ) → (partWay (x i) (t.1, t.2 + (x i).2) β).2 = τ + (x i).2 ∨
      ρ ^ 2 ≤ ((partWay (x i) (t.1, t.2 + (x i).2) β).2 - (x i).2) ^ 2 := fun {τ} h => by
    rcases hd with hd | hd
    · left; rw [hd, h]; unfold partWay; simp only; ring
    · right
      unfold Service.sqDist at hd
      have h1 : (partWay (x i) (t.1, t.2 + (x i).2) β).1 = (x i).1 := by rw [h]; unfold partWay; simp only; ring
      rw [h1] at hd
      nlinarith [hd]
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
  rcases ht with ⟨-, ⟨-, b, hb, l', hl', hnear, Ξ, k, ⟨hsig, k1, k2, -, hfo, -⟩, -, -, ht⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨hno, ⟨-, c', hc', Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · -- a call
    right
    obtain rfl := (base_odd ho).1 hb
    obtain ⟨j, -, rfl⟩ := (hQ l').1 hl'
    obtain rfl : j = l := SevenSpan.lead_one hn hc ⟨hb0, wide_of_near hnear⟩ hl
    have hsig : lower (x i).2 x j = sig n (palette col).card 0 Ξ (x i).1 k := hsig
    refine ⟨fun h0 => (sig_facts ho (C.onc hi) hfo k1 k2 Ξ).2.2.2.1 ((congrArg Prod.fst hsig).symm.trans h0),
      Ξ + (x i).2, k, k1, k2, ?_, (ex ht).imp_left fun h => by rw [h]; unfold row; ring⟩
    have sg : sig n (palette col).card 0 (Ξ + (x i).2) (x i).1 k =
        ((sig n (palette col).card 0 Ξ (x i).1 k).1, (sig n (palette col).card 0 Ξ (x i).1 k).2 + (x i).2) := by
      unfold sig; ext <;> simp only; ring
    rw [sg, ← hsig]
    exact Prod.ext rfl (by unfold lower; simp only; ring)
  · exact absurd ht stay
  · exact absurd ht stay
  swap
  · exact absurd ht stay
  -- a last signal
  left
  refine ⟨by_contra fun h0 => hno ⟨0, hb0, _, hQ.mem (Ne.symm hi), hl.2, h0⟩, ?_⟩
  have hself : (((x i).1, (0 : ℝ)), c') ∈ insert (((x i).1, (0 : ℝ)), c') Q := Finset.mem_insert_self _ _
  have hot : ∀ {j}, j ≠ i → (lower (x i).2 x j, col j) ∈ insert (((x i).1, (0 : ℝ)), c') Q := fun hj =>
    Finset.mem_insert_of_mem (hQ.mem hj)
  have hOne := hR.1
  have hpat := SevenSpanMid.pat_of ho (F := fun j => j ≠ l ∧ j ≠ i) (v := (x i).2) (fun j hj => hot hj.2) (fun j hj => (inn hj.1).foll) hOne
  obtain ⟨own1, own2⟩ := hOne.1.2.1 _ hself (inn hi).foll
  have eo : off (palette col) Ξ (((x i).1, (0 : ℝ)), c') = -(row Ξ (rk (palette col) c')) := by unfold off; simp only; ring
  rw [eo] at own1 own2
  have own3 : -(row Ξ (rk (palette col) c')) ≠ 0 → 0 < row Ξ (rk (palette col) c') := fun h => by
    obtain ⟨b, hb, hcl, h3⟩ := own2 h
    obtain rfl := (base_odd ho).1 hb
    have := (h3.resolve_right fun h => h.2 (own_mid _)).1
    rw [eo] at this
    linarith
  have r0 : 0 ≤ row Ξ (rk (palette col) c') := by
    by_contra hneg
    rw [not_le] at hneg
    linarith [own3 (by linarith)]
  have r1 : row Ξ (rk (palette col) c') ≤ 1 / 4 := by linarith [(abs_le.1 own1).1]
  have er : row Ξ (rk (palette col) c') + (x i).2 = Ξ + (x i).2 - 1 / 2 - (rk (palette col) c' : ℕ) := by unfold row; ring
  refine ⟨Ξ + (x i).2 - 1 / 2, rk (palette col) c', rk_pos hc', rk_le _ _, hpat, ⟨by linarith, by linarith⟩, fun hne j hj hji hjo => ?_, ?_⟩
  · have h1 : off (palette col) Ξ (lower (x i).2 x j, col j) ≠ 0 := by
      have : off (palette col) Ξ (lower (x i).2 x j, col j) = (x j).2 - (Ξ + (x i).2 - 1 / 2 - rr col j) := by
        unfold off row lower; simp only; ring
      rw [this]; exact sub_ne_zero.2 hjo
    have ec : col j = c' := hOne.2 _ (hot hji) _ hself (inn hj).foll (inn hi).foll h1 (by rw [eo]; exact fun h => hne (by linarith))
    unfold rr; rw [ec]
  · have t1 : t = ((x i).1, row Ξ (rk (palette col) c')) ∨ t = ((x i).1, row Ξ (rk (palette col) c') - 1 / 4) := by
      rcases hRep with ⟨h, -⟩ | ⟨-, ⟨hN, ⟨hSt, ⟨-, ht⟩ | ⟨hno, -⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
      · exact absurd ho h.1
      · exact .inr ht
      · obtain ⟨⟨b, hN⟩, -⟩ := hN
        exact (hno ⟨b, hN, by rw [(base_odd ho).1 hN.1]; exact own_mid _⟩).elim
      · exact absurd ht stay
      · exact .inl ht
    rcases t1 with ht | ht
    · exact (ex ht).elim (fun h => .inl (by rw [h, er])) fun h => .inr (.inr h)
    · exact (ex ht).elim (fun h => .inr (.inl (by rw [h]; linarith))) fun h => .inr (.inr h)

end looks

/-! ## The potential of one follower -/

section count

variable {ρ v p q : ℝ}

/-- The heights at which a destination can be. -/
def ends (v : ℝ) : Finset ℝ := {v - 3 / 2, v - 7 / 4, v - 5 / 2, v - 11 / 4}

/-- How many new targets a follower with target height `p` can still get on the way down. -/
def dnc (ρ v p : ℝ) : ℕ := ⌊(p - (v - 11 / 4)) / ρ⌋₊ + ((ends v).filter (· < p)).card

/-- How many new targets a follower with target height `p` can still get on the way up. -/
def upc (ρ v p : ℝ) : ℕ := ⌊(v - 3 / 2 - p) / ρ⌋₊ + ((ends v).filter (p < ·)).card

/-- The bound for one follower. -/
def cap (ρ : ℝ) : ℕ := ⌊5 / 4 / ρ⌋₊ + 4

theorem floor_step {c d : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c) (h : c + ρ ≤ d) : ⌊c / ρ⌋₊ + 1 ≤ ⌊d / ρ⌋₊ := by
  rw [← Nat.floor_add_one (div_nonneg hc hρ.le)]
  refine Nat.floor_le_floor ?_
  rw [div_add_one hρ.ne']
  exact div_le_div_of_nonneg_right h hρ.le

theorem card_ends (v : ℝ) : (ends v).card ≤ 4 := Finset.card_le_four

theorem dnc_lt (hρ : 0 < ρ) (h0 : v - 11 / 4 ≤ q) (h1 : q < p) (h : q ∈ ends v ∨ ρ ≤ p - q) : dnc ρ v q < dnc ρ v p := by
  have hs : (ends v).filter (· < q) ⊆ (ends v).filter (· < p) := fun d hd => by
    rw [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.trans h1⟩
  have hf : ⌊(q - (v - 11 / 4)) / ρ⌋₊ ≤ ⌊(p - (v - 11 / 4)) / ρ⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hρ.le)
  unfold dnc
  rcases h with h | h
  · refine add_lt_add_of_le_of_lt hf (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hs, fun he => ?_⟩))
    have : q ∈ (ends v).filter (· < q) := by rw [he]; exact Finset.mem_filter.2 ⟨h, h1⟩
    exact lt_irrefl _ (Finset.mem_filter.1 this).2
  · have := floor_step hρ (sub_nonneg.2 h0) (d := p - (v - 11 / 4)) (by linarith)
    have := Finset.card_le_card hs
    omega

theorem upc_lt (hρ : 0 < ρ) (h0 : q ≤ v - 3 / 2) (h1 : p < q) (h : q ∈ ends v ∨ ρ ≤ q - p) : upc ρ v q < upc ρ v p := by
  have hs : (ends v).filter (q < ·) ⊆ (ends v).filter (p < ·) := fun d hd => by
    rw [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, h1.trans hd.2⟩
  have hf : ⌊(v - 3 / 2 - q) / ρ⌋₊ ≤ ⌊(v - 3 / 2 - p) / ρ⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hρ.le)
  unfold upc
  rcases h with h | h
  · refine add_lt_add_of_le_of_lt hf (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hs, fun he => ?_⟩))
    have : q ∈ (ends v).filter (q < ·) := by rw [he]; exact Finset.mem_filter.2 ⟨h, h1⟩
    exact lt_irrefl _ (Finset.mem_filter.1 this).2
  · have := floor_step hρ (sub_nonneg.2 h0) (d := v - 3 / 2 - p) (by linarith)
    have := Finset.card_le_card hs
    omega

theorem dnc_le (hρ : 0 < ρ) (h : p ≤ v - 3 / 2) : dnc ρ v p ≤ cap ρ :=
  add_le_add (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hρ.le)) ((Finset.card_filter_le _ _).trans (card_ends v))

theorem upc_le (hρ : 0 < ρ) (h : v - 11 / 4 ≤ p) : upc ρ v p ≤ cap ρ :=
  add_le_add (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hρ.le)) ((Finset.card_filter_le _ _).trans (card_ends v))

end count

/-! ## Three regimes -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a b c h : Fin n} {u : Fin n → ℝ} {v ρ : ℝ}

/-- **Follower `c`, of the first rank, has been called for the last rank**, and since then the leader goes outwards from the signal point of this call. -/
structure Off (n : ℕ) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (c : Fin n) : Prop where
  h0 : (x l).1 ≠ 0
  out : Out (x l) (y l) (fun _ : Fin n => False) x
  bd : Bd (sig n 2 0 v (u c) 2) (x l)

/-- The leader is on the lowest row or below it, and so is its target. -/
def Down (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop := (x l).2 ≤ v - 5 / 2 ∧ (y l).2 ≤ v - 5 / 2

variable (I : St0 col x y u l v a b) (K : Crew0 col u l a) (C : Fix col x y e l)
include I K C

omit K in
theorem side_of (K : Crew0 col u l a) (hc : c ≠ l) : rad v (sig n 2 0 v (u c) 2) = 1 / 9 ∧ (sig n 2 0 v (u c) 2).2 < v ∧ |(sig n 2 0 v (u c) 2).1| < 1 / 3 := by
  obtain ⟨h1, h2, -, -, h5⟩ := C.facts (p := sig n 2 0 v (u c) 2) (Ξ := v) (j := c) (k := 2) hc one_le_two K.k2.ge (by rw [I.ab c hc, K.k2])
  exact ⟨h1, h2, h5⟩

/-- **After such a call no view of the leader is good.** -/
theorem off_bad (L : Lev col x u l v b) (hc : c ≠ l) (rc : rr col c = 1) (F : Off n x y u l v c) : ¬ Snd col x l := fun h => by
  obtain ⟨-, -, q, hq, t, t0, t1, ht⟩ := I.snd_off K C L F.h0 h
  obtain ⟨c1, c2, -⟩ := side_of I C K hc
  obtain ⟨hr, -, -, r3⟩ := C.ray hq t0 t1 ht
  have e1 := F.bd.eq c1 c2 (by rw [hr]; nlinarith) r3
  have : t = 1 := by
    rw [e1, c1] at hr
    nlinarith
  have ht' : x l = signalFor col x 0 v q := by rw [ht, this]; unfold onWay; ext <;> simp
  obtain ⟨h5, h6⟩ := C.dec hq hc (rk_pos (mem_palette col q)) (rk_le _ _) one_le_two K.k2.ge ht' (by rw [e1, I.ab c hc, K.k2])
  rw [h5] at h6
  have : rr col c = 2 := h6
  omega

omit K in
theorem Off.move (F : Off n x y u l v c) (K : Crew0 col u l a) (hc : c ≠ l) (h : Mv x y x') : Off n x' y u l v c := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have hs := out_step (x := x) F.out b0 b1
  have hm := F.out.move b0 b1
  rw [← hβ] at hs hm
  exact ⟨fun h' => by have := hs.side; rw [h', mul_zero] at this; exact lt_irrefl _ this, hm.mono fun j hj => hj.elim,
    F.bd.out (side_of I C K hc).2.2 hs⟩

theorem Off.lead (F : Off n x y u l v c) (L : Lev col x u l v b) (hc : c ≠ l) (rc : rr col c = 1) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hy : ∀ j, j ≠ l → y' j = y j) (hρ : 0 < ρ) (hT : Turn col x l ρ (y' l)) : Off n x y' u l v c := by
  rcases ((I.lead_look K C L hW hy hT).2 hρ (off_bad I K C L hc rc F)).1 with ⟨-, h⟩ | ⟨h, -⟩
  · exact ⟨F.h0, h, F.bd⟩
  · exact absurd h F.h0

/-- **A low leader stays low.** -/
theorem Down.lead (F : Down x y l v) (L : Lev col x u l v b) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) : Down x y' l v := by
  refine ⟨F.1, ?_⟩
  by_cases h0 : (x l).1 = 0
  · rcases (I.lead_look K C L hW hy hT).1.up h0 with h | h
    · exact h.trans F.1
    · linarith [F.1]
  · rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, h2, h3⟩ | K' | ⟨h, -⟩
    · exfalso
      refine I.no_home K C V ⟨fun f hf => h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), fun b' l' hb => ?_, 0, l, C.hl, h0⟩
      obtain ⟨rfl, rfl⟩ := C.ld hb
      rw [offs_mid]
      exact ⟨⟨abs_nonneg _, h2⟩, h3⟩
    · exact K'.le.trans F.1
    · obtain ⟨-, -, q, hq, t, t0, t1, ht⟩ := I.snd_off K C L h0 h
      linarith [(C.ray hq t0 t1 ht).2.1, F.1]

/-- **A call of a follower of the first rank for the last rank starts the regime `Off`.** -/
theorem off_of (hi : i ≠ l) (ri : rr col i = 1) (h0 : (x l).1 ≠ 0) (hs : x l = sig n 2 0 v (u i) 2) : Off n x y u l v i := by
  refine ⟨h0, ?_, ?_⟩
  · rcases I.ld with ⟨-, (⟨-, o⟩ | ⟨h, -⟩) | ⟨q, hq, t, t', t0, t1, t2, p1, -⟩⟩ | ⟨-, -, -, o, -⟩
    · exact o
    · exact absurd h h0
    · exfalso
      have hr := (C.ray hq (t0.trans t1) t2 p1).1
      have ht : t = 1 := by rw [hs, (side_of I C K hi).1] at hr; nlinarith
      have p1 : x l = signalFor col x 0 v q := by rw [p1, ht]; unfold onWay; ext <;> simp
      obtain ⟨h5, h6⟩ := C.dec hq hi (rk_pos (mem_palette col q)) (rk_le _ _) one_le_two K.k2.ge p1 (by rw [hs, I.ab i hi, K.k2])
      rw [h5] at h6
      have : rr col i = 2 := h6
      omega
    · exact o
  · rw [← hs]
    exact ⟨by have := sq_pos_of_ne_zero h0; nlinarith, le_rfl, fun _ => le_rfl⟩

/-- **The new target of a follower**: none; or down, while the leader is not low, and from the first row only in the regime `Off`; or up, with the leader on the middle
column.  It is at least `ρ` away or one of the four heights `ends`. -/
theorem turn_cases (L : Lev col x u l v b) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hρ : 0 < ρ) (hT : Turn col x i ρ (y' i)) :
    y' i = x i ∨
      ((y' i).2 < (x i).2 ∧ ((y' i).2 ∈ ends v ∨ ρ ≤ (x i).2 - (y' i).2) ∧ v - 5 / 2 < (x l).2 ∧ (v - 7 / 4 ≤ (x i).2 → Off n x y u l v i) ∧
        ((x l).1 ≠ 0 → (∀ j, j ≠ l → j ≠ i → Gd col x v j) ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ x l = sig n 2 0 v (u i) k ∧ v - 1 / 2 - k ≤ (y' i).2)) ∨
      ((x i).2 < (y' i).2 ∧ ((y' i).2 ∈ ends v ∨ ρ ≤ (y' i).2 - (x i).2) ∧ (x l).1 = 0 ∧
        (v - 7 / 4 ≤ (x i).2 → ∀ j, j ≠ l → j ≠ i → (x j).2 ≠ v - 1 / 2 - rr col j → rr col j = 1)) := by
  by_cases hz : y' i = x i
  · exact .inl hz
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  have far : ∀ {p : ℝ}, 0 ≤ p → ρ ^ 2 ≤ p ^ 2 → ρ ≤ p := fun h h' => (sq_le_sq₀ hρ.le h).1 h'
  have two : ∀ {k : ℕ}, 1 ≤ k → k ≤ 2 → (k = 1 ∧ ((k : ℕ) : ℝ) = 1) ∨ (k = 2 ∧ ((k : ℕ) : ℝ) = 2) := fun {k} k1 k2 => by
    have : k = 1 ∨ k = 2 := by omega
    rcases this with h | h
    · exact .inl ⟨h, by rw [h]; norm_num⟩
    · exact .inr ⟨h, by rw [h]; norm_num⟩
  right
  rcases goal C hi hW hT hz with ⟨h0, M, k, k1, k2, hP, ⟨o1, o2⟩, hc, hd⟩ | ⟨h0, Ξ, k, k1, k2, hs, hd⟩
  · obtain rfl := I.pin K C h0 hi hP
    obtain ⟨M, k', hs⟩ := (SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    obtain rfl := I.pin K C h0 hi hs.pat
    have hz2 : (y' i).2 ≠ (x i).2 := fun h => hz (Prod.ext hs.side h)
    obtain ⟨M, k'', q1, q2, q3, hP', hup, hdn⟩ := last_place C.ho C.hn C.hc C.hl h0 hi hW hL hz2
    obtain rfl := I.pin K C h0 hi hP'
    have p1 := hs.k1
    have p2 := hs.k2
    obtain ⟨p3, p4⟩ := hs.own
    rw [K.k2] at k2 p2 q2
    have ek : k' = k := by
      rcases two k1 k2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases two p1 p2 with ⟨g, g'⟩ | ⟨g, g'⟩ <;> first | omega | (exfalso; rw [h'] at o1 o2; rw [g'] at p3 p4; linarith)
    have ek' : k'' = k := by
      rcases two k1 k2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases two q1 q2 with ⟨g, g'⟩ | ⟨g, g'⟩ <;> first | omega | (exfalso; rw [h'] at o1 o2; rw [g'] at q3; linarith [q3.1, q3.2])
    rw [ek'] at hup hdn
    have hmem : (y' i).2 ∈ ends v ∨ ρ ^ 2 ≤ ((y' i).2 - (x i).2) ^ 2 := by
      rw [← or_assoc] at hd
      refine hd.imp_left fun hd => ?_
      unfold ends
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases two k1 k2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at hd <;> rcases hd with hd | hd
      · exact .inl (by linarith)
      · exact .inr (.inl (by linarith))
      · exact .inr (.inr (.inl (by linarith)))
      · exact .inr (.inr (.inr (by linarith)))
    rcases lt_or_gt_of_ne hz2 with h | h
    · left
      have hk : k = 2 := by rw [← ek, (hs.down h).1]; exact K.rl
      rw [hk] at o1 o2 hdn; push_cast at o1 o2
      refine ⟨h, hmem.imp_right fun h' => far (by linarith) (by nlinarith [h']), ?_, fun h' => by linarith, fun h' => absurd h0 h'⟩
      rcases hdn h with h' | ⟨k₀, a1, a2, a3, a4⟩
      · linarith
      · rw [K.k2] at a2
        have : k₀ = 1 := by omega
        rw [this] at a4; push_cast at a4; linarith
    · right
      refine ⟨h, hmem.imp_right fun h' => far (by linarith) h', h0, fun h' j j1 j2 j3 => ?_⟩
      have hk : k = 1 := by
        rcases two k1 k2 with ⟨g, -⟩ | ⟨-, g⟩
        · exact g
        · rw [g] at o2; linarith
      rw [← hk]
      exact hc (hup h).1.ne j j1 j2 j3
  · left
    obtain ⟨c1, c2, c3, -, c5⟩ := C.facts hi k1 k2 hs
    obtain ⟨Ξ', k', p1, p2, p3, hG, r1, r2, z1, z2, z3⟩ := (SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    obtain ⟨d1, d2, d3, -, d5⟩ := C.facts hi p1 p2 p3
    obtain rfl := L h0 hi d3.le d2 d5.le hG (.inr ⟨k', p1, by rw [← K.k2]; exact p2, by rw [p3, I.ab i hi, K.k2]; rfl⟩)
    have eΞ : Ξ = Ξ' := by
      obtain ⟨-, ek⟩ := C.dec hi hi k1 k2 p1 p2 hs p3
      rw [ek] at hs
      have := congrArg Prod.snd (hs.symm.trans p3)
      unfold sig at this; simp only at this; linarith
    obtain ⟨-, ek⟩ := C.dec hi hi k1 k2 p1 p2 hs p3
    subst eΞ
    subst ek
    have hlt : (y' i).2 < (x i).2 := lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)
    rw [K.k2] at k2
    refine ⟨hlt, ?_, by linarith, fun h' => ?_, fun _ => ⟨hG, k, k1, k2, by rw [p3, I.ab i hi, K.k2], by unfold row at z2; linarith⟩⟩
    · rcases hd with hd | hd
      · left
        unfold ends row at *
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases two k1 k2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at hd
        · exact .inl (by linarith)
        · exact .inr (.inr (.inl (by linarith)))
      · exact .inr (far (by linarith) (by nlinarith [hd]))
    · have hf := (I.fx i hi).2
      have ri : rr col i = 1 := by
        rcases K.num i with ⟨h, -⟩ | ⟨-, h⟩
        · exact h
        · rw [h] at hf; linarith
      have hk : k = 2 := by
        rcases two k1 k2 with ⟨-, h⟩ | ⟨h, -⟩
        · unfold row at z2; rw [h] at z2; rw [ri] at hf; push_cast at hf; linarith
        · exact h
      refine off_of I K C hi ri h0 ?_
      rw [p3, I.ab i hi, K.k2, hk]

/-- **Where the leader is, whatever `a` does**: so high that no view beside the middle column has the level `v - 3/2`; far out; low; on the middle column while the last
signal of `h` is complete; or `a` is below its right row and does not go up, and the leader is beside the middle column or that signal is complete. -/
def Ok (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a h : Fin n) : Prop :=
  (v - 3 / 2 ≤ (x l).2 ∧ v - 3 / 2 ≤ (y l).2) ∨ (2 / 5 ≤ |(x l).1| ∧ 2 / 5 ≤ |(y l).1|) ∨ Down x y l v ∨
    ((x l).1 = 0 ∧ (y l).1 = 0 ∧ ((x h).2 = v - 11 / 4 ∧ y h = x h) ∧ (y a).2 ≤ (x a).2) ∨
    ((x a).2 < v - 3 / 2 ∧ (y a).2 ≤ (x a).2 ∧
      (((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x) ∨ ((x h).2 = v - 11 / 4 ∧ y h = x h)))

/-- **What replaces the second follower of the leader's colour, also when `a` goes up again.** -/
structure Ep (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (a h : Fin n) : Prop where
  rest : (∀ p, Fd col u l a p → y p = x p ∧ (x p).2 = v - 3 / 2) ∨ ((x h).2 = v - 5 / 2 ∧ y h = x h) ∨
    ((x a).2 = v - 3 / 2 ∧ y a = x a ∧ ∃ c, (c ≠ l ∧ c ≠ a ∧ rr col c = 1) ∧ Off n x y u l v c)
  lead : ((x a).2 < v - 3 / 2 ∨ y a = x a) ∨ Off n x y u l v a ∨ ((y a).2 ≤ (x a).2 ∧ Tp col x y l v h)
  ok : Ok x y l v a h

omit C in
theorem ha0 : (x a).2 ≤ v - 3 / 2 ∧ (y a).2 ≤ v - 3 / 2 ∧ v - 11 / 4 ≤ (x a).2 := by
  have h1 := I.fx a K.al
  have h3 := I.fy a K.al
  rw [K.ra] at h1 h3; push_cast at h1 h3
  exact ⟨by linarith [h1.2], by linarith [h3.2], h1.1⟩

omit C in
theorem hh0 (O : One col l h) : h ≠ a ∧ ((x h).2 ≤ v - 5 / 2 ∧ v - 11 / 4 ≤ (x h).2) ∧ v - 11 / 4 ≤ (y h).2 := by
  have h1 := I.fx h O.hl
  rw [O.rh] at h1; push_cast at h1
  exact ⟨fun h' => by have := K.ra; rw [← h', O.rh] at this; omega, ⟨by linarith [h1.2], h1.1⟩, (I.fy h O.hl).1⟩

omit C in
/-- `h` goes up only if the leader is low. -/
theorem h_up (O : One col l h) (h1 : (x h).2 < (y h).2) : Down x y l v :=
  (I.rs0 h O.hl h1).resolve_right fun k => (hh0 I K O).1 k.1

/-- In the regime `Off` of `c` only `c` can be called. -/
theorem off_one {k : ℕ} (hc : c ≠ l) (hi : i ≠ l) (F : Off n x y u l v c) (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : x l = sig n 2 0 v (u i) k) : i = c := by
  obtain ⟨c1, c2, -⟩ := side_of I C K hc
  have hs' : x l = sig n (palette col).card 0 v (x i).1 k := by rw [hs, I.ab i hi, K.k2]
  obtain ⟨d1, -, -, -, d5⟩ := C.facts hi k1 (by rw [K.k2]; exact k2) hs'
  have := F.bd.eq c1 c2 d1.le d5.le
  exact (C.dec hi hc k1 (by rw [K.k2]; exact k2) one_le_two K.k2.ge hs' (by rw [this, I.ab c hc, K.k2])).1

namespace Ep

variable (E : Ep col x y u l v a h) (O : One col l h)
include E O

omit I K C O in
/-- As long as `a` has not moved from its right row, the older invariant holds. -/
theorem old (hq : ¬ ((x a).2 < v - 3 / 2 ∨ y a = x a)) (hT : Tp col x y l v h) : Ext col x y u l v a h :=
  ⟨by
    rcases E.rest with h | h | ⟨-, h, -⟩
    · exact .inl h
    · exact .inr h
    · exact absurd (.inr h) hq, .inr hT⟩

omit C in
/-- **The level of every view beside the middle column is `v`.** -/
theorem lev : Lev col x u l v b := by
  intro i Ξ h0 hi r1 r2 hlt hG _
  have hkh : ((rr col h : ℕ) : ℝ) = 2 := by rw [O.rh]; norm_num
  have hka : ((rr col a : ℕ) : ℝ) = 1 := by rw [K.ra]; norm_num
  obtain ⟨hah, ⟨xh, xh'⟩, -⟩ := hh0 I K O
  obtain ⟨xa, -, xa'⟩ := ha0 I K
  obtain ⟨p, hp, hpb⟩ := K.e1 b
  have hpx := (I.dn p hp hpb).2
  obtain ⟨hp1, hph⟩ := O.fd K hp
  rw [hp1] at hpx
  have gp : p ≠ i → Ξ = v ∨ Ξ = v - 3 / 2 := fun hpi => by
    have hgp := hG p hp.1 hpi
    simp only [Gd, row_eq] at hgp
    rw [hp1] at hgp
    rcases hgp with h | h
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  have ga : a ≠ i → (x a).2 = Ξ ∨ (x a).2 = Ξ - 3 / 2 := fun hai => by
    have hga := hG a K.al hai
    simp only [Gd, row_eq] at hga
    rw [hka] at hga
    exact hga.imp id fun h => by linarith
  by_cases hih : i = h
  · refine (gp (fun h' => hph (h'.trans hih))).resolve_right fun hΞ => ?_
    have hxa : (x a).2 = v - 3 / 2 := by
      rcases ga fun h' => hah (hih.symm.trans h'.symm) with h | h <;> linarith
    rcases E.ok with ⟨f, -⟩ | ⟨f, -⟩ | ⟨f, -⟩ | ⟨f, -⟩ | ⟨f, -⟩
    · linarith
    · linarith
    · linarith
    · exact h0 f
    · linarith
  · have hgh := hG h O.hl (Ne.symm hih)
    simp only [Gd, row_eq] at hgh
    rw [hkh] at hgh
    have hΞ : (x h).2 = Ξ - 5 / 2 := by
      rcases hgh with hgh | hgh
      · exfalso
        rcases I.hh (.inl h0) (.inl (by linarith)) with ⟨f, -⟩ | ⟨-, f, -⟩ | ⟨f, -, -⟩ <;> linarith
      · linarith
    rcases E.rest with hR | ⟨hR, -⟩ | ⟨hR, -, -⟩
    · obtain ⟨q, hq, hqi⟩ := K.e1 i
      have hqx := (hR q hq).2
      have hgq := hG q hq.1 hqi
      simp only [Gd, row_eq] at hgq
      rw [(O.fd K hq).1] at hgq
      rcases hgq with hgq | hgq <;> linarith
    · linarith
    · by_cases hai : a = i
      · rcases gp fun h' => hp.2.1 (h'.trans hai.symm) with h | h
        · exact h
        · linarith
      · rcases ga hai with h | h <;> linarith

/-- **A move keeps the invariant.** -/
theorem move (H : Mv x y x') (C' : Fix col x' y e l) : Ep col x' y u l v a h := by
  obtain ⟨xa, ya, -⟩ := ha0 I K
  have offs : ∀ {c}, c ≠ l → Off n x y u l v c → Off n x' y u l v c := fun hc F => Off.move I C F K hc H
  have hle : (y a).2 ≤ (x a).2 → (y a).2 ≤ (x' a).2 := fun h => H.ge h le_rfl
  have hlt : (x a).2 < v - 3 / 2 → (y a).2 ≤ (x a).2 → (x' a).2 < v - 3 / 2 := fun h h' => mv_lt H h (h'.trans_lt h)
  refine ⟨?_, ?_, ?_⟩
  · rcases E.rest with h | h | ⟨h1, h3, d, d1, d2⟩
    · exact .inl fun p hp => by rw [H.fix (h p hp).1]; exact h p hp
    · exact .inr (.inl (by rw [H.fix h.2]; exact h))
    · exact .inr (.inr ⟨by rw [H.fix h3]; exact h1, by rw [H.fix h3]; exact h3, d, d1, offs d1.1 d2⟩)
  · by_cases hq : (x a).2 < v - 3 / 2 ∨ y a = x a
    · left
      rcases hq with hq | hq
      swap
      · right; rw [H.fix hq]; exact hq
      by_cases h3 : (x' a).2 < v - 3 / 2
      · exact .inl h3
      right
      have h4 : (x' a).2 ≤ v - 3 / 2 := H.le xa ya
      have h5 : (y a).2 = v - 3 / 2 := le_antisymm ya (not_lt.1 fun h => h3 (mv_lt H hq h))
      exact Prod.ext (C'.yx K.al) (by linarith)
    · rcases E.lead.resolve_left hq with F | ⟨F, hT⟩
      · exact .inr (.inl (offs K.al F))
      · have hya : (y a).2 < v - 3 / 2 := lt_of_le_of_ne ya fun h => hq (.inr (Prod.ext (C.yx K.al) (by linarith)))
        rcases ((old E hq hT).move I K C O hya H C').lead with h | h
        · exact .inl (.inl h)
        · exact .inr (.inr ⟨hle F, h⟩)
  · obtain ⟨β, b0, b1, hβ⟩ := id H l
    have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
    rcases E.ok with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2, ⟨f3, f4⟩, f5⟩ | ⟨f1, f2, f3⟩
    · exact .inl ⟨H.ge f1 f2, f2⟩
    · have hs : 0 < (x l).1 * (y l).1 := by
        rcases I.ld with ⟨-, (⟨-, o⟩ | ⟨g, -⟩) | ⟨q, hq, t, t', t0, t1, t2, p1, -⟩⟩ | ⟨-, -, -, o, -⟩
        · exact o.side
        · rw [g, abs_zero] at f1; norm_num at f1
        · linarith [(C.ray hq (t0.trans t1) t2 p1).2.2.2]
        · exact o.side
      refine .inr (.inl ⟨?_, f2⟩)
      rw [e1, (mix_abs hs b0 b1).1]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 f2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 f1)]
    · exact .inr (.inr (.inl ⟨H.le f1 f2, f2⟩))
    · exact .inr (.inr (.inr (.inl ⟨by rw [e1, f1, f2]; ring, f2, by rw [H.fix f4]; exact ⟨f3, f4⟩, hle f5⟩)))
    · refine .inr (.inr (.inr (.inr ⟨hlt f1 f2, hle f2, f3.imp (fun ⟨g0, o⟩ => ?_) fun g => by rw [H.fix g.2]; exact g⟩)))
      have hs := out_step (x := x) o b0 b1
      have hm := o.move b0 b1
      rw [← hβ] at hs hm
      exact ⟨fun h' => by have := hs.side; rw [h', mul_zero] at this; exact lt_irrefl _ this, hm.mono fun j hj => hj.elim⟩

/-- **A follower looks.** -/
theorem foll (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hρ : 0 < ρ)
    (C' : Fix col x y' e l) (hT : Turn col x i ρ (y' i)) : Ep col x y' u l v a h := by
  have L := E.lev I K O
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  have hyl : y' l = y l := hy l hi.symm
  by_cases hz : y' i = x i
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    rw [this]; exact E
  have R := (turn_cases I K C L hW hi hρ hT).resolve_left hz
  obtain ⟨⟨b', I'⟩, -⟩ := I.foll_look K C L hW hi hyi hy hL
  obtain ⟨xa, ya, xa'⟩ := ha0 I K
  obtain ⟨-, ya', -⟩ := ha0 I' K
  obtain ⟨hah, ⟨xh, xh'⟩, yh⟩ := hh0 I K O
  have yh' := (hh0 I' K O).2.2
  have offs : ∀ {c}, Off n x y u l v c → Off n x y' u l v c := fun F => ⟨F.h0, by rw [hyl]; exact F.out, F.bd⟩
  have low : Down x y l v → Down x y' l v := fun F => ⟨F.1, by rw [hyl]; exact F.2⟩
  -- the last signal of `h` stays complete, or the leader is low
  have sig_h : (x h).2 = v - 11 / 4 → ((x h).2 = v - 11 / 4 ∧ y' h = x h) ∨ Down x y' l v := fun g1 => by
    rcases yh'.lt_or_eq with h1 | h1
    · exact .inr (h_up I' K O (by linarith))
    · exact .inl ⟨g1, Prod.ext (C'.yx O.hl) (by linarith)⟩
  have dn_a : (y a).2 ≤ (x a).2 → (x h).2 = v - 11 / 4 → (y' a).2 ≤ (x a).2 ∨ Down x y' l v := fun g1 g2 => by
    by_cases hia : i = a
    swap
    · exact .inl (by rw [hy a fun h => hia h.symm]; exact g1)
    subst hia
    rcases R with ⟨d1, -⟩ | ⟨d1, -, -, d4⟩
    · exact .inl d1.le
    · refine (I'.rs0 i hi d1).symm.imp_left fun k => ?_
      have := d4 k.2 h O.hl hah (by rw [g2, O.rh]; push_cast; intro h'; linarith)
      rw [O.rh] at this; omega
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : (x l).1 = 0
    · refine .inl fun p hp => ?_
      have := I'.dn p hp (by rw [I'.mid h0]; exact hp.2.1)
      rw [(O.fd K hp).1] at this
      exact ⟨this.1, by linarith [this.2]⟩
    obtain ⟨d1, -, -, d4, d5⟩ := R.resolve_right fun k => h0 k.2.2.1
    obtain ⟨hG, k, k1, k2, hs, z2⟩ := d5 h0
    have hk : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast k2
    rcases E.rest with hR | ⟨g1, g2⟩ | ⟨g1, g2, d, d1', d2'⟩
    · by_cases hF : Fd col u l a i
      swap
      · exact .inl fun p hp => by rw [hy p fun h => hF (h ▸ hp)]; exact hR p hp
      have hai : a ≠ i := fun h => hF.2.1 h.symm
      have ri : rr col i = 1 := by exact_mod_cast (O.fd K hF).1
      by_cases hq : (x a).2 < v - 3 / 2 ∨ y a = x a
      · have hga := hG a K.al hai
        simp only [Gd, row_eq] at hga
        rw [K.ra] at hga; push_cast at hga
        have hxa : (x a).2 = v - 3 / 2 := by rcases hga with h | h <;> linarith
        exact .inr (.inr ⟨hxa, by rw [hy a hai]; exact hq.resolve_left (by rw [hxa]; exact lt_irrefl _), i, ⟨hi, hF.2.1, ri⟩,
          offs (d4 (by rw [(hR i hF).2]; linarith))⟩)
      · rcases E.lead.resolve_left hq with F | ⟨-, hTp⟩
        · exact absurd (off_one I K C K.al hi F k1 k2 hs) hF.2.1
        · exact ((old E hq hTp).foll_look I K C O hW hi hyi hy hL).rest.imp_right .inl
    · by_cases hih : h = i
      · subst hih; linarith
      · exact .inr (.inl ⟨g1, by rw [hy h hih]; exact g2⟩)
    · have hai : a ≠ i := fun h => d1'.2.1 ((off_one I K C d1'.1 hi d2' k1 k2 hs).symm.trans h.symm)
      exact .inr (.inr ⟨g1, by rw [hy a hai]; exact g2, d, d1', offs d2'⟩)
  · by_cases hq : (x a).2 < v - 3 / 2 ∨ y a = x a
    · by_cases hia : i = a
      · subst hia
        rcases R with ⟨-, -, -, d4, -⟩ | ⟨d1, -⟩
        · by_cases hlt : (x i).2 < v - 3 / 2
          · exact .inl (.inl hlt)
          · exact .inr (.inl (offs (d4 (by linarith [not_lt.1 hlt]))))
        · exact .inl (.inl (d1.trans_le ya'))
      · exact .inl (by rw [hy a fun h => hia h.symm]; exact hq)
    · rcases E.lead.resolve_left hq with F | ⟨F, hTp⟩
      · exact .inr (.inl (offs F))
      · have hia : a ≠ i := fun h => hq (.inr (by rw [h]; exact hyi))
        rcases ((old E hq hTp).foll_look I K C O hW hi hyi hy hL).lead with h | h
        · exact .inl (.inl h)
        · exact .inr (.inr ⟨by rw [hy a hia]; exact F, h⟩)
  · rcases E.ok with ⟨f1, f2⟩ | ⟨f1, f2⟩ | F | ⟨f1, f2, ⟨f3, -⟩, f5⟩ | ⟨f1, f2, f3⟩
    · exact .inl ⟨f1, by rw [hyl]; exact f2⟩
    · exact .inr (.inl ⟨f1, by rw [hyl]; exact f2⟩)
    · exact .inr (.inr (.inl (low F)))
    · rcases sig_h f3 with g | g
      · rcases dn_a f5 f3 with g' | g'
        · exact .inr (.inr (.inr (.inl ⟨f1, by rw [hyl]; exact f2, g, g'⟩)))
        · exact .inr (.inr (.inl g'))
      · exact .inr (.inr (.inl g))
    · rcases f3 with ⟨g0, o⟩ | ⟨g1, -⟩
      · refine .inr (.inr (.inr (.inr ⟨f1, ?_, .inl ⟨g0, by rw [hyl]; exact o⟩⟩)))
        by_cases hia : i = a
        · subst hia; exact (R.resolve_right fun k => g0 k.2.2.1).1.le
        · rw [hy a fun h => hia h.symm]; exact f2
      · rcases sig_h g1 with g | g
        · rcases dn_a f2 g1 with g' | g'
          · exact .inr (.inr (.inr (.inr ⟨f1, g', .inr g⟩)))
          · exact .inr (.inr (.inl g'))
        · exact .inr (.inr (.inl g))

/-- **Where the leader goes** (the last field of `Ep`). -/
theorem lead_ok (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (hρ : 0 < ρ) (hT : Turn col x l ρ (y' l)) :
    Ok x y' l v a h := by
  have L := E.lev I K O
  have hL : Look col x l (y' l) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  obtain ⟨I', hbad⟩ := I.lead_look K C L hW hy hT
  obtain ⟨xa, ya, xa'⟩ := ha0 I K
  obtain ⟨hah, ⟨xh, xh'⟩, yh⟩ := hh0 I K O
  have hkh : ((rr col h : ℕ) : ℝ) = 2 := by rw [O.rh]; norm_num
  have hka : ((rr col a : ℕ) : ℝ) = 1 := by rw [K.ra]; norm_num
  have eh := hy h O.hl
  have ea := hy a K.al
  by_cases hD : Down x y l v
  · exact .inr (.inr (.inl (Down.lead I K C hD L hW hy hT)))
  by_cases h0 : (x l).1 = 0
  · have hlt : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
    -- the leader is high, or the last signal of `h` is complete and `a` does not go up
    have cs : (v - 3 / 2 ≤ (x l).2) ∨ (((x h).2 = v - 11 / 4 ∧ y h = x h) ∧ (y a).2 ≤ (x a).2) := by
      rcases E.ok with ⟨f, -⟩ | ⟨f, -⟩ | f | ⟨-, -, f, f'⟩ | ⟨-, f', ⟨f, -⟩ | f⟩
      · exact .inl f
      · linarith
      · exact absurd f hD
      · exact .inr ⟨f, f'⟩
      · exact absurd h0 f
      · exact .inr ⟨f, f'⟩
    have mid : (y' l).1 = 0 → ((x h).2 = v - 11 / 4 ∧ y h = x h) ∧ (y a).2 ≤ (x a).2 → Ok x y' l v a h := fun z ⟨f, f'⟩ =>
      .inr (.inr (.inr (.inl ⟨h0, z, by rw [eh]; exact f, by rw [ea]; exact f'⟩)))
    by_cases hS : Snd col x l
    · rcases mid_kin C h0 hS hL with h1 | ⟨Ξ, hG, j, j1, j2⟩ | ⟨z1, M, hP, hco, β, τ, b0, b1, hz, hT'⟩
      · exact cs.elim (fun f => .inl ⟨f, by rw [h1]; exact f⟩) (mid (by rw [h1]; exact h0))
      · exfalso
        obtain ⟨rfl, h⟩ := I.lev_mid K C h0 hG
        exact j2 (by rw [row_eq]; exact h j j1)
      · rcases cs with f | f
        swap
        · exact mid z1 f
        obtain rfl := I.pin K C h0 K.al (hP.mono fun j hj => hj.1)
        have high : v - 3 / 2 ≤ τ → Ok x y' l v a h := fun g => .inl ⟨f, by rw [hz]; nlinarith⟩
        rcases hT' with ⟨g, -⟩ | g | ⟨j, j1, j2, g⟩
        · exact high (by linarith)
        · exact high (by linarith)
        rcases K.num j with ⟨-, e'⟩ | ⟨e', e''⟩
        · exact high (by rw [g, e']; linarith)
        obtain rfl := O.one j j1 e'
        rw [e''] at j2
        have g1 : (x j).2 = v - 11 / 4 := by linarith
        refine mid z1 ⟨⟨g1, Prod.ext (C.yx j1) (le_antisymm (not_lt.1 fun h' => ?_) (by linarith))⟩, not_lt.1 fun h' => ?_⟩
        · linarith [(h_up I K O h').1]
        · have := hco a j K.al j1 (by rw [hka]; intro h''; linarith) (by rw [e'', g1]; intro h''; linarith)
          have : rr col a = rr col j := by unfold rr; rw [this]
          rw [K.ra, e'] at this; omega
    · obtain ⟨β, s, w, t, ⟨b0, b1⟩, -, ⟨-, hw⟩, ⟨e1, e2⟩, -, hB⟩ := breaks_low C hS hW (I.no_home K C) hT
      have hwh := hw h O.hl
      rw [K.kc, h0, abs_zero] at hB
      rcases hB with ⟨g, -⟩ | ⟨-, ⟨g, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨g, rfl⟩⟩⟩
      · norm_num at g
      · have z2 : (y' l).2 = (x l).2 := by rw [e2]; ring
        exact .inr (.inr (.inl ⟨by linarith, by linarith⟩))
      · -- sideways
        have z2 : (y' l).2 = (x l).2 := by rw [e2]; ring
        rcases cs with f | ⟨f, f'⟩
        · exact .inl ⟨f, by rw [z2]; exact f⟩
        by_cases hlo : (x l).2 ≤ v - 5 / 2
        · exact .inr (.inr (.inl ⟨hlo, by rw [z2]; exact hlo⟩))
        refine .inr (.inr (.inr (.inr ⟨lt_of_le_of_ne xa fun hxa => hS ?_, by rw [ea]; exact f', .inr (by rw [eh]; exact f)⟩)))
        refine SevenOddSingle.snd_called C O K.rl h0 ⟨(not_le.1 hlo).le, I.xl.2⟩ (fun j j1 j2 => ?_) f.1
        by_cases hja : j = a
        · rw [hja, hxa, hka]; ring
        · exact (I.dn j (O.other K j1 hja j2) (by rw [I.mid h0]; exact hja)).2
      · -- straight down
        have z1 : (y' l).1 = 0 := by rw [e1, h0]; ring
        rcases cs with f | f
        · exact absurd ⟨by norm_num, by linarith⟩ g
        · exact mid z1 f
  · by_cases hS : Snd col x l
    · obtain ⟨-, hE, q, hq, t, t0, t1, ht⟩ := I.snd_off K C L h0 hS
      obtain ⟨β, b0, b1, h⟩ := SevenOddSingle.ray_home C hE h0 hS hW (I.no_home K C) hL
      have e0 : ((0 : ℝ), v) = onWay 0 v (signalFor col x 0 v q) 0 := by unfold onWay; simp
      have h : y' l = onWay 0 v (signalFor col x 0 v q) (t + β * (0 - t)) := by rw [h, e0]; nth_rw 1 [ht]; rw [way_ray]
      have r1 := (C.ray hq t0 t1 ht).2.1
      have r2 := (C.ray hq (by nlinarith) (by nlinarith) h).2.1
      exact .inl ⟨by linarith, by linarith⟩
    · have hO : Out (x l) (y' l) (fun _ : Fin n => False) x := by
        rcases (hbad hρ hS).1 with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h h0
      by_cases far : 2 / 5 ≤ |(x l).1|
      · exact .inr (.inl ⟨far, hO.far far⟩)
      rcases E.ok with ⟨f, -⟩ | ⟨f, -⟩ | f | ⟨f, -⟩ | ⟨f1, f2, -⟩
      · refine .inl ⟨f, f.trans (not_lt.1 fun hlt => ?_)⟩
        rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, h2, h3⟩ | K' | ⟨h, -⟩
        · refine I.no_home K C V ⟨fun f hf => h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), fun b' l' hb => ?_, 0, l, C.hl, h0⟩
          obtain ⟨rfl, rfl⟩ := C.ld hb
          rw [offs_mid]
          exact ⟨⟨abs_nonneg _, h2⟩, h3⟩
        · linarith [K'.dn (not_le.1 far) hlt h O.hl]
        · exact hS h
      · exact absurd f far
      · exact absurd f hD
      · exact absurd f h0
      · exact .inr (.inr (.inr (.inr ⟨f1, by rw [ea]; exact f2, .inl ⟨h0, hO⟩⟩)))

/-- **The leader looks.** -/
theorem lead_look (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (hρ : 0 < ρ) (hT : Turn col x l ρ (y' l)) :
    Ep col x y' u l v a h := by
  have L := E.lev I K O
  have ea := hy a K.al
  refine ⟨?_, ?_, E.lead_ok I K C O hW hy hρ hT⟩
  · rcases E.rest with hR | hR | ⟨h1, h3, d, d1, d2⟩
    · exact .inl fun p hp => by rw [hy p hp.1]; exact hR p hp
    · exact .inr (.inl (by rw [hy h O.hl]; exact hR))
    · exact .inr (.inr ⟨h1, by rw [ea]; exact h3, d, d1, Off.lead I K C d2 L d1.1 d1.2.2 hW hy hρ hT⟩)
  · by_cases hq : (x a).2 < v - 3 / 2 ∨ y a = x a
    · exact .inl (by rw [ea]; exact hq)
    · rcases E.lead.resolve_left hq with F | ⟨F, hTp⟩
      · exact .inr (.inl (Off.lead I K C F L K.al K.ra hW hy hρ hT))
      · rcases ((old E hq hTp).lead_look I K C O hW hy hT).lead with h | h
        · exact .inl (.inl h)
        · exact .inr (.inr ⟨by rw [ea]; exact F, h⟩)

end Ep

omit I C in
/-- **From `Served` to the invariant.** -/
theorem ep_of {θ : ℝ} (O : One col l h) (I : Pe col x y l v a θ) (hS : Served col x y l v a) (E : Ext col x y u l v a h) : Ep col x y u l v a h := by
  have hah : h ≠ a := fun h' => by have := K.ra; rw [← h', O.rh] at this; omega
  obtain ⟨d1, d3⟩ := I.dp ⟨h, ⟨O.hl, hah⟩, .inl (hS.2.1 h O.hl hah)⟩ (by rw [hS.1, abs_zero]; norm_num)
  exact ⟨E.rest.imp_right .inl, E.lead.imp .inl fun h => .inr ⟨(I.ba.fo a I.al).2.1, h⟩, .inl ⟨by linarith, by linarith⟩⟩

end states

/-! ## Counting the new targets of the followers -/

section runs

open SevenQuiet (looks_in)
open SevenOddHeld (look_turn event Going)
open SevenOddEnter (Soon Held)
open SevenOddPending (PeAt ServedAt short keeps_pe start_pe held_level)
open SevenOddMate (st0_of st0_goes crew_seven crew_five)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ v θ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {u : Fin w.1.n → ℝ}
  {l i j a b h : Fin w.1.n} {s T t t₁ s' : ℕ}

/-- **If no follower gets a new target for two epochs, all robots rest at one time.** -/
theorem quiet (G : Going r α c v e l (fun j => j ≠ l) s T) (H : ∀ t, s ≤ t → t ≤ T → tgt r α c t ≠ plc r α c t) (hs : s ≤ s') {q : ℕ} (hq : q ≤ T)
    (hE : r.EpochsBetween 2 s' q) (hc : ∀ t, s' ≤ t → t < q → ∀ i, i ≠ l → tgt r α c (t + 1) i = tgt r α c t i) : False := by
  obtain ⟨p, e1, e2⟩ := epochs_add 1 (b := 1) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have rest : ∀ i, i ≠ l → ∀ t, p ≤ t → t ≤ q → tgt r α c t i = plc r α c t i := fun i hi t t1 t2 => by
    obtain ⟨p', a1, a2, a3⟩ := looks_in e1 i
    have key : ∀ t, p' ≤ t → t ≤ q → tgt r α c t i = plc r α c t i := fun t t1 => by
      induction t, t1 using Nat.le_induction with
      | base => exact fun _ => (look_turn G.pos G.adm G.n5 G.two (G.stay _ (by omega)) a3).1
      | succ t t1 ih =>
        intro t2
        have h := ih (by omega)
        rcases event G.pos G.adm G.n5 G.two (G.stay t (by omega)) with ⟨h1, h3⟩ | ⟨j, h1, h3, h4, -⟩
        · rw [h1, h3.fix h, h]
        · rw [hc t (by omega) (by omega) i hi, h3, h]
    exact key t (by omega) t2
  obtain ⟨p', a1, a2, a3⟩ := looks_in e2 l
  refine H p' (by omega) (by omega) (funext fun i => ?_)
  by_cases hi : i = l
  · rw [hi]; exact (look_turn G.pos G.adm G.n5 G.two (G.stay _ (by omega)) a3).1
  · exact rest i hi p' a1 (by omega)

/-- **The counting argument**: if each new target of a follower makes its number `f` smaller, a run that is never at rest has at most `2 (N + 1)` epochs, where `N` is
the sum of these numbers at the beginning. -/
theorem count (G : Going r α c v e l (fun j => j ≠ l) s T) (H : ∀ t, s ≤ t → t ≤ T → tgt r α c t ≠ plc r α c t) (f : Fin w.1.n → ℝ → ℕ)
    (hf : ∀ t, s ≤ t → t < T → ∀ i, i ≠ l → tgt r α c (t + 1) i = tgt r α c t i ∨ f i (tgt r α c (t + 1) i).2 < f i (tgt r α c t i).2) :
    ∀ (N s' : ℕ), s ≤ s' → (∑ i, if i = l then 0 else f i (tgt r α c s' i).2) ≤ N → r.EpochsBetween (2 * (N + 1)) s' T → False := by
  have one : ∀ t, s ≤ t → t < T → ∀ i, (if i = l then 0 else f i (tgt r α c (t + 1) i).2) ≤ if i = l then 0 else f i (tgt r α c t i).2 :=
    fun t t1 t2 i => by
      by_cases hi : i = l
      · rw [ite_eq_left hi, ite_eq_left hi]
      · rw [ite_eq_right hi, ite_eq_right hi]
        rcases hf t t1 t2 i hi with h | h
        · rw [h]
        · exact h.le
  have anti : ∀ p q, s ≤ p → p ≤ q → q ≤ T →
      (∑ i, if i = l then 0 else f i (tgt r α c q i).2) ≤ ∑ i, if i = l then 0 else f i (tgt r α c p i).2 := fun p q p1 pq => by
    induction q, pq using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ q pq ih => exact fun q2 => (Finset.sum_le_sum fun i _ => one q (by omega) (by omega) i).trans (ih (by omega))
  intro N
  induction N with
  | zero =>
    intro s' hs hN hE
    refine quiet G H hs le_rfl (epochs_fewer hE (by omega)) fun t t1 t2 i hi => (hf t (by omega) t2 i hi).resolve_right fun h => ?_
    have h1 := (anti s' t hs t1 t2.le).trans hN
    have h3 := Finset.single_le_sum (f := fun i => if i = l then 0 else f i (tgt r α c t i).2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [ite_eq_right hi] at h3
    omega
  | succ N ih =>
    intro s' hs hN hE
    have hE' : r.EpochsBetween (2 + 2 * (N + 1)) s' T := epochs_fewer hE (by omega)
    obtain ⟨q, e1, e2⟩ := epochs_add _ hE'
    have l1 := epochs_le e1
    have l2 := epochs_le e2
    by_cases hlt : (∑ i, if i = l then 0 else f i (tgt r α c q i).2) < ∑ i, if i = l then 0 else f i (tgt r α c s' i).2
    · exact ih q (by omega) (by omega) e2
    refine quiet G H hs l2 e1 fun t t1 t2 i hi => (hf t (by omega) (by omega) i hi).resolve_right fun h => hlt ?_
    refine (anti (t + 1) q (by omega) (by omega) l2).trans_lt (lt_of_lt_of_le ?_ (anti s' t hs t1 (by omega)))
    refine Finset.sum_lt_sum (fun i _ => one t (by omega) (by omega) i) ⟨i, Finset.mem_univ i, ?_⟩
    rw [ite_eq_right hi, ite_eq_right hi]; exact h

/-! ## The run after the leader is served -/

/-- The state at time `t` is `St0`, for some `b`. -/
abbrev St0At (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (u : Fin w.1.n → ℝ) (l a : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ b, St0 w.1.col (plc r α c t) (tgt r α c t) u l v a b

/-- At time `t` not all robots rest, there is no complete break, and the level of every view beside the middle column is `v`. -/
def Fine (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (u : Fin w.1.n → ℝ) (l a : Fin w.1.n) (t : ℕ) : Prop :=
  tgt r α c t ≠ plc r α c t ∧ (¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h) ∧
    ∀ b, St0 w.1.col (plc r α c t) (tgt r α c t) u l v a b → Lev w.1.col (plc r α c t) u l v b

/-- **One event**, with everything that it keeps. -/
theorem step (G : Going r α c v e l (fun j => j ≠ l) s T) (K : Crew0 w.1.col u l a) (ht : s ≤ t) (hF : Fine r α c v u l a t) (I : St0At r α c v u l a t) :
    St0At r α c v u l a (t + 1) ∧
      (∀ d, d ≠ l → rr w.1.col d = 1 → Off w.1.n (plc r α c t) (tgt r α c t) u l v d → Off w.1.n (plc r α c (t + 1)) (tgt r α c (t + 1)) u l v d) ∧
      (Down (plc r α c t) (tgt r α c t) l v → Down (plc r α c (t + 1)) (tgt r α c (t + 1)) l v) := by
  obtain ⟨b, I⟩ := I
  obtain ⟨-, hW, L⟩ := hF
  have L := L b I
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · unfold St0At
    rw [h1] at C' ⊢
    exact ⟨⟨b, I.move C K h3 C'⟩, fun d hd _ F => Off.move I C F K hd h3, fun F => ⟨h3.le F.1 F.2, F.2⟩⟩
  · unfold St0At
    rw [h3]
    by_cases hi : i = l
    · subst hi
      exact ⟨⟨b, (I.lead_look K C L hW h4 hT).1⟩, fun d hd rd F => Off.lead I K C F L hd rd hW h4 hρ hT, fun F => Down.lead I K C F L hW h4 hT⟩
    · obtain ⟨Q, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
      have hl := h4 l (Ne.symm hi)
      refine ⟨(I.foll_look K C L hW hi h1 h4 ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩).1, fun d _ _ F => ⟨F.h0, ?_, F.bd⟩, fun F => ⟨F.1, by rw [hl]; exact F.2⟩⟩
      rw [hl]; exact F.out

section after

variable (G : Going r α c v e l (fun j => j ≠ l) s T) (K : Crew0 w.1.col u l a) (H : ∀ t, s ≤ t → t ≤ T → St0At r α c v u l a t → Fine r α c v u l a t)
include G K H

theorem run0 (I : St0At r α c v u l a s) (h1 : s ≤ t) (h3 : t ≤ T) : St0At r α c v u l a t := by
  induction t, h1 using Nat.le_induction with
  | base => exact I
  | succ t h1 ih => have I := ih (by omega); exact (step G K h1 (H t h1 (by omega) I) I).1

omit K H in
/-- The numbers at the beginning are at most `cap` each. -/
theorem sum_cap (I : St0At r α c v u l a t) (f : Fin w.1.n → ℝ → ℕ) (hf : ∀ i, f i = dnc (δ / α) v ∨ f i = upc (δ / α) v) :
    (∑ i, if i = l then 0 else f i (tgt r α c t i).2) ≤ w.1.n * cap (δ / α) := by
  obtain ⟨b, I⟩ := I
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  calc _ ≤ ∑ _i : Fin w.1.n, cap (δ / α) := Finset.sum_le_sum fun i _ => by
        by_cases hi : i = l
        · rw [ite_eq_left hi]; exact Nat.zero_le _
        rw [ite_eq_right hi]
        obtain ⟨h1, h3⟩ := I.fy i hi
        have := rr_one w.1.col i
        rcases hf i with h | h <;> rw [h]
        · exact dnc_le hρ (by linarith)
        · exact upc_le hρ h1
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **What one event does to the target of a follower.** -/
theorem new (I : St0At r α c v u l a s) (h1 : s ≤ t) (h3 : t < T) (hi : i ≠ l) :
    tgt r α c (t + 1) i = tgt r α c t i ∨
      (dnc (δ / α) v (tgt r α c (t + 1) i).2 < dnc (δ / α) v (tgt r α c t i).2 ∧ v - 5 / 2 < (plc r α c t l).2 ∧
        (v - 7 / 4 ≤ (plc r α c t i).2 → Off w.1.n (plc r α c t) (tgt r α c t) u l v i)) ∨
      (upc (δ / α) v (tgt r α c (t + 1) i).2 < upc (δ / α) v (tgt r α c t i).2 ∧ (plc r α c t l).1 = 0 ∧
        (tgt r α c t i).2 < (tgt r α c (t + 1) i).2 ∧ (Down (plc r α c (t + 1)) (tgt r α c (t + 1)) l v ∨ i = a)) := by
  have J := run0 G K H I h1 h3.le
  have J' := run0 G K H I (t := t + 1) (by omega) h3
  obtain ⟨-, hW, L⟩ := H t h1 h3.le J
  obtain ⟨b, J⟩ := J
  obtain ⟨b', J'⟩ := J'
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  rcases event G.pos G.adm G.n5 G.two (G.stay t h1) with ⟨g1, -⟩ | ⟨j, g1, g3, g4, hT⟩
  · left; rw [g1]
  by_cases hj : i = j
  swap
  · exact .inl (g4 i hj)
  subst hj
  obtain ⟨y1, y3⟩ := J'.fy i hi
  have := rr_one w.1.col i
  rw [g1]
  refine (turn_cases J K (G.fix h1) (L b J) hW hi hρ hT).imp_right (Or.imp (fun ⟨k1, k2, k3, k4, _⟩ => ⟨dnc_lt hρ y1 k1 k2, k3, k4⟩)
    fun ⟨k1, k2, k3, _⟩ => ⟨upc_lt hρ (by linarith) k1 k2, k3, k1, ?_⟩)
  exact (J'.rs0 i hi (by rw [g3]; exact k1)).imp id fun h => h.1

/-- **From the state `St0` with the target of `a` at most `1/4` below its right row such a run has fewer than `4 (n cap + 1)` epochs.** -/
theorem short0 (I : St0At r α c v u l a s) (hx : v - 7 / 4 ≤ (plc r α c s a).2) (hy : v - 7 / 4 ≤ (tgt r α c s a).2)
    (hE : r.EpochsBetween (4 * (w.1.n * cap (δ / α) + 1)) s T) : False := by
  have rest : ∀ t, s ≤ t → t ≤ T → tgt r α c t ≠ plc r α c t := fun t t1 t2 => (H t t1 t2 (run0 G K H I t1 t2)).1
  obtain ⟨q, e1, e2⟩ := epochs_add (2 * (w.1.n * cap (δ / α) + 1)) (b := 2 * (w.1.n * cap (δ / α) + 1)) (epochs_fewer hE (by omega))
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have cut : ∀ {s₁ T₁ : ℕ}, s ≤ s₁ → T₁ ≤ T → Going r α c v e l (fun j => j ≠ l) s₁ T₁ := fun {s₁ T₁} h1 h3 =>
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun t ht => G.stay t (h1.trans ht), (G.fix h1).hl, G.crew, fun t t1 t2 B => G.goes t (h1.trans t1) (t2.trans h3) B⟩
  by_cases hreg : ∃ t, s ≤ t ∧ t ≤ q ∧ ((∃ d, d ≠ l ∧ rr w.1.col d = 1 ∧ Off w.1.n (plc r α c t) (tgt r α c t) u l v d) ∨
      Down (plc r α c t) (tgt r α c t) l v)
  · obtain ⟨t, t1, t2, hR⟩ := hreg
    have G' := cut (T₁ := T) t1 le_rfl
    have eE := epochs_earlier t2 e2
    rcases hR with ⟨d, d1, d2, F⟩ | F
    · -- only calls
      have F' : ∀ p, t ≤ p → p ≤ T → Off w.1.n (plc r α c p) (tgt r α c p) u l v d := fun p p1 => by
        induction p, p1 using Nat.le_induction with
        | base => exact fun _ => F
        | succ p p1 ih =>
          intro p2
          have J := run0 G K H I (t := p) (by omega) (by omega)
          exact (step G K (by omega) (H p (by omega) (by omega) J) J).2.1 d d1 d2 (ih (by omega))
      refine count G' (fun p p1 p2 => rest p (by omega) p2) (fun _ => dnc (δ / α) v) (fun p p1 p2 i hi => ?_) _ t le_rfl
        (sum_cap G (run0 G K H I t1 (by omega)) _ fun _ => .inl rfl) eE
      rcases new G K H I (t := p) (by omega) p2 hi with h | h | h
      · exact .inl h
      · exact .inr h.1
      · exact absurd h.2.1 (F' p p1 p2.le).h0
    · -- only signals upwards
      have F' : ∀ p, t ≤ p → p ≤ T → Down (plc r α c p) (tgt r α c p) l v := fun p p1 => by
        induction p, p1 using Nat.le_induction with
        | base => exact fun _ => F
        | succ p p1 ih =>
          intro p2
          have J := run0 G K H I (t := p) (by omega) (by omega)
          exact (step G K (by omega) (H p (by omega) (by omega) J) J).2.2 (ih (by omega))
      refine count G' (fun p p1 p2 => rest p (by omega) p2) (fun _ => upc (δ / α) v) (fun p p1 p2 i hi => ?_) _ t le_rfl
        (sum_cap G (run0 G K H I t1 (by omega)) _ fun _ => .inr rfl) eE
      rcases new G K H I (t := p) (by omega) p2 hi with h | h | h
      · exact .inl h
      · exact absurd (F' p p1 p2.le).1 (not_le.2 h.2.1)
      · exact .inr h.1
  · -- neither
    push Not at hreg
    have hno : ∀ t, s ≤ t → t ≤ q → (∀ d, d ≠ l → rr w.1.col d = 1 → ¬ Off w.1.n (plc r α c t) (tgt r α c t) u l v d) ∧
        ¬ Down (plc r α c t) (tgt r α c t) l v := hreg
    have sh : ∀ t, s ≤ t → t ≤ q → v - 7 / 4 ≤ (plc r α c t a).2 ∧ v - 7 / 4 ≤ (tgt r α c t a).2 := fun t t1 => by
      induction t, t1 using Nat.le_induction with
      | base => exact fun _ => ⟨hx, hy⟩
      | succ t t1 ih =>
        intro t2
        obtain ⟨g1, g3⟩ := ih (by omega)
        have hp : v - 7 / 4 ≤ (plc r α c (t + 1) a).2 := by
          rcases event G.pos G.adm G.n5 G.two (G.stay t t1) with ⟨-, h⟩ | ⟨-, -, h, -⟩
          · exact h.ge g1 g3
          · rw [h]; exact g1
        refine ⟨hp, ?_⟩
        rcases new G K H I t1 (by omega) K.al with h | h | h
        · rw [h]; exact g3
        · exact absurd (h.2.2 g1) ((hno t t1 (by omega)).1 a K.al K.ra)
        · exact g3.trans h.2.2.1.le
    refine count (cut (T₁ := q) le_rfl l2) (fun p p1 p2 => rest p p1 (by omega)) (fun i => if i = a then upc (δ / α) v else dnc (δ / α) v)
      (fun p p1 p2 i hi => ?_) _ s le_rfl
      (sum_cap G I _ fun i => by
        by_cases h : i = a
        · exact .inr (ite_eq_left h)
        · exact .inl (ite_eq_right h)) e1
    rcases new G K H I p1 (by omega) hi with h | h | h
    · exact .inl h
    · right
      have hia : i ≠ a := fun h' => (hno p p1 p2.le).1 i hi (by rw [h']; exact K.ra) (h.2.2 (by rw [h']; exact (sh p p1 p2.le).1))
      simp only [ite_eq_right hia]; exact h.1
    · right
      have hia : i = a := h.2.2.2.resolve_left (hno (p + 1) (by omega) p2).2
      simp only [ite_eq_left hia]; exact h.1

end after

/-- The number of epochs after the leader is served and the six before it, for `n` robots and `ρ = δ / α`; `cap ρ = ⌊5 / (4 ρ)⌋ + 4`. -/
def time (n : ℕ) (ρ : ℝ) : ℕ := 6 + 4 * (n * cap ρ + 1)

/-- **From `St0` with `a` not on the way up there is no run of that many epochs.** -/
theorem done (G : Going r α c v e l (fun j => j ≠ l) s T) (K : Crew0 w.1.col u l a)
    (H : ∀ t, s ≤ t → t ≤ T → St0At r α c v u l a t → Fine r α c v u l a t) (S : St0 w.1.col (plc r α c s) (tgt r α c s) u l v a a)
    (hle : (tgt r α c s a).2 ≤ (plc r α c s a).2) (hE : r.EpochsBetween (4 * (w.1.n * cap (δ / α) + 1)) s T) : False := by
  by_cases hy : (tgt r α c s a).2 < v - 7 / 4
  · have h8 : 8 ≤ 4 * (w.1.n * cap (δ / α) + 1) := by
      have h1 : 1 ≤ cap (δ / α) := by unfold cap; omega
      have := Nat.mul_le_mul G.n5 h1
      omega
    refine SevenOddMate.st_short G K (fun t t1 t2 ⟨b, S⟩ => ?_) ⟨a, { toSt0 := S, ya := hy }⟩ (epochs_fewer hE h8)
    obtain ⟨h1, h3, h4⟩ := H t t1 t2 ⟨b, S.toSt0⟩
    exact ⟨h1, h3, fun b S => h4 b S.toSt0⟩
  · exact short0 G K H ⟨a, S⟩ ((not_lt.1 hy).trans hle) (not_lt.1 hy) hE

/-- **Until the leader is served**: a start with one wrong call that is not over soon has such a time within six epochs. -/
theorem served (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c s j = plc r α c s j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c s a).2 ∧ (tgt r α c s a).2 ≤ (plc r α c s a).2 ∧ (tgt r α c s a).2 < rowOf w.1.col v a)
    (hno : ¬ Soon r α c (ρ * α) s T) {q : ℕ} (hq : q ≤ T) (hE : r.EpochsBetween 6 s q) :
    ∃ e, Going r α c v e l (fun j => j ≠ l) s T ∧ ∃ t, s ≤ t ∧ t ≤ q ∧ PeAt r α c v 0 l a t ∧ ServedAt r α c v l a t ∧
      SevenOddSingle.Up w.1.col (plc r α c t) (tgt r α c t) l v a := by
  obtain ⟨e, G, I⟩ := start_pe (θ := 0) hδ hr ho hn h2 hFr hl hSr ⟨hρ.1, by linarith [hρ.2]⟩ hal hrest le_rfl ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩ hno
  refine ⟨e, G, ?_⟩
  have hS : ∃ t, s ≤ t ∧ t ≤ q ∧ PeAt r α c v 0 l a t ∧ ServedAt r α c v l a t := by
    by_contra h
    push Not at h
    have G' : Going r α c v e l (fun j => j ≠ l) s q :=
      ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, G.crew, fun t t1 t2 B => G.goes t t1 (by omega) B⟩
    exact short G' (keeps_pe G' h) hal I hE
  obtain ⟨t, ⟨t1, t2, J, hS⟩, hmin⟩ : ∃ t, (s ≤ t ∧ t ≤ q ∧ PeAt r α c v 0 l a t ∧ ServedAt r α c v l a t) ∧
      ∀ p, p < t → ¬ (s ≤ p ∧ p ≤ q ∧ PeAt r α c v 0 l a p ∧ ServedAt r α c v l a p) :=
    ⟨Nat.find hS, Nat.find_spec hS, fun p => Nat.find_min hS⟩
  exact ⟨t, t1, t2, J, hS, SevenOddSingle.up_first G I (fun _ _ _ => by rw [hrest l hal.symm]) t1 (by omega) hS
    fun p p1 p2 h => hmin p p2 ⟨p1, by omega, h⟩⟩

/-- **The invariant `Ep` along a run.** -/
theorem ep_run (G : Going r α c v e l (fun j => j ≠ l) s T) (K : Crew0 w.1.col u l a) (O : One w.1.col l h)
    (hg : ∀ q b, s ≤ q → q ≤ T → St0 w.1.col (plc r α c q) (tgt r α c q) u l v a b →
      tgt r α c q ≠ plc r α c q ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c q)) h)
    (I : St0At r α c v u l a s) (E : Ep w.1.col (plc r α c s) (tgt r α c s) u l v a h) (q1 : s ≤ t) :
    t ≤ T → St0At r α c v u l a t ∧ Ep w.1.col (plc r α c t) (tgt r α c t) u l v a h := by
  induction t, q1 using Nat.le_induction with
  | base => exact fun _ => ⟨I, E⟩
  | succ q q1 ih =>
    intro q2
    obtain ⟨S, F⟩ := ih (by omega)
    have C := G.fix q1
    have C' := G.fix (t := q + 1) (by omega)
    have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
    obtain ⟨b, S₀⟩ := id S
    obtain ⟨hne, hW⟩ := hg q b q1 (by omega) S₀
    refine ⟨(step G K q1 ⟨hne, hW, fun b S => F.lev S K O⟩ S).1, ?_⟩
    rcases event G.pos G.adm G.n5 G.two (G.stay q q1) with ⟨g1, g3⟩ | ⟨i, g1, g3, g4, hT⟩
    · rw [g1] at C' ⊢
      exact F.move S₀ K C O g3 C'
    · rw [g3] at C' ⊢
      by_cases hi : i = l
      · subst hi; exact F.lead_look S₀ K C O hW g4 hρ hT
      · exact F.foll S₀ K C O hW hi g1 g4 hρ C' hT

/-- **One wrong call is pending, two colours, the leader of the last rank**, the target anywhere below the right row and not below the lowest row, for a team as in
`SevenOddMate.Crew` or with a single follower of the leader's colour: within `time n (δ / α)` epochs the start is over or all robots rest, near the old row. -/
theorem pending (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hrest : ∀ j, j ≠ a → tgt r α c s j = plc r α c s j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c s a).2 ∧ (tgt r α c s a).2 ≤ (plc r α c s a).2 ∧ (tgt r α c s a).2 < rowOf w.1.col v a)
    (K : Crew0 w.1.col (fun j => (plc r α c s j).1) l a) (hK : Crew w.1.col (fun j => (plc r α c s j).1) l a ∨ ∃ h, One w.1.col l h)
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : Soon r α c (ρ * α) s T := by
  by_contra hno
  obtain ⟨q, e1, e2⟩ := epochs_add 6 (b := 4 * (w.1.n * cap (δ / α) + 1)) hE
  have l2 := epochs_le e2
  obtain ⟨e, G, t, t1, t2, J, hS, U⟩ := served hδ hr ho hn h2 hFr hl hSr hρ K.al hrest hw hno l2 e1
  have G' : Going r α c v e l (fun j => j ≠ l) t T :=
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun q hq => G.stay q (by omega), (G.fix t1).hl, G.crew, fun q q1 q2 B => G.goes q (by omega) q2 B⟩
  have S := st0_of (G.fix t1) K (fun j hj => (G.fix le_rfl).same (G.fix t1) hj) J hS
  have hg := fun (q : ℕ) (b : Fin w.1.n) (q1 : t ≤ q) (q2 : q ≤ T) (S : St0 w.1.col (plc r α c q) (tgt r α c q) _ l v a b) => st0_goes G' K hρ t1 hno q1 q2 S
  refine done G' K (fun q q1 q2 ⟨b, S'⟩ => ⟨(hg q b q1 q2 S').1, (hg q b q1 q2 S').2, ?_⟩) S (J.ba.fo a K.al).2.1 (epochs_earlier t2 e2)
  rcases hK with hK | ⟨h, O⟩
  · exact fun b S => S.lev hK
  · exact fun b S' => (ep_run G' K O hg ⟨a, S⟩ (ep_of K O J hS (SevenOddSingle.ext_of K O J hS U)) q1 q2).2.lev S' K O

/-! ## From a state `Held` -/

/-- **From a state `Held` with exactly one pending follower**, two colours, any odd `n ≥ 5`, the target of `a` anywhere below its right row and not below the lowest row,
for the teams of `pending`. -/
theorem held_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2) (hla : w.1.col l ≠ w.1.col a)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a)
    (hK : ∀ e, Fix w.1.col (plc r α c t₁) (tgt r α c t₁) e l → rr w.1.col a = 1 → rr w.1.col l = 2 →
      Crew w.1.col (fun j => (plc r α c t₁ j).1) l a ∨ ∃ h, One w.1.col l h) (hE : r.EpochsBetween (time w.1.n (δ / α)) t₁ T) :
    ∃ ρ', ρ - 1 / 4 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T := by
  rcases held_level hδ hr ho hn h2 hFr H hst hSr hal hrest hw.2 (epochs_le hE) with h | ⟨hl, ⟨h1, h3⟩, hle⟩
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
  have hFr' := p2_frame δ hδ w r hr hn h2 α c s hFr t₁ hst
  obtain ⟨-, e, he⟩ := id hFr'
  have C : Fix w.1.col (plc r α c t₁) (tgt r α c t₁) e l := ⟨ho, hn, h2, w.2.2.2, fun j => (he j).1, fun j => (he j).2, hl⟩
  have K : Crew0 w.1.col (fun j => (plc r α c t₁ j).1) l a :=
    (hK e C ra rl).elim (fun K => K.toCrew0) fun ⟨_, O⟩ => SevenOddSingle.crew_of C O hκ hal ra rl
  obtain ⟨q, u1, u2, h⟩ := pending (ρ := max v (ρ - 1 / 4)) hδ hr ho hn h2 hFr' hl hSr
    ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩ hrest ⟨hw.1, hle, hw.2⟩ K (hK e C ra rl) hE
  exact ⟨_, le_max_right _ _, max_le h1 (by linarith), q, by omega, u2, h⟩

/-- **`SevenOddMate.held_last` without the hypothesis that the target of `a` is more than `1/4` below its right row**, with `time n (δ / α)` for fourteen epochs: two
followers `f`, `g` have the colour of the leader, and `n ≥ 7` or they are not equally far out. -/
theorem last {f g : Fin w.1.n} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2) (hla : w.1.col l ≠ w.1.col a)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a)
    (hf : f ≠ l) (hg : g ≠ l) (hfg : f ≠ g) (cf : w.1.col f = w.1.col l) (cg : w.1.col g = w.1.col l)
    (hd : 7 ≤ w.1.n ∨ |(plc r α c t₁ f).1| ≠ |(plc r α c t₁ g).1|) (hE : r.EpochsBetween (time w.1.n (δ / α)) t₁ T) :
    ∃ ρ', ρ - 1 / 4 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T := by
  refine held_of hδ hr ho hn h2 hκ hla hFr H hst hSr hal hrest hw (fun e C ra rl => .inl ?_) hE
  have rf : rr w.1.col f = 2 := by rw [← rl]; unfold rr; rw [cf]
  have rg : rr w.1.col g = 2 := by rw [← rl]; unfold rr; rw [cg]
  by_cases h7 : 7 ≤ w.1.n
  · exact crew_seven C h7 hκ hal ra rl hf hg hfg rf rg
  have h5 : w.1.n = 5 := by obtain ⟨k, hk⟩ := ho; omega
  rcases lt_or_gt_of_ne (hd.resolve_left h7) with h | h
  · exact crew_five C h5 hκ hal ra rl hf hg rf rg h
  · exact crew_five C h5 hκ hal ra rl hg hf rg rf h

/-- **`SevenOddSingle.held_single` without the hypothesis that the target of `a` is more than `1/4` below its right row**, with `time n (δ / α)` for fourteen epochs:
exactly one follower has the colour of the leader. -/
theorem single (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2) (hla : w.1.col l ≠ w.1.col a)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a)
    (hone : ∀ f g, f ≠ l → g ≠ l → w.1.col f = w.1.col l → w.1.col g = w.1.col l → f = g) (hE : r.EpochsBetween (time w.1.n (δ / α)) t₁ T) :
    ∃ ρ', ρ - 1 / 4 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T := by
  refine held_of hδ hr ho hn h2 hκ hla hFr H hst hSr hal hrest hw (fun e C ra rl => .inr ?_) hE
  obtain ⟨f, f1, f2⟩ := w.2.2.2 l
  exact ⟨f, f1, by rw [← rl]; unfold rr; rw [f2], fun j hj hj2 => hone j f hj f1 (SevenSpanMid.rr_col (hj2.trans rl.symm)) f2⟩

/-- **One case is left**, for a target anywhere below the right row, two colours, and a leader without the colour of `a`: `n = 5`, and two followers of the leader's colour
are equally far out. -/
theorem pair (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2) (hla : w.1.col l ≠ w.1.col a)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a)
    (hE : r.EpochsBetween (time w.1.n (δ / α)) t₁ T) :
    (∃ ρ', ρ - 1 / 4 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T) ∨
      (w.1.n = 5 ∧ ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ w.1.col f = w.1.col l ∧ w.1.col g = w.1.col l ∧ |(plc r α c t₁ f).1| = |(plc r α c t₁ g).1|) := by
  by_cases hone : ∀ f g, f ≠ l → g ≠ l → w.1.col f = w.1.col l → w.1.col g = w.1.col l → f = g
  · exact .inl (single hδ hr ho hn h2 hκ hla hFr H hst hSr hal hrest hw hone hE)
  push Not at hone
  obtain ⟨f, g, hf, hg, cf, cg, hfg⟩ := hone
  by_cases hd : 7 ≤ w.1.n ∨ |(plc r α c t₁ f).1| ≠ |(plc r α c t₁ g).1|
  · exact .inl (last hδ hr ho hn h2 hκ hla hFr H hst hSr hal hrest hw hf hg hfg cf cg hd hE)
  · push Not at hd
    exact .inr ⟨by obtain ⟨k, hk⟩ := ho; omega, f, g, hf, hg, hfg, cf, cg, hd.2⟩

/-- **The bound fits the budget of `SevenOddExact.LooseAny`**: thirty times `epochs`, if the spacing is as after an entry (`Entry.size`). -/
theorem time_le (hδ : 0 < δ) (hα : 0 < α) (hn : 5 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) :
    time w.1.n (δ / α) ≤ 30 * epochs δ w.1 := by
  have hnr : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have h1 := Nat.le_ceil (height w.1 / δ)
  have h3 := Nat.le_ceil (width w.1 / δ)
  set A := ⌈height w.1 / δ⌉₊ with hA
  set B := ⌈width w.1 / δ⌉₊ with hB
  have ha : 4 * α ≤ width w.1 + 2 * height w.1 := by rw [hh] at hsp; nlinarith
  have h4 : α / δ ≤ (B + 2 * A) / 4 := by
    have : 4 * (α / δ) ≤ width w.1 / δ + 2 * (height w.1 / δ) := by
      have := div_le_div_of_nonneg_right ha hδ.le
      calc 4 * (α / δ) = 4 * α / δ := by ring
        _ ≤ _ := this
        _ = _ := by ring
    linarith
  have hpos : 0 < α / δ := div_pos hα hδ
  have hS : 1 ≤ A + B := by
    by_contra h0
    have hA0 : A = 0 := by omega
    have hB0 : B = 0 := by omega
    rw [hA0, hB0] at h4
    norm_num at h4; linarith
  have hf : ⌊5 / 4 / (δ / α)⌋₊ ≤ A + B := by
    have e : 5 / 4 / (δ / α) = 5 / 4 * (α / δ) := by field_simp
    have h5 : 5 / 4 / (δ / α) ≤ ((A + B : ℕ) : ℝ) := by
      rw [e]; push_cast
      have := (Nat.cast_nonneg A : (0 : ℝ) ≤ A)
      have := (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
      linarith
    exact (Nat.floor_le_floor h5).trans (Nat.floor_natCast _).le
  have he : epochs δ w.1 = w.1.n * (A + B) := rfl
  rw [he]
  unfold time cap
  have h6 : w.1.n * (⌊5 / 4 / (δ / α)⌋₊ + 4) ≤ w.1.n * (5 * (A + B)) := Nat.mul_le_mul_left _ (by omega)
  have h7 : 5 * 1 ≤ w.1.n * (A + B) := Nat.mul_le_mul hn hS
  have h8 : w.1.n * (5 * (A + B)) = 5 * (w.1.n * (A + B)) := by ring
  omega

end runs

end SevenOddShort

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
