module

public import MobilityMatters.Survey.Separation.Async.SevenOddArrive

/-!
# Seventh revision, seven robots, three colours: a wider start, with called followers stopped early or a second far target

`SevenOddMates.sunk_seven_all` ends a run from `SevenOddArrive.Start (3/50)`: the places of a service and **one** follower `a` with a target more than `3/50` below its right row.  `SevenOddArrive` has two runs after an `Entry` that do not fit:
in `never_start` a called follower was stopped early, its target is less than `3/50` below its right row, and `Start (3/50)` holds at no time up to the last view; in `two_far` a second follower has a far target.

**Results** (task 7552).  Seven robots, three colours, a leader of any rank.

* `Wide`: **a wider start**.  Beside `a` there is a set `P` of followers with **any** targets between the lowest row and their places.  So a follower stopped early and a second far target are the same case.  The least prices of
  the followers in `P` (`paid`) are taken off the `3/50` that the other followers have.
* `Wide.soon`, `Wide.after`: from it the start is over or all robots rest, near the level, within `time 7 (δ / α)` epochs.  `time` is that of `sunk_seven_all`.
* `never_start_ends`: the run of `never_start` is in `Wide` at its last view, with `P = {2}`.  **It ends in time and is no counterexample.**
* `two_far_ends`: the same for the run of `two_far`, from the state with two far targets itself.  No earlier `Start` is used.
* `rule_w`: beside a far target of a follower **next to the middle column**, the old targets of rule W are never more than `3/50` below the level, if all calls have been paid since the row `0`.

**What this does not say.**  That every run after an `Entry` comes to `Wide` is **not proved** (item (4)), and `SevenOddDrain.LooseDrain` stays open, also for `n = 7` and three colours.  `Wide` is smaller than the state in words of the task in
three points, see "What `Wide` asks for".

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the paper; rule W
is ours.  The states, the prices and the numbers of epochs are ours and are not in the paper.

## Why

`SevenOddSink.Sk` keeps a present level `V`, a higher level `v`, and a set `P` of followers whose calls were paid: the sum of their prices is at most `v - V`.  It says **nothing** about the targets in `P` beyond the lowest row.
`sunk_seven_all` starts it with `P = ∅` and `v = V`.  But a follower that has a target below its right row under `V` was called under a higher level, and this has been paid already.  So `Wide` starts `Sk` with the present `P` and
`v = V + paid`.  The others then need targets at most `3/50` below `v`, not below `V`.  The rest of the proof of `sunk_seven_all` (`sk_soon`, `sk_mates`) is used as it is.

In the two runs `V` is `U`, about `-.0938`; robot `2` has the price `D 3 - D 2`, about `.0464`; so `v` is the level before the last wrong call, about `-.0474`, and the targets `-1/10` of rule W are `.0526` below it.

*Is there a further good view after `never_start`?*  This need not be known: `Wide.soon` holds whatever views follow.

## What `Wide` asks for

1. The targets of the followers outside `P ∪ {a}` are at least `V + paid - 3/50` (or these followers rest on their rows, or one is being served).  With `3/50` below `V` itself, as in `Start`, the case is **open** for `P ≠ ∅`.
2. `paid ≤ 3/50`.  So `P` has at most one follower outside the outermost columns (two of them cost at least `.0638`): `Wide` may be too small as the aim of item (4).
3. `fo`, **only for a leader of the last rank**: a follower of `P` in an outermost column has its target not below its right row, and a follower of `P` of the first rank has it above `V - 5/2`.  These are needed for the final phase
   (`SevenOddMates.km_fp`).  Without them the case is **open**.

Both runs of `SevenOddArrive` have a leader of the last rank and satisfy all three.

## Item (3): where `3/50` is used, and rule W

`sunk_seven_all` uses the number `η = 3/50` in three steps, each time as an upper bound for `η`:

* `SevenOddSink.dear_seven`: any three followers cost more than `η`.  So a follower that was not called is always left, and it fixes the level.  The bound proved there is `.0319 + 2 (.01455) = .061`.
* `SevenOddMates.left`: a follower of the first rank that was called to the last row costs more than `η`.  The bound is `.0688` (`SevenOddMates.drop`).
* `SevenOddMates.km_fp`: two calls outside the outermost columns cost more than `η`.  The bound is `2 (.0319) = .0638`.

So this proof does not reach `1/10`.  *Do old targets of rule W between `3/50` and `1/10` below the level occur beside a far target after an `Entry`?*  If `a` is next to the middle column: no, by `rule_w`, whose hypothesis `Ξ + S ≤ 0` says
that the level at the call is not above the row less what was paid before.  For `a` further out it is **open in Lean**.

By hand, not in Lean: a follower obeys a call only if all followers nearer to the middle are on their rows.  So the first wrong call goes to a column next to the middle, and it costs at least `.0464`.  For a wrong call further out, under a level
that has sunk since, robots `2` and `4` must be on their rows for the new level, so they had targets below their old rows, from wrong calls of their own.  This suggests the answer no for every `a`; it is the invariant to prove for item (4).

## Status

`Run`: `0 < δ`, admitted run, `n = 7`, three colours or more (a world of this kind has at most three here).  `Fix`: as in `SevenOddHeld`.  `Row`: `0 < δ ≤ 1/100`, `-7/2 ≤ A < U - 5/2`, the team and the colours of `SevenOddArrive`.

| statement | status | hypotheses |
|---|---|---|
| `of_start` | PROVED | `Start (3/50)`; then `Wide` with `P = ∅` |
| `paid_eq`, `paid_nonneg` | PROVED | `Fix`, the leader is not in `P` |
| `outer` | PROVED | `Fix`, `n = 7`, a follower of an outermost column |
| `Wide.sk` (`WideAt.sk`) | PROVED | `Wide`, `Fix` (`WideAt η` with `0 ≤ η ≤ 1/8`, `Fix`) |
| `Wide.km` | PROVED | `Wide`, `Fix`, `n = 7`, three colours, a leader of the last rank, `Sk` |
| `WideAt.soon`, the margin `η ≤ .0681` instead of `3/50` | PROVED | as for `Wide.soon`, and `hP`: three followers with `P` among them, and two outside the outermost columns with `P`, cost more than `η` |
| `Wide.soon` (items (1) and (2)) | PROVED | `Run`, `Wide` at `s`, a frame at `s`, `l` leads at `s`, `time 7 (δ / α)` epochs |
| `Wide.after` | PROVED | `Run`, `Wide` at `s`, an `Entry` at `s₀ ≤ s`, `l` leads at `s₀`, the same epochs |
| `inner_cost` | PROVED | a follower column at distance `1`, `n = 7`, three colours, ranks `1` to `3` |
| `rule_w` (item (3), part) | PROVED | `Fix`, `n = 7`, three colours, **`a` next to the middle column**, the leader was on a signal point of `a` under `Ξ` and is on a ray under `v < Ξ`, **`Ξ + S ≤ 0`** |
| `paid_two`, `last_wide` | PROVED | the last places (and targets) of `SevenOddArrive.low_pair`; `last_wide`: `-7/2 ≤ A < U - 5/2` |
| `low_ends` | PROVED | `Row` |
| `never_start_ends`, `two_far_ends` | PROVED | `0 < δ ≤ 1/100` |
| the state of item (1) with the other targets down to `V - 3/50`, or with `paid > 3/50`, or without `fo` for a leader of the last rank | OPEN here; `paid > 3/50` beside a paid follower next to the middle column: `SevenOddPastPhase` | |
| item (3) for `a` not next to the middle column, and `Ξ + S ≤ 0` along a run after an `Entry` | OPEN in Lean, by hand above | |
| item (4), arrival at `Wide` from every `Entry` | OPEN, no attempt | |
| `SevenOddDrain.LooseDrain` for `n = 7` and three colours | OPEN | |

No search was run: the state was read off the invariant `Sk`, and Lean decides the two runs.

Limits.  "All robots rest" is said of one moment.  Two colours, other `n` and even teams are not treated.  Import closure: 153 modules of this library with this file.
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

namespace SevenOddWider

open SevenSpan (plc tgt)
open SevenSpanOdd (Out Srv col_at)
open SevenSpanMid (rr row_eq rr_one)
open SevenOddHeld (Fix Dn Going)
open SevenOddEnter (Soon Entry)
open SevenOddSink (SkAt Rl wt wt_eq wt_pos stays sk_soon dear_seven two_of_three)
open SevenOddMates (KmAt Oc hi_ray sk_mates)
open SevenOddRank (time)
open SevenOddTwo (cost)
open SevenOddArrive (Start)

/-! ## The wider start -/

section state

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c V η : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l a : Fin w.1.n} {P : Finset (Fin w.1.n)} {s T : ℕ}

/-- **What the calls of the followers in `P` have cost at least**: for each of them the price of the last rank in its column. -/
def paid (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (P : Finset (Fin w.1.n)) (s : ℕ) : ℝ :=
  ∑ j ∈ P, cost w.1.n (palette w.1.col).card (plc r α c s j).1 (palette w.1.col).card

/-- **The wider start.**  As `SevenOddArrive.Start (3/50)`, for the level `V` and the follower `a` with the far target, but the followers in `P` may have **any** targets between the lowest row and their
places: they were called and stopped early, or they have far targets too.  Their prices are taken off the `3/50` that the targets of the others have (`ot`).  `fo` is asked only if the leader has the last
rank: then a follower of `P` in an outermost column has its target not below its right row, and one of the first rank has it above `V - 5/2`.  The margin `η` is `3/50` in `Wide`; `SevenOddPastPhase`
uses a larger one, `.0681`, if a follower of `P` is next to the middle column. -/
structure WideAt (η : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c V : ℝ) (l a : Fin w.1.n) (P : Finset (Fin w.1.n)) (s : ℕ) : Prop where
  srv : Srv w.1.col (plc r α c s) l V
  ly : (tgt r α c s l).2 = (plc r α c s l).2 ∧ 0 ≤ (plc r α c s l).1 * (tgt r α c s l).1 ∧ |(plc r α c s l).1| ≤ |(tgt r α c s l).1|
  ne : a ≠ l
  nl : l ∉ P
  sum : paid r α c P s ≤ η
  hx : (plc r α c s a).2 ≤ rowOf w.1.col V a
  far : (tgt r α c s a).2 < rowOf w.1.col V a + paid r α c P s - η
  lo : ∀ j, j ≠ l → row V (palette w.1.col).card ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2
  ot : ∀ j, j ≠ l → j ≠ a → j ∉ P → V + paid r α c P s - η ≤ (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) V j ∨
    (plc r α c s l = signalFor w.1.col (plc r α c s) 0 V j ∧ rowOf w.1.col V j ≤ (tgt r α c s j).2)
  fo : rk (palette w.1.col) (w.1.col l) = (palette w.1.col).card → ∀ j ∈ P, j ≠ a → (|(plc r α c s j).1| = 3 → rowOf w.1.col V j ≤ (tgt r α c s j).2) ∧
    (rk (palette w.1.col) (w.1.col j) = 1 → V - 5 / 2 < (tgt r α c s j).2)

/-- **The wider start** with the margin `3/50`, which needs nothing about the followers in `P`. -/
abbrev Wide (r : SepERun (axesAt δ) program w.1 w.junk) (α c V : ℝ) (l a : Fin w.1.n) (P : Finset (Fin w.1.n)) (s : ℕ) : Prop := WideAt (3 / 50) r α c V l a P s

/-- `Start (3/50)` is the case in which no follower is in `P`. -/
theorem of_start (I : Start r α c V l a s) : Wide r α c V l a ∅ s := by
  have h0 : paid r α c ∅ s = 0 := Finset.sum_empty
  refine ⟨I.srv, I.ly, I.ne, Finset.notMem_empty _, by rw [h0]; norm_num, I.hx, by rw [h0, add_zero]; exact I.far, I.lo, fun j j1 j2 _ => by rw [h0, add_zero]; exact I.ot j j1 j2,
    fun _ _ hj => absurd hj (Finset.notMem_empty _)⟩

theorem paid_eq (C : Fix w.1.col (plc r α c s) (tgt r α c s) e l) (hP : l ∉ P) : paid r α c P s = ∑ j ∈ P, wt w.1.n (palette w.1.col).card e j :=
  Finset.sum_congr rfl fun _ hj => (wt_eq C fun h => hP (h ▸ hj)).symm

theorem paid_nonneg (C : Fix w.1.col (plc r α c s) (tgt r α c s) e l) (hP : l ∉ P) : 0 ≤ paid r α c P s := by
  rw [paid_eq C hP]
  exact Finset.sum_nonneg fun j hj => (wt_pos C fun h => hP (h ▸ hj)).le

/-- **The wider start is a state `SevenOddSink.Sk`**: the present level is `V`, the level before the paid calls is taken as `V + paid`. -/
theorem WideAt.sk (I : WideAt η r α c V l a P s) (e0 : 0 ≤ η) (e1 : η ≤ 1 / 8) (C : Fix w.1.col (plc r α c s) (tgt r α c s) e l) :
    ∃ q, SkAt r α c e l (V + paid r α c P s) η V a P q s := by
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, hall⟩ := I.srv
  obtain ⟨-, r1, r2, r3⟩ := C.ray hq t0 t1 ht
  obtain ⟨y2, y1, y3⟩ := I.ly
  have hal := I.ne
  have hx := I.hx
  have hya := I.far
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have ra := rr_one w.1.col a
  have p0 := paid_nonneg C I.nl
  have p1 := I.sum
  have hp := paid_eq C I.nl
  have hot := I.ot
  generalize paid r α c P s = S at *
  rw [row_eq] at hx hya
  have hfo : ∀ j, j ≠ l → V - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2 ∧ (plc r α c s j).2 ≤ V := fun j hj => by
    refine ⟨by have := (I.lo j hj).1; unfold row at this; linarith, (I.lo j hj).2, ?_⟩
    have := rr_one w.1.col j
    rcases hall j hj with h | h | ⟨-, h, -⟩
    · exact h.le
    · rw [h, row_eq]; linarith
    · exact h.le
  have ou : (plc r α c s l).1 ≠ 0 → Out (plc r α c s l) (tgt r α c s l) (fun _ : Fin w.1.n => False) (plc r α c s) := fun h0 => by
    have h1 : (tgt r α c s l).1 ≠ 0 := fun h => by rw [h, abs_zero] at y3; exact h0 (abs_eq_zero.1 (le_antisymm y3 (abs_nonneg _)))
    exact ⟨lt_of_le_of_ne y1 (mul_ne_zero h0 h1).symm, fun _ => ⟨y3, y2.le, fun h => absurd y2 (ne_of_lt h)⟩, fun h => h.trans y3⟩
  have co : ∀ q, (∀ j, j ≠ l → j ≠ a → j ≠ q → j ∉ P → V + S - η ≤ (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) V j) →
      ((q = l ∧ SevenOddSink.Rd w.1.col (plc r α c s) (tgt r α c s) l V) ∨ ((q ≠ l ∧ q ≠ a) ∧ SevenOddSink.Af w.1.col (plc r α c s) (tgt r α c s) l V q)) →
      SkAt r α c e l (V + S) η V a P q s := fun q hf hld =>
    { e0 := e0
      e1 := e1
      bd := ⟨hal, by linarith, by linarith, fun j hj => ⟨by linarith [hfo j hj], by linarith [hfo j hj]⟩, fun j hj => ⟨by linarith [hfo j hj], by linarith [hfo j hj]⟩,
        ⟨by linarith, by linarith⟩, by rw [y2]; constructor <;> linarith, y1, fun _ => .inl (by rw [y2]; constructor <;> linarith)⟩
      lv := ⟨by linarith, by linarith⟩
      fo := fun j hj => ⟨⟨by linarith [hfo j hj], (hfo j hj).2.2⟩, (hfo j hj).1, (hfo j hj).2.1.trans (hfo j hj).2.2⟩
      xl := ⟨r2, by rw [y2]; exact r2⟩
      hh := fun _ => by rw [y2]; exact ⟨r1, r1⟩
      xa := hx
      mv := fun j hj _ => .inl (hfo j hj).2.1
      gd := fun j j1 j2 j3 j4 => (hf j j1 j2 j3 j4).imp_left fun h => ⟨h.trans (hfo j j1).2.1, h⟩
      pl := fun j hj h => I.nl (h ▸ hj)
      pay := by rw [← hp]; linarith
      ld := hld }
  by_cases hc : ∃ j, (j ≠ l ∧ j ≠ a) ∧ plc r α c s l = signalFor w.1.col (plc r α c s) 0 V j ∧ rowOf w.1.col V j ≤ (tgt r α c s j).2
  · obtain ⟨g, ⟨g1, g2⟩, g3, g4⟩ := hc
    obtain ⟨c1, -, -, c4, -⟩ := C.facts (Ξ := V) g1 (rk_pos (mem_palette w.1.col g)) (rk_le _ _) g3
    rw [row_eq] at g4
    refine ⟨g, co g (fun j j1 j2 j3 j4 => ?_) (.inr ⟨⟨g1, g2⟩, _, _, rk_pos (mem_palette w.1.col g), rk_le _ _, g3, Rl.self c4, ou c4, fun _ => y2, fun _ => g4⟩)⟩
    rcases hot j j1 j2 j4 with h | h | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
    · exact absurd (C.dec j1 g1 (rk_pos (mem_palette w.1.col j)) (rk_le _ _) (rk_pos (mem_palette w.1.col g)) (rk_le _ _) h g3).1 j3
  · refine ⟨l, co l (fun j j1 j2 _ j4 => (hot j j1 j2 j4).imp_right fun h => h.resolve_right fun h => hc ⟨j, ⟨j1, j2⟩, h⟩) (.inl ⟨rfl, ?_⟩)⟩
    by_cases h0 : (plc r α c s l).1 = 0
    · exact .inr (.inr ⟨h0, y2.le, .inr y2⟩)
    · exact .inl ⟨h0, ou h0, fun _ => y2⟩

theorem Wide.sk (I : Wide r α c V l a P s) (C : Fix w.1.col (plc r α c s) (tgt r α c s) e l) :
    ∃ q, SkAt r α c e l (V + paid r α c P s) (3 / 50) V a P q s := WideAt.sk I (by norm_num) (by norm_num) C

/-- A follower of an outermost column of seven stands three columns from the middle. -/
theorem outer (C : Fix w.1.col (plc r α c s) (tgt r α c s) e l) (h7 : w.1.n = 7) {j : Fin w.1.n} (hj : j ≠ l) (h : Oc e j) : |(plc r α c s j).1| = 3 := by
  have hh : half w.1.n = 3 := by unfold half; rw [h7]; norm_num
  rw [col_at C.hc (C.inn hj), hh]
  rcases h with h | h <;> rw [h] <;> norm_num

/-- **The wider start satisfies `SevenOddMates.Km`**, for a leader of the last rank. -/
theorem WideAt.km {v : ℝ} {q : Fin w.1.n} (I : WideAt η r α c V l a P s) (e1 : η ≤ 1 / 8) (C : Fix w.1.col (plc r α c s) (tgt r α c s) e l) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3)
    (hL : rr w.1.col l = (palette w.1.col).card) (J : SkAt r α c e l v η V a P q s) : KmAt r α c e l V a q s := by
  obtain ⟨g, hg, ⟨t, t0, t1, ht⟩, -, -⟩ := I.srv
  have p0 := paid_nonneg C I.nl
  have up : ∀ j, j ≠ l → j ≠ a → j ∉ P → V - rr w.1.col j - 1 / 2 ≤ (tgt r α c s j).2 := fun j j1 j2 j3 => by
    have := rr_one w.1.col j
    rcases I.ot j j1 j2 j3 with h | ⟨h1, h⟩ | ⟨-, h⟩
    · linarith
    · rw [h1, h, row_eq]
    · rw [row_eq] at h; exact h
  refine ⟨fun h0 => ?_, fun h0 _ => hi_ray C hg t0 t1 ht h0, fun hq => ?_, fun j j1 j2 _ => ?_⟩
  · have c4 := (C.facts (p := signalFor w.1.col (plc r α c s) 0 V g) (Ξ := V) hg (rk_pos (mem_palette w.1.col g)) (rk_le _ _) rfl).2.2.2.1
    have e1 : (plc r α c s l).1 = t * (signalFor w.1.col (plc r α c s) 0 V g).1 := by rw [ht]; unfold onWay; simp only; ring
    rw [h0] at e1
    have : (plc r α c s l).2 = V := by rw [ht, (mul_eq_zero.1 e1.symm).resolve_right c4, onWay_zero]
    exact ⟨this, fun _ => I.ly.1.trans this⟩
  · rcases J.ld with ⟨h, -⟩ | ⟨-, k, S, k1, k2, hS, hR, -, -, h⟩
    · exact absurd h hq
    obtain ⟨-, a1, a2, -⟩ := stays C hq hg k1 k2 (rk_pos (mem_palette w.1.col g)) (rk_le _ _) hS hR t0 t1 ht
    have hk : k = rr w.1.col q := by rw [← a2, a1]
    exact ⟨k, S, ⟨k1, k2.trans c3.le⟩, hS, hR, by have := h hk; rw [hk]; exact this, fun _ => hk.le⟩
  · by_cases hP : j ∈ P
    · obtain ⟨h1, h2⟩ := I.fo hL j hP j2
      exact ⟨fun ho => by have := h1 (outer C h7 j1 ho); rwa [row_eq] at this, h2⟩
    · have := up j j1 j2 hP
      refine ⟨fun _ => this, fun h => ?_⟩
      rw [h] at this; push_cast at this; linarith

theorem Wide.km {v : ℝ} {q : Fin w.1.n} (I : Wide r α c V l a P s) (C : Fix w.1.col (plc r α c s) (tgt r α c s) e l) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3)
    (hL : rr w.1.col l = (palette w.1.col).card) (J : SkAt r α c e l v (3 / 50) V a P q s) : KmAt r α c e l V a q s := WideAt.km I (by norm_num) C h7 c3 hL J

/-- **From the wider start with a margin `η ≤ .0681` the run ends in time**, if three followers with those in `P` among them cost more than `η`, and so do two followers outside the outermost columns with
those in `P` (`hP`). -/
theorem WideAt.soon (I : WideAt η r α c V l a P s) (e0 : 0 ≤ η) (hη : η ≤ 681 / 10000)
    (hP : ∀ e, Fix w.1.col (plc r α c s) (tgt r α c s) e l → SevenOddSink.FewPaid w.1.n (palette w.1.col).card e l η P ∧ SevenOddMates.InnPaid w.1.n (palette w.1.col).card e l η P)
    (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (k3 : 3 ≤ (palette w.1.col).card)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) :
    Soon r α c ((V + paid r α c P s) * α) s T := by
  have c3 : (palette w.1.col).card = 3 := by have := two_colours_le w; omega
  have e1 : η ≤ 1 / 8 := by linarith
  by_contra hno
  obtain ⟨e, G⟩ := SevenOddSeveral.going_of hδ hr (by rw [h7]; decide) (by omega) (two_of_three k3) hFr hl hno
  have C := G.fix le_rfl
  obtain ⟨q, J⟩ := I.sk e0 e1 C
  obtain ⟨D, H2⟩ := hP e C
  by_cases hL : rr w.1.col l < (palette w.1.col).card
  · refine sk_soon hno G k3 D (.inl hL) J (epochs_fewer hE ?_)
    unfold SevenOddSink.time time SevenOddRank.top
    have : 4 ≤ SevenOddShort.cap (δ / α) := by unfold SevenOddShort.cap; omega
    rw [h7]; omega
  · have hL := le_antisymm (rk_le (palette w.1.col) (w.1.col l)) (not_lt.1 hL)
    exact SevenOddMates.sk_mates_of hno G hη D H2 h7 c3 (hL.trans c3) J (I.km e1 C h7 c3 hL J) hE

/-- **From the wider start the run ends in time.**  Seven robots, three colours, a leader of any rank: within `time 7 (δ / α)` epochs the start is over or all robots rest, near the level. -/
theorem Wide.soon (I : Wide r α c V l a P s) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (k3 : 3 ≤ (palette w.1.col).card)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) :
    Soon r α c ((V + paid r α c P s) * α) s T := by
  have c3 : (palette w.1.col).card = 3 := by have := two_colours_le w; omega
  exact WideAt.soon I (by norm_num) (by norm_num) (fun e C => ⟨(dear_seven h7 c3 C).few P, SevenOddMates.inn_seven C h7 c3 P⟩) hδ hr h7 k3 hFr hl hE

/-- **The same at any time after an `Entry`**: the frame and the leader need no hypothesis at the time `s`. -/
theorem Wide.after {s₀ : ℕ} (I : Wide r α c V l a P s) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (k3 : 3 ≤ (palette w.1.col).card)
    (hEn : Entry r α c s₀) (hl : Leads (plc r α c s₀) 0 l) (hs : s₀ ≤ s) (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) :
    Soon r α c ((V + paid r α c P s) * α) s T := by
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, hce⟩ := SevenRowRest.cells_run hδ hr hn (two_of_three k3) hEn.framed
  exact I.soon hδ hr h7 k3 (p2_frame δ hδ w r hr hn (two_of_three k3) α c s₀ hEn.framed s hs) (Settle.same_lead hn (hce s₀ le_rfl) (hce s hs) hl) hE

end state

/-! ## Rule W beside a far target -/

section rule

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l a i : Fin n} {p : ℝ × ℝ} {v Ξ S t : ℝ} {k k' : ℕ}

/-- **A call of a follower next to the middle column costs more than `1/25`**, seven robots and three colours. -/
theorem inner_cost {u : ℝ} (hu : |u| = 1) (ho : OnCol 7 u) (hf : Foll 7 u) (k1 : 1 ≤ k) (k2 : k ≤ 3) : 1 / 25 < cost 7 3 u k := by
  refine lt_of_lt_of_le ?_ (SevenOddSink.cost_last (by decide) ho hf k1 k2)
  have hd := SevenOddArrive.bounds.2.2.2.2.2.2.1
  have e3 : ang 7 3 0 u 3 = ((3 : ℕ) : ℝ) * SevenOddArrive.tau := by unfold ang SevenOddArrive.tau; rw [sub_zero, hu]; push_cast; ring
  have : cost 7 3 u 3 = SevenOddArrive.D 3 - SevenOddArrive.D 2 := by
    unfold cost SevenOddArrive.D
    rw [e3, show ((3 : ℕ) : ℝ) * SevenOddArrive.tau - Real.pi / (((7 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) * SevenOddArrive.tau from by unfold SevenOddArrive.tau; push_cast; ring]
    ring
  rw [this]; norm_num at hd ⊢; linarith

/-- **Old targets of rule W are not in the way beside a far target of a follower `a` next to the middle column.**  The leader was at a signal point of `a` under the level `Ξ` (a right or a wrong call) and is
now on a ray under a lower level `v`.  If `Ξ + S ≤ 0`, where `0` is the row of the entry and `S` stands for the calls paid before, then `-1/10`, the lowest target of rule W, is above `v + S - 3/50`. -/
theorem rule_w (C : Fix col x y e l) (h7 : n = 7) (c3 : (palette col).card = 3) (ha : a ≠ l) (h1 : |(x a).1| = 1) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ 3) (k1' : 1 ≤ k') (k2' : k' ≤ 3)
    (hp : p = sig n (palette col).card 0 Ξ (x a).1 k) (hR : Rl p (x l)) (t0 : 0 ≤ t) (t1 : t ≤ 1) (ht : x l = onWay 0 v (sig n (palette col).card 0 v (x i).1 k') t) (hlow : v < Ξ)
    (h0 : Ξ + S ≤ 0) : v + S - 3 / 50 < -(1 / 10) := by
  have h := SevenOddSink.price C ha hi k1 (k2.trans c3.ge) k1' (k2'.trans c3.ge) hp hR t0 t1 ht hlow
  have ho := C.onc ha
  have hf := C.fol ha
  subst h7
  rw [c3] at h
  linarith [inner_cost h1 ho hf k1 k2]

end rule

/-! ## The runs of `SevenOddArrive` end -/

section runs

open SevenOddEntry (seven seat st hts st_l st_f st_leads seat_two hts_g)
open SevenOddArrive (shade C D U V Z numbers bounds card_shade rk_mid row_mid low_pair last_sound last_open Runs shade_twice tau Kept)
open SevenOddLoose (World)
open SevenOddEntry (first_inj)
open SevenRowRest (Dropped)

variable {δ A : ℝ} {r : Runs δ} {t : ℕ}

/-- The price of robot `2`. -/
theorem paid_two (ex : plc r 1 0 t = st (C 2, V - D 3) (hts (U - 5 / 2) (U - 5 / 2) U)) : paid r 1 0 {(2 : Fin 7)} t = D 3 - D 2 := by
  have h : paid r 1 0 {(2 : Fin 7)} t = cost 7 (palette shade).card (plc r 1 0 t (2 : Fin 7)).1 (palette shade).card := Finset.sum_singleton _ _
  have hu : (plc r 1 0 t (2 : Fin 7)).1 = -1 := by rw [ex, st_f (by decide)]; exact seat_two
  have e3 : ang 7 3 0 (-1) 3 = ((3 : ℕ) : ℝ) * tau := by unfold ang tau; rw [sub_zero, abs_neg, abs_one]; push_cast; ring
  rw [h, hu, card_shade]
  unfold cost D
  rw [e3, show ((3 : ℕ) : ℝ) * tau - Real.pi / (((7 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) * tau from by unfold tau; push_cast; ring]
  ring

/-- **The last state of the runs of `SevenOddArrive` is a wider start**, for every target `A` of robot `2`: robot `4` has the far target, and robot `2` is in `P`. -/
theorem last_wide (A1 : -(7 / 2) ≤ A) (A2 : A < U - 5 / 2) (ex : plc r 1 0 t = st (C 2, V - D 3) (hts (U - 5 / 2) (U - 5 / 2) U))
    (ey : tgt r 1 0 t = st (C 2, V - D 3) (hts A (V - 7 / 2) (-(1 / 10)))) : Wide r 1 0 U (3 : Fin 7) (4 : Fin 7) {(2 : Fin 7)} t := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have hd := bounds.2.2.2.2.2.2
  norm_num at hd
  have hV : V = Z - 1 / 1000 := rfl
  have hU : U = V - D 3 + D 2 := rfl
  have hp := paid_two ex
  have r3 : row U (palette shade).card = U - 7 / 2 := by rw [card_shade]; unfold row; push_cast; ring
  have r4 : rowOf shade U 4 = U - 5 / 2 := row_mid (.inr rfl) U
  refine ⟨?_, ?_, by decide, by decide, by rw [hp]; linarith, ?_, ?_, fun j hj => ?_, fun j j1 j2 j3 => .inl ?_, fun _ j hj _ => ?_⟩
  · rw [ex]; exact last_sound.2
  · rw [ex, ey]; exact ⟨rfl, mul_self_nonneg _, le_rfl⟩
  · rw [ex]; exact r4.ge
  · rw [ey, hp]; show V - 7 / 2 < rowOf shade U 4 + (D 3 - D 2) - 3 / 50; rw [r4]; linarith
  · have hj : j ≠ (3 : Fin 7) := hj
    rw [ex, ey]
    show row U (palette shade).card ≤ (st (C 2, V - D 3) (hts A (V - 7 / 2) (-(1 / 10))) j).2 ∧ (st (C 2, V - D 3) (hts A (V - 7 / 2) (-(1 / 10))) j).2 ≤
      (st (C 2, V - D 3) (hts (U - 5 / 2) (U - 5 / 2) U) j).2
    rw [r3, st_f hj, st_f hj]
    by_cases j2 : j = (2 : Fin 7)
    · subst j2; exact ⟨by show U - 7 / 2 ≤ A; linarith, A2.le⟩
    by_cases j4 : j = (4 : Fin 7)
    · subst j4; exact ⟨by show U - 7 / 2 ≤ V - 7 / 2; linarith, by show V - 7 / 2 ≤ U - 5 / 2; linarith⟩
    · rw [hts_g j j2 hj j4, hts_g j j2 hj j4]; constructor <;> simp only <;> linarith
  · have j1 : j ≠ (3 : Fin 7) := j1
    have j2 : j ≠ (4 : Fin 7) := j2
    have j3 : j ≠ (2 : Fin 7) := fun h => j3 (Finset.mem_singleton.2 h)
    rw [ey, hp, st_f j1, hts_g j j3 j1 j2]; show U + (D 3 - D 2) - 3 / 50 ≤ -(1 / 10); linarith
  · obtain rfl : j = (2 : Fin 7) := Finset.mem_singleton.1 hj
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ex, st_f (by decide)] at h
      have h : |seat 2| = 3 := h
      rw [seat_two] at h; norm_num at h
    · have h : rk (palette shade) (shade 2) = 1 := h
      rw [rk_mid (.inl rfl)] at h; exact absurd h (by norm_num)

/-- **All runs of `SevenOddArrive.low_pair` end in time.**  The run after an `Entry`, with the last state of `last_wide`; `time 7 δ` epochs do pass after it, and
within them the start is over or all robots rest, near the row. -/
theorem low_ends (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) (A1 : -(7 / 2) ≤ A) (A2 : A < U - 5 / 2) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World seven shade_twice first_inj).1 r ∧ ∃ s t₁ t, s ≤ t₁ ∧ t₁ ≤ t ∧
      Entry r 1 0 s ∧ (∀ i, r.posAt s i 1 / 1 = 0) ∧ SevenOddEnter.Held r 1 0 0 s t₁ (3 : Fin 7) ∧
      (∀ t', s ≤ t' → t' ≤ t₁ → Dropped r 1 0 0 t' → ¬ SevenOddHeld.Crowd r 1 0 0 t') ∧ ¬ Over r 1 0 t ∧
      plc r 1 0 t = st (C 2, V - D 3) (hts (U - 5 / 2) (U - 5 / 2) U) ∧ tgt r 1 0 t = st (C 2, V - D 3) (hts A (V - 7 / 2) (-(1 / 10))) ∧
      (∀ t', s ≤ t' → t' ≤ t → Kept A (plc r 1 0 t', tgt r 1 0 t')) ∧
      Wide r 1 0 U (3 : Fin 7) (4 : Fin 7) {(2 : Fin 7)} t ∧
      (∃ T, r.EpochsBetween (time 7 δ) t T) ∧ ∀ T, r.EpochsBetween (time 7 δ) t T → Soon r 1 0 V t T := by
  obtain ⟨r, hr, s, t₁, t, a1, a2, a3, a4, a5, a6, ex, ey, a7⟩ := low_pair h0 h1 A1 A2
  have I := last_wide A1 A2 ex ey
  refine ⟨r, hr, s, t₁, t, a1, a2, a3, a4, a5, a6, last_open A2 ex ey, ex, ey, a7, I, epochs_exist hr.2.1 _ t, fun T hT => ?_⟩
  have h := I.after h0 hr rfl card_shade.ge a3 a5.lead (a1.trans a2) (T := T) (by rw [div_one]; exact hT)
  rw [paid_two ex, mul_one, show U + (D 3 - D 2) = V from by unfold U; ring] at h
  exact h

/-- **The run of `never_start` is no counterexample: it ends in time.**  At no time from the entry to `t` is it in `Start (3/50)`, but at `t` it is in the wider start, with robot `2`, stopped early less than
`3/50` below its right row and still on its way, in `P`. -/
theorem never_start_ends (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World seven shade_twice first_inj).1 r ∧ ∃ s t, s ≤ t ∧ Entry r 1 0 s ∧ ¬ Over r 1 0 t ∧
      (∀ t', s ≤ t' → t' ≤ t → ∀ v (a : Fin 7), ¬ Start r 1 0 v (3 : Fin 7) a t') ∧
      ((tgt r 1 0 t (2 : Fin 7)).2 < (plc r 1 0 t (2 : Fin 7)).2 ∧ (plc r 1 0 t (2 : Fin 7)).2 = rowOf shade U 2 ∧ rowOf shade U 2 - 3 / 50 < (tgt r 1 0 t (2 : Fin 7)).2) ∧
      Wide r 1 0 U (3 : Fin 7) (4 : Fin 7) {(2 : Fin 7)} t ∧
      (∃ T, r.EpochsBetween (time 7 δ) t T) ∧ ∀ T, r.EpochsBetween (time 7 δ) t T → Soon r 1 0 V t T := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have hd := bounds.2.2.2.2.2.2
  norm_num at hd
  have hV : V = Z - 1 / 1000 := rfl
  have hU : U = V - D 3 + D 2 := rfl
  obtain ⟨r, hr, s, t₁, t, a1, a2, a3, -, -, -, a4, ex, ey, a5, a6, a7⟩ := low_ends (A := Z - 5 / 2 - 3 / 50) h0 h1 (by linarith) (by linarith)
  refine ⟨r, hr, s, t, a1.trans a2, a3, a4, fun t' h h' v a I => (a5 t' h h').no_start le_rfl I.srv I.ne I.hx I.far I.ot, ?_, a6, a7⟩
  rw [ex, ey, row_mid (.inl rfl)]
  exact ⟨by show Z - 5 / 2 - 3 / 50 < U - 5 / 2; linarith, rfl, by show U - 5 / 2 - 3 / 50 < Z - 5 / 2 - 3 / 50; linarith⟩

/-- **The run of `two_far` ends in time from its last state**, where two followers have targets more than `9/10` below the right rows on which they stand.  No earlier state
`Start` is used. -/
theorem two_far_ends (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World seven shade_twice first_inj).1 r ∧ ∃ s t, s ≤ t ∧ Entry r 1 0 s ∧ ¬ Over r 1 0 t ∧
      (∀ i : Fin 7, i = 2 ∨ i = 4 → (plc r 1 0 t i).2 = rowOf shade U i ∧ (tgt r 1 0 t i).2 < rowOf shade U i - 9 / 10) ∧
      Wide r 1 0 U (3 : Fin 7) (4 : Fin 7) {(2 : Fin 7)} t ∧
      (∃ T, r.EpochsBetween (time 7 δ) t T) ∧ ∀ T, r.EpochsBetween (time 7 δ) t T → Soon r 1 0 V t T := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have hV : V = Z - 1 / 1000 := rfl
  obtain ⟨r, hr, s, t₁, t, a1, a2, a3, -, -, -, a4, ex, ey, -, a6, a7⟩ := low_ends (A := -(7 / 2)) h0 h1 le_rfl (by linarith)
  refine ⟨r, hr, s, t, a1.trans a2, a3, a4, fun i hi => ?_, a6, a7⟩
  rw [ex, ey, row_mid hi]
  rcases hi with rfl | rfl
  · exact ⟨rfl, by show -(7 / 2 : ℝ) < _; linarith⟩
  · exact ⟨rfl, by show V - 7 / 2 < _; linarith⟩

end runs

end SevenOddWider

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
