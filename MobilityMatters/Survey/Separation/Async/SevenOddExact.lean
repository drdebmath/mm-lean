module

public import MobilityMatters.Survey.Separation.Async.SevenOddServed

/-!
# Seventh revision, odd teams: the pending follower exactly on its right row

`SevenOddServed` follows a run after one wrong call: a follower `a` has a target more than `1/4` below its right row under the level `v`, all others rest.
Within fourteen epochs the start is over or all robots rest, or at some time the run is in the state `Served` with `a` **exactly** on its right row.  There a
second follower can be called.  This file treats that exception.

**Result** (`pending_low`, `held_low`): there is no exception if `a` has the last rank but one and the leader does not have the last rank.  For two colours
this says: the leader has the colour of `a` (`held_mate`, any odd `n ≥ 5`).  For **five robots** the exception is left only if the leader does not have the colour
of `a` (`held_five`).  The case left is open.

**`LooseEnds` can use `held`** (`separates_of_any`): `held` speaks of a height `ρ'` near the old row `ρ` and counts from the frame.  `LooseEnds` as it is
written asks for `ρ` itself and for a time after `t₁`, but the weaker statement `LooseAny`, with any height and any time after the entry, is enough.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.
The program is our seventh revision (`RevisedSeven`), not the program of the paper.  The states, the numbers of epochs and the case distinction are ours
and are not in the paper.

## Why

A second call does happen while `a` is on its row: a leader that goes sideways on an old target passes a signal point.  So "only `a` is called" is false.
The state `Ws` allows any number of wrong calls, and uses only this:

* At least two followers have the last rank, and they rest on the lowest row.  They cannot be called to a lower row, and they get no last signal, since the
  leader does not have their colour.
* The leader stays at least `1` above them while it is less than `2/5` from the middle.  So one of them fixes the level of every view: it is `v`
  (`Ws.level`, `Ws.pin`, `Ws.snd_off`).
* Hence when `a` is more than `1/4` below its row, no view of the leader is good (`Ws.no_snd`), and beside the middle column nobody but `a` is called
  (`Ws.foll_look`).

So (`ws_short`): one epoch until `a` is there; one until the leader does not go home any more; one until it is beside the middle column; one until the others rest
for ever; two until the leader is farther than `1/3` from `(0, v)`; one for the last move of `a`; one more *Look* of the leader.  The followers may all come
to one height, so the rule of the break is needed without the hypothesis of `SevenOddServed.breaks` that they do not (`breaks_home`).

## Status

| statement | status | hypotheses |
|---|---|---|
| `breaks_home` | PROVED | odd `n ≥ 5`, two colours, `l` leads; no good view, no complete break, no homecoming |
| `ws_short` | PROVED | odd `n ≥ 5`, two colours, `0 < δ`, admitted run, a frame and a leader `l` from `s` on (`Going`), the state `Ws` at `s`; no state `Ws` before `T` is at rest or a complete break; then fewer than eight epochs from `s` to `T` |
| `pending_low` | PROVED | those of `SevenOddServed.pending` (odd `n ≥ 5`, two colours or more, `0 < δ`, admitted run, a frame at `s`, `l` leads, the places of a service under `v`, `v ≤ ρ ≤ v + 1/4`, all but `a ≠ l` rest, lowest row `≤` target of `a` `≤` its place, target more than `1/4` below its right row, fourteen epochs), **and** the rank of `a` is the last but one, the rank of the leader is not the last; no alternative in the conclusion |
| `held_low` | PROVED | those of `SevenOddServed.held` (a frame at `s`, `Held`, `s ≤ t₁`, at `t₁` the places of a service under `v`, all but `a ≠ l` rest, the same bounds on the target, fourteen epochs from `t₁`), **and** the same two on the ranks |
| `held_mate` | PROVED | those of `SevenOddServed.held`, exactly two colours, the leader has the colour of `a` |
| `held_five` | PROVED | those of `SevenOddServed.held`, `n = 5`; **an alternative of the conclusion**: the leader does not have the colour of `a`, and at some time `Served` with `a` exactly on its right row |
| `separates_of_any` | PROVED (CONDITIONAL: `LooseAny`) | |
| `soon_of_any_at`, `separates_of_any_at` | PROVED (CONDITIONAL: `LooseAnyAt` for the one team; hub task 7612) | `0 < δ`, odd `n`; for the first `n ≥ 5` and two colours or more |
| `LooseAny` | STATED ONLY; `LooseEnds` implies it (`any_of_loose`) | |
| the exception when the leader has the last rank, also for `n = 5` | OPEN | |
| the exception when the rank of `a` is not the last but one (three colours or more) | OPEN | |
| target of `a` at most `1/4` below its right row | OPEN, no attempt here | |
| a run reaches the hypotheses of `held` | OPEN, no attempt here | |
| two pending followers in general | OPEN, no attempt here; `Ws` allows more of them only after the first call, under the hypotheses on the ranks | |
| `SevenOddHeld.LooseEnds`, `LooseAny`, also for `n = 5` | OPEN | |

Limits.  "All robots rest" is said of one moment.  In `held_low`, `held_mate` and `held_five` the conclusion counts from the time `s` of the frame, and "near the row"
is said for a height `ρ'` with `ρ - 1/4 ≤ ρ' ≤ ρ`.

**The case left for five robots, by hand, not proved.**  The leader has the last rank.  Then a follower of the last rank can get a last signal while `a` is still on its
row, and the leader follows it down to the lowest row, so it is no longer above the lowest followers.  If two followers of the last rank are equally far out, both can be
`1/4` lower; then all views could agree on a level `1/4` below `v` while `a` passes the row of that level.  The search below did not find this.

## Search

A search came before the proof; it is evidence, not a proof.  Program: that of `SevenOddServed` (long double, tolerance `1e-11`, starts planted in the state
`Served` with `a` exactly on its row, an adversarial scheduler with early stops, at most 4000 steps), about 400 CPU-seconds in all.  Every start ended over or at rest.

| teams | starts | most completed epochs | starts with a wrong call besides `a` | with two such followers |
|---|---|---|---|---|
| `n = 5`, two colours, leader's rank at most that of `a` | 1 285 602 | 3 | 490 | 0 |
| `n = 7`, three colours, leader's rank at most that of `a` | 267 417 | 3 | 156 | 0 |
| `n = 5`, two colours, leader of the last rank | 5 094 310 | 4 | 3120 | 0 |
| `n = 7`, three colours, leader's rank above that of `a` | 249 903 | 3 | 126 | 0 |

In 3 906 529 of the 5 094 310 starts the followers of the last rank were watched: none was sent more than `1/4` below its row.  So there the second called follower has
the colour of `a`, not that of the leader.

Import closure: 122 library modules.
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

namespace SevenOddExact

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Srv Out foll_iff sig_facts own_mid offs_mid mix_abs)
open SevenSpanMid (rr row_eq rr_one Gd Pat Mv nat_near)
open SevenMixed (Snd Turn)
open SevenOddHeld (Brk Dn Fix rad lead_see out_step rad_ge way_ray)
open SevenOddPending (Pe Served mid_look top_rank)
open SevenOddServed (mv_lt Stp)

/-! ## The break, when the followers may be on one height -/

section looks

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {j l : Fin n} {z : ℝ × ℝ} {ρ : ℝ}

/-- **What the leader does without a good view**, as `SevenOddServed.breaks`, but the followers may be on one height: only a homecoming is excluded. -/
theorem breaks_home (C : Fix col x y e l) (hS : ¬ Snd col x l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hH : ∀ H, ¬ SevenOver.HomeX x H) (hT : Turn col x l ρ z) :
    ∃ (β s w : ℝ) (t : ℝ × ℝ), (0 ≤ β ∧ β ≤ 1) ∧ (s = 1 ∨ s = -1) ∧ (∀ j, j ≠ l → w ≤ (x j).2 - (x l).2) ∧
      (z.1 = (x l).1 + β * (t.1 - (x l).1) ∧ z.2 = (x l).2 + β * t.2) ∧ (β = 0 → ρ ^ 2 ≤ 0) ∧
      Sel (|(x l).1| = 2 / 5) (t.2 = 0)
        (Sel (2 * ((palette col).card : ℝ) + 2 ≤ w) (t = (0 + s * (2 / 5), 0))
          (Sel (|(x l).1| < 2 / 5 ∧ w + 3 / 4 < 0) (t = (0 + s / 2, 0)) (t = ((x l).1, w - 2 * (palette col).card - 2)))) := by
  by_cases hf : ∀ V, ¬ ∀ j, j ≠ l → (x j).2 = V
  · exact SevenOddServed.breaks C hS hW hf hT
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
  refine ⟨β, outward σ 0 (x l).1, w, t, ⟨b0, b1⟩, hs1, fun j hj => hBot.2 _ (hQ.mem hj) (C.fol hj), ⟨e1, e2⟩, fun h => ?_, ?_⟩
  · rcases hd with hd | hd
    · rw [h] at hd; norm_num at hd
    · have : z = x l := by rw [hz, h]; unfold partWay; simp
      rw [this] at hd
      unfold Service.sqDist at hd
      linarith
  · unfold BreakAt at hB
    rw [offs_mid] at hB
    rcases hB with ⟨h, ⟨-, l', hl', ⟨b, hb, hne, -⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩ | h
    · exact absurd ((base_odd C.ho).1 hb) hne
    · exact .inl ⟨h, by rw [ht]⟩
    · exact .inl ⟨h, by rw [ht]⟩
    · exact .inr h

end looks

/-! ## The state from `Served` on, the leader not of the lowest colour -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a q : Fin n} {z : ℝ × ℝ}
  {v Ξ M ρ : ℝ} {k : ℕ}

/-- **The leader is on the middle column or goes outwards.** -/
def Go (x y : Fin n → ℝ × ℝ) (l : Fin n) : Prop :=
  ((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x) ∨ ((x l).1 = 0 ∧ ((y l).1 = 0 ∨ (y l).2 ≤ (x l).2))

/-- **The leader goes home** on the ray from the signal point of `q` to `(0, v)`. -/
def Hm (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop :=
  ∃ q, q ≠ l ∧ ∃ t t', 0 ≤ t' ∧ t' ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t ∧ y l = onWay 0 v (signalFor col x 0 v q) t'

/-- **`a` is pending, on its right row or below it.**  Its rank is the last but one and the leader does not have the last rank.  All followers of the
last rank rest on their row; no other follower is above its row or more than `1/4` below the lowest row.  Any number of them can be pending. -/
structure Ws (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop where
  al : a ≠ l
  ra : rr col a + 1 = (palette col).card
  rl : rr col l < (palette col).card
  dn : ∀ j, j ≠ l → rr col j = (palette col).card → y j = x j ∧ (x j).2 = v - (palette col).card - 1 / 2
  fx : ∀ j, j ≠ l → v - (palette col).card - 3 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v - rr col j - 1 / 2
  fy : ∀ j, j ≠ l → v - (palette col).card - 3 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - rr col j - 1 / 2
  ya : (y a).2 < v - (palette col).card + 1 / 4
  xl : v - 3 * (palette col).card - 11 / 4 ≤ (x l).2 ∧ (x l).2 ≤ v
  yl : v - 3 * (palette col).card - 11 / 4 ≤ (y l).2 ∧ (y l).2 ≤ v
  hh : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 → (v - (palette col).card + 1 / 2 ≤ (x l).2 ∧ v - (palette col).card + 1 / 2 ≤ (y l).2) ∨
    ((y l).2 = (x l).2 ∧ (x l).2 ≤ v - (palette col).card - 3 / 4 ∧ 2 / 5 ≤ |(y l).1| ∧ |(y l).1| ≤ |(x l).1|)
  ld : Go x y l ∨ Hm col x y l v

/-- A move keeps `Go`. -/
theorem Go.move (G : Go x y l) (h : Mv x y x') : Go x' y l := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  rcases G with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    have hm := h1.move b0 b1
    rw [← hβ] at hm
    refine ⟨fun h' => ?_, hm.mono fun j hj => hj.elim⟩
    have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
  · rw [h0] at e1
    by_cases h0' : (x' l).1 = 0
    · exact .inr ⟨h0', h1.imp_right fun h1 => by rw [e2]; nlinarith⟩
    · left
      have y0 : (y l).1 ≠ 0 := fun h' => h0' (by rw [e1, h']; ring)
      have h1 := h1.resolve_left y0
      have hb : 0 < β := lt_of_le_of_ne b0 fun h' => h0' (by rw [e1, ← h']; ring)
      have e1 : (x' l).1 = β * (y l).1 := by rw [e1]; ring
      have hle : |(x' l).1| ≤ |(y l).1| := by rw [e1, abs_mul, abs_of_pos hb]; nlinarith [abs_nonneg (y l).1]
      refine ⟨h0', ?_, fun _ => ⟨hle, by rw [e2]; nlinarith, fun _ _ h => h.elim⟩, fun h' => h'.trans hle⟩
      rw [e1]; have := mul_pos hb (sq_pos_of_ne_zero y0); nlinarith

namespace Ws

variable (I : Ws col x y l v a) (C : Fix col x y e l)
include I

theorem ra' : ((rr col a : ℕ) : ℝ) + 1 = (palette col).card := by exact_mod_cast I.ra

theorem two : (2 : ℝ) ≤ (palette col).card := by linarith [I.ra', rr_one col a]

/-- Inside `2/5` the leader is not below the right row of `a`. -/
theorem high (h : |(x l).1| < 2 / 5) : v - (palette col).card + 1 / 2 ≤ (x l).2 ∧ v - (palette col).card + 1 / 2 ≤ (y l).2 :=
  (I.hh (.inl h.le)).resolve_right fun ⟨_, _, h1, h3⟩ => by linarith

include C

/-- **A resting follower of the last rank**, different from `i`. -/
theorem low (i : Fin n) : ∃ f, f ≠ l ∧ f ≠ i ∧ rr col f = (palette col).card ∧ (x f).2 = v - (palette col).card - 1 / 2 := by
  obtain ⟨g, hg⟩ := top_rank col l
  obtain ⟨g', h1, h3⟩ := C.tw g
  have hg' : rr col g' = (palette col).card := by rw [← hg]; unfold rr; rw [h3]
  have ne : ∀ {f}, rr col f = (palette col).card → f ≠ l := fun hf h => absurd I.rl (by rw [← h, hf]; exact lt_irrefl _)
  by_cases h : g = i
  · exact ⟨g', ne hg', by rw [← h]; exact h1, hg', (I.dn g' (ne hg') hg').2⟩
  · exact ⟨g, ne hg, h, hg, (I.dn g (ne hg) hg).2⟩

/-- **The level is `v`** for every view in which all followers but one are good and that is not below the right row of `a`. -/
theorem level (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (hΞ : v - (palette col).card + 1 / 2 ≤ Ξ) : Ξ = v := by
  obtain ⟨f, f1, f2, f3, f4⟩ := I.low C i
  have h := hG f f1 f2
  simp only [Gd, row_eq] at h
  rw [f3, f4] at h
  rcases h with h | h <;> linarith

omit C in
/-- A follower that is good for `v` is on its row. -/
theorem exact (hj : j ≠ l) (h : Gd col x v j) : (x j).2 = v - rr col j - 1 / 2 := by
  have := (I.fx j hj).2
  have := rr_one col j
  simp only [Gd, row_eq] at h
  rcases h with h | h <;> linarith

/-- **A pattern of last signals is that of `v`.** -/
theorem pin (hi : i ≠ l) (h : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) : M = v - 1 / 2 := by
  obtain ⟨f, f1, f2, f3, f4⟩ := I.low C i
  have h1 := (h.1 f ⟨f1, f2⟩).2
  rw [f3, f4] at h1
  obtain ⟨g, g1, g2, g3⟩ := h.exact C.ho C.hn C.hc C.hl hi
  have := (I.fx g g1).2
  linarith

/-- **A complete break is settled.** -/
theorem settled (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  obtain ⟨p1, p2, p3, p4⟩ := (I.hh (.inl h1.le)).resolve_left fun h' => by
    obtain ⟨f, f1, -, -, f2⟩ := I.low C l
    have := h3 f (C.inn f1)
    linarith [h'.1]
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact le_antisymm (p4.trans h1.le) p3⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  linarith [(I.fy f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1]

/-- **No homecoming.** -/
theorem no_home (H : ℝ) : ¬ SevenOver.HomeX x H := fun ⟨h1, h2, _⟩ => by
  obtain ⟨f, f1, -, -, f2⟩ := I.low C l
  have hf := h1 f (C.inn f1)
  obtain ⟨⟨-, h3⟩, h4⟩ := h2 0 l C.hl
  rw [offs_mid] at h3 h4
  have := abs_nonneg (x l).1
  rcases I.hh (.inl h3) with ⟨p, -⟩ | ⟨-, p, -⟩ <;> linarith

/-- **A good view beside the middle column**: all followers are on their rows for `v`, and the leader is on a ray of the signals of `v`. -/
theorem snd_off (h0 : (x l).1 ≠ 0) (h : Snd col x l) : (∀ j, j ≠ l → (x j).2 = v - rr col j - 1 / 2) ∧
    ∃ q, q ≠ l ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t := by
  obtain ⟨-, Ξ, q, hq, ⟨t, t0, t1, ht⟩, -, hf⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 h
  obtain ⟨-, r1, r2, r3⟩ := C.ray hq t0 t1 ht
  have hi := (I.high (by linarith)).1
  obtain ⟨f, f1, -, f3, f4⟩ := I.low C l
  obtain ⟨g, g1, g2, g3, g4⟩ := I.low C f
  have key : ∀ {f}, rr col f = (palette col).card → (x f).2 = v - (palette col).card - 1 / 2 → Gd col x Ξ f → Ξ = v := fun h1 h2 h => by
    simp only [Gd, row_eq] at h
    rw [h1, h2] at h
    rcases h with h | h <;> linarith
  have hv : Ξ = v := by
    rcases or_assoc.2 (hf f f1) with h | ⟨-, -, h⟩
    · exact key f3 f4 h
    rcases or_assoc.2 (hf g g1) with h' | ⟨-, -, h'⟩
    · exact key g3 g4 h'
    · exact absurd (C.dec f1 g1 (rk_pos (mem_palette col f)) (rk_le _ _) (rk_pos (mem_palette col g)) (rk_le _ _) h h').1 g2.symm
  subst hv
  refine ⟨fun j hj => ?_, q, hq, t, t0, t1, ht⟩
  rcases or_assoc.2 (hf j hj) with h | ⟨h, -⟩
  · exact I.exact hj h
  · rw [row_eq] at h; exact absurd (I.fx j hj).2 (not_le.2 h)

/-- **When `a` has passed its row by more than `1/4`, no view of the leader is good.** -/
theorem no_snd (hx : (x a).2 < v - (palette col).card + 1 / 4) : ¬ Snd col x l := fun h => by
  have ha := I.ra'
  by_cases h0 : (x l).1 = 0
  · rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 h with ⟨M, hM⟩ | hG
    · obtain rfl := I.pin C I.al (hM.mono fun j hj => hj.1)
      linarith [(hM.1 a I.al).1]
    · have hv := I.level C (i := l) (fun j j1 _ => hG j j1) (I.high (by rw [h0, abs_zero]; norm_num)).1
      rw [hv] at hG
      linarith [I.exact I.al (hG a I.al)]
  · linarith [(I.snd_off C h0 h).1 a I.al]

/-- **A move keeps the state.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : Ws col x' y l v a := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  have k2 := I.two
  have sg : ∀ {q}, q ≠ l → signalFor col x' 0 v q = signalFor col x 0 v q := fun hq => by unfold signalFor; rw [C.same C' hq]
  have hm : Hm col x y l v → Hm col x' y l v ∧ v - 1 / 3 ≤ (x' l).2 ∧ v - 1 / 3 ≤ (y l).2 := fun ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩ => by
    have e3 : x' l = onWay 0 v (signalFor col x 0 v q) (t + β * (t' - t)) := by rw [hβ, p1, p2, way_ray]
    have s0 : t' ≤ t + β * (t' - t) := by nlinarith
    have s1 : t + β * (t' - t) ≤ t := by nlinarith
    exact ⟨⟨q, hq, _, t', t0, s0, s1.trans t2, by rw [sg hq]; exact e3, by rw [sg hq]; exact p2⟩,
      (C.ray hq (t0.trans s0) (s1.trans t2) e3).2.1, (C.ray hq t0 (t1.trans t2) p2).2.1⟩
  refine ⟨I.al, I.ra, I.rl, fun j h1 h3 => ?_, fun j hj => ⟨h.ge (I.fx j hj).1 (I.fy j hj).1, h.le (I.fx j hj).2 (I.fy j hj).2⟩, I.fy, I.ya,
    ⟨h.ge I.xl.1 I.yl.1, h.le I.xl.2 I.yl.2⟩, I.yl, fun hx => ?_, ?_⟩
  · rw [h.fix (I.dn j h1 h3).1]; exact I.dn j h1 h3
  · rcases I.ld with G | H
    swap
    · obtain ⟨-, p1, p2⟩ := hm H
      exact .inl ⟨by linarith, by linarith⟩
    have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
      rcases G with ⟨-, h1⟩ | ⟨h0, -⟩
      swap
      · left; rw [h0, abs_zero]; norm_num
      by_contra hno
      push Not at hno
      obtain ⟨n1, n2⟩ := hno
      have hx := hx.resolve_right (not_le.2 n2)
      rw [e1, (mix_abs h1.side b0 b1).1] at hx
      nlinarith [mul_nonneg b0 (sub_nonneg.2 n2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 n1.le)]
    rcases I.hh hx' with ⟨p1, p2⟩ | ⟨p1, p2, p3, p4⟩
    · exact .inl ⟨h.ge p1 p2, p2⟩
    · right
      have h1 := (G.resolve_right fun h' => by rw [h'.1, abs_zero] at p4; linarith).2
      have e3 : |(x' l).1| = |(x l).1| + β * (|(y l).1| - |(x l).1|) := by rw [e1]; exact (mix_abs h1.side b0 b1).1
      have e4 : (x' l).2 = (x l).2 := by rw [e2, p1]; ring
      exact ⟨by rw [e4]; exact p1, by rw [e4]; exact p2, p3, by rw [e3]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p4)]⟩
  · exact I.ld.imp (fun G => G.move h) fun H => (hm H).1

omit C in
/-- A follower with a new target. -/
theorem put (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j)
    (h1 : v - (palette col).card - 3 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ v - rr col i - 1 / 2) (h2 : i = a → (y' i).2 < v - (palette col).card + 1 / 4)
    (h3 : rr col i = (palette col).card → y' i = x i) : Ws col x y' l v a := by
  have hl := hy l hi.symm
  refine ⟨I.al, I.ra, I.rl, fun j j1 j2 => ?_, I.fx, fun j j1 => ?_, ?_, I.xl, by rw [hl]; exact I.yl, by rw [hl]; exact I.hh, ?_⟩
  · refine ⟨?_, (I.dn j j1 j2).2⟩
    by_cases h : j = i
    · subst h; exact h3 j2
    · rw [hy j h]; exact (I.dn j j1 j2).1
  · by_cases h : j = i
    · rw [h]; exact h1
    · rw [hy j h]; exact I.fy j j1
  · by_cases h : a = i
    · rw [h]; exact h2 h.symm
    · rw [hy a h]; exact I.ya
  · have := I.ld
    unfold Go Hm at this ⊢
    rw [hl]; exact this

/-- **A follower looks**: beside the middle column, once `a` is below its right row, only `a` can get a new target, and only when the leader is on a signal
point of `v`. -/
theorem foll_look (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) :
    Ws col x y' l v a ∧ ((x l).1 ≠ 0 → (x a).2 < v - (palette col).card + 1 / 4 → y' i = x i ∨ i = a ∧ rad v (x l) = 1 / 9) := by
  have ha := I.ra'
  have hfi := I.fx i hi
  have hya : i = a → (x i).2 < v - (palette col).card + 1 / 4 := fun h => by rw [← hyi, h]; exact I.ya
  have still : y' i = x i → Ws col x y' l v a := fun h =>
    I.put hi hy (by rw [h]; exact hfi) (fun h' => by rw [h]; exact hya h') fun _ => h
  have hle : ∀ {k : ℕ}, k ≤ (palette col).card → (k : ℝ) ≤ (palette col).card := fun h => by exact_mod_cast h
  by_cases h0 : (x l).1 = 0
  · refine ⟨?_, fun h => absurd h0 h⟩
    rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨M, k, h⟩
    · exact still h
    obtain rfl := I.pin C hi h.pat
    obtain ⟨o1, o2⟩ := h.own
    obtain ⟨z1, z2⟩ := h.new
    have hk := hle h.k2
    have hik : rr col i ≤ k := by
      by_contra h'
      have : ((k : ℕ) : ℝ) + 1 ≤ rr col i := by exact_mod_cast not_le.1 h'
      linarith
    have hik' : ((rr col i : ℕ) : ℝ) ≤ k := by exact_mod_cast hik
    refine I.put hi hy ⟨by linarith, by linarith⟩ (fun hia => ?_) fun hκ => Prod.ext h.side ?_
    · have h1 := hya hia
      have h3 : rr col a < k := by
        by_contra h'
        have : ((k : ℕ) : ℝ) ≤ rr col a := by exact_mod_cast not_lt.1 h'
        linarith
      have : ((rr col a : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h3
      linarith
    · have hkκ : k = (palette col).card := le_antisymm h.k2 (by rw [← hκ]; exact hik)
      have hx := (I.dn i hi hκ).2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hz | hz
      · have := (h.down hz).1
        exact absurd I.rl (by rw [← this, hkκ]; exact lt_irrefl _)
      · rw [hkκ] at z2; linarith
  · rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
    · exact ⟨still h, fun _ _ => .inl h⟩
    obtain ⟨c1, c2, -, -, c5⟩ := C.facts hi k1 k2 k3
    obtain rfl := I.level C hG (by linarith [(I.high (by linarith)).1])
    have hk := hle k2
    unfold row at z2 r1
    refine ⟨I.put hi hy ⟨by linarith, z3.trans hfi.2⟩ (fun h => z3.trans_lt (hya h)) fun hκ => Prod.ext z1 (le_antisymm z3 ?_), fun _ hx => ?_⟩
    · rw [(I.dn i hi hκ).2]; linarith
    · refine .inr ⟨?_, c1⟩
      by_contra hia
      linarith [I.exact I.al (hG a I.al fun h => hia h.symm)]

omit C in
/-- The leader with a new target. -/
theorem steer (hy : ∀ j, j ≠ l → y' j = y j) (h1 : v - 3 * (palette col).card - 11 / 4 ≤ (y' l).2 ∧ (y' l).2 ≤ v)
    (h2 : |(x l).1| ≤ 2 / 5 ∨ |(y' l).1| ≤ 2 / 5 → (v - (palette col).card + 1 / 2 ≤ (x l).2 ∧ v - (palette col).card + 1 / 2 ≤ (y' l).2) ∨
      ((y' l).2 = (x l).2 ∧ (x l).2 ≤ v - (palette col).card - 3 / 4 ∧ 2 / 5 ≤ |(y' l).1| ∧ |(y' l).1| ≤ |(x l).1|))
    (h3 : Go x y' l ∨ Hm col x y' l v) : Ws col x y' l v a :=
  ⟨I.al, I.ra, I.rl, fun j j1 j2 => by rw [hy j j1]; exact I.dn j j1 j2, I.fx, fun j j1 => by rw [hy j j1]; exact I.fy j j1,
    by rw [hy a I.al]; exact I.ya, I.xl, h1, h2, h3⟩

/-- **The leader looks on the middle column**: it does not go below the right row of `a`. -/
theorem mid_step (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 = 0) (hL : Look col x l (y' l)) :
    Ws col x y' l v a := by
  have ha := I.ra'
  have k2 := I.two
  have hx := (I.high (by rw [h0, abs_zero]; norm_num)).1
  have hxv := I.xl.2
  obtain ⟨f, f1, f2, f3, f4⟩ := I.low C a
  have fin : v - (palette col).card + 1 / 2 ≤ (y' l).2 → (y' l).2 ≤ v → ((y' l).1 = 0 ∨ (y' l).2 ≤ (x l).2) → Ws col x y' l v a := fun h1 h2 h3 =>
    I.steer hy ⟨by linarith, h2⟩ (fun _ => .inl ⟨hx, h1⟩) (.inl (.inr ⟨h0, h3⟩))
  rcases mid_look C h0 hL with h | ⟨-, h1, h3⟩ | ⟨h1, M, hP, β, T, β0, β1, h3, h4⟩ | ⟨⟨Ξ, h1, j, j1, j2⟩, Ξ', h3⟩
  · exact fin (by rw [h]; exact hx) (by rw [h]; exact hxv) (.inr h.le)
  · linarith [h3 f f1]
  · obtain rfl := I.pin C I.al (hP.mono fun j hj => hj.1)
    have T1 : v - (palette col).card + 1 / 2 ≤ T ∧ T ≤ v := by
      rcases h4 with h | h | ⟨j, j1, j2, h⟩
      · rw [h]; constructor <;> linarith
      · rw [h]; exact ⟨hx, hxv⟩
      · have hj : rr col j < (palette col).card := by
          refine lt_of_le_of_ne (rk_le _ _) fun hκ => ?_
          have := (I.dn j j1 hκ).2
          rw [hκ] at j2; linarith
        have : ((rr col j : ℕ) : ℝ) + 1 ≤ (palette col).card := by exact_mod_cast hj
        have := rr_one col j
        rw [h]; constructor <;> linarith
    exact fin (by rw [h3]; nlinarith [mul_nonneg β0 (sub_nonneg.2 T1.1), mul_nonneg (sub_nonneg.2 β1) (sub_nonneg.2 hx)])
      (by rw [h3]; nlinarith [mul_nonneg β0 (sub_nonneg.2 T1.2), mul_nonneg (sub_nonneg.2 β1) (sub_nonneg.2 hxv)]) (.inl h1)
  · -- no service: all followers would be on their rows
    exfalso
    have hΞ : Ξ = v ∨ Ξ = v - (palette col).card - 1 / 2 := by
      have h := h1 f f1
      simp only [Gd, row_eq] at h
      rw [f3, f4] at h
      rcases h with h | h
      · exact .inr h.symm
      · left; linarith
    rcases hΞ with rfl | rfl
    · exact j2 (by rw [row_eq]; exact I.exact j1 (h1 j j1))
    have hga := h1 a I.al
    have hfa := I.fx a I.al
    simp only [Gd, row_eq] at hga
    rcases h3 with ⟨h, hG⟩ | h
    · have hv := I.level C (i := l) (fun j j1 _ => hG j j1) (by rw [← h]; exact hx)
      rw [hv] at hG
      have := I.exact I.al (hG a I.al)
      rcases hga with h | h <;> linarith
    · have p1 := abs_le.1 (h f f1)
      have p2 := abs_le.1 (h a I.al)
      simp only [row_eq] at p1 p2
      rw [f3, f4] at p1
      rcases hga with h | h <;> linarith [p1.1, p1.2, p2.1, p2.2]

/-- **The leader looks beside the middle column**: it goes outwards, or all followers are on their rows. -/
theorem off_step (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 ≠ 0)
    (hT : Turn col x l ρ (y' l)) :
    Ws col x y' l v a ∧ (Out (x l) (y' l) (fun _ : Fin n => False) x ∨ ∀ j, j ≠ l → (x j).2 = v - rr col j - 1 / 2) := by
  have ha := I.ra'
  have k2 := I.two
  obtain ⟨f, f1, f2, f3, f4⟩ := I.low C a
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, h2, h3⟩ | K | ⟨hS, hD⟩
  · exfalso
    have hV := h1 f f1
    have := abs_nonneg (x l).1
    rcases I.hh (.inl h2) with ⟨p, -⟩ | ⟨-, p, -⟩ <;> linarith
  · have hO := K.out h0
    have hO' : Out (x l) (y' l) (fun _ : Fin n => False) x := hO.mono fun j hj => hj.elim
    refine ⟨I.steer hy ⟨?_, K.le.trans I.xl.2⟩ (fun hp => ?_) (.inl (.inl ⟨h0, hO'⟩)), .inl hO'⟩
    · have := K.ge (v - (palette col).card - 3 / 4) (fun j hj => (I.fx j hj).1) (by linarith [I.xl.1])
      linarith
    by_cases hx : |(x l).1| ≤ 2 / 5
    swap
    · rw [not_le] at hx
      have hz := hp.resolve_left (not_le.2 hx)
      have hfa := hO.far hx.le
      have hS : ¬ Snd col x l := fun h => by
        obtain ⟨-, q, hq, t, t0, t1, ht⟩ := I.snd_off C h0 h
        linarith [(C.ray hq t0 t1 ht).2.2.2]
      obtain ⟨β, s, w, t, -, -, hw, ⟨e1, e2⟩, -, hB⟩ := breaks_home C hS hW (I.no_home C) hT
      rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, ht⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ht⟩⟩⟩
      · exact absurd h hx.ne'
      · exact .inr ⟨by rw [e2, ht]; ring, by linarith [hw f f1], hfa, hz.trans hx.le⟩
      · exact absurd h.1 (not_lt.2 hx.le)
      · rw [e1, ht] at hz; simp only [sub_self, mul_zero, add_zero] at hz; linarith
    rcases I.hh (.inl hx) with ⟨p, -⟩ | ⟨-, p2, p3, -⟩
    swap
    · -- a complete break
      exfalso
      rw [hyl] at p3
      refine hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun g hg => ?_⟩)
      · obtain ⟨rfl, rfl⟩ := C.ld hb
        exact ⟨by rw [offs_mid]; exact le_antisymm hx p3, rfl⟩
      · linarith [(I.fx g ((foll_iff C.ho C.hn C.hc C.hl).1 hg)).1]
    left
    refine ⟨p, ?_⟩
    rcases hx.lt_or_eq with hlt | heq
    · by_contra hlt'
      have := K.dn hlt (by linarith [not_le.1 hlt']) f f1
      linarith
    · rcases K.bk (.inl hx) with h | ⟨h, -⟩ | ⟨-, h, -⟩
      · exact absurd (hO.far heq.ge) (not_le.2 h)
      · rw [h]; exact p
      · rw [h]; exact p
  · -- a good view: all followers are on their rows
    obtain ⟨hE, q, hq, t, t0, t1, ht⟩ := I.snd_off C h0 hS
    obtain ⟨r0, r1, r2, r3⟩ := C.ray hq t0 t1 ht
    refine ⟨?_, .inr hE⟩
    have fin : v - 1 / 3 ≤ (y' l).2 → (y' l).2 ≤ v → (Go x y' l ∨ Hm col x y' l v) → Ws col x y' l v a := fun h1 h2 h3 =>
      I.steer hy ⟨by linarith, h2⟩ (fun _ => .inl ⟨by linarith, by linarith⟩) h3
    have home : ∀ β, 0 ≤ β → β ≤ 1 → y' l = partWay (x l) (0, v) β → Ws col x y' l v a := fun β b0 b1 h => by
      have e0 : ((0 : ℝ), v) = onWay 0 v (signalFor col x 0 v q) 0 := by unfold onWay; simp
      have h : y' l = onWay 0 v (signalFor col x 0 v q) (t + β * (0 - t)) := by rw [h, e0]; nth_rw 1 [ht]; rw [way_ray]
      have s0 : 0 ≤ t + β * (0 - t) := by nlinarith
      have s1 : t + β * (0 - t) ≤ t := by nlinarith
      obtain ⟨-, q1, q2, -⟩ := C.ray hq s0 (s1.trans t1) h
      exact fin q1 q2 (.inr ⟨q, hq, t, _, s0, s1, t1, ht, h⟩)
    rcases hD with h | ⟨-, ⟨M, hP, h⟩ | ⟨Ξ, hG, β, b0, b1, h⟩⟩
    · exact fin (by rw [h]; exact r1) (by rw [h]; exact r2) (.inl (.inl ⟨h0, by rw [h]; exact Out.self h0⟩))
    · obtain ⟨β, b0, b1, h⟩ := h h0
      obtain rfl := I.pin C I.al (hP.mono fun j hj => hj.1)
      exact home β b0 b1 (by rw [h, sub_add_cancel])
    have hv : Ξ = v := by
      have h1 := hE a I.al
      refine I.level C (i := l) (fun j j1 _ => hG j j1) ?_
      have := hG a I.al
      simp only [Gd, row_eq] at this
      rcases this with h | h <;> linarith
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
    generalize s + β * (1 - s) = u at h u0 u1
    obtain ⟨-, q1, q2, -⟩ := C.ray hg (s0.le.trans u0) u1 h
    have e4 : (y' l).1 = u * (signalFor col x 0 Ξ g).1 := by rw [h]; unfold onWay; simp only; ring
    have e5 : (y' l).2 = Ξ + u * ((signalFor col x 0 Ξ g).2 - Ξ) := by rw [h]; rfl
    refine fin q1 q2 (.inl (.inl ⟨h0, ?_, fun _ => ⟨?_, by rw [e2, e5]; nlinarith, fun _ _ h => h.elim⟩, fun h' => by linarith⟩))
    · have : 0 < (signalFor col x 0 Ξ g).1 ^ 2 := sq_pos_of_ne_zero fun h' => h0 (by rw [e1, h', mul_zero])
      have := mul_pos (mul_pos s0 (s0.trans_le u0)) this
      rw [e1, e4]; linarith
    · rw [e1, e4, abs_mul, abs_mul, abs_of_pos s0, abs_of_pos (s0.trans_le u0)]
      exact mul_le_mul_of_nonneg_right u0 (abs_nonneg _)

/-- **When `a` has passed its row by more than `1/4`, the leader leaves its column.** -/
theorem leave (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hρ : 0 < ρ) (hx : (x a).2 < v - (palette col).card + 1 / 4)
    (hlt : |(x l).1| < 2 / 5) (hT : Turn col x l ρ z) : z.1 ≠ (x l).1 := by
  obtain ⟨f, f1, -, -, f4⟩ := I.low C a
  obtain ⟨β, s, w, t, -, hs, hw, ⟨e1, -⟩, hβ, hB⟩ := breaks_home C (I.no_snd C hx) hW (I.no_home C) hT
  have hw := hw f f1
  have hi := (I.high hlt).1
  have ht : t = (0 + s / 2, 0) := by
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨h, -⟩⟩⟩
    · exact absurd h hlt.ne
    · linarith [I.two]
    · exact ht
    · exact absurd ⟨hlt, by linarith⟩ h
  obtain ⟨g1, g3⟩ := abs_lt.1 hlt
  have hne : t.1 - (x l).1 ≠ 0 := fun h => by
    rw [ht] at h; simp only at h
    rcases hs with h' | h' <;> rw [h'] at h <;> linarith
  intro h
  rw [e1] at h
  have := hβ ((mul_eq_zero.1 (by linarith : β * (t.1 - (x l).1) = 0)).resolve_right hne)
  nlinarith

/-! ### What one event keeps when `a` is far below its row -/

omit C in
theorem stp_move (G : Go x y l) (h : Mv x y x') : Stp x y x' y l a v (v - (palette col).card + 1 / 4) := by
  have key : (x l).1 ≠ 0 → (x' l).1 ≠ 0 ∧ (rad v (x l) ≤ rad v (x' l) ∨ 4 / 25 ≤ rad v (x' l)) := fun h0 => by
    obtain ⟨β, b0, b1, hβ⟩ := h l
    have hs := out_step (x := x) (G.resolve_right fun h' => h0 h'.1).2 b0 b1
    rw [← hβ] at hs
    exact ⟨fun h' => by have := hs.side; rw [h', mul_zero] at this; exact lt_irrefl _ this, rad_ge hs I.xl.2⟩
  exact ⟨fun h1 => mv_lt h h1 I.ya, fun h0 => (key h0).1, id, fun _ i _ hi => .inl (by rw [h.fix hi, hi]),
    fun h0 h1 => (key h0).2.elim h1.trans fun h => by linarith, fun h0 h1 => (key h0).2.elim h1.trans_le fun h => by linarith, fun _ h => h⟩

theorem stp_foll (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hx : (x a).2 < v - (palette col).card + 1 / 4) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) : Stp x y x y' l a v (v - (palette col).card + 1 / 4) := by
  have hl := hy l hi.symm
  refine ⟨id, id, by rw [hl]; exact id, fun h0 j _ h => ?_, fun _ h => h, fun _ h => h, by rw [hl]; exact fun _ h => h⟩
  by_cases hj : j = i
  · subst hj; exact (I.foll_look C hW hi hyi hy hL).2 h0 hx
  · exact .inl (by rw [hy j hj]; exact h)

/-- The leader goes outwards when `a` is far below its row. -/
theorem out (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hx : (x a).2 < v - (palette col).card + 1 / 4) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 ≠ 0) (hT : Turn col x l ρ (y' l)) : Out (x l) (y' l) (fun _ : Fin n => False) x :=
  (I.off_step C hW hyl hy h0 hT).2.resolve_right fun h => by linarith [h a I.al, I.ra']

theorem stp_lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hx : (x a).2 < v - (palette col).card + 1 / 4) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) : Stp x y x y' l a v (v - (palette col).card + 1 / 4) := by
  have hO := fun h0 => I.out C hW hx hyl hy h0 hT
  refine ⟨id, id, fun h0 h' => ?_, fun _ j hj h => .inl (by rw [hy j hj]; exact h), fun _ h => h, fun _ h => h, fun h0 h => ?_⟩
  · rw [hyl] at h0
    have := (hO h0).side
    rw [h', mul_zero] at this; exact lt_irrefl _ this
  · rw [hyl] at h
    exact (rad_ge (hO h0) I.xl.2).elim h.trans_le fun h => by linarith

/-- After a *Look* with `a` far below its row the leader does not go home. -/
theorem go_lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hx : (x a).2 < v - (palette col).card + 1 / 4) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) (h' : Ws col x y' l v a) : Go x y' l := by
  by_cases h0 : (x l).1 = 0
  · refine h'.ld.elim id fun ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩ => .inr ⟨h0, .inl ?_⟩
    have hs := (C.facts (p := signalFor col x 0 v q) (Ξ := v) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl).2.2.2.1
    have e1 : (x l).1 = t * (signalFor col x 0 v q).1 := by rw [p1]; unfold onWay; simp only; ring
    have e2 : (y' l).1 = t' * (signalFor col x 0 v q).1 := by rw [p2]; unfold onWay; simp only; ring
    have ht : t = 0 := (mul_eq_zero.1 (e1.symm.trans h0)).resolve_right hs
    rw [e2, le_antisymm (t1.trans ht.le) t0, zero_mul]
  · exact .inl ⟨h0, I.out C hW hx hyl hy h0 hT⟩

/-- After a *Look* at the distance at least `1/3` from `(0, v)` the leader goes further away. -/
theorem away (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hρ : 0 < ρ) (hx : (x a).2 < v - (palette col).card + 1 / 4) (h0 : (x l).1 ≠ 0)
    (hr : 1 / 9 ≤ rad v (x l)) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) : 1 / 9 < rad v (y' l) := by
  have hO := I.out C hW hx hyl hy h0 hT
  rcases hr.eq_or_lt with h | h
  swap
  · exact (rad_ge hO I.xl.2).elim h.trans_le fun h => by linarith
  by_contra hle
  have hlt : |(x l).1| < 2 / 5 := by
    unfold rad at h
    exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg ((x l).2 - v)]) (by norm_num)
  refine I.leave C hW hρ hx hlt hT ?_
  by_cases hv : (x l).2 < v
  · rw [SevenOddHeld.rad_eq hO hv h.symm (not_lt.1 hle)]
  · obtain ⟨h1, -, -⟩ := hO.near hlt
    have hv : (x l).2 = v := le_antisymm I.xl.2 (not_lt.1 hv)
    have h2 := sq_le_sq.2 h1
    unfold rad at h hle
    rw [hv] at h
    have h3 : (y' l).1 ^ 2 = (x l).1 ^ 2 := by nlinarith [sq_nonneg ((y' l).2 - v)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h' | h'
    · exact h'
    · have := hO.side; rw [h'] at this; nlinarith [sq_nonneg (x l).1]

end Ws

end states

/-! ## Runs -/

section runs

open SevenReturns (Stay)
open SevenQuiet (looks_in)
open SevenOddHeld (look_turn event Going)
open SevenOddEnter (Soon NearRow Held Entry rests_of_units near_of_close entry_in_time goal_of_soon row_height soon_or_held)
open SevenOddHeld (soon_of_crowd)
open SevenRowRest (Dropped)
open SevenOddPending (PeAt ServedAt short keeps_pe start_pe held_level)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ v : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l i j a : Fin w.1.n} {s T t u t₁ : ℕ}

/-- The state at time `t` is `Ws`. -/
abbrev WsAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l a : Fin w.1.n) (t : ℕ) : Prop :=
  Ws w.1.col (plc r α c t) (tgt r α c t) l v a

/-- One event keeps `Ws`; when `a` is more than `1/4` below its row it also keeps `Go`, and gives `Stp`. -/
theorem ws_step (G : Going r α c v e l (fun j => j ≠ l) s T) (ht : s ≤ t) (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
    (I : WsAt r α c v l a t) : WsAt r α c v l a (t + 1) ∧ ((plc r α c t a).2 < v - (palette w.1.col).card + 1 / 4 →
      (plc r α c (t + 1) a).2 < v - (palette w.1.col).card + 1 / 4 ∧ (r.Looks t l → Go (plc r α c (t + 1)) (tgt r α c (t + 1)) l) ∧
      (Go (plc r α c t) (tgt r α c t) l → Go (plc r α c (t + 1)) (tgt r α c (t + 1)) l ∧
        Stp (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) l a v (v - (palette w.1.col).card + 1 / 4))) := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  -- a *Look* of the leader
  have lead : ∀ {y'}, plc r α c (t + 1) = plc r α c t → tgt r α c (t + 1) = y' → tgt r α c t l = plc r α c t l →
      (∀ j, j ≠ l → y' j = tgt r α c t j) → Turn w.1.col (plc r α c t) l (δ / α) (y' l) → WsAt r α c v l a (t + 1) := by
    intro y' h3 h5 h1 h4 hT
    unfold WsAt; rw [h3, h5]
    by_cases h0 : (plc r α c t l).1 = 0
    · obtain ⟨Q, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
      exact I.mid_step C h4 h0 ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩
    · exact (I.off_step C hW h1 h4 h0 hT).1
  have back : r.Looks t l → (plc r α c t a).2 < v - (palette w.1.col).card + 1 / 4 → Go (plc r α c (t + 1)) (tgt r α c (t + 1)) l := fun hq hx => by
    obtain ⟨h1, hT⟩ := look_turn G.pos G.adm G.n5 G.two (G.stay t ht) hq
    have hFr := (G.stay t ht).framed
    have hinj := hFr.inj G.n5
    obtain ⟨z, σ, d, β, O, -, hp, hg, -⟩ := (run_event G.adm (fun a b e => hinj (congrArg (fun q : P => q 0) e))).2 l hq
    have h3 : plc r α c (t + 1) = plc r α c t := by unfold plc; rw [hp]
    have h4 : ∀ j, j ≠ l → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
      unfold tgt shape
      rw [hg, Function.update_of_ne hj]
    have hw := lead h3 rfl h1 h4 hT
    unfold WsAt at hw
    rw [h3] at hw ⊢
    exact I.go_lead C hW hx h1 h4 hT hw
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · unfold WsAt
    rw [h1] at C' ⊢
    exact ⟨I.move C h3 C', fun hx => ⟨mv_lt h3 hx I.ya, fun hq => by have := back hq hx; rwa [h1] at this, fun hG => ⟨hG.move h3, I.stp_move hG h3⟩⟩⟩
  · by_cases hi : i = l
    · subst hi
      have hw := lead h3 rfl h1 h4 hT
      refine ⟨hw, fun hx => ?_⟩
      unfold WsAt at hw
      rw [h3] at hw ⊢
      have := I.go_lead C hW hx h1 h4 hT hw
      exact ⟨hx, fun _ => this, fun _ => ⟨this, I.stp_lead C hW hx h1 h4 hT⟩⟩
    · obtain ⟨Q, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
      have hL : Look w.1.col (plc r α c t) i (tgt r α c (t + 1) i) := ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩
      refine ⟨by unfold WsAt; rw [h3]; exact (I.foll_look C hW hi h1 h4 hL).1, fun hx => ⟨by rw [h3]; exact hx, fun hq => back hq hx, fun hG => ?_⟩⟩
      rw [h3]
      refine ⟨?_, I.stp_foll C hW hx hi h1 h4 hL⟩
      unfold Go at hG ⊢
      rw [h4 l (Ne.symm hi)]; exact hG

section after

variable (G : Going r α c v e l (fun j => j ≠ l) s T)
  (H : ∀ t, s ≤ t → t ≤ T → WsAt r α c v l a t → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
include G H

theorem ws_run (I : WsAt r α c v l a s) (h1 : s ≤ t) (h3 : t ≤ T) : WsAt r α c v l a t := by
  induction t, h1 using Nat.le_induction with
  | base => exact I
  | succ t h1 ih => have I := ih (by omega); exact (ws_step G h1 (H t h1 (by omega) I).2 I).1

/-- **From the state `Ws` such a run has fewer than eight epochs.** -/
theorem ws_short (I : WsAt r α c v l a s) (hE : r.EpochsBetween 8 s T) : False := by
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
  have look : ∀ {t i}, s ≤ t → r.Looks t i → tgt r α c t i = plc r α c t i ∧
      Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) := fun ht h => look_turn G.pos G.adm G.n5 G.two (G.stay _ ht) h
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  have at_ : ∀ {t}, s ≤ t → t ≤ T → WsAt r α c v l a t := fun h1 h3 => ws_run G H I h1 h3
  have nw : ∀ {t}, s ≤ t → t ≤ T → ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun h1 h3 => (H _ h1 h3 (at_ h1 h3)).2
  have keep : ∀ (P : ℕ → Prop) {t u}, t ≤ u → P t → (∀ q, t ≤ q → q < u → P q → P (q + 1)) → P u := fun P t u htu h0 hs => by
    induction u, htu using Nat.le_induction with
    | base => exact h0
    | succ u hu ih => exact hs u hu (Nat.lt_succ_self u) (ih fun q q1 q2 => hs q q1 (by omega))
  have others : ∀ {t}, s ≤ t → ∀ {q}, r.Looks t q → ∀ j, j ≠ q → tgt r α c (t + 1) j = tgt r α c t j := fun {t} ht {q} hq j hj => by
    have hx := (G.stay t ht).framed.inj G.n5
    obtain ⟨z, σ, d, β, O, -, -, hg, -⟩ := (run_event G.adm (fun a b e => hx (congrArg (fun q : P => q 0) e))).2 q hq
    unfold tgt shape
    rw [hg, Function.update_of_ne hj]
  -- first epoch: `a` has landed
  obtain ⟨t1, a1, b1, c1⟩ := looks_in e1 a
  have land : ∀ {t}, t1 ≤ t → t ≤ T → (plc r α c t a).2 < v - (palette w.1.col).card + 1 / 4 := fun {t} h1 h3 =>
    keep (fun t => (plc r α c t a).2 < v - (palette w.1.col).card + 1 / 4) h1 (by rw [← (look a1 c1).1]; exact (at_ a1 (by omega)).ya)
      fun q q1 q2 h => ((ws_step G (by omega) (nw (by omega) (by omega)) (at_ (by omega) (by omega))).2 h).1
  -- second epoch: the leader does not go home any more, and gets a target beside the middle column
  obtain ⟨t2, a2, b2, c2⟩ := looks_in e2 l
  have s2 : s ≤ t2 := by omega
  have go : ∀ {t}, t2 + 1 ≤ t → t ≤ T → Go (plc r α c t) (tgt r α c t) l := fun {t} h1 h3 =>
    keep (fun t => Go (plc r α c t) (tgt r α c t) l) h1
      (((ws_step G s2 (nw s2 (by omega)) (at_ s2 (by omega))).2 (land (by omega) (by omega))).2.1 c2)
      fun q q1 q2 h => (((ws_step G (by omega) (nw (by omega) (by omega)) (at_ (by omega) (by omega))).2 (land (by omega) (by omega))).2.2 h).1
  have stp : ∀ {t}, t2 + 1 ≤ t → t ≤ T → Stp (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) l a v
      (v - (palette w.1.col).card + 1 / 4) := fun h1 h3 =>
    (((ws_step G (by omega) (nw (by omega) h3) (at_ (by omega) h3)).2 (land (by omega) h3)).2.2 (go h1 h3)).2
  have aim2 : (tgt r α c (t2 + 1) l).1 ≠ 0 := by
    have hx := land (t := t2) (by omega) (by omega)
    by_cases h0 : (plc r α c t2 l).1 = 0
    · have := (at_ s2 (by omega)).leave (G.fix s2) (nw s2 (by omega)) hρ hx (by rw [h0, abs_zero]; norm_num) (look s2 c2).2
      rwa [h0] at this
    · intro h'
      have := ((at_ s2 (by omega)).out (y' := tgt r α c (t2 + 1)) (G.fix s2) (nw s2 (by omega)) hx (look s2 c2).1 (others s2 c2) h0 (look s2 c2).2).side
      rw [h', mul_zero] at this; exact lt_irrefl _ this
  -- third epoch: it is there
  obtain ⟨t3, a3, b3, c3⟩ := looks_in e3 l
  have off : ∀ {t}, t3 ≤ t → t ≤ T → (plc r α c t l).1 ≠ 0 := fun {t} h1 h3 =>
    keep (fun t => (plc r α c t l).1 ≠ 0) h1
      (by rw [← (look (by omega) c3).1]
          exact keep (fun t => (tgt r α c t l).1 ≠ 0) (t := t2 + 1) (by omega) aim2 fun q q1 q2 h => (stp (by omega) (by omega)).aim h)
      fun q q1 q2 h => (stp (by omega) (by omega)).off h
  -- fourth epoch: the others rest for ever, and `a` rests until it is called
  have rest : ∀ i, i ≠ l → i ≠ a → ∀ {t}, u4 ≤ t → t ≤ T → tgt r α c t i = plc r α c t i := fun i hi hia {t} h1 h3 => by
    obtain ⟨q, q1, q2, q3⟩ := looks_in e4 i
    exact keep (fun t => tgt r α c t i = plc r α c t i) (t := q) (by omega) (look (by omega) q3).1 fun p p1 p2 h =>
      ((stp (by omega) (by omega)).rest (off (by omega) (by omega)) i hi h).resolve_right fun h => hia h.1
  obtain ⟨t4, a4, b4, c4⟩ := looks_in e4 a
  have call : ∀ {t}, t4 ≤ t → t ≤ T → tgt r α c t a = plc r α c t a ∨ 1 / 9 ≤ rad v (plc r α c t l) := fun {t} h1 h3 =>
    keep (fun t => tgt r α c t a = plc r α c t a ∨ 1 / 9 ≤ rad v (plc r α c t l)) h1 (.inl (look (by omega) c4).1) fun q q1 q2 h => by
      have S := stp (t := q) (by omega) (by omega)
      have h0 := off (t := q) (by omega) (by omega)
      rcases h with h | h
      · rcases S.rest h0 a I.al h with h | ⟨-, h⟩
        · exact .inl h
        · exact .inr (S.r1 h0 h.ge)
      · exact .inr (S.r1 h0 h)
  have all : ∀ {t}, u4 ≤ t → t ≤ T → r.Looks t l → tgt r α c t a ≠ plc r α c t a := fun {t} h1 h3 hq h => by
    refine (H t (by omega) h3 (at_ (by omega) h3)).1 (funext fun i => ?_)
    by_cases hi : i = l
    · rw [hi]; exact (look (by omega) hq).1
    by_cases hia : i = a
    · rw [hia]; exact h
    · exact rest i hi hia h1 h3
  -- fifth epoch: the leader goes away from the circle
  obtain ⟨t5, a5, b5, c5⟩ := looks_in e5 l
  have s5 : s ≤ t5 := by omega
  have far5 : 1 / 9 < rad v (tgt r α c (t5 + 1) l) :=
    (at_ s5 (by omega)).away (y' := tgt r α c (t5 + 1)) (G.fix s5) (nw s5 (by omega)) hρ (land (by omega) (by omega))
      (off (by omega) (by omega)) ((call (by omega) (by omega)).resolve_left (all a5 (by omega) c5)) (look s5 c5).1 (others s5 c5) (look s5 c5).2
  -- sixth epoch: it is outside
  obtain ⟨t6, a6, b6, c6⟩ := looks_in e6 l
  have far : ∀ {t}, t6 ≤ t → t ≤ T → 1 / 9 < rad v (plc r α c t l) := fun {t} h1 h3 =>
    keep (fun t => 1 / 9 < rad v (plc r α c t l)) h1
      (by rw [← (look (by omega) c6).1]
          exact keep (fun t => 1 / 9 < rad v (tgt r α c t l)) (t := t5 + 1) (by omega) far5 fun q q1 q2 h =>
            (stp (by omega) (by omega)).r3 (off (by omega) (by omega)) h)
      fun q q1 q2 h => (stp (by omega) (by omega)).r2 (off (by omega) (by omega)) h
  -- seventh epoch: `a` rests for ever; eighth: all robots rest
  obtain ⟨t7, a7, b7, c7⟩ := looks_in e7 a
  obtain ⟨t8, a8, b8, c8⟩ := looks_in e8 l
  exact all (by omega) (by omega) c8 (keep (fun t => tgt r α c t a = plc r α c t a) (by omega) (look (by omega) c7).1 fun q q1 q2 h =>
    ((stp (by omega) (by omega)).rest (off (by omega) (by omega)) a I.al h).resolve_right fun h =>
      absurd h.2 (far (by omega) (by omega)).ne')

end after

/-- **From `Served` to `Ws`**, `a` on its right row or below it. -/
theorem ws_of {n m : ℕ} {col : Fin n → Fin m} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l a : Fin n} {v : ℝ} (C : Fix col x y e l)
    (I : Pe col x y l v a (1 / 4)) (hS : Served col x y l v a) (ha : rr col a + 1 = (palette col).card) (hl : rr col l < (palette col).card) :
    Ws col x y l v a := by
  obtain ⟨h0, hD, hle⟩ := hS
  have ha' : ((rr col a : ℕ) : ℝ) + 1 = (palette col).card := by exact_mod_cast ha
  have k1 := rr_one col a
  have hw := I.wr
  rw [row_eq] at hw hle
  obtain ⟨j, j1, j2, -⟩ := SevenSpanOdd.fourth C.hn l a a
  obtain ⟨d1, d3⟩ := I.dp ⟨j, ⟨j1, j2⟩, .inl (hD j j1 j2)⟩ (by rw [h0, abs_zero]; norm_num)
  have fo : ∀ j, j ≠ l → v - (palette col).card - 3 / 4 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ v - rr col j - 1 / 2 := fun j hj => by
    refine ⟨by linarith [(I.ba.fo j hj).1], (I.ba.fo j hj).2.1, ?_⟩
    by_cases h : j = a
    · rw [h]; exact hle
    · rw [(hD j hj h).2, row_eq]
  refine ⟨I.al, ha, hl, fun j j1 hj => ?_, fun j hj => ⟨(fo j hj).1.trans (fo j hj).2.1, (fo j hj).2.2⟩,
    fun j hj => ⟨(fo j hj).1, (fo j hj).2.1.trans (fo j hj).2.2⟩, by linarith,
    ⟨by linarith [I.ba.xl.1], I.ba.xl.2⟩, ⟨by linarith [I.ba.yl.1], I.ba.yl.2⟩, fun _ => .inl ⟨by linarith, by linarith⟩, .inl (.inr ⟨h0, ?_⟩)⟩
  · obtain ⟨h1, h3⟩ := hD j j1 fun h => by rw [h] at hj; omega
    rw [row_eq, hj] at h3
    exact ⟨h1, h3⟩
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

/-- **One wrong call is pending, odd `n ≥ 5`, no exception.**  As `SevenOddServed.pending`, for a follower `a` of the last rank but one and a leader that
does not have the last rank: within fourteen epochs the start is over or all robots rest, near the old row, also if `a` is exactly on its right row when all
others are served. -/
theorem pending_low (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c s j = plc r α c s j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c s a).2 ∧ (tgt r α c s a).2 ≤ (plc r α c s a).2 ∧
      (tgt r α c s a).2 < rowOf w.1.col v a - 1 / 4) (ha : rr w.1.col a + 1 = (palette w.1.col).card) (hL : rr w.1.col l < (palette w.1.col).card)
    (hE : r.EpochsBetween 14 s T) : Soon r α c (ρ * α) s T := by
  by_contra hno
  obtain ⟨u, e1, e2⟩ := epochs_add 6 (b := 8) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  obtain ⟨e, G, I⟩ := start_pe (θ := 1 / 4) hδ hr ho hn h2 hFr hl hSr ⟨hρ.1, by linarith [hρ.2]⟩ hal hrest (by norm_num) hw hno
  have hS : ∃ t, s ≤ t ∧ t ≤ u ∧ PeAt r α c v (1 / 4) l a t ∧ ServedAt r α c v l a t := by
    by_contra h
    push Not at h
    have G' : Going r α c v e l (fun j => j ≠ l) s u :=
      ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, G.crew, fun t t1 t2 B => G.goes t t1 (by omega) B⟩
    exact short G' (keeps_pe G' h) hal I e1
  obtain ⟨t, t1, t2, J, hS⟩ := hS
  have G' : Going r α c v e l (fun j => j ≠ l) t T :=
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun q hq => G.stay q (by omega), (G.fix t1).hl, G.crew, fun q q1 q2 B => G.goes q (by omega) q2 B⟩
  have hα := (G.stay s le_rfl).1
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  refine ws_short G' (fun q q1 q2 S => ?_) (ws_of (G.fix t1) J hS ha hL) (epochs_earlier t2 e2)
  have hN : NearRow r α (ρ * α) q := near_of_close (c := c) hα fun i => by
    change |(plc r α c q i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c q i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
    have key : ∀ {z : ℝ}, v - 3 * (palette w.1.col).card - 11 / 4 ≤ z → z ≤ v → |z - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 :=
      fun h1 h3 => abs_le.2 ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
    by_cases hi : i = l
    · rw [hi]; exact ⟨key S.xl.1 S.xl.2, key S.yl.1 S.yl.2⟩
    · have := rr_one w.1.col i
      exact ⟨key (by linarith [(S.fx i hi).1]) (by linarith [(S.fx i hi).2]), key (by linarith [(S.fy i hi).1]) (by linarith [(S.fy i hi).2])⟩
  exact ⟨fun h => hno ⟨q, by omega, q2, .inr (rests_of_units (c := c) ho hα h), hN⟩,
    fun h => hno ⟨q, by omega, q2, .inl (.inr (.inl (S.settled (G.fix (by omega)) h))), hN⟩⟩

/-- **From a state `Held` with exactly one pending follower**, `a` of the last rank but one and the leader not of the last rank: `SevenOddServed.held`
without its exception. -/
theorem held_low (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a - 1 / 4)
    (ha : rr w.1.col a + 1 = (palette w.1.col).card) (hL : rr w.1.col l < (palette w.1.col).card) (hE : r.EpochsBetween 14 t₁ T) :
    ∃ ρ', ρ - 1 / 4 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T := by
  rcases held_level hδ hr ho hn h2 hFr H hst hSr hal hrest (by linarith [hw.2]) (epochs_le hE) with h | ⟨hl, ⟨h1, h3⟩, hle⟩
  · exact ⟨ρ, by linarith, le_rfl, h⟩
  · obtain ⟨u, u1, u2, h⟩ := pending_low (ρ := max v (ρ - 1 / 4)) hδ hr ho hn h2 (p2_frame δ hδ w r hr hn h2 α c s hFr t₁ hst) hl hSr
      ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩ hal hrest ⟨hw.1, hle, hw.2⟩ ha hL hE
    exact ⟨_, le_max_right _ _, max_le h1 (by linarith), u, by omega, u2, h⟩

/-- **Two colours, the leader has the colour of `a`**, any odd `n ≥ 5`: no exception. -/
theorem held_mate (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2) (hla : w.1.col l = w.1.col a)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a - 1 / 4)
    (hE : r.EpochsBetween 14 t₁ T) : ∃ ρ', ρ - 1 / 4 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T := by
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
  have hl : rr w.1.col l = rr w.1.col a := by unfold rr; rw [hla]
  exact held_low hδ hr ho hn h2 hFr H hst hSr hal hrest hw (by omega) (by omega) hE

/-- **Five robots**: the exception of `SevenOddServed.held_five` is only possible if the leader does not have the colour of `a`. -/
theorem held_five (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h5 : w.1.n = 5) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a - 1 / 4) (hE : r.EpochsBetween 14 t₁ T) :
    (∃ ρ', ρ - 1 / 4 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T) ∨
      (w.1.col l ≠ w.1.col a ∧ ∃ t, t₁ ≤ t ∧ t ≤ T ∧ ServedAt r α c v l a t ∧ (plc r α c t a).2 = rowOf w.1.col v a ∧
        (tgt r α c t a).2 < rowOf w.1.col v a - 1 / 4) := by
  have ho : Odd w.1.n := by rw [h5]; exact ⟨2, rfl⟩
  by_cases hla : w.1.col l = w.1.col a
  · left
    have h1 := two_colours_le w
    have h3 : 1 < (palette w.1.col).card := by
      obtain ⟨i, j, hij⟩ := h2
      exact Finset.one_lt_card.2 ⟨_, mem_palette w.1.col i, _, mem_palette w.1.col j, hij⟩
    exact held_mate hδ hr ho h5.ge h2 (by omega) hla hFr H hst hSr hal hrest hw hE
  · exact (SevenOddServed.held hδ hr ho h5.ge h2 hFr H hst hSr hal hrest hw hE).imp_right fun h => ⟨hla, h⟩

/-! ## What `LooseEnds` needs -/

/-- **A weaker form of `SevenOddHeld.LooseEnds`** (STATED ONLY): the start is over or all robots rest at some time after the entry `s`, not only after `t₁`, and near
**some** height, not only near the row `ρ`. -/
def LooseAny : Prop := ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s →
  (∀ i, r.posAt s i 1 / α = ρ) → s ≤ t₁ → Held r α c ρ s t₁ l →
  (∀ t₀, s ≤ t₀ → t₀ ≤ t₁ → Dropped r α c ρ t₀ → ¬ SevenOddHeld.Crowd r α c ρ t₀) → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
  ∃ Y, Soon r α c Y s T

theorem any_of_loose (h : SevenOddHeld.LooseEnds) : LooseAny := by
  obtain ⟨K, h⟩ := h
  refine ⟨K, fun δ hδ w hn ho h2 r hr α c ρ s t₁ l hE hρ hs hH hC T hT => ?_⟩
  obtain ⟨u, a, b, h'⟩ := h δ hδ w hn ho h2 r hr α c ρ s t₁ l hE hρ hs hH hC T hT
  exact ⟨_, u, hs.trans a, b, h'⟩

/-- **`LooseAny` for one team `w` and one `δ`**, with the constant `K` (STATED ONLY, as a hypothesis for one team). -/
def LooseAnyAt (K : ℕ) (δ : ℝ) (w : SepWorld) : Prop :=
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s →
  (∀ i, r.posAt s i 1 / α = ρ) → s ≤ t₁ → Held r α c ρ s t₁ l →
  (∀ t₀, s ≤ t₀ → t₀ ≤ t₁ → Dropped r α c ρ t₀ → ¬ SevenOddHeld.Crowd r α c ρ t₀) → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
  ∃ Y, Soon r α c Y s T

/-- **One team**: after an entry the start is over or all robots rest, in time, near some height, if `LooseAnyAt` holds for this team. -/
theorem soon_of_any_at (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {K : ℕ} (h : LooseAnyAt K δ w) :
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s, Entry r α c s →
    ∀ T, r.EpochsBetween ((93 + (6 + K)) * epochs δ w.1) s T → ∃ Y, Soon r α c Y s T := by
  intro r hr α c s hE T hT
  have h1 := (SevenRowRest.budget hδ hE.framed.1 hn hE.size).1
  rw [add_mul] at hT
  obtain ⟨T₁, e₁, e₂⟩ := epochs_add _ hT
  obtain ⟨ρ, hρ, -⟩ := row_height hE.framed.1 hE.row
  rcases soon_or_held hδ hn ho h2 hr hE.framed hE.row hE.size hρ e₁ with ⟨u, a, b, h'⟩ | ⟨t₁, l, a, b, h'⟩
  · exact ⟨_, u, a, b.trans (epochs_le e₂), h'⟩
  by_cases hC : ∃ t₀, s ≤ t₀ ∧ t₀ ≤ t₁ ∧ Dropped r α c ρ t₀ ∧ SevenOddHeld.Crowd r α c ρ t₀
  · obtain ⟨t₀, b1, b3, hD, hC⟩ := hC
    have hE6 : 6 ≤ (6 + K) * epochs δ w.1 := by nlinarith
    obtain ⟨u, a', b', h''⟩ := soon_of_crowd hδ hr ho hn h2 (p2_frame δ hδ w r hr hn h2 α c s hE.framed t₀ b1) hD hC
      (epochs_earlier (b3.trans b) (epochs_fewer e₂ hE6))
    exact ⟨_, u, b1.trans a', b', h''⟩
  · push Not at hC
    exact h r hr α c ρ s t₁ l hE hρ a h' (fun t₀ b1 b3 hD => hC t₀ b1 b3 hD) T
      (epochs_earlier b (epochs_fewer e₂ (Nat.mul_le_mul_right _ (Nat.le_add_left K 6))))

/-- After an entry of an odd team the start is over or all robots rest, in time, near some height, if `LooseAny` holds. -/
theorem soon_of_any (h : LooseAny) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s, Entry r α c s →
    ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → ∃ Y, Soon r α c Y s T := by
  obtain ⟨K, h⟩ := h
  exact ⟨93 + (6 + K), fun δ hδ w hn ho h2 => soon_of_any_at hδ hn ho h2 (h δ hδ w hn ho h2)⟩

/-- **One odd team separates under our program, if `LooseAnyAt` holds for it.**  The number `C` is absolute: it does not depend on `K`, on `δ` or on the team. -/
theorem separates_of_any_at : ∃ C : ℕ, ∀ (K : ℕ) (δ : ℝ), 0 < δ → ∀ w : SepWorld, Odd w.1.n → (5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → LooseAnyAt K δ w) →
    (modelAt δ).Solves program w ∧ ETimeBound (axesAt δ) asyncGoal program w.1 w.junk ((C + K) * epochs δ w.1) := by
  obtain ⟨C₀, h0⟩ := SevenOddPattern.separates
  obtain ⟨C₁, h1⟩ := entry_in_time
  obtain ⟨C₃, h3⟩ := goal_of_soon
  refine ⟨105 + C₀ + C₁ + C₃, fun K δ hδ w ho h => ?_⟩
  have key : ETimeBound (axesAt δ) asyncGoal program w.1 w.junk ((105 + C₀ + C₁ + C₃ + K) * epochs δ w.1) := by
    intro r hr T hT
    by_cases hS : Small w.1
    · exact time_small hδ hS r hr T (epochs_fewer hT (Nat.mul_le_mul_right _ (by omega)))
    obtain ⟨hn, h2⟩ := big hS
    by_cases hs : ∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start)
    · exact (h0 δ hδ w hn ho h2 hs).2 r hr T (epochs_fewer hT (Nat.mul_le_mul_right _ (by omega)))
    have hT := epochs_fewer hT (Nat.mul_le_mul_right _ (by omega : C₁ + ((93 + (6 + K)) + C₃) ≤ 105 + C₀ + C₁ + C₃ + K))
    rw [add_mul, add_mul] at hT
    obtain ⟨T₁, e₁, hT⟩ := epochs_add _ hT
    obtain ⟨T₂, e₂, e₃⟩ := epochs_add _ hT
    obtain ⟨s, sT, α, c, hE⟩ := h1 δ hδ w hn h2 r hr hs T₁ e₁
    obtain ⟨Y, hY⟩ := soon_of_any_at hδ hn ho h2 (h hn h2) r hr α c s hE T₂ (epochs_earlier sT e₂)
    exact h3 δ hδ w hn ho h2 r hr α c Y s T₂ hE.framed hY hE.size T e₃
  exact ⟨solves_of_time key, key⟩

/-- **Every odd team separates under our program, if `LooseAny` holds**: a height near the old row, as in `held_low`, is enough. -/
theorem separates_of_any (h : LooseAny) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, Odd w.1.n →
    (modelAt δ).Solves program w ∧ ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1) := by
  obtain ⟨K, h⟩ := h
  obtain ⟨C, h'⟩ := separates_of_any_at
  exact ⟨C + K, fun δ hδ w ho => h' K δ hδ w ho fun hn h2 => h δ hδ w hn ho h2⟩

end runs

end SevenOddExact

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
