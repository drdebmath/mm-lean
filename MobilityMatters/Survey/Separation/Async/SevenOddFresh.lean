module

public import MobilityMatters.Survey.Separation.Async.SevenOddEqual

/-!
# Seventh revision, odd teams, two colours: the leader with the colour of the called follower, and what is left of `LooseAny`

One wrong call is pending: a follower `a` has a target below its right row, all other robots rest, and the leader is at a place of a service.  `SevenOddEqual.pair` ends such a run if the
leader does **not** have the colour of `a`; `SevenOddExact.held_mate` ends it if the leader has this colour and the target is **more than** `1/4` below the row.  This file proves the case
between them and reduces `SevenOddExact.LooseAny` to the states that are left.

**Results.**

* `mate`: two colours, any odd `n ≥ 5`, the leader has the colour of `a`, the target of `a` anywhere below its right row and not below the lowest row.  Within `time n (δ / α)` epochs the
  start is over or all robots rest, near the old row.  Here `time n ρ = 14 + 6 (n (⌊5 / (4 ρ)⌋ + 4) + 1)`.
* `called`: the same for **any** colour of the leader, from any time of a frame (the state `Called`), near some height.  Together with `SevenOddShort.pending` and `SevenOddEqual.pending`.
* `loose_iff`: `LooseAny` holds if and only if `LooseLeft` and `LooseMany` hold.  `LooseLeft` is `LooseAny` for two colours and only for runs that are never `Called` in the time allowed;
  by `called_or_left` they are always in one of the states `Left`.  `LooseMany` is `LooseAny` for three colours or more.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision
(`RevisedSeven`), not the program of the paper.  The states, the counting argument and the numbers of epochs are ours and are not in the paper.

## Why

The leader and `a` have the first rank.  The followers of the last rank rest on the lowest row for ever, and they fix the level `v` of every view, as in `SevenOddExact.Ws`.  So only followers
of the first rank get new targets.

* If one of them gets a target more than `1/4` below its row, this is the state `Ws` for that follower (`deep`), and `SevenOddExact.ws_short` ends the run in eight epochs.
* Until then all their places and targets are at most `1/4` below the row (`Sh`).  A follower gets a target **down only while the leader is not at `(0, v - 3/2)`**, the row of its colour on the
  middle column, and a target **up only while it is there** (`Sh.newt`).
* The leader is there in **one stretch of time**.  It comes to this place only with this place as its target (`Sh.enter`).  There it stays, or goes straight sideways (`Sh.lead_mid`).  Once beside
  the column at this height it is too low for a good view, so it goes outwards for ever (`Gone`, `Sh.lead_gone`).
* So the new targets go down, then up, then down.  In each stretch `SevenOddShort.count` bounds the epochs (`sh_short`).

The state `Ws` asks for a target of `a` more than `1/4` below the row.  `Sh` uses the lemmas about `Ws` with the target of `a` replaced (`tilt`): apart from the bounds on this target they do not depend on it.

## Status

`Fix` is: odd `n ≥ 5`, two colours or more, no colour occurs once, a frame, `l` leads.  "A *Look*" is one with no complete break.

| statement | status | hypotheses |
|---|---|---|
| `deep` | PROVED | exactly two colours, `Ws` with the target of `a` replaced, targets of the first rank between `v - 11/4` and `v - 3/2`, a follower `d` of the first rank with its target below `v - 7/4` |
| `Sh.settled`, `Sh.newt`, `Sh.foll`, `Sh.lead`, `Sh.lead_mid`, `Sh.lead_gone` | PROVED | `Sh`, `Fix`; a complete break for `settled`; else a *Look*, of a robot at rest for `foll` and `lead`; `0 < ρ` for `newt`, `foll`, `lead_mid`; the leader on its row for `lead_mid`; `Gone` for `lead_gone` |
| `Sh.move`, `Sh.enter`, `Mid.move`, `Gone.move` | PROVED | a move; `Sh`, `Fix` for the first two |
| `sh_of` | PROVED | `Fix`, `SevenOddPending.Pe`, `Served`, exactly two colours, `a` and `l` of the first rank, target of `a` at most `1/4` below its row |
| `sh_short` | PROVED | `Going` (admitted run, odd `n ≥ 5`, two colours or more, a frame and a leader from `s` on), `Sh` at `s`, the leader not on its row; no state `Sh` or `Ws` up to `T` is at rest or a complete break |
| `mate` | PROVED | `0 < δ`, admitted run, odd `n ≥ 5`, exactly two colours, the leader has the colour of `a`, a frame at `s`, `l` leads, the places of a service under `v`, `v ≤ ρ ≤ v + 1/4`, all but `a ≠ l` rest, lowest row `≤` target of `a` `≤` its place, target below its right row, `time n (δ / α)` epochs from `s` |
| `called` | PROVED | `0 < δ`, admitted run, odd `n ≥ 5`, exactly two colours, a frame at `s`, `l` leads, `Called` at `s`, `SevenOddEqual.time n (δ / α)` epochs from `s` |
| `called_or_left` | PROVED | none |
| `loose_iff` | PROVED | none |
| `separates_of_left` | PROVED (CONDITIONAL: `LooseLeft`, `LooseMany`) | |
| `LooseLeft` | STATED ONLY | |
| `LooseMany` (three colours or more) | STATED ONLY | |
| rule W: after an `Entry`, no state with the leader at home, all followers on their rows, and both followers of one colour with old targets more than `1/4` below | OPEN; searched, see below; no attempt at a proof here | |
| `SevenOddExact.LooseAny`, `SevenOddHeld.LooseEnds` | OPEN | |

Limits.  "All robots rest" is said of one moment.  `Left` lists every state that is not `Called`; it is not claimed that a run after an entry reaches each kind.  `LooseLeft` speaks of whole
stretches of a run in these states, and nothing here says how long such a stretch can be.  Even teams are not treated.

## Search from an entry (evidence, not a proof)

The C++ port of the rules used for `SevenOddSingle` and `SevenOddShort` (long double, tolerance `1e-11`, **not exact arithmetic**; the least move `δ` is not enforced) was run from entry states: all followers on one level at
rest, the leader between `2/5` and `1/2` on its way to the middle column.  At every place of a service the followers with a target below their right row were counted.  Each line took 90 CPU-seconds.  The
table gives the number of runs by the largest such count.

| `n`, colours, seed | runs | no service | none below | one | two | three | two or more targets more than `1/4` below |
|---|---|---|---|---|---|---|---|
| 5, 2, 1 | 3097307 | 2431076 | 665765 | 466 | 0 | 0 | 0 |
| 5, 2, 2 | 3070870 | 2411471 | 658953 | 444 | 1 | 1 | 0 |
| 7, 2, 1 | 1416133 | 1179953 | 236161 | 19 | 0 | 0 | 0 |
| 7, 2, 2 | 1414119 | 1177249 | 236855 | 15 | 0 | 0 | 0 |

In the states printed for the runs with two or three, one target was that of a wrong call and the others were last signals, `1/4` below.  Two more runs of the program (`n = 5` and `n = 7`, seed 3, 90 CPU-seconds each), in
which most walks go on from stored states of earlier walks, also gave no service with two targets more than `1/4` below.  So the state of rule W was not found.  A few runs were cut off after 300 steps.

Import closure: 127 library modules.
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

namespace SevenOddFresh

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv offs_mid)
open SevenSpanMid (rr row_eq rr_one Mv)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix lead_see)
open SevenOddPending (Pe Served)
open SevenOddExact (Go Ws)
open SevenOddShort (goal ends dnc upc cap dnc_lt upc_lt dnc_le upc_le)

/-! ## The state while no target of the first rank is more than `1/4` below its row -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a d : Fin n} {z : ℝ × ℝ} {v ρ : ℝ}

/-- The targets `y`, with the target of `a` put on the lowest row for the level `v`. -/
def tilt (y : Fin n → ℝ × ℝ) (a : Fin n) (v : ℝ) : Fin n → ℝ × ℝ := Function.update y a ((y a).1, v - 5 / 2)

theorem tilt_ne (h : j ≠ a) : tilt y a v j = y j := Function.update_of_ne h _ _

theorem tilt_self : tilt y a v a = ((y a).1, v - 5 / 2) := Function.update_self _ _ _

theorem tilt_fix (C : Fix col x y e l) : Fix col x (tilt y a v) e l :=
  ⟨C.ho, C.hn, C.h2, C.tw, C.hc, fun j => by
    by_cases h : j = a
    · rw [h, tilt_self]; exact C.hy a
    · rw [tilt_ne h]; exact C.hy j, C.hl⟩

/-- **Two colours, the leader has the colour of `a`, and no follower of the first rank has a place or a target more than `1/4` below its row.**  The followers of the last
rank rest, and the leader is where `SevenOddExact.Ws` allows it: `w` is the state `Ws` with another target of `a`. -/
structure Sh (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop where
  k2 : (palette col).card = 2
  w : Ws col x (tilt y a v) l v a
  sh : ∀ j, j ≠ l → rr col j = 1 → (v - 7 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v - 3 / 2) ∧ v - 7 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - 3 / 2

theorem two_or (hκ : (palette col).card = 2) (j : Fin n) : rr col j = 1 ∨ rr col j = 2 := by
  have h1 : 1 ≤ rr col j := rk_pos (mem_palette col j)
  have h3 : rr col j ≤ 2 := by rw [← hκ]; exact rk_le _ _
  omega

theorem cast_two (hκ : (palette col).card = 2) : (((palette col).card : ℕ) : ℝ) = 2 := by rw [hκ]; norm_num

/-- **A follower of the first rank with a target more than `1/4` below its row** gives the state `Ws` for this follower. -/
theorem deep (hκ : (palette col).card = 2) (W : Ws col x (tilt y a v) l v a)
    (hr : ∀ j, j ≠ l → rr col j = 1 → v - 11 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - 3 / 2) (hd : d ≠ l) (rd : rr col d = 1) (h : (y d).2 < v - 7 / 4) :
    Ws col x y l v d := by
  have hk := cast_two hκ
  have hl : y l = tilt y a v l := (tilt_ne W.al.symm).symm
  have low : ∀ j, j ≠ l → rr col j = 2 → y j = x j ∧ (x j).2 = v - 5 / 2 := fun j j1 j2 => by
    have hja : j ≠ a := fun h' => by have := W.ra; rw [← h', j2] at this; omega
    obtain ⟨h1, h3⟩ := W.dn j j1 (by rw [j2, hκ])
    rw [tilt_ne hja] at h1
    rw [hk] at h3
    exact ⟨h1, by linarith⟩
  refine ⟨hd, by rw [rd, hκ], W.rl, fun j j1 j2 => ?_, W.fx, fun j hj => ?_, by rw [hk]; linarith, W.xl, by rw [hl]; exact W.yl, by rw [hl]; exact W.hh, ?_⟩
  · rw [hκ] at j2
    obtain ⟨h1, h3⟩ := low j j1 j2
    exact ⟨h1, by rw [hk]; linarith⟩
  · rw [hk]
    rcases two_or hκ j with g | g
    · have := hr j hj g
      rw [g]; push_cast; constructor <;> linarith [this.1, this.2]
    · obtain ⟨h1, h3⟩ := low j hj g
      rw [h1, h3, g]; push_cast; constructor <;> linarith
  · have := W.ld
    unfold Go SevenOddExact.Hm at this ⊢
    rw [hl]; exact this

/-- The leader is on the middle column, on the row of its colour. -/
def Bp (x : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop := x l = (0, v - 3 / 2)

/-- **The leader is on its row** and rests, or it has a target straight beside this place. -/
def Mid (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop := Bp x l v ∧ (y l = x l ∨ ((y l).1 ≠ 0 ∧ (y l).2 = (x l).2))

/-- **The leader has left its row**: it is beside the middle column, not above this row, and goes outwards. -/
def Gone (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop :=
  (x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x ∧ (x l).2 ≤ v - 3 / 2 ∧ (y l).2 ≤ v - 3 / 2

theorem Gone.not_bp (h : Gone x y l v) : ¬ Bp x l v := fun h' => h.1 (by rw [h'])

theorem Gone.move (h : Gone x y l v) (H : Mv x y x') : Gone x' y l v := by
  obtain ⟨h0, o, h1, h3⟩ := h
  obtain ⟨β, b0, b1, hβ⟩ := H l
  have hm := o.move b0 b1
  rw [← hβ] at hm
  exact ⟨fun h' => by have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this, hm.mono fun j hj => hj.elim, H.le h1 h3, h3⟩

theorem Mid.move (h : Mid x y l v) (H : Mv x y x') : Mid x' y l v ∨ Gone x' y l v := by
  obtain ⟨hB, h⟩ := h
  rcases h with h | ⟨h1, h3⟩
  · left; unfold Mid Bp; rw [H.fix h]; exact ⟨hB, .inl h⟩
  have x0 : (x l).1 = 0 := by rw [hB]
  have x2 : (x l).2 = v - 3 / 2 := by rw [hB]
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have e1 : (x' l).1 = β * (y l).1 := by
    have : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
    rw [this, x0]; ring
  have e2 : (x' l).2 = (x l).2 := by
    have : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
    rw [this, h3]; ring
  by_cases h0 : (x' l).1 = 0
  · left
    have ex : x' l = x l := Prod.ext (h0.trans x0.symm) e2
    unfold Mid Bp; rw [ex]; exact ⟨hB, .inr ⟨h1, h3⟩⟩
  · right
    have hG : Go x y l := .inr ⟨x0, .inr h3.le⟩
    exact ⟨h0, ((hG.move H).resolve_right fun h => h0 h.1).2, by rw [e2, x2], by rw [h3, x2]⟩

namespace Sh

variable (I : Sh col x y l v a) (C : Fix col x y e l)
include I

theorem rl : rr col l = 1 := (two_or I.k2 l).resolve_right fun h => by have := I.w.rl; rw [h, I.k2] at this; exact lt_irrefl _ this

theorem ra : rr col a = 1 := by have := I.w.ra; rw [I.k2] at this; omega

theorem tl : tilt y a v l = y l := tilt_ne I.w.al.symm

/-- A resting follower of the last rank. -/
theorem dn (hj : j ≠ l) (rj : rr col j = 2) : y j = x j ∧ (x j).2 = v - 5 / 2 := by
  have hja : j ≠ a := fun h => by have := I.ra; rw [← h, rj] at this; omega
  obtain ⟨h1, h3⟩ := I.w.dn j hj (by rw [rj, I.k2])
  rw [tilt_ne hja] at h1
  rw [cast_two I.k2] at h3
  exact ⟨h1, by linarith⟩

theorem ht (hj : j ≠ l) : (v - 11 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v - 3 / 2) ∧ v - 11 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - 3 / 2 := by
  rcases two_or I.k2 j with g | g
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := I.sh j hj g
    exact ⟨⟨by linarith, h2⟩, by linarith, h4⟩
  · obtain ⟨h1, h3⟩ := I.dn hj g
    rw [h1, h3]; constructor <;> constructor <;> linarith

/-- Inside `2/5` the leader is not below its row. -/
theorem high (h : |(x l).1| < 2 / 5) : v - 3 / 2 ≤ (x l).2 ∧ v - 3 / 2 ≤ (y l).2 := by
  have := I.w.high h
  rw [I.tl, cast_two I.k2] at this
  constructor <;> linarith [this.1, this.2]

theorem lx : v - 35 / 4 ≤ (x l).2 ∧ (x l).2 ≤ v := by
  have := I.w.xl
  rw [cast_two I.k2] at this
  exact ⟨by linarith [this.1], this.2⟩

theorem ly : v - 35 / 4 ≤ (y l).2 ∧ (y l).2 ≤ v := by
  have := I.w.yl
  rw [cast_two I.k2, I.tl] at this
  exact ⟨by linarith [this.1], this.2⟩

include C

/-- A complete break is settled. -/
theorem settled (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  have S := I.w.settled (tilt_fix C) h
  intro b l' hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := S b l' hb
  obtain ⟨-, rfl⟩ := C.ld hb
  rw [I.tl] at h2
  refine ⟨⟨h1, h2⟩, fun f hf => ⟨(h3 f hf).1, ?_⟩⟩
  have h4 := (h3 f hf).2
  by_cases hfa : f = a
  · subst hfa
    rw [tilt_self] at h4
    have := (I.sh f I.w.al I.ra).2.1
    simp only at h4; linarith
  · rwa [tilt_ne hfa] at h4

/-- **The new target of a follower of the first rank**: none; or down, while the leader is not on its row; or up, while the leader is there.  It is at least `ρ` away or one of
the four heights `ends`. -/
theorem newt (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (ri : rr col i = 1) (hρ : 0 < ρ) (hT : Turn col x i ρ z) :
    z = x i ∨ ((z.2 < (x i).2 ∧ v - 5 / 2 ≤ z.2 ∧ (z.2 ∈ ends v ∨ ρ ≤ (x i).2 - z.2) ∧ ¬ Bp x l v) ∨
      ((x i).2 < z.2 ∧ z.2 ≤ v - 3 / 2 ∧ (z.2 ∈ ends v ∨ ρ ≤ z.2 - (x i).2) ∧ Bp x l v)) := by
  by_cases hz : z = x i
  · exact .inl hz
  right
  have C₀ : Fix col x (tilt y a v) e l := tilt_fix C
  obtain ⟨⟨x1, x2⟩, -⟩ := I.sh i hi ri
  have hL : Look col x i z := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  have far : ∀ {p : ℝ}, 0 ≤ p → ρ ^ 2 ≤ p ^ 2 → ρ ≤ p := fun h h' => (sq_le_sq₀ hρ.le h).1 h'
  have one : ∀ {M : ℝ} {k : ℕ}, M = v - 1 / 2 → 1 ≤ k → k ≤ (palette col).card → (M - k - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ M - k) → k = 1 := by
    intro M k hM k1 k2 ⟨o1, o2⟩
    rw [I.k2] at k2
    by_contra hne
    have : k = 2 := by omega
    rw [this] at o2; push_cast at o2; linarith
  rcases goal C hi hW hT hz with ⟨h0, M, k, k1, k2, hP, hown, -, hd⟩ | ⟨h0, Ξ, k, k1, k2, hs, hd⟩
  · have hM := I.w.pin C₀ hi hP
    have hk := one hM k1 k2 hown
    obtain ⟨M', k', h⟩ := (SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    have hM' := I.w.pin C₀ hi h.pat
    have hk' := one hM' h.k1 h.k2 h.own
    have hz2 : z.2 ≠ (x i).2 := fun h' => hz (Prod.ext h.side h')
    obtain ⟨M'', k'', q1, q2, q3, hP'', hup, -⟩ := SevenOddMate.last_place C.ho C.hn C.hc C.hl h0 hi hW hL hz2
    have hM'' := I.w.pin C₀ hi hP''
    have hk'' := one hM'' q1 q2 q3
    obtain ⟨n1, n2⟩ := h.new
    rw [hM', hk'] at n1 n2
    push_cast at n1 n2
    have hmem : z.2 ∈ ends v ∨ ρ ^ 2 ≤ (z.2 - (x i).2) ^ 2 := by
      rw [← or_assoc] at hd
      refine hd.imp_left fun hd => ?_
      rw [hM, hk] at hd
      push_cast at hd
      unfold ends
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hd with hd | hd
      · exact .inl (by linarith)
      · exact .inr (.inl (by linarith))
    rcases lt_or_gt_of_ne hz2 with g | g
    · refine .inl ⟨g, by linarith, hmem.imp_right fun h' => far (by linarith) (by nlinarith [h']), fun hB => ?_⟩
      have hB : (x l).2 = v - 3 / 2 := by rw [hB]
      obtain ⟨-, -, -, h4⟩ := h.down g
      rw [hM', hk'] at h4
      rcases h4 with h4 | ⟨k₀, -, a2, a3⟩
      · linarith
      · have : ((k₀ : ℕ) : ℝ) = 1 := by linarith
        exact a2 (by exact_mod_cast this)
    · refine .inr ⟨g, by linarith, hmem.imp_right fun h' => far (by linarith) h', Prod.ext h0 ?_⟩
      have := (hup g).2 (by rw [hk'', I.rl])
      rw [hM'', hk''] at this
      push_cast at this
      show (x l).2 = v - 3 / 2
      linarith
  · obtain ⟨Ξ', k', p1, p2, p3, hG, r1, r2, z1, z2, z3⟩ := (SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    obtain ⟨-, d2, -, -, d5⟩ := C.facts hi p1 p2 p3
    have hh := (I.w.high (by linarith)).1
    have hv : Ξ' = v := I.w.level C₀ hG (by linarith)
    obtain ⟨-, ek⟩ := C.dec hi hi k1 k2 p1 p2 hs p3
    have eΞ : Ξ = Ξ' := by
      rw [ek] at hs
      have := congrArg Prod.snd (hs.symm.trans p3)
      unfold sig at this; simp only at this; linarith
    rw [eΞ, hv, ek] at hd
    rw [hv] at z2
    have hlt : z.2 < (x i).2 := lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)
    have hk : k' = 2 := by
      rw [I.k2] at p2
      by_contra hne
      have : k' = 1 := by omega
      rw [this] at z2; unfold row at z2; push_cast at z2; linarith
    rw [hk] at hd z2
    unfold row at hd z2
    push_cast at hd z2
    refine .inl ⟨hlt, by linarith, ?_, fun hB => h0 (by rw [hB])⟩
    rcases hd with hd | hd
    · left
      unfold ends
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact .inr (.inr (.inl (by linarith)))
    · exact .inr (far (by linarith) (by nlinarith [hd]))

/-- **A move.** -/
theorem move (H : Mv x y x') (C' : Fix col x' y e l) : Sh col x' y l v a := by
  have hal := I.w.al
  set x₁ : Fin n → ℝ × ℝ := Function.update x' a (x a) with hx₁
  have u1 : ∀ {j}, j ≠ a → x₁ j = x' j := fun h => Function.update_of_ne h _ _
  have u2 : x₁ a = x a := Function.update_self _ _ _
  have H₁ : Mv x (tilt y a v) x₁ := fun j => by
    by_cases h : j = a
    · rw [h, u2]; exact ⟨0, le_rfl, zero_le_one, by unfold partWay; simp⟩
    · rw [u1 h, tilt_ne h]; exact H j
  have C₁ : Fix col x₁ (tilt y a v) e l := by
    refine ⟨C.ho, C.hn, C.h2, C.tw, fun j => ?_, (tilt_fix C).hy, ?_⟩
    · by_cases h : j = a
      · rw [h, u2]; exact C.hc a
      · rw [u1 h]; exact C'.hc j
    · have := C'.hl
      unfold Leads at this ⊢
      rw [u1 hal.symm]; exact this
  have W := I.w.move (tilt_fix C) H₁ C₁
  have sh : ∀ j, j ≠ l → rr col j = 1 → (v - 7 / 4 ≤ (x' j).2 ∧ (x' j).2 ≤ v - 3 / 2) ∧ v - 7 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - 3 / 2 := fun j h1 h3 => by
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := I.sh j h1 h3
    exact ⟨⟨H.ge g1 g3, H.le g2 g4⟩, g3, g4⟩
  have el : x₁ l = x' l := u1 hal.symm
  have hk := cast_two I.k2
  refine ⟨I.k2, ⟨hal, W.ra, W.rl, fun j j1 j2 => ?_, fun j hj => ?_, W.fy, W.ya, by rw [← el]; exact W.xl, W.yl, by rw [← el]; exact W.hh, ?_⟩, sh⟩
  · have hja : j ≠ a := fun h => by have := W.ra; rw [← h, j2] at this; omega
    have := W.dn j j1 j2
    rwa [u1 hja] at this
  · by_cases h : j = a
    · obtain ⟨⟨g1, g2⟩, -⟩ := sh a hal I.ra
      rw [h, hk, I.ra]; push_cast; constructor <;> linarith
    · have := W.fx j hj
      rwa [u1 h] at this
  · have sg : ∀ {q}, q ≠ l → signalFor col x₁ 0 v q = signalFor col x' 0 v q := fun hq => by
      unfold signalFor; rw [C₁.same (e := e) (y' := y) C' hq]
    rcases W.ld with (⟨h0, o⟩ | h) | ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩
    · rw [el] at h0 o
      exact .inl (.inl ⟨h0, o.mono fun j hj => hj.elim⟩)
    · rw [el] at h; exact .inl (.inr h)
    · rw [sg hq] at p1 p2; rw [el] at p1
      exact .inr ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩

/-- **A follower looks**: the state stays, or a target of the first rank is more than `1/4` below its row. -/
theorem foll (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hρ : 0 < ρ)
    (C' : Fix col x y' e l) (hT : Turn col x i ρ (y' i)) : (Sh col x y' l v a ∨ ∃ d, Ws col x y' l v d) ∧ (rr col i = 2 → y' i = x i) := by
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  have W : Ws col x (tilt y' a v) l v a := by
    by_cases hia : i = a
    · have : tilt y' a v = tilt y a v := funext fun j => by
        by_cases h : j = a
        · rw [h, tilt_self, tilt_self, C'.yx I.w.al, C.yx I.w.al]
        · rw [tilt_ne h, tilt_ne h, hy j fun h' => h (h'.trans hia)]
      rw [this]; exact I.w
    · refine (I.w.foll_look (tilt_fix C) hW hi (by rw [tilt_ne hia]; exact hyi) (fun j hj => ?_) (by rw [tilt_ne hia]; exact hL)).1
      by_cases h : j = a
      · rw [h, tilt_self, tilt_self, hy a fun h' => hia h'.symm]
      · rw [tilt_ne h, tilt_ne h, hy j hj]
  have r2 : rr col i = 2 → y' i = x i := fun g => by
    have hia : i ≠ a := fun h => by have := I.ra; rw [← h, g] at this; omega
    have := (W.dn i hi (by rw [g, I.k2])).1
    rwa [tilt_ne hia] at this
  refine ⟨?_, r2⟩
  rcases two_or I.k2 i with g | g
  · obtain ⟨⟨x1, x2⟩, -⟩ := I.sh i hi g
    have hr : v - 5 / 2 ≤ (y' i).2 ∧ (y' i).2 ≤ v - 3 / 2 := by
      rcases I.newt C hW hi g hρ hT with h | ⟨h1, h3, -⟩ | ⟨h1, h3, -⟩
      · rw [h]; constructor <;> linarith
      · constructor <;> linarith
      · constructor <;> linarith
    by_cases hd : (y' i).2 < v - 7 / 4
    · refine .inr ⟨i, deep I.k2 W (fun j j1 j2 => ?_) hi g hd⟩
      by_cases h : j = i
      · rw [h]; exact ⟨by linarith [hr.1], hr.2⟩
      · rw [hy j h]; exact (I.ht j1).2
    · refine .inl ⟨I.k2, W, fun j j1 j2 => ?_⟩
      by_cases h : j = i
      · rw [h]; exact ⟨⟨x1, x2⟩, not_lt.1 hd, hr.2⟩
      · rw [hy j h]; exact I.sh j j1 j2
  · refine .inl ⟨I.k2, W, fun j j1 j2 => ?_⟩
    rw [hy j fun h => by rw [h, g] at j2; omega]; exact I.sh j j1 j2

/-- **The leader looks.** -/
theorem lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) :
    Sh col x y' l v a := by
  have hal := I.w.al
  have e2 : tilt y' a v l = y' l := tilt_ne hal.symm
  have hy₀ : ∀ j, j ≠ l → tilt y' a v j = tilt y a v j := fun j hj => by
    by_cases h : j = a
    · rw [h, tilt_self, tilt_self, hy a hal]
    · rw [tilt_ne h, tilt_ne h, hy j hj]
  have W : Ws col x (tilt y' a v) l v a := by
    by_cases h0 : (x l).1 = 0
    · refine I.w.mid_step (tilt_fix C) hy₀ h0 ?_
      rw [e2]
      obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
      exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
    · exact (I.w.off_step (ρ := ρ) (tilt_fix C) hW (by rw [I.tl]; exact hyl) hy₀ h0 (by rw [e2]; exact hT)).1
  exact ⟨I.k2, W, fun j j1 j2 => by rw [hy j j1]; exact I.sh j j1 j2⟩

/-- **The leader looks on its row**: it stays, or it goes straight sideways. -/
theorem lead_mid (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hρ : 0 < ρ) (hB : Bp x l v) (hT : Turn col x l ρ z) :
    z = x l ∨ (z.1 ≠ 0 ∧ z.2 = (x l).2) := by
  have h0 : (x l).1 = 0 := by rw [hB]
  have hx : (x l).2 = v - 3 / 2 := by rw [hB]
  have C₀ : Fix col x (tilt y a v) e l := tilt_fix C
  have hk := cast_two I.k2
  obtain ⟨f, f1, -, f3, f4⟩ := I.w.low C₀ l
  rw [hk] at f4
  -- the old targets play no part in a *Look*
  set y₁ : Fin n → ℝ × ℝ := fun j => ((x j).1, (x j).2 + 1) with hy₁
  have hne : y₁ ≠ x := fun h => by
    have := congrArg Prod.snd (congrFun h l)
    simp only [hy₁] at this; linarith
  have K : SevenSpanMid.Ctx col x y₁ e l := ⟨C.ho, C.hn, C.h2, C.tw, C.hc, C.hl, hW, fun h => absurd h hne, fun h => absurd h hne⟩
  rcases SevenOddPattern.lead_look K h0 hρ hT with ⟨-, h | ⟨-, -, h⟩⟩ | ⟨hS, h⟩
  · exact .inr h
  · linarith [h f f1]
  left
  rcases SevenOddPattern.seen_col C.ho C.hn C.tw C.hc C.hl h0 hS with ⟨M, b, hV⟩ | hG
  · have hM : M = v - 1 / 2 := I.w.pin C₀ I.w.al (hV.pat.mono fun j hj => hj.1)
    obtain ⟨z1, z2, z3, z4⟩ := h M b hV
    have b1 : 1 ≤ rk (palette col) b := rk_pos hV.mem
    have b2 : rk (palette col) b ≤ 2 := by rw [← I.k2]; exact rk_le _ _
    have : rk (palette col) b = 1 ∨ rk (palette col) b = 2 := by omega
    rcases this with hb | hb
    · refine Prod.ext (z1.trans h0.symm) (le_antisymm z3 ?_)
      rw [hb, hM] at z2; push_cast at z2; linarith
    · refine z4 fun g hg hgb => ?_
      have rg : rr col g = 2 := by unfold rr; rw [hgb]; exact hb
      rw [(I.dn hg rg).2, hM, hb]; push_cast; intro h'; linarith
  · exfalso
    have := hG f f1
    simp only [SevenSpanMid.Gd, row_eq] at this
    rw [f3, hk, f4, hx] at this
    rcases this with h | h <;> linarith

omit C in
/-- **How the leader comes to its row**: with this place as its target. -/
theorem enter (C : Fix col x y e l) (H : Mv x y x') (hB : ¬ Bp x l v) (hB' : Bp x' l v) : Mid x' y l v := by
  have e1' : (x' l).1 = 0 := by rw [hB']
  have e2' : (x' l).2 = v - 3 / 2 := by rw [hB']
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  have ld := I.w.ld
  unfold Go SevenOddExact.Hm at ld
  rw [I.tl] at ld
  rcases ld with (⟨h0, o⟩ | ⟨h0, -⟩) | ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩
  · exfalso
    have := (o.move b0 b1).side
    rw [← hβ, e1', zero_mul] at this
    exact lt_irrefl _ this
  · obtain ⟨g1, g2⟩ := I.high (by rw [h0, abs_zero]; norm_num)
    have g3 : v - 3 / 2 < (x l).2 := lt_of_le_of_ne g1 fun h => hB (Prod.ext h0 h.symm)
    have hb : β = 1 := by
      by_contra hne
      have hb : 0 < 1 - β := by linarith [lt_of_le_of_ne b1 hne]
      nlinarith [mul_pos hb (sub_pos.2 g3), mul_nonneg b0 (sub_nonneg.2 g2)]
    have ex : x' l = y l := by rw [hβ, hb]; unfold partWay; ext <;> simp
    exact ⟨hB', .inl ex.symm⟩
  · exfalso
    have r1 := (C.ray hq (t0.trans t1) t2 p1).2.1
    have r2 := (C.ray hq t0 (t1.trans t2) p2).2.1
    linarith [H.ge r1 r2]

/-- **A leader that has left its row does not come back.** -/
theorem lead_gone (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hG : Gone x y l v) (hT : Turn col x l ρ (y' l)) : Gone x y' l v := by
  obtain ⟨h0, -, h1, -⟩ := hG
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, hV, -⟩ | K | ⟨hS, -⟩
  · exfalso
    obtain ⟨f, f1, -, f3, f4⟩ := I.w.low (tilt_fix C) l
    rw [cast_two I.k2] at f4
    have := (I.sh a I.w.al I.ra).1.1
    linarith [hV f f1, hV a I.w.al]
  · exact ⟨h0, (K.out h0).mono fun j hj => hj.elim, h1, K.le.trans h1⟩
  · exfalso
    obtain ⟨-, q, hq, t, t0, t1, ht⟩ := I.w.snd_off (tilt_fix C) h0 hS
    linarith [(C.ray hq t0 t1 ht).2.1]

end Sh

/-- **From `Served` to the state `Sh`**, `a` on its right row or at most `1/4` below it. -/
theorem sh_of {θ : ℝ} (C : Fix col x y e l) (I : Pe col x y l v a θ) (hS : Served col x y l v a) (hκ : (palette col).card = 2) (ra : rr col a = 1)
    (rl : rr col l = 1) (ha : v - 7 / 4 ≤ (y a).2) : Sh col x y l v a ∧ ¬ Bp x l v := by
  obtain ⟨h0, hD, hle⟩ := hS
  have hk := cast_two hκ
  rw [row_eq, ra] at hle
  push_cast at hle
  obtain ⟨j, j1, j2, -⟩ := SevenSpanOdd.fourth C.hn l a a
  obtain ⟨d1, d3⟩ := I.dp ⟨j, ⟨j1, j2⟩, .inl (hD j j1 j2)⟩ (by rw [h0, abs_zero]; norm_num)
  have hya := (I.ba.fo a I.al).2.1
  have lo : ∀ j, j ≠ l → j ≠ a → y j = x j ∧ (x j).2 = v - rr col j - 1 / 2 := fun j j1 j2 => by
    have := hD j j1 j2
    exact ⟨this.1, by rw [this.2, row_eq]⟩
  have tl : tilt y a v l = y l := tilt_ne I.al.symm
  have xl := I.ba.xl
  have yl := I.ba.yl
  rw [hk] at xl yl
  refine ⟨⟨hκ, ⟨I.al, by rw [ra, hκ], by rw [rl, hκ]; norm_num, fun j j1 j2 => ?_, fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, fun _ => .inl ?_, .inl (.inr ⟨h0, ?_⟩)⟩,
    fun j j1 j2 => ?_⟩, fun h => ?_⟩
  · have hja : j ≠ a := fun h => by rw [h, ra, hκ] at j2; omega
    obtain ⟨h1, h3⟩ := lo j j1 hja
    rw [tilt_ne hja]
    exact ⟨h1, by rw [h3, j2]⟩
  · rw [hk]
    by_cases h : j = a
    · rw [h, ra]; push_cast; constructor <;> linarith
    · have := (lo j hj h).2
      rcases two_or hκ j with g | g <;> rw [g] at this ⊢ <;> push_cast at this ⊢ <;> constructor <;> linarith
  · rw [hk]
    by_cases h : j = a
    · rw [h, tilt_self, ra]; push_cast; constructor <;> linarith
    · have := (lo j hj h).2
      rw [tilt_ne h, (lo j hj h).1]
      rcases two_or hκ j with g | g <;> rw [g] at this ⊢ <;> push_cast at this ⊢ <;> constructor <;> linarith
  · rw [tilt_self, hk]; simp only; linarith
  · rw [hk]; exact ⟨by linarith, xl.2⟩
  · rw [hk, tl]; exact ⟨by linarith, yl.2⟩
  · rw [hk, tl]; constructor <;> linarith
  · rw [tl]
    rcases I.ld with ⟨h, -⟩ | ⟨q, hq, t, t', -, -, -, -, h1, -, -⟩ | ⟨-, h⟩
    · exact absurd h0 h
    · right
      have c4 := (C.facts (p := signalFor col x 0 v q) (Ξ := v) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl).2.2.2.1
      have e1 : (x l).1 = t * (signalFor col x 0 v q).1 := by rw [h1]; unfold onWay; simp only; ring
      have ht : t = 0 := by rw [h0] at e1; exact (mul_eq_zero.1 e1.symm).resolve_right c4
      have e2 : (x l).2 = v := by rw [h1, ht]; unfold onWay; simp
      rw [e2]; exact yl.2
    · exact h.imp_right le_of_eq
  · by_cases h : j = a
    · rw [h]; exact ⟨⟨by linarith, by linarith⟩, ha, by linarith⟩
    · obtain ⟨h1, h3⟩ := lo j j1 h
      rw [h1, h3, j2]; push_cast; constructor <;> constructor <;> linarith
  · have : (x l).2 = v - 3 / 2 := by rw [h]
    linarith

end states

/-! ## Counting the new targets, in three stretches of time -/

section runs

open SevenOddHeld (event Going)
open SevenOddEnter (Soon NearRow Held Entry rests_of_units near_of_close)
open SevenOddPending (PeAt ServedAt short keeps_pe start_pe)
open SevenOddExact (WsAt LooseAny ws_run ws_short)
open SevenOddShort (count)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ v : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l i j a : Fin w.1.n} {s T t t₁ : ℕ}

/-- The state at time `t` is `Sh`. -/
abbrev ShAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l a : Fin w.1.n) (t : ℕ) : Prop := Sh w.1.col (plc r α c t) (tgt r α c t) l v a

/-- **One event.** -/
theorem step (G : Going r α c v e l (fun j => j ≠ l) s T) (ht : s ≤ t) (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
    (I : ShAt r α c v l a t) : (ShAt r α c v l a (t + 1) ∨ ∃ d, WsAt r α c v l d (t + 1)) ∧
      (∀ i, i ≠ l → tgt r α c (t + 1) i = tgt r α c t i ∨
        (dnc (δ / α) v (tgt r α c (t + 1) i).2 < dnc (δ / α) v (tgt r α c t i).2 ∧ ¬ Bp (plc r α c t) l v) ∨
        (upc (δ / α) v (tgt r α c (t + 1) i).2 < upc (δ / α) v (tgt r α c t i).2 ∧ Bp (plc r α c t) l v)) ∧
      (Mid (plc r α c t) (tgt r α c t) l v →
        Mid (plc r α c (t + 1)) (tgt r α c (t + 1)) l v ∨ Gone (plc r α c (t + 1)) (tgt r α c (t + 1)) l v) ∧
      (Gone (plc r α c t) (tgt r α c t) l v → Gone (plc r α c (t + 1)) (tgt r α c (t + 1)) l v) ∧
      (¬ Bp (plc r α c t) l v → Bp (plc r α c (t + 1)) l v → Mid (plc r α c (t + 1)) (tgt r α c (t + 1)) l v) := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · unfold ShAt
    rw [h1] at C' ⊢
    exact ⟨.inl (I.move C h3 C'), fun _ _ => .inl rfl, fun h => h.move h3, fun h => h.move h3, fun h h' => I.enter C h3 h h'⟩
  · unfold ShAt WsAt
    rw [h3] at C' ⊢
    by_cases hi : i = l
    · subst hi
      refine ⟨.inl (I.lead C hW h1 h4 hT), fun j hj => .inl (h4 j hj), fun h => .inl ⟨h.1, I.lead_mid C hW hρ h.1 hT⟩, fun h => I.lead_gone C hW h hT,
        fun h h' => absurd h' h⟩
    · have hl := h4 l (Ne.symm hi)
      obtain ⟨g1, g2⟩ := I.foll C hW hi h1 h4 hρ C' hT
      refine ⟨g1, fun j hj => ?_, fun h => .inl ⟨h.1, by rw [hl]; exact h.2⟩, fun h => ⟨h.1, by rw [hl]; exact h.2.1, h.2.2.1, by rw [hl]; exact h.2.2.2⟩,
        fun h h' => absurd h' h⟩
      by_cases hji : j = i
      swap
      · exact .inl (h4 j hji)
      rw [hji, h1]
      rcases two_or I.k2 i with g | g
      · obtain ⟨⟨x1, x2⟩, -⟩ := I.sh i hi g
        rcases I.newt C hW hi g hρ hT with h | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩
        · exact .inl h
        · exact .inr (.inl ⟨dnc_lt hρ (by linarith) k1 k3, k4⟩)
        · exact .inr (.inr ⟨upc_lt hρ k2 k1 k3, k4⟩)
      · exact .inl (g2 g)

/-- The numbers at the beginning are at most `cap` each. -/
theorem sum_cap (G : Going r α c v e l (fun j => j ≠ l) s T) (I : ShAt r α c v l a t) (f : Fin w.1.n → ℝ → ℕ)
    (hf : ∀ i, f i = dnc (δ / α) v ∨ f i = upc (δ / α) v) : (∑ i, if i = l then 0 else f i (tgt r α c t i).2) ≤ w.1.n * cap (δ / α) := by
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  calc _ ≤ ∑ _i : Fin w.1.n, cap (δ / α) := Finset.sum_le_sum fun i _ => by
        by_cases hi : i = l
        · rw [ite_eq_left hi]; exact Nat.zero_le _
        rw [ite_eq_right hi]
        obtain ⟨-, h1, h3⟩ := I.ht hi
        rcases hf i with h | h <;> rw [h]
        · exact dnc_le hρ h3
        · exact upc_le hρ h1
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

section after

variable (G : Going r α c v e l (fun j => j ≠ l) s T)
  (H : ∀ t, s ≤ t → t ≤ T → (ShAt r α c v l a t ∨ ∃ d, WsAt r α c v l d t) →
    tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
include G H

/-- **From the state `Sh` such a run has fewer than `8 + 6 (n cap + 1)` epochs**: the followers get targets down, then up, then down. -/
theorem sh_short (I : ShAt r α c v l a s) (hB : ¬ Bp (plc r α c s) l v) (hE : r.EpochsBetween (8 + 6 * (w.1.n * cap (δ / α) + 1)) s T) : False := by
  set N := w.1.n * cap (δ / α) with hN
  obtain ⟨q₁, e1, hE⟩ := epochs_add (2 * (N + 1)) (b := 8 + 4 * (N + 1)) (epochs_fewer hE (by omega))
  obtain ⟨q₂, e2, hE⟩ := epochs_add (2 * (N + 1)) (b := 8 + 2 * (N + 1)) (epochs_fewer hE (by omega))
  obtain ⟨q₃, e3, e4⟩ := epochs_add (2 * (N + 1)) (b := 8) (epochs_fewer hE (by omega))
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have cut : ∀ {s₁ T₁ : ℕ}, s ≤ s₁ → T₁ ≤ T → Going r α c v e l (fun j => j ≠ l) s₁ T₁ := fun {s₁ T₁} h1 h3 =>
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun t ht => G.stay t (h1.trans ht), (G.fix h1).hl, G.crew, fun t t1 t2 B => G.goes t (h1.trans t1) (t2.trans h3) B⟩
  by_cases hd : ∃ t, s ≤ t ∧ t ≤ q₃ ∧ ∃ d, WsAt r α c v l d t
  · obtain ⟨t, t1, t2, d, W⟩ := hd
    exact ws_short (cut (T₁ := T) t1 le_rfl) (fun p p1 p2 W => H p (by omega) p2 (.inr ⟨d, W⟩)) W (epochs_earlier t2 e4)
  push Not at hd
  have at_ : ∀ {t}, s ≤ t → t ≤ q₃ → ShAt r α c v l a t := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => I
    | succ t h1 ih =>
      intro h3
      have J := ih (by omega)
      exact (step G h1 (H t h1 (by omega) (.inl J)).2 J).1.resolve_right fun ⟨d, W⟩ => hd (t + 1) (by omega) h3 d W
  have rest : ∀ t, s ≤ t → t ≤ q₃ → tgt r α c t ≠ plc r α c t := fun t t1 t2 => (H t t1 (by omega) (.inl (at_ t1 t2))).1
  have st := fun {t : ℕ} (t1 : s ≤ t) (t2 : t ≤ q₃) => step G t1 (H t t1 (by omega) (.inl (at_ t1 t2))).2 (at_ t1 t2)
  -- first stretch: the leader is not on its row
  have hx : ∃ t, s ≤ t ∧ t ≤ q₁ ∧ Bp (plc r α c t) l v := by
    by_contra hno
    push Not at hno
    refine count (cut (T₁ := q₁) le_rfl (by omega)) (fun p p1 p2 => rest p p1 (by omega)) (fun _ => dnc (δ / α) v) (fun p p1 p2 i hi => ?_) N s le_rfl
      (sum_cap G I _ fun _ => .inl rfl) e1
    rcases (st p1 (by omega)).2.1 i hi with h | h | h
    · exact .inl h
    · exact .inr h.1
    · exact absurd h.2 (hno p p1 p2.le)
  obtain ⟨t, ⟨t1, t2, tB⟩, hmin⟩ : ∃ t, (s ≤ t ∧ t ≤ q₁ ∧ Bp (plc r α c t) l v) ∧ ∀ p, p < t → ¬ (s ≤ p ∧ p ≤ q₁ ∧ Bp (plc r α c p) l v) :=
    ⟨Nat.find hx, Nat.find_spec hx, fun p => Nat.find_min hx⟩
  have hM : Mid (plc r α c t) (tgt r α c t) l v := by
    obtain ⟨p, rfl⟩ : ∃ p, t = p + 1 := ⟨t - 1, by
      have : t ≠ s := fun h => hB (by rw [← h]; exact tB)
      omega⟩
    have p1 : s ≤ p := by
      by_contra h
      have : p + 1 = s := by omega
      exact hB (by rw [← this]; exact tB)
    exact (st p1 (by omega)).2.2.2.2 (fun h => hmin p (by omega) ⟨p1, by omega, h⟩) tB
  -- second stretch: it is there
  have hy : ∃ p, t ≤ p ∧ p ≤ q₂ ∧ Gone (plc r α c p) (tgt r α c p) l v := by
    by_contra hno
    push Not at hno
    have on : ∀ p, t ≤ p → p ≤ q₂ → Mid (plc r α c p) (tgt r α c p) l v := fun p p1 => by
      induction p, p1 using Nat.le_induction with
      | base => exact fun _ => hM
      | succ p p1 ih => exact fun p2 => ((st (t := p) (by omega) (by omega)).2.2.1 (ih (by omega))).resolve_right (hno (p + 1) (by omega) p2)
    refine count (cut (T₁ := q₂) t1 (by omega)) (fun p p1 p2 => rest p (by omega) (by omega)) (fun _ => upc (δ / α) v) (fun p p1 p2 i hi => ?_) N t le_rfl
      (sum_cap G (at_ t1 (by omega)) _ fun _ => .inr rfl) (epochs_earlier t2 e2)
    rcases (st (t := p) (by omega) (by omega)).2.1 i hi with h | h | h
    · exact .inl h
    · exact absurd (on p p1 p2.le).1 h.2
    · exact .inr h.1
  -- third stretch: it has left
  obtain ⟨p, p1, p2, hG⟩ := hy
  have off : ∀ q, p ≤ q → q ≤ q₃ → Gone (plc r α c q) (tgt r α c q) l v := fun q h1 => by
    induction q, h1 using Nat.le_induction with
    | base => exact fun _ => hG
    | succ q h1 ih => exact fun h3 => (st (t := q) (by omega) (by omega)).2.2.2.1 (ih (by omega))
  refine count (cut (s₁ := p) (T₁ := q₃) (by omega) l4) (fun q h1 h3 => rest q (by omega) h3) (fun _ => dnc (δ / α) v) (fun q h1 h3 i hi => ?_) N p le_rfl
    (sum_cap G (at_ (t := p) (by omega) (by omega)) _ fun _ => .inl rfl) (epochs_earlier p2 e3)
  rcases (st (t := q) (by omega) (by omega)).2.1 i hi with h | h | h
  · exact .inl h
  · exact .inr h.1
  · exact absurd h.2 (off q h1 h3.le).not_bp

end after

/-- The number of epochs for `n` robots and `ρ = δ / α`; `cap ρ = ⌊5 / (4 ρ)⌋ + 4`. -/
def time (n : ℕ) (ρ : ℝ) : ℕ := 14 + 6 * (n * cap ρ + 1)

/-- A state near the level `v` of a start that is not over soon is not at rest and no complete break. -/
theorem goes_of (ho : Odd w.1.n) (hα : 0 < α) (hκ : (palette w.1.col).card = 2) (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hno : ¬ Soon r α c (ρ * α) s T) {q : ℕ} (q1 : s ≤ q)
    (q2 : q ≤ T) (hb : ∀ i, (v - 35 / 4 ≤ (plc r α c q i).2 ∧ (plc r α c q i).2 ≤ v) ∧ v - 35 / 4 ≤ (tgt r α c q i).2 ∧ (tgt r α c q i).2 ≤ v)
    (hS : (∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c q)) h) → Settled (plc r α c q) (tgt r α c q)) :
    tgt r α c q ≠ plc r α c q ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c q)) h := by
  have hN : NearRow r α (ρ * α) q := near_of_close (c := c) hα fun i => by
    change |(plc r α c q i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c q i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
    rw [cast_two hκ]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hb i
    exact ⟨abs_le.2 ⟨by linarith [hρ.2], by linarith [hρ.1]⟩, abs_le.2 ⟨by linarith [hρ.2], by linarith [hρ.1]⟩⟩
  exact ⟨fun h => hno ⟨q, q1, q2, .inr (rests_of_units (c := c) ho hα h), hN⟩, fun h => hno ⟨q, q1, q2, .inl (.inr (.inl (hS h))), hN⟩⟩

/-- **One wrong call is pending, two colours, the leader has the colour of the called follower `a`**, any odd `n ≥ 5`, the target of `a` anywhere below its right row and not
below the lowest row: within `time n (δ / α)` epochs the start is over or all robots rest, near the old row. -/
theorem mate (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2) (hla : w.1.col l = w.1.col a)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c s j = plc r α c s j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c s a).2 ∧ (tgt r α c s a).2 ≤ (plc r α c s a).2 ∧ (tgt r α c s a).2 < rowOf w.1.col v a)
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : Soon r α c (ρ * α) s T := by
  by_contra hno
  have ra : rr w.1.col a = 1 := (two_or hκ a).resolve_right fun h => by
    have h1 := hw.1
    have h3 := hw.2.2
    rw [row_eq, h] at h3
    unfold row at h1
    rw [hκ] at h1
    linarith
  have rl : rr w.1.col l = 1 := by rw [← ra]; unfold rr; rw [hla]
  have hk := cast_two hκ
  obtain ⟨q, e1, e2⟩ := epochs_add 6 (b := 8 + 6 * (w.1.n * cap (δ / α) + 1)) (epochs_fewer hE (by unfold time; omega))
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  obtain ⟨e, G, I⟩ := start_pe (θ := 0) hδ hr ho hn h2 hFr hl hSr ⟨hρ.1, by linarith [hρ.2]⟩ hal hrest le_rfl ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩ hno
  have hS : ∃ t, s ≤ t ∧ t ≤ q ∧ PeAt r α c v 0 l a t ∧ ServedAt r α c v l a t := by
    by_contra h
    push Not at h
    have G' : Going r α c v e l (fun j => j ≠ l) s q :=
      ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, G.crew, fun t t1 t2 B => G.goes t t1 (by omega) B⟩
    exact short G' (keeps_pe G' h) hal I e1
  obtain ⟨t, t1, t2, J, hS⟩ := hS
  have hα := (G.stay s le_rfl).1
  have G' : Going r α c v e l (fun j => j ≠ l) t T :=
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun p hp => G.stay p (by omega), (G.fix t1).hl, G.crew, fun p p1 p2 B => G.goes p (by omega) p2 B⟩
  have goW : ∀ p, t ≤ p → p ≤ T → ∀ d, WsAt r α c v l d p →
      tgt r α c p ≠ plc r α c p ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c p)) h := fun p p1 p2 d W => by
    refine goes_of ho hα hκ hρ hno (by omega) p2 (fun i => ?_) (W.settled (G.fix (by omega)))
    by_cases hi : i = l
    · have h1 := W.xl
      have h3 := W.yl
      rw [hk] at h1 h3
      rw [hi]; exact ⟨⟨by linarith [h1.1], h1.2⟩, by linarith [h3.1], h3.2⟩
    · have h1 := W.fx i hi
      have h3 := W.fy i hi
      have := rr_one w.1.col i
      rw [hk] at h1 h3
      exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h3.1], by linarith [h3.2]⟩
  by_cases hya : (tgt r α c t a).2 < v - 7 / 4
  · have J' : PeAt r α c v (1 / 4) l a t := { J with th := by norm_num, wr := by rw [row_eq, ra]; push_cast; linarith }
    exact ws_short G' (fun p p1 p2 W => goW p p1 p2 a W) (SevenOddExact.ws_of (G.fix t1) J' hS (by rw [ra, hκ]) (by rw [rl, hκ]; norm_num))
      (epochs_earlier t2 (epochs_fewer e2 (by omega)))
  · obtain ⟨S, hB⟩ := sh_of (G.fix t1) J hS hκ ra rl (not_lt.1 hya)
    refine sh_short G' (fun p p1 p2 h => ?_) S hB (epochs_earlier t2 e2)
    rcases h with S | ⟨d, W⟩
    · refine goes_of ho hα hκ hρ hno (by omega) p2 (fun i => ?_) (S.settled (G.fix (by omega)))
      by_cases hi : i = l
      · rw [hi]; exact ⟨S.lx, S.ly⟩
      · obtain ⟨⟨h1, h3⟩, h4, h5⟩ := S.ht hi
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact goW p p1 p2 d W

theorem time_mono (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : time n ρ ≤ SevenOddEqual.time n ρ := by
  have := SevenOddEqual.time_mono n hρ
  have h : cap ρ ≤ SevenOddEqual.top ρ := Nat.add_le_add_right (Nat.floor_le_floor (div_le_div_of_nonneg_right (by norm_num) hρ.le)) 4
  have := Nat.mul_le_mul_left n h
  unfold time SevenOddEqual.time SevenOddEqual.Nn
  omega

/-! ## Two colours, any leader -/

/-- **The state from which a start is over or at rest soon, for two colours** (`called`): the leader `l` is at a place of a service under some level, exactly one robot is pending, and this is a follower whose
target is not above its place, below its right row and not below the lowest row. -/
def Called (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ v a, a ≠ l ∧ Srv w.1.col (plc r α c t) l v ∧ (∀ j, j ≠ a → tgt r α c t j = plc r α c t j) ∧
    row v (palette w.1.col).card ≤ (tgt r α c t a).2 ∧ (tgt r α c t a).2 ≤ (plc r α c t a).2 ∧ (tgt r α c t a).2 < rowOf w.1.col v a

/-- **Two colours, any odd `n ≥ 5`, any colour of the leader**: from a state `Called` at any time in a frame the start is over or all robots rest within
`SevenOddEqual.time n (δ / α)` epochs. -/
theorem called (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2) (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (H : Called r α c l s)
    (hE : r.EpochsBetween (SevenOddEqual.time w.1.n (δ / α)) s T) : ∃ Y, Soon r α c Y s T := by
  obtain ⟨v, a, hal, hSr, hrest, hw⟩ := H
  have hρ : 0 < δ / α := div_pos hδ hFr.1
  have hv : v ≤ v ∧ v ≤ v + 1 / 4 := ⟨le_rfl, by linarith⟩
  by_cases hla : w.1.col l = w.1.col a
  · exact ⟨_, mate hδ hr ho hn h2 hκ hla hFr hl hSr hv hal hrest hw (epochs_fewer hE (time_mono _ hρ))⟩
  have hE' := epochs_fewer hE (SevenOddEqual.time_mono _ hρ)
  have ra : rr w.1.col a = 1 := (two_or hκ a).resolve_right fun h => by
    have h1 := hw.1
    have h3 := hw.2.2
    rw [row_eq, h] at h3
    unfold row at h1
    rw [hκ] at h1
    linarith
  have rl : rr w.1.col l = 2 := (two_or hκ l).resolve_left fun h => hla (SevenSpanMid.rr_col (h.trans ra.symm))
  obtain ⟨-, e, he⟩ := id hFr
  have C : Fix w.1.col (plc r α c s) (tgt r α c s) e l := ⟨ho, hn, h2, w.2.2.2, fun j => (he j).1, fun j => (he j).2, hl⟩
  by_cases hone : ∀ f g, f ≠ l → g ≠ l → rr w.1.col f = 2 → rr w.1.col g = 2 → f = g
  · obtain ⟨f, f1, f2⟩ := w.2.2.2 l
    have rf : rr w.1.col f = 2 := by rw [← rl]; unfold rr; rw [f2]
    have O : SevenOddSingle.One w.1.col l f := ⟨f1, rf, fun j hj hj2 => hone j f hj f1 hj2 rf⟩
    exact ⟨_, SevenOddShort.pending hδ hr ho hn h2 hFr hl hSr hv hrest hw (SevenOddSingle.crew_of C O hκ hal ra rl) (.inr ⟨f, O⟩) hE'⟩
  push Not at hone
  obtain ⟨f, g, hf, hg, rf, rg, hfg⟩ := hone
  have by_crew : SevenOddMate.Crew w.1.col (fun j => (plc r α c s j).1) l a → ∃ Y, Soon r α c Y s T := fun K =>
    ⟨_, SevenOddShort.pending hδ hr ho hn h2 hFr hl hSr hv hrest hw K.toCrew0 (.inl K) hE'⟩
  by_cases h7 : 7 ≤ w.1.n
  · exact by_crew (SevenOddMate.crew_seven C h7 hκ hal ra rl hf hg hfg rf rg)
  have h5 : w.1.n = 5 := by obtain ⟨k, hk⟩ := ho; omega
  rcases lt_trichotomy |(plc r α c s f).1| |(plc r α c s g).1| with h | h | h
  · exact by_crew (SevenOddMate.crew_five C h5 hκ hal ra rl hf hg rf rg h)
  · obtain ⟨b, D⟩ := SevenOddEqual.duo_of C h5 hκ hal ra rl hf hg hfg rf rg h
    obtain ⟨ρ', -, -, h⟩ := SevenOddEqual.pending hδ hr ho hn h2 hFr hl hSr hv hrest hw D hE
    exact ⟨_, h⟩
  · exact by_crew (SevenOddMate.crew_five C h5 hκ hal ra rl hg hf rg rf h)

/-! ## What is left of `LooseAny` -/

/-- **The states that are left** for a leader `l`: all robots rest; or `l` is at no place of a service; or two robots are pending; or only the leader is; or only one follower
is, but its target is above its place, on or above its right row, or below the lowest row. -/
def Left (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  tgt r α c t = plc r α c t ∨ (∀ v, ¬ Srv w.1.col (plc r α c t) l v) ∨
    (∃ i j, i ≠ j ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j) ∨
    (tgt r α c t l ≠ plc r α c t l ∧ ∀ j, j ≠ l → tgt r α c t j = plc r α c t j) ∨
    ∃ v a, a ≠ l ∧ Srv w.1.col (plc r α c t) l v ∧ tgt r α c t a ≠ plc r α c t a ∧ (∀ j, j ≠ a → tgt r α c t j = plc r α c t j) ∧
      ((plc r α c t a).2 < (tgt r α c t a).2 ∨ rowOf w.1.col v a ≤ (tgt r α c t a).2 ∨ (tgt r α c t a).2 < row v (palette w.1.col).card)

/-- **Every state is `Called` or `Left`.** -/
theorem called_or_left (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t : ℕ) : Called r α c l t ∨ Left r α c l t := by
  by_cases h1 : tgt r α c t = plc r α c t
  · exact .inr (.inl h1)
  by_cases h2 : ∀ v, ¬ Srv w.1.col (plc r α c t) l v
  · exact .inr (.inr (.inl h2))
  by_cases h3 : ∃ i j, i ≠ j ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j
  · exact .inr (.inr (.inr (.inl h3)))
  push Not at h2 h3
  obtain ⟨v, hv⟩ := h2
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h1
  have hrest : ∀ j, j ≠ a → tgt r α c t j = plc r α c t j := fun j hj => h3 a j hj.symm ha
  by_cases hal : a = l
  · subst hal; exact .inr (.inr (.inr (.inr (.inl ⟨ha, hrest⟩))))
  by_cases h4 : row v (palette w.1.col).card ≤ (tgt r α c t a).2 ∧ (tgt r α c t a).2 ≤ (plc r α c t a).2 ∧ (tgt r α c t a).2 < rowOf w.1.col v a
  · exact .inl ⟨v, a, hal, hv, hrest, h4⟩
  refine .inr (.inr (.inr (.inr (.inr ⟨v, a, hal, hv, ha, hrest, ?_⟩))))
  by_contra h5
  push Not at h5
  exact h4 ⟨h5.2.2, h5.1, h5.2.1⟩

/-- **`LooseAny` for two colours, and only for runs that stay in the states `Left`** (STATED ONLY). -/
def LooseLeft : Prop := ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card = 2 →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s →
  (∀ i, r.posAt s i 1 / α = ρ) → s ≤ t₁ → Held r α c ρ s t₁ l →
  (∀ t₀, s ≤ t₀ → t₀ ≤ t₁ → SevenRowRest.Dropped r α c ρ t₀ → ¬ SevenOddHeld.Crowd r α c ρ t₀) → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
  (∀ t, t₁ ≤ t → t ≤ T → Left r α c l t) → ∃ Y, Soon r α c Y s T

/-- **`LooseAny` for three colours or more** (STATED ONLY). -/
def LooseMany : Prop := ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → 3 ≤ (palette w.1.col).card →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s →
  (∀ i, r.posAt s i 1 / α = ρ) → s ≤ t₁ → Held r α c ρ s t₁ l →
  (∀ t₀, s ≤ t₀ → t₀ ≤ t₁ → SevenRowRest.Dropped r α c ρ t₀ → ¬ SevenOddHeld.Crowd r α c ρ t₀) → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
  ∃ Y, Soon r α c Y s T

/-- **The reduction**: `LooseAny` is exactly `LooseLeft` and `LooseMany` together. -/
theorem loose_iff : LooseAny ↔ LooseLeft ∧ LooseMany := by
  constructor
  · rintro ⟨K, h⟩
    exact ⟨⟨K, fun δ hδ w hn ho h2 _ r hr α c ρ s t₁ l hE hρ hs hH hC T hT _ => h δ hδ w hn ho h2 r hr α c ρ s t₁ l hE hρ hs hH hC T hT⟩,
      ⟨K, fun δ hδ w hn ho h2 _ r hr α c ρ s t₁ l hE hρ hs hH hC T hT => h δ hδ w hn ho h2 r hr α c ρ s t₁ l hE hρ hs hH hC T hT⟩⟩
  rintro ⟨⟨K₁, h1⟩, ⟨K₂, h3⟩⟩
  refine ⟨K₁ + 252 + K₂, fun δ hδ w hn ho h2 r hr α c ρ s t₁ l hE hρ hs hH hC T hT => ?_⟩
  have hc : 1 < (palette w.1.col).card := by
    obtain ⟨i, j, hij⟩ := h2
    exact Finset.one_lt_card.2 ⟨_, mem_palette w.1.col i, _, mem_palette w.1.col j, hij⟩
  by_cases hκ : (palette w.1.col).card = 2
  swap
  · exact h3 δ hδ w hn ho h2 (by omega) r hr α c ρ s t₁ l hE hρ hs hH hC T (epochs_fewer hT (Nat.mul_le_mul_right _ (by omega)))
  have hT := epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.le_add_right (K₁ + 252) K₂))
  rw [add_mul] at hT
  obtain ⟨u, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  by_cases hx : ∃ t, t₁ ≤ t ∧ t ≤ u ∧ Called r α c l t
  · obtain ⟨t, t1, t2, hc⟩ := hx
    have hst : s ≤ t := hs.trans t1
    obtain ⟨e, hce⟩ := SevenRowRest.cells_run hδ hr hn h2 hE.framed
    have hl : Leads (plc r α c t) 0 l := Settle.same_lead hn (hce s le_rfl) (hce t hst) hH.lead
    obtain ⟨Y, q, q1, q2, h⟩ := called hδ hr ho hn h2 hκ (p2_frame δ hδ w r hr hn h2 α c s hE.framed t hst) hl hc
      (epochs_earlier t2 (epochs_fewer e2 (SevenOddEqual.time_le hδ hE.framed.1 hn hE.size)))
    exact ⟨Y, q, hst.trans q1, q2, h⟩
  · push Not at hx
    obtain ⟨Y, q, q1, q2, h⟩ := h1 δ hδ w hn ho h2 hκ r hr α c ρ s t₁ l hE hρ hs hH hC u e1
      fun t t1 t2 => (called_or_left r α c l t).resolve_left (hx t t1 t2)
    exact ⟨Y, q, q1, q2.trans l2, h⟩

/-- **Every odd team separates under our program, if `LooseLeft` and `LooseMany` hold.** -/
theorem separates_of_left (h : LooseLeft) (h' : LooseMany) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, Odd w.1.n →
    (modelAt δ).Solves program w ∧ ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1) :=
  SevenOddExact.separates_of_any (loose_iff.2 ⟨h, h'⟩)

end runs

end SevenOddFresh

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
