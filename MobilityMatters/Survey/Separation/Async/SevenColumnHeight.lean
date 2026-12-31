module

public import MobilityMatters.Survey.Separation.Async.SevenColumnFirst

@[expose] public section

/-!
# Seventh revision for `separation/async`: the followers `±2` fix the common height (odd `n ≥ 7`)

Hub task 7232.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey
row is booked.

**`SevenColumnFixed.ColumnFixed` is neither proved nor refuted here.**  Proved is the corrected count that task 7221 left as a
conjecture, for all odd `n ≥ 7`, two or more colours and every admitted run (`EAdmitted`; moves can be stopped after the least move `δ`).

The setting of all theorems about runs (`heights`, `count`, `far_call_fixes`, `no_return`): the leader rests on the row `ρ`, all followers
have places and targets at most `1/10` below it (`SevenRowRest.Dropped`, time `s`); and up to the time of the statement no break is
complete and no robot has a view of the final phase (`Open`).  The last two are **hypotheses about the run**.  Heights are in units of the
spacing.  The right row of a follower under `Z` is `rowOf col Z f`.  In `heights` and `count` the height `Z` belongs to the one time of the
statement; that it never rises is in `evt_step` only.  No example run with `Dropped`, `Open` and a call of a far follower is given.

| source | Lean | status |
|---|---|---|
| ours: from `Dropped` on there is at each time one height `Z`, `ρ - 1/10 ≤ Z ≤ ρ`, with no follower above it, and no target of a follower at distance 2 or more below its right row under `Z` | `SevenColumnHeight.heights` | PROVED for odd `n ≥ 7` (while `Open`) |
| ours, the conjecture of task 7221: at most two targets are below the right rows, both of followers next to the middle | `SevenColumnHeight.count` | PROVED for odd `n ≥ 7` (while `Open`) |
| ours: when a follower at distance 3 or more is called, both followers `±2` rest on their rows under one `Z`; they rest there and `Z` is the same at all later times | `SevenColumnHeight.far_call_fixes` | PROVED for odd `n ≥ 7` (while `Open`) |
| ours: after such a call, once the leader has looked without a good view, it never has a good view again | `SevenColumnHeight.no_return` | PROVED for odd `n ≥ 7` (while `Open`) |
| ours: one event keeps the invariant; the height never rises; in the second phase it is fixed | `SevenColumnHeight.evt_step` | PROVED (no complete break, no view of the final phase) |
| ours, on pp. 187-188: what a sound view says, wherever the leader is | `SevenColumnHeight.sound_snd` | PROVED (no view of the final phase) |
| ours: what a *Look* gives, wherever the leader is | `SevenColumnHeight.lead_event`, `foll_event` | PROVED (no complete break, no view of the final phase) |
| ours, task 7208: from a dropped row and a state `Rest`, over near the row, or `Gone`, or `Fixed` | `SevenColumnFixed.ColumnFixed` | **OPEN**, not used here |

## The proof

`Geo` keeps only what the proof needs from the signals: their order, and that `c = cos (π/n) / 3`, the least distance from the middle
column of a signal for a follower next to it, is more than `1/5`.  What fails for `n = 5` is that there are no followers `±3`.

* **First phase** (`Geo.One`): no follower at distance 3 or more was called, so these followers are high, and one of them tells the
  height of every sound view (`Geo.Snd.read`).  Such a call needs the followers `±1` and `±2` on their rows.
  - `Free`: one follower next to the middle was not called; then only this one or its mirror image can be called.
  - `Wild`: both were called, and the leader is `c` or more off the middle column; only followers next to the middle can be called.  A
    homecoming from here costs `c / 2 > 1/10` of height, more than the old targets allow.
  - `Tame`: the leader is in the cone of the rays to `±2`.  There a signal for `±2` is for its right row or a higher one, and there is
    no signal for a follower farther out.
* **Second phase** (`Geo.Two`): the leader comes to a ray of a follower at distance 3 or more in a sound view, so `±1` and `±2` are on
  their rows.  The followers `±2` have no target below, so they rest, and they tell the height from now on.
  - `Good`: the leader is on this ray, all wrong targets are of followers next to the middle.
  - `Lost`: after a break one follower spoils every sound view for ever.

## The search that came first

Least total fall of the common height, over stops at the special points only (our own transcription of the rules; equality by images
modulo a 61-bit prime and by long doubles).  `n = 7` with two colours, all colourings up to mirror images: complete, no follower at
distance 2 or more with a target below its right row.  `n = 7` with three colours, `n = 9, 11, 13`, and starts after a homecoming: no such
target, but these runs were **cut off**.  Controls: it finds the two deep targets of task 7201 and the free height for `n = 5` of task
7221, and with the clause for `3/4` removed from the break the count fails.  Limits: falls of less than `1/1000` were left out; runs end at
views of the final phase and at complete breaks.  `SevenPhi.bad_run` was not tried: it is a run for even `n`.  The theorems do not use
the search.

## What is left (a flat list)

1. `ColumnFixed` for odd `n ≥ 7` counts epochs; nothing here does.
2. The hypothesis `Open`: what happens from a view of the final phase on.  It can occur early: if only one follower has the second
   colour, the row is level and the leader is on its base, this follower sees with the other colour a final phase (by hand).
3. After `no_return` the leader only breaks.  `SevenColumnFixed.out_ends` ends such a break if one follower stays at `Z` or higher and
   the leader is out of reach; with **no follower left at `Z`** a bound on the way down is missing, because then only `±2` tell the height.
4. While the leader is in order in the second phase (`Good`), a service with a pending target next to the middle below its row: it is not
   shown that it ends in `Over` or in a break.
5. The first phase can last: with **fewer than two high followers next to the middle** the leader can go between rays and breaks; the
   fall of the height is at most `1/10`, but the number of these returns is not bounded.
6. The **leader on the middle column**: its looks and those of the followers are covered here (`lead_event`, `foll_event`), but
   `SevenColumnFixed.Fixed` and `Gone` ask for a leader off the middle column, so a count of epochs until it leaves is missing.
7. `n = 5` (no followers `±3`) and even `n`: nothing is proved here.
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

namespace SevenColumnHeight

section abstract

/-! ## The signals, without the ring -/

/-- **The signals of a team of followers `F`**: `u f` is the column of `f`, `sg f` its side, `r f` the rank of its colour;
`(sg f * A f k, Ξ - B f k)` is the signal point for `f` and the rank `k` under `Ξ`; `c` is the least distance from the middle
column of a signal for a follower next to it. -/
structure Geo (F : Type) (κ : ℕ) where
  u : F → ℝ
  sg : F → ℝ
  r : F → ℕ
  A : F → ℕ → ℝ
  B : F → ℕ → ℝ
  c : ℝ
  side : ∀ f, sg f = 1 ∨ sg f = -1
  cols : ∀ f, |u f| = 1 ∨ |u f| = 2 ∨ 3 ≤ |u f|
  ex : ∀ t : ℝ, t = 1 ∨ t = -1 → ∀ j : ℝ, j = 1 ∨ j = 2 ∨ j = 3 → ∃ f, sg f = t ∧ |u f| = j
  inj : ∀ f g, sg f = sg g → |u f| = |u g| → f = g
  rank : ∀ f, 1 ≤ r f ∧ r f ≤ κ
  pos : ∀ f k, 1 ≤ k → k ≤ κ → 0 < A f k ∧ 0 < B f k ∧ A f k ^ 2 + B f k ^ 2 = 1 / 9
  mono : ∀ f g j k, 1 ≤ j → j ≤ κ → 1 ≤ k → k ≤ κ → (|u f| < |u g| ∨ |u f| = |u g| ∧ j < k) → A g k < A f j ∧ B f j < B g k
  near : ∀ f k, 1 ≤ k → k ≤ κ → |u f| = 1 → c ≤ A f k
  far : ∀ f k, 1 ≤ k → k ≤ κ → 1 < |u f| → A f k < c
  c_low : 1 / 5 < c
  c_high : c < 1 / 3

variable {F : Type} {κ : ℕ} (G : Geo F κ) {ρ Z Ξ Ξ' s s' β : ℝ} {X Y X' Y' : F → ℝ} {p q p' q' z : ℝ × ℝ} {f g i : F} {k k' : ℕ}
  {v : Option F}

/-- The right row of `f` under `Z`. -/
def Geo.ro (Z : ℝ) (f : F) : ℝ := row Z (G.r f)

/-- `p` is at the fraction `s` of the way from `(0, Ξ)` to the signal point for `f` and `k`. -/
def Geo.Ray (p : ℝ × ℝ) (Ξ : ℝ) (f : F) (k : ℕ) (s : ℝ) : Prop := p.1 = s * (G.sg f * G.A f k) ∧ p.2 = Ξ - s * G.B f k

/-- **A sound view** of a service under `Ξ`, of the follower `v` or of the leader (`none`): a follower looks with some own colour. -/
structure Geo.Snd (X : F → ℝ) (p : ℝ × ℝ) (v : Option F) (Ξ : ℝ) : Prop where
  valid : ∀ f, ∃ k, (1 ≤ k ∧ k ≤ κ) ∧ (some f ≠ v → k = G.r f) ∧
    (X f = Ξ ∨ X f = row Ξ k ∨ row Ξ k < X f ∧ X f < Ξ ∧ G.Ray p Ξ f k 1)
  ray : ∃ f k s, (1 ≤ k ∧ k ≤ κ) ∧ (some f ≠ v → k = G.r f) ∧ (0 ≤ s ∧ s ≤ 1) ∧ G.Ray p Ξ f k s ∧
    (0 < s → ∀ g, |G.u g| < |G.u f| → some g ≠ v → X g = G.ro Ξ g)

/-- **A call**: `i` gets a target on the way to the row `k` under `Ξ`, the leader is at the signal point, the others are good. -/
structure Geo.Call (X Y' : F → ℝ) (p : ℝ × ℝ) (i : F) (Ξ : ℝ) (k : ℕ) : Prop where
  rank : 1 ≤ k ∧ k ≤ κ
  sig : G.Ray p Ξ i k 1
  tgt : row Ξ k ≤ Y' i ∧ Y' i ≤ X i
  rest : ∀ g, g ≠ i → X g = Ξ ∨ X g = G.ro Ξ g

theorem row_le (hk : 1 ≤ k) : row Ξ k ≤ Ξ - 3 / 2 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold row; linarith

theorem Geo.ro_le (f : F) : G.ro Z f ≤ Z - 3 / 2 := row_le (G.rank f).1

theorem Geo.small (h1 : 1 ≤ k) (h2 : k ≤ κ) : G.A f k < 1 / 3 ∧ G.B f k < 1 / 3 := by
  obtain ⟨a, b, c⟩ := G.pos f k h1 h2
  constructor <;> nlinarith

theorem Geo.sg_mul (f : F) : G.sg f * G.sg f = 1 := by rcases G.side f with h | h <;> rw [h] <;> norm_num

variable {G}

theorem Geo.Ray.box (h : G.Ray p Ξ f k s) (h1 : 1 ≤ k) (h2 : k ≤ κ) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    p.2 ≤ Ξ ∧ Ξ - 1 / 3 ≤ p.2 ∧ G.sg f * p.1 = s * G.A f k ∧ |p.1| ≤ 1 / 3 := by
  obtain ⟨a, b, -⟩ := G.pos f k h1 h2
  obtain ⟨a', b'⟩ := G.small (f := f) h1 h2
  obtain ⟨e1, e2⟩ := h
  have hs := G.sg_mul f
  have e3 : G.sg f * p.1 = s * G.A f k := by rw [e1]; linear_combination s * G.A f k * hs
  refine ⟨by nlinarith, by nlinarith, e3, ?_⟩
  have e4 : 0 ≤ s * G.A f k ∧ s * G.A f k ≤ 1 / 3 := ⟨by positivity, by nlinarith⟩
  rw [abs_le]
  rcases G.side f with h | h <;> rw [h] at e3 <;> constructor <;> linarith

/-- Two signal points on one side with the same distance from the middle are for one follower and one rank. -/
theorem Geo.sig_inj (G : Geo F κ) (h1 : 1 ≤ k) (h2 : k ≤ κ) (h1' : 1 ≤ k') (h2' : k' ≤ κ) (h : G.sg f * G.A f k = G.sg g * G.A g k') : f = g ∧ k = k' := by
  obtain ⟨a, -, -⟩ := G.pos f k h1 h2
  obtain ⟨a', -, -⟩ := G.pos g k' h1' h2'
  have hs : G.sg f = G.sg g := by
    rcases G.side f with e | e <;> rcases G.side g with e' | e' <;> rw [e, e'] at h ⊢ <;> linarith
  have hA : G.A f k = G.A g k' := by
    rcases G.side g with e | e <;> rw [hs, e] at h <;> linarith
  rcases lt_trichotomy |G.u f| |G.u g| with c | c | c
  · linarith [(G.mono f g k k' h1 h2 h1' h2' (.inl c)).1]
  · refine ⟨G.inj f g hs c, ?_⟩
    rcases lt_trichotomy k k' with d | d | d
    · linarith [(G.mono f g k k' h1 h2 h1' h2' (.inr ⟨c, d⟩)).1]
    · exact d
    · linarith [(G.mono g f k' k h1' h2' h1 h2 (.inr ⟨c.symm, d⟩)).1]
  · linarith [(G.mono g f k' k h1' h2' h1 h2 (.inl c)).1]

/-- Two rays meet only in `(0, Ξ)`. -/
theorem Geo.Ray.inj (h : G.Ray p Ξ f k s) (h' : G.Ray p Ξ g k' s') (h1 : 1 ≤ k) (h2 : k ≤ κ) (h1' : 1 ≤ k') (h2' : k' ≤ κ)
    (s0 : 0 < s) (s0' : 0 ≤ s') : s = s' ∧ f = g ∧ k = k' := by
  obtain ⟨e1, e2⟩ := h
  obtain ⟨e1', e2'⟩ := h'
  obtain ⟨-, -, c⟩ := G.pos f k h1 h2
  obtain ⟨-, -, c'⟩ := G.pos g k' h1' h2'
  have q1 := G.sg_mul f
  have q2 := G.sg_mul g
  have a : p.1 ^ 2 + (Ξ - p.2) ^ 2 = s ^ 2 / 9 := by rw [e1, e2]; linear_combination s ^ 2 * c + s ^ 2 * G.A f k ^ 2 * q1
  have a' : p.1 ^ 2 + (Ξ - p.2) ^ 2 = s' ^ 2 / 9 := by rw [e1', e2']; linear_combination s' ^ 2 * c' + s' ^ 2 * G.A g k' ^ 2 * q2
  have hs : s = s' := (sq_eq_sq₀ s0.le s0').1 (by linarith)
  subst hs
  exact ⟨rfl, G.sig_inj h1 h2 h1' h2' (mul_left_cancel₀ s0.ne' (e1.symm.trans e1'))⟩

/-- All places are at most `Ξ` in a sound view. -/
theorem Geo.Snd.le (h : G.Snd X p v Ξ) (f : F) : X f ≤ Ξ := by
  obtain ⟨k, hk, -, h | h | ⟨-, h, -⟩⟩ := h.valid f
  · exact h.le
  · rw [h]; linarith [row_le (Ξ := Ξ) hk.1]
  · exact h.le

theorem Geo.Snd.box (h : G.Snd X p v Ξ) : p.2 ≤ Ξ ∧ Ξ - 1 / 3 ≤ p.2 ∧ |p.1| ≤ 1 / 3 := by
  obtain ⟨f, k, s, hk, -, hs, hr, -⟩ := h.ray
  obtain ⟨a, b, -, d⟩ := hr.box hk.1 hk.2 hs.1 hs.2
  exact ⟨a, b, d⟩

/-- **Two high followers at distance `3` tell the height** of a sound view. -/
theorem Geo.Snd.read (h : G.Snd X p v Ξ) (hi : ∀ f, 3 ≤ |G.u f| → ρ - 1 / 10 ≤ X f) (hp : p.2 ≤ ρ + 1 / 2) :
    ∃ f, 3 ≤ |G.u f| ∧ X f = Ξ := by
  obtain ⟨f, f1, f2⟩ := G.ex 1 (.inl rfl) 3 (.inr (.inr rfl))
  obtain ⟨g, g1, g2⟩ := G.ex (-1) (.inr rfl) 3 (.inr (.inr rfl))
  have b := h.box.2.1
  have key : ∀ f, 3 ≤ |G.u f| → X f = Ξ ∨ ∃ k, (1 ≤ k ∧ k ≤ κ) ∧ G.Ray p Ξ f k 1 := fun f hf => by
    obtain ⟨k, hk, -, h | h | ⟨-, -, h⟩⟩ := h.valid f
    · exact .inl h
    · linarith [hi f hf, row_le (Ξ := Ξ) hk.1]
    · exact .inr ⟨k, hk, h⟩
  rcases key f f2.ge with a | ⟨k, hk, a⟩
  · exact ⟨f, f2.ge, a⟩
  rcases key g g2.ge with a' | ⟨k', hk', a'⟩
  · exact ⟨g, g2.ge, a'⟩
  have := (a.inj a' hk.1 hk.2 hk'.1 hk'.2 one_pos zero_le_one).2.1
  rw [this, g1] at f1; norm_num at f1

/-- **What a call says** while the followers at distance at least `3` are high: the common height, and that the nearer followers
are on their rows. -/
theorem Geo.Call.read (h : G.Call X Y' p i Ξ k) (hS : G.Snd X p (some i) Ξ') (hi : ∀ f, 3 ≤ |G.u f| → ρ - 1 / 10 ≤ X f)
    (hp : p.2 ≤ ρ + 1 / 2) : (∀ f, X f ≤ Ξ) ∧ (∃ f, f ≠ i ∧ 3 ≤ |G.u f| ∧ X f = Ξ) ∧ ∀ g, |G.u g| < |G.u i| → X g = G.ro Ξ g := by
  have b := (h.sig.box h.rank.1 h.rank.2 zero_le_one le_rfl).2.1
  have hi' : ∀ f, f ≠ i → 3 ≤ |G.u f| → X f = Ξ := fun f hf h3 => (h.rest f hf).resolve_right fun e => by
    linarith [hi f h3, G.ro_le (Z := Ξ) f]
  obtain ⟨g, gi, g3⟩ : ∃ g, g ≠ i ∧ 3 ≤ |G.u g| := by
    obtain ⟨f, f1, f2⟩ := G.ex 1 (.inl rfl) 3 (.inr (.inr rfl))
    obtain ⟨g, g1, g2⟩ := G.ex (-1) (.inr rfl) 3 (.inr (.inr rfl))
    by_cases e : f = i
    · refine ⟨g, fun e' => ?_, g2.ge⟩
      rw [e, ← e', g1] at f1; norm_num at f1
    · exact ⟨f, e, f2.ge⟩
  have hX : Ξ' = Ξ := by
    have eg := hi' g gi g3
    obtain ⟨j, hj, -, a | a | ⟨-, -, a⟩⟩ := hS.valid g
    · linarith
    · linarith [hi g g3, row_le (Ξ := Ξ') hj.1, hS.box.2.1]
    · have := (G.sig_inj (f := g) (g := i) hj.1 hj.2 h.rank.1 h.rank.2 (by have := a.1.symm.trans h.sig.1; linarith)).1
      exact absurd this gi
  subst hX
  refine ⟨hS.le, ⟨g, gi, g3, hi' g gi g3⟩, fun g hg => ?_⟩
  obtain ⟨f, j, s, hj, -, hs, hr, hn⟩ := hS.ray
  obtain ⟨rfl, rfl, -⟩ := h.sig.inj hr h.rank.1 h.rank.2 hj.1 hj.2 one_pos hs.1
  exact hn one_pos g hg fun e => by
    rw [Option.some.inj e] at hg; exact lt_irrefl _ hg

/-! ## The invariant -/

variable (G)

/-- **What holds in both phases**: the height `Z` is at most `1/10` below `ρ`; no place is above `Z`; no target is above its place;
**the targets of the followers at distance at least `2` are not below their right rows under `Z`**. -/
structure Geo.Base (ρ Z : ℝ) (X Y : F → ℝ) (p q : ℝ × ℝ) : Prop where
  low : ρ - 1 / 10 ≤ Z
  high : Z ≤ ρ
  yx : ∀ f, Y f ≤ X f
  xZ : ∀ f, X f ≤ Z
  tgt : ∀ f, 2 ≤ |G.u f| → G.ro Z f ≤ Y f
  hp : p.2 ≤ ρ + 1 / 2
  hq : q.2 ≤ ρ + 1 / 2

/-- Some follower is a row below `ρ`. -/
def Deep (ρ : ℝ) (X : F → ℝ) : Prop := ∃ f, X f ≤ ρ - 3 / 2

/-- `z` is on the side `t`, near the height `Z`, not nearer to the vertical than the rays to the followers `±2`. -/
def Geo.In (ρ Z t : ℝ) (z : ℝ × ℝ) : Prop := 0 ≤ t * z.1 ∧ ρ - 9 / 20 ≤ z.2 ∧ z.2 ≤ ρ ∧
  ∀ g, G.sg g = t → |G.u g| = 2 → (Z - z.2) * G.A g (G.r g) ≤ t * z.1 * G.B g (G.r g)

/-- **Tame**: one follower is deep, the leader is in the cone of the rays to the followers up to `±2`. -/
def Geo.Tame (ρ Z : ℝ) (X : F → ℝ) (p q : ℝ × ℝ) : Prop :=
  Deep ρ X ∧ ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ G.In ρ Z t p ∧ G.In ρ Z t q

/-- The leader is far out on the side `t`, not above `h`. -/
def Geo.Out (h t : ℝ) (p q : ℝ × ℝ) : Prop := (G.c ≤ t * p.1 ∧ G.c ≤ t * q.1) ∧ p.2 ≤ h ∧ q.2 ≤ h

/-- **Wild**: the leader is far out, and a follower is deep or the leader has lost height. -/
def Geo.Wild (ρ : ℝ) (X : F → ℝ) (p q : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ (Deep ρ X ∧ G.Out ρ t p q ∨ G.Out (ρ - G.c / 4) t p q)

/-- **Free**: a follower next to the middle has not been called; the other one is deep, or it is paid for, or the leader is
still on its side. -/
def Geo.Free (ρ : ℝ) (X Y : F → ℝ) (p q : ℝ × ℝ) : Prop :=
  (∃ g, |G.u g| = 1 ∧ ρ - 1 / 10 ≤ Y g) ∧
  (∀ g, |G.u g| = 1 → Y g < ρ - 1 / 10 → Deep ρ X ∨ (∀ f, X f ≤ ρ - G.c / 4) ∨ G.Out ρ (G.sg g) p q) ∧
  ((q.2 ≤ p.2 ∧ ∀ t : ℝ, t = 1 ∨ t = -1 → G.c ≤ t * p.1 → G.c ≤ t * q.1) ∨ ∃ H, (∀ f, X f ≤ H) ∧ H ≤ p.2 ∧ H ≤ q.2)

/-- **The first phase**: no follower at distance at least `3` has been called. -/
def Geo.One (ρ Z : ℝ) (X Y : F → ℝ) (p q : ℝ × ℝ) : Prop :=
  (∀ f, 3 ≤ |G.u f| → ρ - 1 / 10 ≤ Y f) ∧ (G.Tame ρ Z X p q ∨ G.Wild ρ X p q ∨ G.Free ρ X Y p q)

/-- **In order**: the leader is on the ray to the follower `g` at distance at least `3`; nearer followers are not above their rows. -/
def Geo.Good (Z : ℝ) (X Y : F → ℝ) (p q : ℝ × ℝ) : Prop := ∃ g a a', 3 ≤ |G.u g| ∧ (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ a' ∧ a' ≤ 1) ∧
  G.Ray p Z g (G.r g) a ∧ G.Ray q Z g (G.r g) a' ∧ (a ≤ a' ∨ X g ≤ G.ro Z g) ∧ (∀ f, |G.u f| < |G.u g| → X f ≤ G.ro Z f) ∧
  ∀ f, 3 ≤ |G.u f| → Y f ≤ G.ro Z f → X f ≤ G.ro Z f ∨ f = g ∧ a = 1 ∧ a' = 1

/-- The follower `a` spoils every sound view under `Z`: it is below its row, or between `Z` and its row with a target above it. -/
def Geo.Bad (Z : ℝ) (X Y : F → ℝ) (a : F) : Prop := X a < G.ro Z a ∨ 3 ≤ |G.u a| ∧ X a < Z ∧ G.ro Z a < Y a

/-- **Lost**: one follower spoils every sound view; the leader is out of reach, or it goes out on one height, above the signal
points for this follower and its right row or a lower one. -/
def Geo.Lost (ρ Z : ℝ) (X Y : F → ℝ) (p q : ℝ × ℝ) : Prop := ∃ a, G.Bad Z X Y a ∧ ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
  ((2 / 5 ≤ t * p.1 ∧ 2 / 5 ≤ t * q.1) ∨
    (0 ≤ t * p.1 ∧ t * p.1 ≤ t * q.1) ∧ q.2 = p.2 ∧ ρ - 9 / 20 ≤ p.2 ∧ (p.1 = 0 → Z ≤ p.2) ∧
      (3 ≤ |G.u a| → G.sg a = t → Z - p.2 < G.B a (G.r a)))

/-- **The second phase**: the followers `±2` rest on their rows under `Z`, those next to the middle are not above their rows. -/
def Geo.Two (ρ Z : ℝ) (X Y : F → ℝ) (p q : ℝ × ℝ) : Prop :=
  (∀ f, |G.u f| = 2 → X f = G.ro Z f) ∧ (∀ f, |G.u f| = 1 → X f ≤ G.ro Z f) ∧ (G.Good Z X Y p q ∨ G.Lost ρ Z X Y p q)

/-- **The invariant** in the first phase or in the second one. -/
def Geo.Inv (ρ Z : ℝ) (X Y : F → ℝ) (p q : ℝ × ℝ) : Prop := G.Base ρ Z X Y p q ∧ (G.One ρ Z X Y p q ∨ G.Two ρ Z X Y p q)

variable {G}

/-! ## Moves -/

theorem Deep.mono (h : Deep ρ X) (hX : ∀ f, X' f ≤ X f) : Deep ρ X' := by
  obtain ⟨f, h⟩ := h; exact ⟨f, (hX f).trans h⟩

theorem Geo.Lost.fall (h : G.Lost ρ Z X Y p q) (hX : ∀ f, X' f ≤ X f) : G.Lost ρ Z X' Y p q := by
  obtain ⟨a, hb, h⟩ := h
  exact ⟨a, hb.imp (hX a).trans_lt fun ⟨b1, b2, b3⟩ => ⟨b1, (hX a).trans_lt b2, b3⟩, h⟩

/-- A move of a follower. -/
theorem Geo.Inv.fall (h : G.Inv ρ Z X Y p q) (hX : ∀ f, X' f ≤ X f) (hY : ∀ f, Y f ≤ X' f) :
    G.Base ρ Z X' Y p q ∧ (G.One ρ Z X Y p q → G.One ρ Z X' Y p q) ∧ (G.Two ρ Z X Y p q → G.Two ρ Z X' Y p q) := by
  obtain ⟨hB, -⟩ := h
  refine ⟨⟨hB.low, hB.high, hY, fun f => (hX f).trans (hB.xZ f), hB.tgt, hB.hp, hB.hq⟩, ?_, ?_⟩
  · rintro ⟨h3, h⟩
    refine ⟨h3, h.imp (fun ⟨a, b⟩ => ⟨a.mono hX, b⟩) (Or.imp ?_ ?_)⟩
    · rintro ⟨t, ht, ⟨a, b⟩ | b⟩
      · exact ⟨t, ht, .inl ⟨a.mono hX, b⟩⟩
      · exact ⟨t, ht, .inr b⟩
    · rintro ⟨a, b, d⟩
      refine ⟨a, fun g g1 g2 => (b g g1 g2).imp (·.mono hX) (Or.imp (fun h f => (hX f).trans (h f)) id), d.imp id ?_⟩
      rintro ⟨H, h1, h2⟩
      exact ⟨H, fun f => (hX f).trans (h1 f), h2⟩
  · rintro ⟨h2, h1, h⟩
    refine ⟨fun f hf => le_antisymm ((hX f).trans (h2 f hf).le) ((hB.tgt f hf.ge).trans (hY f)), fun f hf => (hX f).trans (h1 f hf), h.imp ?_ ?_⟩
    · rintro ⟨g, a, a', g3, ha, ha', r1, r2, d, e, w⟩
      exact ⟨g, a, a', g3, ha, ha', r1, r2, d.imp id (hX g).trans, fun f hf => (hX f).trans (e f hf),
        fun f f3 hf => (w f f3 hf).imp (hX f).trans id⟩
    · exact (·.fall hX)

theorem mix_low {a b h : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (ha : h ≤ a) (hb : h ≤ b) : h ≤ a + β * (b - a) := by
  nlinarith [mul_nonneg b0 (sub_nonneg.2 hb), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 ha)]

theorem mix_high {a b h : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (ha : a ≤ h) (hb : b ≤ h) : a + β * (b - a) ≤ h := by
  nlinarith [mul_nonneg b0 (sub_nonneg.2 hb), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 ha)]

/-- The leader is on its way from `p` to `q`. -/
def Mix (p q p' : ℝ × ℝ) (β : ℝ) : Prop := p'.1 = p.1 + β * (q.1 - p.1) ∧ p'.2 = p.2 + β * (q.2 - p.2)

theorem Mix.low (h : Mix p q p' β) (b0 : 0 ≤ β) (b1 : β ≤ 1) {t c : ℝ} (hp : c ≤ t * p.1) (hq : c ≤ t * q.1) : c ≤ t * p'.1 := by
  rw [h.1]; have := mix_low b0 b1 hp hq; linarith

theorem Geo.Out.mix {h t : ℝ} (hO : G.Out h t p q) (hM : Mix p q p' β) (b0 : 0 ≤ β) (b1 : β ≤ 1) : G.Out h t p' q :=
  ⟨⟨hM.low b0 b1 hO.1.1 hO.1.2, hO.1.2⟩, by rw [hM.2]; exact mix_high b0 b1 hO.2.1 hO.2.2, hO.2.2⟩

theorem Geo.In.mix {t : ℝ} (hp : G.In ρ Z t p) (hq : G.In ρ Z t q) (hM : Mix p q p' β) (b0 : 0 ≤ β) (b1 : β ≤ 1) : G.In ρ Z t p' := by
  refine ⟨hM.low b0 b1 hp.1 hq.1, by rw [hM.2]; exact mix_low b0 b1 hp.2.1 hq.2.1, by rw [hM.2]; exact mix_high b0 b1 hp.2.2.1 hq.2.2.1,
    fun g h1 h2 => ?_⟩
  have a := hp.2.2.2 g h1 h2
  have b := hq.2.2.2 g h1 h2
  rw [hM.1, hM.2]
  nlinarith [mul_nonneg b0 (sub_nonneg.2 b), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a)]

theorem Geo.Lost.go (h : G.Lost ρ Z X Y p q) (hM : Mix p q p' β) (b0 : 0 ≤ β) (b1 : β ≤ 1) : G.Lost ρ Z X Y p' q := by
  obtain ⟨a, hb, t, ht, ⟨o1, o2⟩ | ⟨⟨o1, o2⟩, o3, o4, o5, o6⟩⟩ := h
  · exact ⟨a, hb, t, ht, .inl ⟨hM.low b0 b1 o1 o2, o2⟩⟩
  · have e2 : p'.2 = p.2 := by rw [hM.2, o3]; ring
    have e1 : t * p.1 ≤ t * p'.1 := hM.low b0 b1 le_rfl o2
    refine ⟨a, hb, t, ht, .inr ⟨⟨o1.trans e1, ?_⟩, by rw [e2]; exact o3, by rw [e2]; exact o4, fun h0 => ?_, by rw [e2]; exact o6⟩⟩
    · have := mix_high b0 b1 o2 (le_refl (t * q.1))
      rw [hM.1]; linarith
    · rw [e2]; refine o5 ?_
      rw [h0, mul_zero] at e1
      have : t * p.1 = 0 := le_antisymm e1 o1
      rcases ht with rfl | rfl <;> linarith

/-- A move of the leader. -/
theorem Geo.Inv.go (h : G.Inv ρ Z X Y p q) (hM : Mix p q p' β) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    G.Base ρ Z X Y p' q ∧ (G.One ρ Z X Y p q → G.One ρ Z X Y p' q) ∧ (G.Two ρ Z X Y p q → G.Two ρ Z X Y p' q) := by
  obtain ⟨hB, -⟩ := h
  refine ⟨⟨hB.low, hB.high, hB.yx, hB.xZ, hB.tgt, by rw [hM.2]; exact mix_high b0 b1 hB.hp hB.hq, hB.hq⟩, ?_, ?_⟩
  · rintro ⟨h3, h⟩
    refine ⟨h3, h.imp ?_ (Or.imp ?_ ?_)⟩
    · rintro ⟨a, t, ht, b, d⟩
      exact ⟨a, t, ht, b.mix d hM b0 b1, d⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨t, ht, h.imp (fun ⟨a, b⟩ => ⟨a, b.mix hM b0 b1⟩) (·.mix hM b0 b1)⟩
    · rintro ⟨a, b, d⟩
      refine ⟨a, fun g g1 g2 => (b g g1 g2).imp id (Or.imp id (·.mix hM b0 b1)), d.imp ?_ ?_⟩
      · rintro ⟨d1, d2⟩
        refine ⟨by rw [hM.2]; exact mix_low b0 b1 d1 le_rfl, fun t ht hc => ?_⟩
        by_contra hq
        push Not at hq
        have hp : t * p.1 < G.c := lt_of_not_ge fun hp => absurd (d2 t ht hp) (not_le.2 hq)
        rw [hM.1] at hc
        have := mix_high (β := β) b0 b1 (h := max (t * p.1) (t * q.1)) (le_max_left _ _) (le_max_right _ _)
        have := max_lt hp hq
        linarith
      · rintro ⟨H, h1, h2, h4⟩
        exact ⟨H, h1, by rw [hM.2]; exact mix_low b0 b1 h2 h4, h4⟩
  · rintro ⟨h2, h1, h⟩
    refine ⟨h2, h1, h.imp ?_ ?_⟩
    · rintro ⟨g, a, a', g3, ha, ha', r1, r2, d, e, w⟩
      refine ⟨g, a + β * (a' - a), a', g3, ⟨mix_low b0 b1 ha.1 ha'.1, mix_high b0 b1 ha.2 ha'.2⟩, ha', ⟨?_, ?_⟩, r2, ?_, e, fun f f3 hf => ?_⟩
      · rw [hM.1, r1.1, r2.1]; ring
      · rw [hM.2, r1.2, r2.2]; ring
      · exact d.imp (fun d => mix_high b0 b1 d le_rfl) id
      · refine (w f f3 hf).imp id fun ⟨e1, e2, e3⟩ => ⟨e1, ?_, e3⟩
        rw [e2, e3]; ring
    · exact (·.go hM b0 b1)

end abstract

section abstract

variable {F : Type} {κ : ℕ} (G : Geo F κ) {ρ Z Ξ Ξ' s s' β t H : ℝ} {X Y X' Y' : F → ℝ} {p q p' q' z : ℝ × ℝ} {f g i : F} {k k' : ℕ}
  {v : Option F}

/-! ## The looks -/

/-- The leader at `p` can serve under `Ξ`: all followers are good or called, `p` is on a ray in order. -/
def Geo.Fit (X : F → ℝ) (p : ℝ × ℝ) (Ξ : ℝ) : Prop :=
  (∀ f, X f = Ξ ∨ X f = G.ro Ξ f ∨ G.ro Ξ f < X f ∧ X f < Ξ ∧ G.Ray p Ξ f (G.r f) 1) ∧
  ∃ f s, (0 ≤ s ∧ s ≤ 1) ∧ G.Ray p Ξ f (G.r f) s ∧ (0 < s → ∀ g, |G.u g| < |G.u f| → X g = G.ro Ξ g)

/-- **A good look of the leader** at `p` under `Ξ`: its new target `z` is on the ray of one follower. -/
def Geo.Sees (X : F → ℝ) (p z : ℝ × ℝ) (Ξ : ℝ) : Prop :=
  (∀ f, X f = Ξ ∨ X f = G.ro Ξ f ∨ G.ro Ξ f < X f ∧ X f < Ξ ∧ G.Ray p Ξ f (G.r f) 1) ∧
  ∃ f s s', (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ s' ∧ s' ≤ 1) ∧ G.Ray p Ξ f (G.r f) s ∧ G.Ray z Ξ f (G.r f) s' ∧
    (s < s' → X f ≠ G.ro Ξ f) ∧ (s' < s → X f = G.ro Ξ f) ∧ (0 < s ∨ 0 < s' → ∀ g, |G.u g| < |G.u f| → X g = G.ro Ξ g)

/-- **A look of the leader in a homecoming** to `H`. -/
def Home (X : F → ℝ) (p z : ℝ × ℝ) (H : ℝ) : Prop :=
  (∀ f, X f = H) ∧ |p.1| ≤ 2 / 5 ∧ p.2 = H + |p.1| / 4 ∧ H ≤ z.2 ∧ z.2 ≤ p.2

/-- **A break of the leader**: sideways, outwards up to `2/5`; or down, if it is not at `2/5` and, nearer to the middle, no
follower is more than `3/4` below. -/
def Breaks (X : F → ℝ) (p z : ℝ × ℝ) : Prop :=
  (z.2 = p.2 ∧ 0 ≤ p.1 * z.1 ∧ ∀ d : ℝ, 0 < d → d ≤ 2 / 5 → d ≤ |p.1| → d ≤ |z.1|) ∨
    (z.1 = p.1 ∧ z.2 ≤ p.2 ∧ (|p.1| < 2 / 5 → ∀ f, p.2 ≤ X f + 3 / 4))

variable {G}

theorem Geo.Sees.snd (h : G.Sees X p z Ξ) : G.Snd X p none Ξ := by
  obtain ⟨h1, f, s, s', hs, -, hr, -, -, -, hn⟩ := h
  exact ⟨fun f => ⟨_, G.rank f, fun _ => rfl, h1 f⟩, f, _, s, G.rank f, fun _ => rfl, hs, hr, fun h0 g hg _ => hn (.inl h0) g hg⟩

theorem abs_side (ht : t = 1 ∨ t = -1) {a : ℝ} (h : 0 ≤ t * a) : |a| = t * a := by
  rcases ht with rfl | rfl
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith)]; ring

theorem side_ex (a : ℝ) : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ 0 ≤ t * a := by
  rcases le_total 0 a with h | h
  · exact ⟨1, .inl rfl, by linarith⟩
  · exact ⟨-1, .inr rfl, by linarith⟩

theorem Breaks.le (h : Breaks X p z) : z.2 ≤ p.2 := by
  rcases h with ⟨h, -⟩ | ⟨-, h, -⟩
  · exact h.le
  · exact h

theorem Breaks.keep (h : Breaks X p z) (ht : t = 1 ∨ t = -1) {d : ℝ} (d0 : 0 < d) (d1 : d ≤ 2 / 5) (hd : d ≤ t * p.1) : d ≤ t * z.1 := by
  rcases h with ⟨-, h, h'⟩ | ⟨h, -⟩
  · have a := h' d d0 d1 (by rw [abs_side ht (by linarith)]; exact hd)
    have : 0 ≤ t * z.1 := by
      by_contra hn
      push Not at hn
      have e : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
      have : (t * p.1) * (t * z.1) = p.1 * z.1 := by linear_combination p.1 * z.1 * e
      nlinarith
    rwa [abs_side ht this] at a
  · rw [h]; exact hd

/-! ## Rays -/

/-- A leader at a place with `t * p.1 > 0` on the ray to `f` is on the side of `f`. -/
theorem Geo.Ray.side (h : G.Ray p Ξ f k s) (h1 : 1 ≤ k) (h2 : k ≤ κ) (s0 : 0 ≤ s) (ht : t = 1 ∨ t = -1) (hp : 0 < t * p.1) : G.sg f = t := by
  obtain ⟨a, -, -⟩ := G.pos f k h1 h2
  have e := h.1
  have := mul_nonneg s0 a.le
  rcases G.side f with e1 | e1 <;> rcases ht with rfl | rfl <;> rw [e1] at e ⊢ <;> nlinarith

/-- Outwards on a ray. -/
theorem Geo.Ray.outer (h : G.Ray p Ξ f (G.r f) s) (h' : G.Ray z Ξ f (G.r f) s') (s0 : 0 ≤ s) (hs : s ≤ s') :
    z.2 ≤ p.2 ∧ ∀ t : ℝ, t = 1 ∨ t = -1 → G.c ≤ t * p.1 → G.c ≤ t * z.1 := by
  obtain ⟨a, b, -⟩ := G.pos f _ (G.rank f).1 (G.rank f).2
  refine ⟨by rw [h.2, h'.2]; nlinarith, fun t ht hc => ?_⟩
  have e := h.side (G.rank f).1 (G.rank f).2 s0 ht (by linarith [G.c_low])
  have e1 : t * p.1 = s * G.A f (G.r f) := by rw [h.1, ← e]; linear_combination s * G.A f (G.r f) * G.sg_mul f
  have e2 : t * z.1 = s' * G.A f (G.r f) := by rw [h'.1, ← e]; linear_combination s' * G.A f (G.r f) * G.sg_mul f
  rw [e1] at hc; rw [e2]; nlinarith

/-- The rays to the followers up to `±2` are in the cone. -/
theorem Geo.Ray.cone (h : G.Ray z Ξ f (G.r f) s) (hs : 0 ≤ s ∧ s ≤ 1) (hf : |G.u f| = 1 ∨ |G.u f| = 2) (h1 : ρ - 1 / 10 ≤ Ξ) (h2 : Ξ ≤ ρ) :
    G.In ρ Ξ (G.sg f) z := by
  obtain ⟨b1, b2, b3, -⟩ := h.box (G.rank f).1 (G.rank f).2 hs.1 hs.2
  obtain ⟨a, b, -⟩ := G.pos f _ (G.rank f).1 (G.rank f).2
  refine ⟨by rw [b3]; exact mul_nonneg hs.1 a.le, by linarith, by linarith, fun g g1 g2 => ?_⟩
  rw [b3, h.2]
  have key : G.B f (G.r f) * G.A g (G.r g) ≤ G.A f (G.r f) * G.B g (G.r g) := by
    rcases hf with hf | hf
    · obtain ⟨c1, c2⟩ := G.mono f g _ _ (G.rank f).1 (G.rank f).2 (G.rank g).1 (G.rank g).2 (.inl (by rw [hf, g2]; norm_num))
      nlinarith
    · obtain rfl := G.inj f g g1.symm (hf.trans g2.symm)
      exact (mul_comm _ _).le
  have := mul_le_mul_of_nonneg_left key hs.1
  nlinarith

theorem Geo.In.lower (h : G.In ρ Z t z) (hZ : Ξ ≤ Z) : G.In ρ Ξ t z :=
  ⟨h.1, h.2.1, h.2.2.1, fun g h1 h2 => le_trans (mul_le_mul_of_nonneg_right (by linarith) (G.pos g _ (G.rank g).1 (G.rank g).2).1.le) (h.2.2.2 g h1 h2)⟩

/-- In the cone the leader is at no signal point beyond the right one of the follower `±2` on its side. -/
theorem Geo.In.not_beyond (h : G.In ρ Z t p) (ht : t = 1 ∨ t = -1) (hr : G.Ray p Ξ i k 1) (h1 : 1 ≤ k) (h2 : k ≤ κ) (hZ : Ξ ≤ Z)
    (hg : G.sg g = G.sg i) (g2 : |G.u g| = 2) : ¬ (G.A i k < G.A g (G.r g) ∧ G.B g (G.r g) < G.B i k) := by
  rintro ⟨c1, c2⟩
  obtain ⟨a, b, -⟩ := G.pos i k h1 h2
  obtain ⟨a', b', -⟩ := G.pos g _ (G.rank g).1 (G.rank g).2
  have e3 := (hr.box h1 h2 zero_le_one le_rfl).2.2.1
  have hs : G.sg i = t := by
    have h0 := h.1
    rcases G.side i with e | e <;> rcases ht with rfl | rfl <;> rw [e] at e3 ⊢ <;> linarith
  have := h.2.2.2 g (hg.trans hs) g2
  rw [← hs, e3, hr.2] at this
  nlinarith [mul_pos a a', mul_nonneg (sub_nonneg.2 hZ) a'.le, mul_pos (sub_pos.2 c2) a', mul_pos (sub_pos.2 c1) b']

theorem Geo.Base.ro_mono (hZ : Ξ ≤ Z) (f : F) : G.ro Ξ f ≤ G.ro Z f := by unfold Geo.ro row; linarith

/-- The height sinks, and the target of the leader changes. -/
theorem Geo.Base.sink (h : G.Base ρ Z X Y p q) (h1 : ρ - 1 / 10 ≤ Ξ) (h2 : Ξ ≤ Z) (hX : ∀ f, X f ≤ Ξ) (hz : z.2 ≤ ρ + 1 / 2) :
    G.Base ρ Ξ X Y p z :=
  ⟨h1, h2.trans h.high, h.yx, hX, fun f hf => (Geo.Base.ro_mono h2 f).trans (h.tgt f hf), h.hp, hz⟩

theorem Geo.Base.high3 (h : G.Base ρ Z X Y p q) (h3 : ∀ f, 3 ≤ |G.u f| → ρ - 1 / 10 ≤ Y f) : ∀ f, 3 ≤ |G.u f| → ρ - 1 / 10 ≤ X f :=
  fun f hf => (h3 f hf).trans (h.yx f)

/-! ## The first phase -/

/-- **A call in the first phase** keeps it: the called follower is next to the middle, or it is `±2` and its target is not below
its right row. -/
theorem Geo.One.call (hB : G.Base ρ Z X Y p q) (h : G.One ρ Z X Y p q) (hY : ∀ j, j ≠ i → Y' j = Y j)
    (hC : G.Call X Y' p i Ξ k) (hS : G.Snd X p (some i) Ξ') : ∃ Z' ≤ Z, G.Base ρ Z' X Y' p q ∧ G.One ρ Z' X Y' p q := by
  obtain ⟨h3, h⟩ := h
  obtain ⟨le, ⟨f₀, -, f3, e0⟩, nr⟩ := hC.read hS (hB.high3 h3) hB.hp
  have low : ρ - 1 / 10 ≤ Ξ := e0 ▸ hB.high3 h3 f₀ f3
  have high : Ξ ≤ Z := e0 ▸ hB.xZ f₀
  obtain ⟨r1, r2⟩ := hC.rank
  obtain ⟨a, b, -⟩ := G.pos i k r1 r2
  obtain ⟨b1, b2, b3, b4⟩ := hC.sig.box r1 r2 zero_le_one le_rfl
  rw [one_mul] at b3
  have hp2 : p.2 < Ξ := by rw [hC.sig.2]; linarith
  have base : ∀ Z', ρ - 1 / 10 ≤ Z' → Z' ≤ Z → (∀ f, X f ≤ Z') → (2 ≤ |G.u i| → G.ro Z' i ≤ Y' i) → G.Base ρ Z' X Y' p q :=
    fun Z' c1 c2 c3 c4 => by
      have hb := hB.sink (z := q) c1 c2 c3 hB.hq
      refine ⟨c1, hb.high, fun f => ?_, c3, fun f hf => ?_, hB.hp, hB.hq⟩ <;> by_cases e : f = i
      · rw [e]; exact hC.tgt.2
      · rw [hY f e]; exact hB.yx f
      · rw [e] at hf ⊢; exact c4 hf
      · rw [hY f e]; exact hb.tgt f hf
  have idle : |G.u i| < 3 → ∀ f, 3 ≤ |G.u f| → ρ - 1 / 10 ≤ Y' f := fun h f hf => by
    rw [hY f fun e => by rw [e] at hf; linarith]; exact h3 f hf
  rcases h with ⟨hD, t, ht, c1, c2⟩ | ⟨t, ht, hW⟩ | ⟨⟨g₀, g1, g2⟩, hE, hM⟩
  · rcases G.cols i with hi | hi | hi
    · exact ⟨Z, le_rfl, base Z hB.low le_rfl hB.xZ fun h => by linarith, idle (by linarith), .inl ⟨hD, t, ht, c1, c2⟩⟩
    · have hk : k ≤ G.r i := by
        by_contra hk
        push Not at hk
        exact c1.not_beyond ht hC.sig r1 r2 high rfl hi (G.mono i i _ _ (G.rank i).1 (G.rank i).2 r1 r2 (.inr ⟨rfl, hk⟩))
      have hk : (k : ℝ) ≤ G.r i := by exact_mod_cast hk
      refine ⟨Ξ, high, base Ξ low high le fun _ => le_trans ?_ hC.tgt.1, idle (by linarith), .inl ⟨hD, t, ht, c1.lower high, c2.lower high⟩⟩
      unfold Geo.ro row; linarith
    · exfalso
      obtain ⟨g, g1, g2⟩ := G.ex (G.sg i) (G.side i) 2 (.inr (.inl rfl))
      exact c1.not_beyond ht hC.sig r1 r2 high g1 g2 (G.mono g i _ _ (G.rank g).1 (G.rank g).2 r1 r2 (.inl (by rw [g2]; linarith)))
  · have hp : G.c ≤ t * p.1 := by rcases hW with ⟨-, h⟩ | h <;> exact h.1.1
    have hi : |G.u i| = 1 := by
      by_contra hi
      have : 1 < |G.u i| := by rcases G.cols i with h | h | h <;> [exact absurd h hi; linarith; linarith]
      have hc := G.far i k r1 r2 this
      have hs := hC.sig.side r1 r2 zero_le_one ht (by linarith [G.c_low])
      rw [hs] at b3; linarith
    exact ⟨Z, le_rfl, base Z hB.low le_rfl hB.xZ fun h => by linarith, idle (by linarith), .inr (.inl ⟨t, ht, hW⟩)⟩
  · have hi : |G.u i| = 1 := by
      by_contra hi
      have : 1 < |G.u i| := by rcases G.cols i with h | h | h <;> [exact absurd h hi; linarith; linarith]
      have := nr g₀ (by rw [g1]; exact this)
      linarith [hB.yx g₀, G.ro_le (Z := Ξ) g₀, hB.high]
    have hc := G.near i k r1 r2 hi
    obtain ⟨m1, m2⟩ := hM.resolve_right (by rintro ⟨H, d1, d2, -⟩; linarith [d1 f₀])
    have hO : G.Out ρ (G.sg i) p q := ⟨⟨by rw [b3]; exact hc, m2 _ (G.side i) (by rw [b3]; exact hc)⟩, by linarith [hB.high], by linarith [hB.high]⟩
    refine ⟨Z, le_rfl, base Z hB.low le_rfl hB.xZ fun h => by linarith, idle (by linarith), .inr ?_⟩
    by_cases hall : ∃ g, |G.u g| = 1 ∧ ρ - 1 / 10 ≤ Y' g
    · refine .inr ⟨hall, fun g e1 e2 => ?_, .inl ⟨m1, m2⟩⟩
      by_cases e : g = i
      · rw [e]; exact .inr (.inr hO)
      · rw [hY g e] at e2; exact hE g e1 e2
    · left
      push Not at hall
      obtain ⟨g, e1, e2⟩ := G.ex (-G.sg i) (by rcases G.side i with h | h <;> rw [h] <;> norm_num) 1 (.inl rfl)
      have e : g ≠ i := fun e => by rw [e] at e1; rcases G.side i with h | h <;> rw [h] at e1 <;> norm_num at e1
      have e3 := hall g e2
      rw [hY g e] at e3
      rcases hE g e2 e3 with h | h | h
      · exact ⟨_, G.side i, .inl ⟨h, hO⟩⟩
      · have := h f₀
        exact ⟨_, G.side i, .inr ⟨hO.1, by linarith, by linarith⟩⟩
      · exfalso
        have := h.1.1
        rw [e1] at this
        have := G.c_low
        linarith

/-- **In the first phase no follower at distance at least `3` is called.** -/
theorem Geo.One.not_far (hB : G.Base ρ Z X Y p q) (h : G.One ρ Z X Y p q) (hC : G.Call X Y' p i Ξ k) (hS : G.Snd X p (some i) Ξ') :
    ¬ 3 ≤ |G.u i| := fun hi => by
  obtain ⟨h3, h⟩ := h
  obtain ⟨-, ⟨f₀, -, -, e0⟩, nr⟩ := hC.read hS (hB.high3 h3) hB.hp
  have high : Ξ ≤ Z := e0 ▸ hB.xZ f₀
  obtain ⟨r1, r2⟩ := hC.rank
  have b3 := (hC.sig.box r1 r2 zero_le_one le_rfl).2.2.1
  rcases h with ⟨-, t, ht, c1, -⟩ | ⟨t, ht, hW⟩ | ⟨⟨g₀, g1, g2⟩, -⟩
  · obtain ⟨g, g1, g2⟩ := G.ex (G.sg i) (G.side i) 2 (.inr (.inl rfl))
    exact c1.not_beyond ht hC.sig r1 r2 high g1 g2 (G.mono g i _ _ (G.rank g).1 (G.rank g).2 r1 r2 (.inl (by rw [g2]; linarith)))
  · have hp : G.c ≤ t * p.1 := by rcases hW with ⟨-, h⟩ | h <;> exact h.1.1
    have hc := G.far i k r1 r2 (by linarith)
    rw [hC.sig.side r1 r2 zero_le_one ht (by linarith [G.c_low])] at b3; linarith
  · have := nr g₀ (by rw [g1]; linarith)
    linarith [hB.yx g₀, G.ro_le (Z := Ξ) g₀, hB.high]

/-- A ray to a follower next to the middle, or a ray with a place or a target off the middle column. -/
theorem Geo.Sees.ray (h : G.Sees X p z Ξ) : ∃ f s s', (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ s' ∧ s' ≤ 1) ∧ G.Ray p Ξ f (G.r f) s ∧ G.Ray z Ξ f (G.r f) s' ∧
    (s < s' → X f ≠ G.ro Ξ f) ∧ (s' < s → X f = G.ro Ξ f) ∧
      (|G.u f| = 1 ∨ (0 < s ∨ 0 < s') ∧ ∀ g, |G.u g| < |G.u f| → X g = G.ro Ξ g) := by
  obtain ⟨-, f, s, s', hs, hs', r, r', d1, d2, d3⟩ := h
  by_cases h0 : 0 < s ∨ 0 < s'
  · exact ⟨f, s, s', hs, hs', r, r', d1, d2, .inr ⟨h0, d3 h0⟩⟩
  · push Not at h0
    obtain rfl := le_antisymm h0.1 hs.1
    obtain rfl := le_antisymm h0.2 hs'.1
    obtain ⟨g, -, hg⟩ := G.ex 1 (.inl rfl) 1 (.inl rfl)
    refine ⟨g, 0, 0, hs, hs, ?_, ?_, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _), .inl hg⟩
    · exact ⟨by rw [r.1]; ring, by rw [r.2]; ring⟩
    · exact ⟨by rw [r'.1]; ring, by rw [r'.2]; ring⟩

/-- **A good look of the leader in the first phase** keeps it, or the second phase begins: the ray goes to a follower at distance at
least `3`, and the followers `±2` rest on their rows. -/
theorem Geo.One.look (hB : G.Base ρ Z X Y p p) (h : G.One ρ Z X Y p p) (hL : G.Sees X p z Ξ) :
    ∃ Z' ≤ Z, G.Base ρ Z' X Y p z ∧ (G.One ρ Z' X Y p z ∨ G.Two ρ Z' X Y p z) := by
  obtain ⟨h3, h⟩ := h
  have hS := hL.snd
  obtain ⟨f₀, f3, e0⟩ := hS.read (hB.high3 h3) hB.hp
  have low : ρ - 1 / 10 ≤ Ξ := e0 ▸ hB.high3 h3 f₀ f3
  have high : Ξ ≤ Z := e0 ▸ hB.xZ f₀
  obtain ⟨f, s, s', hs, hs', r, r', d1, d2, hf⟩ := hL.ray
  obtain ⟨a, b, -⟩ := G.pos f _ (G.rank f).1 (G.rank f).2
  have bz := r'.box (G.rank f).1 (G.rank f).2 hs'.1 hs'.2
  have hz : z.2 ≤ ρ + 1 / 2 := by linarith [bz.1, hB.high]
  have hBΞ := hB.sink low high hS.le hz
  have hBZ := hB.sink hB.low le_rfl hB.xZ hz
  have tame : Deep ρ X → |G.u f| = 1 ∨ |G.u f| = 2 → ∃ Z' ≤ Z, G.Base ρ Z' X Y p z ∧ (G.One ρ Z' X Y p z ∨ G.Two ρ Z' X Y p z) :=
    fun hD hf => ⟨Ξ, high, hBΞ, .inl ⟨h3, .inl ⟨hD, _, G.side f, r.cone hs hf low (high.trans hB.high), r'.cone hs' hf low (high.trans hB.high)⟩⟩⟩
  have home : s' < s → |G.u f| = 1 → ∃ Z' ≤ Z, G.Base ρ Z' X Y p z ∧ (G.One ρ Z' X Y p z ∨ G.Two ρ Z' X Y p z) := fun hs hf =>
    tame ⟨f, by rw [d2 hs]; linarith [G.ro_le (Z := Ξ) f, hB.high]⟩ (.inl hf)
  rcases h with ⟨hD, -⟩ | ⟨t, ht, hW⟩ | ⟨⟨g₀, g1, g2⟩, hE, -⟩
  · rcases G.cols f with h1 | h1 | h1
    · exact tame hD (.inl h1)
    · exact tame hD (.inr h1)
    obtain ⟨-, nr⟩ := hf.resolve_left (by linarith)
    have rows : ∀ g, |G.u g| = 2 → X g = G.ro Ξ g := fun g hg => nr g (by linarith)
    obtain rfl : Ξ = Z := by
      obtain ⟨g, -, hg⟩ := G.ex 1 (.inl rfl) 2 (.inr (.inl rfl))
      have c1 := hB.tgt g hg.ge
      have c2 := hB.yx g
      rw [rows g hg] at c2
      have : Z - (G.r g + 1 / 2) ≤ Ξ - (G.r g + 1 / 2) := c1.trans c2
      linarith
    refine ⟨Ξ, le_rfl, hBZ, .inr ⟨rows, fun g hg => (nr g (by linarith)).le, .inl ⟨f, s, s', h1, hs, hs', r, r', ?_, fun g hg => (nr g hg).le,
      fun j j3 hj => ?_⟩⟩⟩
    · rcases le_or_gt s s' with h | h
      · exact .inl h
      · exact .inr (d2 h).le
    · linarith [h3 j j3, G.ro_le (Z := Ξ) j, hB.high]
  · have hp : G.c ≤ t * p.1 := by rcases hW with ⟨-, h⟩ | h <;> exact h.1.1
    have c0 := G.c_low
    have e1 := r.side (G.rank f).1 (G.rank f).2 hs.1 ht (by linarith)
    have hf1 : |G.u f| = 1 := by
      by_contra hi
      have : 1 < |G.u f| := by rcases G.cols f with h | h | h <;> [exact absurd h hi; linarith; linarith]
      have hc := G.far f _ (G.rank f).1 (G.rank f).2 this
      have b3 := (r.box (G.rank f).1 (G.rank f).2 hs.1 hs.2).2.2.1
      rw [e1] at b3; nlinarith
    rcases le_or_gt s s' with h | h
    · obtain ⟨o1, o2⟩ := r.outer r' hs.1 h
      have o3 := o2 t ht hp
      refine ⟨Z, le_rfl, hBZ, .inl ⟨h3, .inr (.inl ⟨t, ht, hW.imp ?_ ?_⟩)⟩⟩
      · exact fun ⟨a, b⟩ => ⟨a, ⟨hp, o3⟩, b.2.1, o1.trans b.2.1⟩
      · exact fun b => ⟨⟨hp, o3⟩, b.2.1, o1.trans b.2.1⟩
    · exact home h hf1
  · have hf1 : |G.u f| = 1 := by
      by_contra hi
      have : 1 < |G.u f| := by rcases G.cols f with h | h | h <;> [exact absurd h hi; linarith; linarith]
      have := (hf.resolve_left hi).2 g₀ (by rw [g1]; exact this)
      linarith [hB.yx g₀, G.ro_le (Z := Ξ) g₀, hB.high]
    rcases le_or_gt s s' with h | h
    · obtain ⟨o1, o2⟩ := r.outer r' hs.1 h
      refine ⟨Z, le_rfl, hBZ, .inl ⟨h3, .inr (.inr ⟨⟨g₀, g1, g2⟩, fun g e1 e2 => (hE g e1 e2).imp id (Or.imp id fun b => ?_), .inl ⟨o1, o2⟩⟩)⟩⟩
      exact ⟨⟨b.1.1, o2 _ (G.side g) b.1.1⟩, b.2.1, o1.trans b.2.1⟩
    · exact home h hf1

/-- **A homecoming in the first phase**: only while a follower next to the middle has not been called. -/
theorem Geo.One.home (hB : G.Base ρ Z X Y p p) (h : G.One ρ Z X Y p p) (hH : Home X p z H) : G.Base ρ Z X Y p z ∧ G.One ρ Z X Y p z := by
  obtain ⟨h3, h⟩ := h
  obtain ⟨hX, h4, e2, z1, z2⟩ := hH
  refine ⟨hB.sink hB.low le_rfl hB.xZ (z2.trans hB.hp), h3, ?_⟩
  have low : ρ - 1 / 10 ≤ H := by
    obtain ⟨f, -, hf⟩ := G.ex 1 (.inl rfl) 3 (.inr (.inr rfl))
    exact hX f ▸ hB.high3 h3 f hf.ge
  have nD : ¬ Deep ρ X := by rintro ⟨f, hf⟩; rw [hX f] at hf; linarith
  have c0 := G.c_low
  have far : ∀ t : ℝ, t = 1 ∨ t = -1 → G.c ≤ t * p.1 → G.c ≤ |p.1| := fun t ht h => by rw [abs_side ht (by linarith)]; exact h
  rcases h with ⟨hD, -⟩ | ⟨t, ht, ⟨hD, -⟩ | hW⟩ | ⟨h1, hE, -⟩
  · exact absurd hD nD
  · exact absurd hD nD
  · have := far t ht hW.1.1
    linarith [hW.2.1]
  · refine .inr (.inr ⟨h1, fun g e1 e2 => .inr (.inl fun f => ?_), .inr ⟨H, fun f => (hX f).le, by linarith [abs_nonneg p.1], z1⟩⟩)
    rcases hE g e1 e2 with h | h | h
    · exact absurd h nD
    · exact h f
    · have := far _ (G.side g) h.1.1
      rw [hX f]; linarith [h.2.1]

/-- **A break in the first phase** keeps it. -/
theorem Geo.One.brk (hB : G.Base ρ Z X Y p p) (h : G.One ρ Z X Y p p) (hK : Breaks X p z) : G.Base ρ Z X Y p z ∧ G.One ρ Z X Y p z := by
  obtain ⟨h3, h⟩ := h
  have hz := hK.le
  refine ⟨hB.sink hB.low le_rfl hB.xZ (hz.trans hB.hp), h3, ?_⟩
  have c0 := G.c_low
  have c1 := G.c_high
  have keep : ∀ t : ℝ, t = 1 ∨ t = -1 → G.c ≤ t * p.1 → G.c ≤ t * z.1 := fun t ht h => hK.keep ht (by linarith) (by linarith) h
  have out : ∀ {h t}, (t = 1 ∨ t = -1) → G.Out h t p p → G.Out h t p z := fun ht hO => ⟨⟨hO.1.1, keep _ ht hO.1.1⟩, hO.2.1, hz.trans hO.2.1⟩
  rcases h with ⟨hD, t, ht, i1, -⟩ | ⟨t, ht, hW⟩ | ⟨h1, hE, -⟩
  · by_cases hp : 2 / 5 ≤ |p.1|
    · have e := abs_side ht i1.1
      have hc : G.c ≤ t * p.1 := by linarith
      exact .inr (.inl ⟨t, ht, .inl ⟨hD, ⟨hc, keep t ht hc⟩, i1.2.2.1, hz.trans i1.2.2.1⟩⟩)
    · push Not at hp
      left
      have e2 : z.2 = p.2 := by
        rcases hK with ⟨e, -⟩ | ⟨-, -, h⟩
        · exact e
        · obtain ⟨f, hf⟩ := hD
          linarith [h hp f, i1.2.1]
      refine ⟨hD, ?_⟩
      by_cases h0 : p.1 = 0
      · obtain ⟨t', ht', hs⟩ := side_ex z.1
        obtain ⟨g, g1, g2⟩ := G.ex t ht 2 (.inr (.inl rfl))
        have := i1.2.2.2 g g1 g2
        rw [h0, mul_zero, zero_mul] at this
        have hZ : Z - p.2 ≤ 0 := by
          by_contra hn
          push Not at hn
          linarith [mul_pos hn (G.pos g _ (G.rank g).1 (G.rank g).2).1]
        have key : ∀ a : ℝ, 0 ≤ a → ∀ g, (Z - p.2) * G.A g (G.r g) ≤ a * G.B g (G.r g) := fun a ha g => by
          obtain ⟨a1, a2, -⟩ := G.pos g _ (G.rank g).1 (G.rank g).2
          nlinarith [mul_nonneg ha a2.le, mul_nonneg (neg_nonneg.2 hZ) a1.le]
        refine ⟨t', ht', ⟨by rw [h0, mul_zero], i1.2.1, i1.2.2.1, fun g _ _ => key _ (by rw [h0, mul_zero]) g⟩, hs, ?_, ?_, fun g _ _ => ?_⟩
        · rw [e2]; exact i1.2.1
        · rw [e2]; exact i1.2.2.1
        · rw [e2]; exact key _ hs g
      · have hpos : 0 < t * p.1 := by rw [← abs_side ht i1.1]; exact abs_pos.2 h0
        have hle := hK.keep ht hpos (by rw [← abs_side ht i1.1]; exact hp.le) le_rfl
        refine ⟨t, ht, i1, hpos.le.trans hle, by rw [e2]; exact i1.2.1, by rw [e2]; exact i1.2.2.1, fun g g1 g2 => ?_⟩
        rw [e2]
        exact (i1.2.2.2 g g1 g2).trans (mul_le_mul_of_nonneg_right hle (G.pos g _ (G.rank g).1 (G.rank g).2).2.1.le)
  · exact .inr (.inl ⟨t, ht, hW.imp (And.imp id (out ht)) (out ht)⟩)
  · exact .inr (.inr ⟨h1, fun g e1 e2 => (hE g e1 e2).imp id (Or.imp id (out (G.side g))), .inl ⟨hz, keep⟩⟩)

/-! ## The second phase -/

theorem ro_eq (h : G.ro Z f = G.ro Ξ f) : Ξ = Z := by
  have h : Z - (G.r f + 1 / 2) = Ξ - (G.r f + 1 / 2) := h
  linarith

/-- **The followers `±2` on their rows tell the height** of a sound view. -/
theorem Geo.Snd.fixed (h : G.Snd X p v Ξ) (h2 : ∀ f, |G.u f| = 2 → X f = G.ro Z f) (hp : Z - 1 < p.2) : Ξ = Z := by
  obtain ⟨b1, -⟩ := h.box
  have key : ∀ f g, G.sg f ≠ G.sg g → |G.u f| = 2 → |G.u g| = 2 → some f ≠ v → Ξ = Z := fun f g hne hf hg hv => by
    obtain ⟨k, hk, e, a⟩ := h.valid f
    obtain rfl := e hv
    rw [h2 f hf] at a
    rcases a with a | a | ⟨a, -, a'⟩
    · linarith [G.ro_le (Z := Z) f]
    · exact ro_eq a
    have a : Ξ - (G.r f + 1 / 2) < Z - (G.r f + 1 / 2) := a
    obtain ⟨k', hk', -, c⟩ := h.valid g
    rw [h2 g hg] at c
    rcases c with c | c | ⟨-, -, c⟩
    · linarith [G.ro_le (Z := Z) g]
    · have c : Z - (G.r g + 1 / 2) = Ξ - (k' + 1 / 2) := c
      have : (k' : ℝ) < G.r g := by linarith
      have : k' + 1 ≤ G.r g := by exact_mod_cast this
      have : (k' : ℝ) + 1 ≤ G.r g := by exact_mod_cast this
      linarith
    · exact absurd (congrArg G.sg (a'.inj c hk.1 hk.2 hk'.1 hk'.2 one_pos zero_le_one).2.1) hne
  obtain ⟨f, f1, f2⟩ := G.ex 1 (.inl rfl) 2 (.inr (.inl rfl))
  obtain ⟨g, g1, g2⟩ := G.ex (-1) (.inr rfl) 2 (.inr (.inl rfl))
  have hne : G.sg f ≠ G.sg g := by rw [f1, g1]; norm_num
  by_cases hv : some f = v
  · refine key g f hne.symm g2 f2 fun hv' => hne ?_
    rw [Option.some.inj (hv.trans hv'.symm)]
  · exact key f g hne f2 g2 hv

theorem Geo.Call.fixed (h : G.Call X Y' p i Ξ k) (h2 : ∀ f, |G.u f| = 2 → X f = G.ro Z f) (hp : Z - 1 < p.2) : Ξ = Z := by
  obtain ⟨b1, -⟩ := h.sig.box h.rank.1 h.rank.2 zero_le_one le_rfl
  have key : ∀ f, |G.u f| = 2 → f ≠ i → Ξ = Z := fun f hf hi => by
    rcases h.rest f hi with a | a <;> rw [h2 f hf] at a
    · linarith [G.ro_le (Z := Z) f]
    · exact ro_eq a
  obtain ⟨f, f1, f2⟩ := G.ex 1 (.inl rfl) 2 (.inr (.inl rfl))
  obtain ⟨g, g1, g2⟩ := G.ex (-1) (.inr rfl) 2 (.inr (.inl rfl))
  by_cases hv : f = i
  · refine key g g2 fun hv' => ?_
    rw [hv, ← hv', g1] at f1; norm_num at f1
  · exact key f f2 hv

/-- A follower that spoils the views is neither on `Z` nor on its row. -/
theorem Geo.Bad.not_good (h : G.Bad Z X Y f) (hY : Y f ≤ X f) : X f ≠ Z ∧ X f ≠ G.ro Z f := by
  have := G.ro_le (Z := Z) f
  rcases h with h | ⟨-, h, h'⟩
  · exact ⟨fun e => by linarith, h.ne⟩
  · exact ⟨h.ne, (h'.trans_le hY).ne'⟩

theorem Geo.Good.high (hB : G.Base ρ Z X Y p q) (h : G.Good Z X Y p q) : ρ - 9 / 20 ≤ p.2 ∧ |p.1| ≤ 1 / 3 := by
  obtain ⟨g, a, a', -, ha, -, r, -⟩ := h
  obtain ⟨-, b, -, d⟩ := r.box (G.rank g).1 (G.rank g).2 ha.1 ha.2
  exact ⟨by linarith [hB.low], d⟩

/-- The state after a call, but for the target of the called follower. -/
theorem Geo.Base.called (hB : G.Base ρ Z X Y p q) (hY : ∀ j, j ≠ i → Y' j = Y j) (hC : G.Call X Y' p i Ξ k)
    (c4 : 2 ≤ |G.u i| → G.ro Z i ≤ Y' i) : G.Base ρ Z X Y' p q := by
  refine ⟨hB.low, hB.high, fun f => ?_, hB.xZ, fun f hf => ?_, hB.hp, hB.hq⟩ <;> by_cases e : f = i
  · rw [e]; exact hC.tgt.2
  · rw [hY f e]; exact hB.yx f
  · rw [e] at hf ⊢; exact c4 hf
  · rw [hY f e]; exact hB.tgt f hf

/-- **A lost follower stays lost by a call**: only this follower can be called. -/
theorem Geo.Lost.call (hB : G.Base ρ Z X Y p q) (h2 : ∀ f, |G.u f| = 2 → X f = G.ro Z f) (h : G.Lost ρ Z X Y p q)
    (hY : ∀ j, j ≠ i → Y' j = Y j) (hC : G.Call X Y' p i Ξ k) : G.Base ρ Z X Y' p q ∧ G.Lost ρ Z X Y' p q := by
  obtain ⟨a, hb, t, ht, h⟩ := h
  obtain ⟨r1, r2⟩ := hC.rank
  obtain ⟨b1, b2, b3, b4⟩ := hC.sig.box r1 r2 zero_le_one le_rfl
  rw [one_mul] at b3
  rcases h with ⟨h, -⟩ | ⟨o1, o2, o3, o4, o5⟩
  · have := abs_side ht (by linarith : 0 ≤ t * p.1); linarith
  obtain rfl := hC.fixed h2 (by linarith [hB.high])
  obtain ⟨n1, n2⟩ := hb.not_good (hB.yx a)
  obtain rfl : a = i := by
    by_contra e
    exact (hC.rest a e).elim n1 n2
  obtain ⟨a1, a2, -⟩ := G.pos a k r1 r2
  rcases hb with hb | ⟨g3, b5, b6⟩
  · exact ⟨hB.called hY hC fun h => by linarith [hB.tgt a h, hB.yx a], a, .inl hb, t, ht, .inr ⟨o1, o2, o3, o4, o5⟩⟩
  · have hs : G.sg a = t := by
      have h0 := o1.1
      rcases G.side a with e | e <;> rcases ht with rfl | rfl <;> rw [e] at b3 ⊢ <;> linarith
    have hB' := o5 g3 hs
    rw [hC.sig.2] at hB'
    have hk : k < G.r a := by
      by_contra hk
      push Not at hk
      rcases hk.lt_or_eq with hk | hk
      · linarith [(G.mono a a _ _ (G.rank a).1 (G.rank a).2 r1 r2 (.inr ⟨rfl, hk⟩)).2]
      · rw [← hk] at hB'; linarith
    have hk : (k : ℝ) < G.r a := by exact_mod_cast hk
    have hr : G.ro Ξ a < Y' a := lt_of_lt_of_le (by unfold Geo.ro row; linarith) hC.tgt.1
    exact ⟨hB.called hY hC fun _ => hr.le, a, .inr ⟨g3, b5, hr⟩, t, ht, .inr ⟨o1, o2, o3, o4, o5⟩⟩

/-- **A call in the second phase** keeps it with the same height; its target is not below the right row, but for followers next to
the middle. -/
theorem Geo.Two.call (hB : G.Base ρ Z X Y p q) (h : G.Two ρ Z X Y p q) (hY : ∀ j, j ≠ i → Y' j = Y j) (hC : G.Call X Y' p i Ξ k) :
    G.Base ρ Z X Y' p q ∧ G.Two ρ Z X Y' p q := by
  obtain ⟨h2, h1, h⟩ := h
  rcases h with h | h
  · obtain ⟨r1, r2⟩ := hC.rank
    obtain rfl := hC.fixed h2 (by linarith [(h.high hB).1, hB.high])
    obtain ⟨g, a, a', g3, ha, ha', r, r', d, e, w⟩ := h
    obtain ⟨rfl, rfl, rfl⟩ := hC.sig.inj r r1 r2 (G.rank g).1 (G.rank g).2 one_pos ha.1
    refine ⟨hB.called hY hC fun _ => hC.tgt.1, h2, h1, .inl ⟨i, 1, a', g3, ha, ha', r, r', d, e, fun f f3 hf => ?_⟩⟩
    by_cases hfi : f = i
    · rcases d with d | d
      · exact .inr ⟨hfi, rfl, le_antisymm ha'.2 d⟩
      · exact .inl (hfi ▸ d)
    · rw [hY f hfi] at hf; exact w f f3 hf
  · obtain ⟨a, b⟩ := h.call hB h2 hY hC
    exact ⟨a, h2, h1, .inr b⟩

/-- A lost follower does not depend on the target of the leader. -/
theorem Geo.Lost.still (h : G.Lost ρ Z X Y p q) : G.Lost ρ Z X Y p p := by
  obtain ⟨a, hb, t, ht, h⟩ := h
  exact ⟨a, hb, t, ht, h.imp (fun h => ⟨h.1, h.1⟩) fun ⟨o1, _, o3⟩ => ⟨⟨o1.1, le_rfl⟩, rfl, o3⟩⟩

/-- A lost follower spoils a good look of the leader. -/
theorem Geo.Lost.no_look (hB : G.Base ρ Z X Y p p) (h2 : ∀ f, |G.u f| = 2 → X f = G.ro Z f) (h : G.Lost ρ Z X Y p p) (hL : G.Sees X p z Ξ) : False := by
  obtain ⟨a, hb, t, ht, h⟩ := h
  rcases h with ⟨h, -⟩ | ⟨o1, o2, o3, o4, o5⟩
  · have := abs_side ht (by linarith : 0 ≤ t * p.1); linarith [hL.snd.box.2.2]
  obtain rfl := hL.snd.fixed h2 (by linarith [hB.high])
  obtain ⟨n1, n2⟩ := hb.not_good (hB.yx a)
  rcases hL.1 a with h | h | ⟨h1, h3, h4⟩
  · exact n1 h
  · exact n2 h
  · obtain ⟨a1, -, -⟩ := G.pos a _ (G.rank a).1 (G.rank a).2
    have b3 := (h4.box (G.rank a).1 (G.rank a).2 zero_le_one le_rfl).2.2.1
    rcases hb with hb | ⟨g3, -⟩
    · exact lt_asymm hb h1
    · have hs : G.sg a = t := by
        have h0 := o1.1
        rcases G.side a with e | e <;> rcases ht with rfl | rfl <;> rw [e] at b3 ⊢ <;> linarith
      have := o5 g3 hs
      rw [h4.2] at this; linarith

/-- **A good look of the leader in the second phase** keeps it with the same height. -/
theorem Geo.Two.look (hB : G.Base ρ Z X Y p p) (h : G.Two ρ Z X Y p p) (hL : G.Sees X p z Ξ) : G.Base ρ Z X Y p z ∧ G.Two ρ Z X Y p z := by
  obtain ⟨h2, h1, h⟩ := h
  have h := h.resolve_right fun h => h.no_look hB h2 hL
  obtain rfl := hL.snd.fixed h2 (by linarith [(h.high hB).1, hB.high])
  obtain ⟨hV, f, s, s', hs, hs', r, r', d1, d2, d3⟩ := hL
  obtain ⟨g, a, a', g3, ha, ha', rg, -, -, e, w⟩ := h
  have rf := G.rank f
  have rg' := G.rank g
  refine ⟨hB.sink hB.low le_rfl hB.xZ (by linarith [(r'.box rf.1 rf.2 hs'.1 hs'.2).1, hB.high]), h2, h1, .inl ?_⟩
  have at0 : s = 0 → ¬ a = 1 := fun h0 h1' => by
    have := (G.pos g _ rg'.1 rg'.2).2.1
    have e1 := r.2
    rw [rg.2, h0, h1'] at e1; linarith
  by_cases h0 : 0 < s ∨ 0 < s'
  · have hf3 : 3 ≤ |G.u f| := by
      rcases hs.1.lt_or_eq with hs0 | hs0
      · rw [(r.inj rg rf.1 rf.2 rg'.1 rg'.2 hs0 ha.1).2.1]; exact g3
      · have hs1 : s < s' := by rcases h0 with h0 | h0 <;> linarith
        by_contra hlt
        have hX : X f ≤ G.ro Ξ f := by
          rcases G.cols f with c | c | c
          · exact h1 f c
          · exact (h2 f c).le
          · exact absurd c hlt
        refine d1 hs1 ?_
        rcases hV f with c | c | ⟨c, -⟩
        · linarith [G.ro_le (Z := Ξ) f]
        · exact c
        · linarith
    refine ⟨f, s, s', hf3, hs, hs', r, r', ?_, fun j hj => (d3 h0 j hj).le, fun j j3 hj => ?_⟩
    · rcases le_or_gt s s' with h | h
      · exact .inl h
      · exact .inr (d2 h).le
    · rcases w j j3 hj with c | ⟨c, c1, -⟩
      · exact .inl c
      · rcases hs.1.lt_or_eq with hs0 | hs0
        · obtain ⟨q1, q2, -⟩ := r.inj rg rf.1 rf.2 rg'.1 rg'.2 hs0 ha.1
          rcases hs'.2.lt_or_eq with c3 | c3
          · left; rw [c, ← q2, d2 (by linarith)]
          · exact .inr ⟨c.trans q2.symm, q1.trans c1, c3⟩
        · exact absurd c1 (at0 hs0.symm)
  · push Not at h0
    have hs0 := le_antisymm h0.1 hs.1
    have hs1 := le_antisymm h0.2 hs'.1
    refine ⟨g, 0, 0, g3, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, .inl le_rfl, e, fun j j3 hj => ?_⟩
    · rw [r.1, hs0]; ring
    · rw [r.2, hs0]; ring
    · rw [r'.1, hs1]; ring
    · rw [r'.2, hs1]; ring
    · exact .inl ((w j j3 hj).resolve_right fun c => at0 hs0 c.2.1)

/-- **No homecoming in the second phase**, if the break is not complete. -/
theorem Geo.Two.no_home (hB : G.Base ρ Z X Y p p) (h : G.Two ρ Z X Y p p) (hH : Home X p z H) (hW : |p.1| = 2 / 5 → ∃ f, X f < p.2 - 1 / 10) : False := by
  obtain ⟨h2, -, h⟩ := h
  obtain ⟨hX, h4, e2, -, -⟩ := hH
  obtain ⟨g, -, hg⟩ := G.ex 1 (.inl rfl) 2 (.inr (.inl rfl))
  have a := h2 g hg
  rw [hX g] at a
  have a' := G.ro_le (Z := Z) g
  have low := hB.high
  rcases h with h | ⟨-, -, t, ht, ⟨h, -⟩ | ⟨-, -, h, -⟩⟩
  · linarith [(h.high hB).1]
  · rw [← abs_side ht (by linarith)] at h
    have e : |p.1| = 2 / 5 := le_antisymm h4 h
    obtain ⟨f, hf⟩ := hW e
    rw [hX f, e2, e] at hf; linarith
  · linarith

/-- Near the height `Z` and less than `2/5` from the middle a break goes sideways: the followers `±2` are low. -/
theorem Breaks.flat (hB : G.Base ρ Z X Y p q) (h2 : ∀ f, |G.u f| = 2 → X f = G.ro Z f) (hK : Breaks X p z) (a : ρ - 9 / 20 ≤ p.2)
    (b : |p.1| < 2 / 5) : z.2 = p.2 := by
  rcases hK with ⟨e, -⟩ | ⟨-, -, h⟩
  · exact e
  · obtain ⟨g, -, hg⟩ := G.ex 1 (.inl rfl) 2 (.inr (.inl rfl))
    have := h b g
    rw [h2 g hg] at this
    linarith [G.ro_le (Z := Z) g, hB.high]

/-- A break from the middle column with a follower that spoils the views. -/
theorem Geo.Bad.lost (hB : G.Base ρ Z X Y p q) (h2 : ∀ f, |G.u f| = 2 → X f = G.ro Z f) (hK : Breaks X p z) (hv : G.Bad Z X Y f)
    (a : ρ - 9 / 20 ≤ p.2) (b : p.1 = 0) (d : Z ≤ p.2) : G.Lost ρ Z X Y p z := by
  obtain ⟨t, ht, hs⟩ := side_ex z.1
  refine ⟨f, hv, t, ht, .inr ⟨⟨by rw [b, mul_zero], by rw [b, mul_zero]; exact hs⟩, hK.flat hB h2 a (by rw [b, abs_zero]; norm_num), a,
    fun _ => d, fun _ _ => ?_⟩⟩
  linarith [(G.pos f _ (G.rank f).1 (G.rank f).2).2.1]

/-- **A lost follower stays lost by a break.** -/
theorem Geo.Lost.brk (hB : G.Base ρ Z X Y p p) (h2 : ∀ f, |G.u f| = 2 → X f = G.ro Z f) (h : G.Lost ρ Z X Y p p) (hK : Breaks X p z) :
    G.Lost ρ Z X Y p z := by
  obtain ⟨a, hb, t, ht, h⟩ := h
  by_cases hp : 2 / 5 ≤ t * p.1
  · exact ⟨a, hb, t, ht, .inl ⟨hp, hK.keep ht (by norm_num) le_rfl hp⟩⟩
  · rcases h with ⟨h, -⟩ | ⟨o1, -, o3, o4, o5⟩
    · exact absurd h hp
    push Not at hp
    by_cases h0 : p.1 = 0
    · exact hb.lost hB h2 hK o3 h0 (o4 h0)
    · have hpos : 0 < t * p.1 := by rw [← abs_side ht o1.1]; exact abs_pos.2 h0
      exact ⟨a, hb, t, ht, .inr ⟨⟨hpos.le, hK.keep ht hpos hp.le le_rfl⟩, hK.flat hB h2 o3 (by rw [abs_side ht hpos.le]; exact hp), o3, o4, o5⟩⟩

/-- **A break in the second phase**: one follower spoils every sound view from now on. -/
theorem Geo.Two.brk (hB : G.Base ρ Z X Y p p) (h : G.Two ρ Z X Y p p) (hK : Breaks X p z) (hno : ¬ G.Fit X p Z) :
    G.Base ρ Z X Y p z ∧ G.Two ρ Z X Y p z ∧ G.Lost ρ Z X Y p z := by
  obtain ⟨h2, h1, h⟩ := h
  have hz := hK.le
  suffices hL : G.Lost ρ Z X Y p z from ⟨hB.sink hB.low le_rfl hB.xZ (hz.trans hB.hp), ⟨h2, h1, .inr hL⟩, hL⟩
  rcases h with h | h
  · obtain ⟨k1, k2⟩ := h.high hB
    obtain ⟨g, a, a', g3, ha, -, r, -, -, e, w⟩ := h
    have rg := G.rank g
    obtain ⟨v, hv, hvg⟩ : ∃ v, G.Bad Z X Y v ∧ ¬ (v = g ∧ a = 1) := by
      by_contra hcon
      push Not at hcon
      have ge : ∀ f, G.ro Z f ≤ X f := fun f => by
        by_contra hlt
        push Not at hlt
        obtain ⟨rfl, -⟩ := hcon f (.inl hlt)
        linarith [hB.tgt f (by linarith), hB.yx f]
      refine hno ⟨fun f => ?_, g, a, ha, r, fun _ f hf => le_antisymm (e f hf) (ge f)⟩
      rcases G.cols f with c | c | c
      · exact .inr (.inl (le_antisymm (h1 f c) (ge f)))
      · exact .inr (.inl (h2 f c))
      · rcases (hB.xZ f).lt_or_eq with d | d
        · right
          rcases (ge f).lt_or_eq with d' | d'
          · right
            by_cases hY : G.ro Z f < Y f
            · obtain ⟨rfl, rfl⟩ := hcon f (.inr ⟨c, d, hY⟩)
              exact ⟨d', d, r⟩
            · push Not at hY
              rcases w f c hY with c' | ⟨rfl, rfl, -⟩
              · linarith
              · exact ⟨d', d, r⟩
          · exact .inl d'.symm
        · exact .inl d
    obtain ⟨a1, a2, -⟩ := G.pos g _ rg.1 rg.2
    rcases ha.1.lt_or_eq with h0 | h0
    · have hpos : 0 < G.sg g * p.1 := by rw [(r.box rg.1 rg.2 ha.1 ha.2).2.2.1]; exact mul_pos h0 a1
      have hle := hK.keep (G.side g) hpos (by rw [← abs_side (G.side g) hpos.le]; linarith) le_rfl
      refine ⟨v, hv, _, G.side g, .inr ⟨⟨hpos.le, hle⟩, hK.flat hB h2 k1 (by linarith), k1, fun h => ?_, fun v3 hs => ?_⟩⟩
      · rw [h, mul_zero] at hpos; exact absurd hpos (lt_irrefl _)
      · rw [r.2]
        rcases lt_trichotomy |G.u v| |G.u g| with c | c | c
        · exfalso
          have c1 := e v c
          have c2 := hB.tgt v (by linarith)
          have c3 := hB.yx v
          rcases hv with hv | ⟨-, -, hv⟩ <;> linarith
        · obtain rfl := G.inj v g hs c
          have : a < 1 := lt_of_le_of_ne ha.2 fun h => hvg ⟨rfl, h⟩
          nlinarith
        · have := (G.mono g v _ _ rg.1 rg.2 (G.rank v).1 (G.rank v).2 (.inl c)).2
          nlinarith [ha.2]
    · exact hv.lost hB h2 hK k1 (by rw [r.1, ← h0]; ring) (by rw [r.2, ← h0]; linarith)
  · exact h.brk hB h2 hK

end abstract

open Settle (Cells same_lead inner_at inner_or lead_one lead_ex lead_iff)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd unit_event)
open SevenRow (offs_mid out_place abs_mix)
open SevenRowRest (leader_breaks image_places cells_run Dropped)
open SevenSideEnds (foll_of onCol_of own_zero team_near)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View foll_look view_lead view_gate)
open Six.Service (InOrder)

section grid

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i f g : Fin n} {col : Fin n → Fin m} {Ξ : ℝ}

/-! ## The signals of the program -/

/-- The followers: all robots but the leader `l`. -/
abbrev Team' (l : Fin n) := {f : Fin n // f ≠ l}

/-- The column of a robot. -/
def place (e : Fin n ≃ Fin n) (f : Fin n) : ℝ := ((e f : ℕ) : ℝ) - half n

/-- The column of a follower and its signals, by the distance `i` and the side `s`. -/
theorem place_form (ho : Odd n) (hl : ((e l : ℕ) : ℝ) = half n) (hf : f ≠ l) : ∃ (i : ℕ) (s : ℝ), 1 ≤ i ∧ 2 * i < n ∧
    (s = 1 ∨ s = -1) ∧ place e f = s * i ∧ |place e f| = i ∧ Real.sign (place e f) = s ∧
      ∀ κ Ξ k, sig n κ 0 Ξ (place e f) k = (s * (Real.cos (theta n κ i k) / 3), Ξ - Real.sin (theta n κ i k) / 3) := by
  have hF : Foll n (place e f) := fun b hb hN => by
    obtain rfl := (base_odd ho).1 hb
    unfold Near at hN
    have h1 : |(((e f : ℕ) : ℤ) - ((e l : ℕ) : ℤ) : ℤ)| < (1 : ℤ) := by
      have : |(((e f : ℕ) : ℤ) - ((e l : ℕ) : ℤ) : ℝ)| < 1 := by
        have h : place e f - 0 = (((e f : ℕ) : ℤ) : ℝ) - (((e l : ℕ) : ℤ) : ℝ) := by unfold place; push_cast; rw [hl]; ring
        rw [← h]; linarith
      exact_mod_cast this
    have h2 := Int.abs_lt_one_iff.1 h1
    exact hf (e.injective (Fin.ext (by omega)))
  obtain ⟨i, s, h1, h2, hs, h3⟩ := col_offset ((base_odd ho).2 rfl) (⟨e f, (e f).isLt, rfl⟩ : OnCol n (place e f)) (own_zero _) hF
  have hi : (0 : ℝ) < i := by exact_mod_cast h1
  refine ⟨i, s, h1, h2, hs, by rw [h3, zero_add], ?_, ?_, fun κ Ξ k => by rw [h3, sig_eval n κ 0 Ξ k h1 hs, zero_add]⟩ <;> rw [h3, zero_add] <;>
    rcases hs with rfl | rfl
  · rw [one_mul, abs_of_pos hi]
  · rw [neg_one_mul, abs_neg, abs_of_pos hi]
  · rw [one_mul, Real.sign_of_pos hi]
  · rw [neg_one_mul, Real.sign_of_neg (by linarith)]

theorem place_ex (ho : Odd n) (hn : 7 ≤ n) (hl : ((e l : ℕ) : ℝ) = half n) {t : ℝ} (ht : t = 1 ∨ t = -1) {j : ℕ} (h1 : 1 ≤ j) (h3 : j ≤ 3) :
    ∃ f, f ≠ l ∧ place e f = t * j := by
  obtain ⟨p, rfl⟩ := ho
  have hh : half (2 * p + 1) = p := by unfold half; push_cast; ring
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have key : ∀ k : Fin (2 * p + 1), ((k : ℕ) : ℝ) = p + t * j → ∃ f, f ≠ l ∧ place e f = t * j := fun k hk => by
    refine ⟨e.symm k, fun h => ?_, by unfold place; rw [Equiv.apply_symm_apply, hh, hk]; ring⟩
    rw [← h, Equiv.apply_symm_apply, hh] at hl
    rcases ht with rfl | rfl <;> linarith
  rcases ht with rfl | rfl
  · exact key ⟨p + j, by omega⟩ (by show ((p + j : ℕ) : ℝ) = _; push_cast; ring)
  · exact key ⟨p - j, by omega⟩ (by show ((p - j : ℕ) : ℝ) = _; rw [Nat.cast_sub (by omega)]; ring)

/-- The angles grow with the distance from the middle and with the rank. -/
theorem theta_lt {κ i i' k k' : ℕ} (hn : 0 < n) (h1 : 1 ≤ k) (h2 : k ≤ κ) (h1' : 1 ≤ k') (h : i < i' ∨ i = i' ∧ k < k') :
    theta n κ i k < theta n κ i' k' := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  refine mul_lt_mul_of_pos_right ?_ (div_pos Real.pi_pos (mul_pos hn hκ))
  rcases h with h | ⟨rfl, h⟩
  · have h : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
    have h2 : (k : ℝ) ≤ κ := by exact_mod_cast h2
    have h1 : (1 : ℝ) ≤ k' := by exact_mod_cast h1'
    nlinarith
  · have h : (k : ℝ) < k' := by exact_mod_cast h
    linarith

theorem theta_edge {κ : ℕ} (hn : 0 < n) (hκ : 1 ≤ κ) : theta n κ 1 κ = Real.pi / n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hκ : (κ : ℝ) ≠ 0 := by exact_mod_cast (by omega : κ ≠ 0)
  unfold theta; push_cast; field_simp; ring

/-- **The signals of the program**, for odd `n ≥ 7`. -/
def geo (ho : Odd n) (hn : 7 ≤ n) (col : Fin n → Fin m) (hl : ((e l : ℕ) : ℝ) = half n) : Geo (Team' l) (palette col).card where
  u f := place e f.1
  sg f := Real.sign (place e f.1)
  r f := rk (palette col) (col f.1)
  A f k := |(sig n (palette col).card 0 0 (place e f.1) k).1|
  B f k := -(sig n (palette col).card 0 0 (place e f.1) k).2
  c := Real.cos (Real.pi / n) / 3
  side f := by
    obtain ⟨i, s, -, -, hs, -, -, h, -⟩ := place_form ho hl f.2
    rw [h]; exact hs
  cols f := by
    obtain ⟨i, s, h1, -, -, -, h, -⟩ := place_form ho hl f.2
    rw [h]
    rcases (by omega : i = 1 ∨ i = 2 ∨ 3 ≤ i) with h | h | h
    · exact .inl (by exact_mod_cast h)
    · exact .inr (.inl (by exact_mod_cast h))
    · exact .inr (.inr (by exact_mod_cast h))
  ex t ht j hj := by
    obtain ⟨j', h1, h3, rfl⟩ : ∃ j' : ℕ, 1 ≤ j' ∧ j' ≤ 3 ∧ (j' : ℝ) = j := by
      rcases hj with rfl | rfl | rfl
      · exact ⟨1, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨3, by norm_num⟩
    obtain ⟨f, hf, h⟩ := place_ex ho hn hl ht h1 h3
    have hj : (0 : ℝ) < j' := by exact_mod_cast h1
    refine ⟨⟨f, hf⟩, ?_, ?_⟩ <;> show _ = _ <;> simp only [h] <;> rcases ht with rfl | rfl
    · rw [one_mul, Real.sign_of_pos hj]
    · rw [neg_one_mul, Real.sign_of_neg (by linarith)]
    · rw [one_mul, abs_of_pos hj]
    · rw [neg_one_mul, abs_neg, abs_of_pos hj]
  inj f g h1 h2 := by
    obtain ⟨i, s, -, -, -, a, b, d, -⟩ := place_form ho hl f.2
    obtain ⟨i', s', -, -, -, a', b', d', -⟩ := place_form ho hl g.2
    have : place e f.1 = place e g.1 := by rw [a, a', ← b, ← b', ← d, ← d', h1, h2]
    unfold place at this
    have : ((e f.1 : ℕ) : ℝ) = (e g.1 : ℕ) := by linarith
    exact Subtype.ext (e.injective (Fin.ext (by exact_mod_cast this)))
  rank f := ⟨rk_pos (mem_palette col f.1), rk_le _ _⟩
  pos f k h1 h2 := by
    obtain ⟨i, s, hi, hin, hs, -, -, -, h⟩ := place_form ho hl f.2
    obtain ⟨p, q⟩ := theta_mem hi hin h1 h2
    have c := Real.cos_pos_of_mem_Ioo (x := theta n _ i k) ⟨by linarith, q⟩
    have d := Real.sin_pos_of_pos_of_lt_pi p (by linarith [Real.pi_pos])
    have hsq := Real.sin_sq_add_cos_sq (theta n (palette col).card i k)
    have e1 : |s * (Real.cos (theta n (palette col).card i k) / 3)| = Real.cos (theta n (palette col).card i k) / 3 := by
      rcases hs with rfl | rfl
      · rw [one_mul, abs_of_pos (by linarith)]
      · rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]
    simp only [h, e1]
    exact ⟨by linarith, by linarith, by nlinarith⟩
  mono f g j k j1 j2 k1 k2 hfg := by
    obtain ⟨i, s, hi, hin, hs, -, b, -, h⟩ := place_form ho hl f.2
    obtain ⟨i', s', hi', hin', hs', -, b', -, h'⟩ := place_form ho hl g.2
    obtain ⟨p, q⟩ := theta_mem hi hin j1 j2
    obtain ⟨p', q'⟩ := theta_mem hi' hin' k1 k2
    rw [b, b'] at hfg
    have hlt := theta_lt (n := n) (by omega) j1 j2 k1 (hfg.imp (fun h => by exact_mod_cast h) fun h => ⟨by exact_mod_cast h.1, h.2⟩)
    have c := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two p.le q'.le hlt
    have d := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) q'.le hlt
    have c' := Real.cos_pos_of_mem_Ioo (x := theta n (palette col).card i' k) ⟨by linarith, q'⟩
    have ab : ∀ {s a : ℝ}, (s = 1 ∨ s = -1) → 0 < a → |s * (a / 3)| = a / 3 := fun hs ha => by
      rcases hs with rfl | rfl
      · rw [one_mul, abs_of_pos (by linarith)]
      · rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]
    simp only [h, h']
    rw [ab hs (c'.trans c), ab hs' c']
    constructor <;> linarith
  near f k h1 h2 hf := by
    obtain ⟨i, s, hi, hin, hs, -, b, -, h⟩ := place_form ho hl f.2
    have hi1 : i = 1 := by rw [b] at hf; exact_mod_cast hf
    subst hi1
    obtain ⟨p, q⟩ := theta_mem hi hin h1 h2
    obtain ⟨p', q'⟩ := theta_mem hi hin (h1.trans h2) le_rfl
    have hle : theta n (palette col).card 1 k ≤ theta n (palette col).card 1 (palette col).card := by
      rcases h2.lt_or_eq with h | h
      · exact (theta_lt (by omega) h1 h2 (h1.trans h2) (.inr ⟨rfl, h⟩)).le
      · rw [h]
    rw [← theta_edge (n := n) (by omega) (h1.trans h2)]
    have c := Real.cos_le_cos_of_nonneg_of_le_pi p.le (by linarith [Real.pi_pos]) hle
    simp only [h]
    rcases hs with rfl | rfl
    · rw [one_mul]; exact le_trans (by linarith) (le_abs_self _)
    · rw [neg_one_mul, abs_neg]; exact le_trans (by linarith) (le_abs_self _)
  far f k h1 h2 hf := by
    obtain ⟨i, s, hi, hin, hs, -, b, -, h⟩ := place_form ho hl f.2
    have hi1 : 1 < i := by rw [b] at hf; exact_mod_cast hf
    obtain ⟨p, q⟩ := theta_mem hi hin h1 h2
    obtain ⟨p', q'⟩ := theta_mem (n := n) (i := 1) le_rfl (by omega) (h1.trans h2) le_rfl
    have hlt := theta_lt (n := n) (i := 1) (by omega) (h1.trans h2) le_rfl h1 (.inl hi1)
    rw [← theta_edge (n := n) (by omega) (h1.trans h2)]
    have c := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two p'.le q.le hlt
    have c' := Real.cos_pos_of_mem_Ioo (x := theta n (palette col).card i k) ⟨by linarith, q⟩
    simp only [h]
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_pos (by linarith)]; linarith
    · rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]; linarith
  c_low := by
    have h7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : Real.pi / n ≤ Real.pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have h0 : 0 < Real.pi / n := div_pos Real.pi_pos (by linarith)
    have h2 := Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith [Real.pi_pos]) h1
    rw [Real.cos_pi_div_four] at h2
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h4 := Real.sqrt_nonneg 2
    nlinarith
  c_high := by
    have h7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : 0 < Real.pi / n := div_pos Real.pi_pos (by linarith)
    have h1 : Real.pi / n < Real.pi := div_lt_self Real.pi_pos (by linarith)
    have := Real.sin_pos_of_pos_of_lt_pi h0 h1
    have := Real.sin_sq_add_cos_sq (Real.pi / n)
    nlinarith

/-- The points of the rays of the program. -/
theorem ray_iff (ho : Odd n) (hn : 7 ≤ n) (col : Fin n → Fin m) (hl : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (f : Team' l)
    (hf : Inner n (x f.1).1) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ (palette col).card) {z : ℝ × ℝ} {s : ℝ} :
    z = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x f.1).1 k) s ↔ (geo ho hn col hl).Ray z Ξ f k s := by
  have hu : (x f.1).1 = place e f.1 := inner_at (by omega) hc hf
  obtain ⟨i, t, hi, hin, hs, -, -, hsg, h⟩ := place_form ho hl f.2
  obtain ⟨p, q⟩ := theta_mem hi hin h1 h2
  have c := Real.cos_pos_of_mem_Ioo (x := theta n (palette col).card i k) ⟨by linarith, q⟩
  have eA : (geo ho hn col hl).sg f * (geo ho hn col hl).A f k = t * (Real.cos (theta n (palette col).card i k) / 3) := by
    show Real.sign (place e f.1) * |(sig n (palette col).card 0 0 (place e f.1) k).1| = _
    rw [hsg, h]
    show t * |t * (Real.cos (theta n (palette col).card i k) / 3)| = _
    rcases hs with rfl | rfl
    · rw [one_mul (Real.cos _ / 3), abs_of_pos (by linarith), one_mul]
    · rw [neg_one_mul (Real.cos _ / 3), abs_neg, abs_of_pos (by linarith), neg_one_mul]
  have eB : (geo ho hn col hl).B f k = Real.sin (theta n (palette col).card i k) / 3 := by
    show -(sig n (palette col).card 0 0 (place e f.1) k).2 = _
    rw [h]; show -(0 - _) = _; ring
  unfold Geo.Ray
  rw [eA, eB, hu, h, Prod.ext_iff]
  unfold onWay
  simp only
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

theorem sig_iff (ho : Odd n) (hn : 7 ≤ n) (col : Fin n → Fin m) (hl : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (f : Team' l)
    (hf : Inner n (x f.1).1) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ (palette col).card) {z : ℝ × ℝ} :
    z = sig n (palette col).card 0 Ξ (x f.1).1 k ↔ (geo ho hn col hl).Ray z Ξ f k 1 := by
  rw [← ray_iff ho hn col hl hc f hf h1 h2, onWay_one]

/-! ## Views -/

/-- **A robot has a view of the final phase**: some robot `i` sees, with some colours for itself and for the leaders, places of the
final phase; or the leader is on its base column and a follower `i` with an open gate finds, with some own colour, a reading of the
final phase. -/
def FinX (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) : Prop :=
  (∃ i v S Ξ, View col x i v S ∧ InFinal n (palette col) S Ξ) ∨
  (∀ b l, Leads x b l → (x l).1 = b) ∧ ∃ i Q, Inner n (x i).1 ∧ Sight (lower (x i).2 x) col i Q ∧ Gate n (palette col) Q (x i).1 ∧
    ∃ c ∈ palette col, ∃ Ξ, Reading n (palette col) (insert (((x i).1, 0), c) (tidy n Q)) Ξ

/-- **What a sound view says outside the final phase**, wherever the leader is. -/
theorem sound_snd (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l) (hF : ¬ FinX col x)
    {w : ℝ} {S : GridView m} (hV : View col x i w S) (hS : Sound n (palette col) S) {v : Option (Team' l)}
    (hv : ∀ f : Team' l, some f ≠ v → f.1 ≠ i) :
    Near (x l).1 0 ∧ ∃ Ξ, (geo ho hn col hle).Snd (fun f => (x f.1).2) (x l) v Ξ := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  obtain ⟨hnear, Ξ, hs⟩ := hS
  obtain ⟨cl, hcl, -⟩ := hV.all l
  have near : Near (x l).1 0 := (hnear 0 hb _ hcl hl.2).1
  have inn : ∀ f : Team' l, Inner n (x f.1).1 := fun f => (inner_ne ho h5 hc hl).2 f.2
  have one : ∀ j, Wide (x j).1 0 → j = l := fun j hj => lead_one h5 hc ⟨hb, hj⟩ hl
  refine ⟨near, Ξ + w, ?_⟩
  rcases hs with ⟨-, hgood, hr⟩ | hall
  · refine ⟨fun f => ?_, ?_⟩
    · obtain ⟨c, hcS, hcc⟩ := hV.all f.1
      have hk : 1 ≤ rk (palette col) c ∧ rk (palette col) c ≤ (palette col).card := ⟨rk_pos (hV.pal _ hcS), rk_le _ _⟩
      refine ⟨rk (palette col) c, hk, fun h => by rw [hcc (inn f) (hv f h)]; rfl, ?_⟩
      show (x f.1).2 = _ ∨ (x f.1).2 = _ ∨ _ < (x f.1).2 ∧ (x f.1).2 < _ ∧ _
      rcases hgood _ hcS (foll_of (inn f)) with (h | h) | ⟨b, hb', -, ⟨d1, d2⟩, l', hl', hw', h⟩
      · have h : (x f.1).2 - w = Ξ := h
        exact .inl (by linarith)
      · have h : (x f.1).2 - w = Ξ - ((rk (palette col) c : ℕ) + 1 / 2) := h
        exact .inr (.inl (by show _ = Ξ + w - _; linarith))
      · obtain rfl := (base_odd ho).1 hb'
        obtain ⟨j, hj, -⟩ := hV.back l' hl'
        rw [hj] at hw' h
        obtain rfl := one j hw'
        have d1 : Ξ - ((rk (palette col) c : ℕ) + 1 / 2) < (x f.1).2 - w := d1
        have d2 : (x f.1).2 - w < Ξ := d2
        refine .inr (.inr ⟨by show Ξ + w - _ < _; linarith, by linarith, (sig_iff ho hn col hle hc f (inn f) hk.1 hk.2).1 ?_⟩)
        have h : ((x j).1, (x j).2 - w) = sig n (palette col).card 0 Ξ (x f.1).1 (rk (palette col) c) := h
        rw [SevenSideEnds.sig_up, ← h]
        exact Prod.ext rfl (by simp)
    · rcases hr 0 hb _ hcl hl.2 with h0 | ⟨p, hp, hf, -, ⟨s, s0, s1, e1, e2⟩, hclear⟩
      · obtain ⟨f, -, -⟩ := (geo ho hn col hle).ex 1 (.inl rfl) 1 (.inl rfl)
        have a : (x l).1 = 0 := congrArg Prod.fst h0
        have a' : (x l).2 - w = Ξ := congrArg Prod.snd h0
        exact ⟨f, _, 0, (geo ho hn col hle).rank f, fun _ => rfl, ⟨le_rfl, zero_le_one⟩, ⟨by rw [a, zero_mul], by linarith⟩,
          fun h => absurd h (lt_irrefl _)⟩
      · obtain ⟨j, hpj, hcj⟩ := hV.back p hp
        have hj : Inner n (x j).1 := (inner_or h5 hc j).resolve_right (by
          rintro ⟨b, h⟩
          obtain rfl := (base_odd ho).1 h.1
          refine hf 0 hb ?_
          rw [hpj, one j h.2]; exact near)
        have hjl := (inner_ne ho h5 hc hl).1 hj
        have hk : 1 ≤ rk (palette col) p.2 ∧ rk (palette col) p.2 ≤ (palette col).card := ⟨rk_pos (hV.pal _ hp), rk_le _ _⟩
        have hsig : sigOf n (palette col) 0 Ξ p = sig n (palette col).card 0 Ξ (x j).1 (rk (palette col) p.2) := by unfold sigOf; rw [hpj]
        rw [hsig] at e1 e2
        refine ⟨⟨j, hjl⟩, rk (palette col) p.2, s, hk, fun h => by rw [hcj hj (hv ⟨j, hjl⟩ h)]; rfl, ⟨s0, s1⟩,
          (ray_iff ho hn col hle hc ⟨j, hjl⟩ hj hk.1 hk.2).1 ?_, fun _ g hg hgv => ?_⟩
        · have e1 : (x l).1 - 0 = _ := e1
          have e2 : (x l).2 - w - Ξ = _ := e2
          rw [SevenSideEnds.sig_up]
          refine Prod.ext ?_ ?_
          · show (x l).1 = 0 + s * _; linarith
          · show (x l).2 = Ξ + w + s * (_ + w - (Ξ + w)); linarith
        · obtain ⟨c, hcS, hcc⟩ := hV.all g.1
          have hg : |place e g.1| < |place e j| := hg
          have h := hclear _ hcS (foll_of (inn g)) (own_zero _) (by
            rw [hpj, sub_zero, sub_zero, inner_at h5 hc hj]; show |(x g.1).1| < _; rw [inner_at h5 hc (inn g)]; exact hg)
          have h : (x g.1).2 - w = Ξ - ((rk (palette col) c : ℕ) + 1 / 2) := h
          rw [hcc (inn g) (hv g hgv)] at h
          show (x g.1).2 = Ξ + w - ((rk (palette col) (col g.1) : ℕ) + 1 / 2); linarith
  · exact absurd (.inl ⟨i, w, S, Ξ, hV, hall⟩) hF

/-- **Places that fit are a service in order.** -/
theorem order_fit (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (h : (geo ho hn col hle).Fit (fun f => (x f.1).2) (x l) Ξ) :
    Near (x l).1 0 ∧ InOrder col x x Ξ := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  obtain ⟨hV, a, s, ⟨s0, s1⟩, hr, hclear⟩ := h
  have ra := (geo ho hn col hle).rank a
  have inn : ∀ f : Team' l, Inner n (x f.1).1 := fun f => (inner_ne ho h5 hc hl).2 f.2
  have hN : Near (x l).1 0 := by
    obtain ⟨-, -, b, -⟩ := hr.box ra.1 ra.2 s0 s1
    have c1 := ((geo ho hn col hle).small (f := a) ra.1 ra.2).1
    have c0 := ((geo ho hn col hle).pos a _ ra.1 ra.2).1
    have c2 : s * (geo ho hn col hle).A a ((geo ho hn col hle).r a) < 1 / 3 := by nlinarith
    have c3 := mul_nonneg s0 c0.le
    unfold Near
    rw [sub_zero, abs_side ((geo ho hn col hle).side a) (by rw [b]; exact c3), b]; exact c2
  have hT := team_near h5 ho hc h2 htw hl hN
  have inn' : ∀ f, Foll n (x f).1 → f ≠ l := fun f hf e' => hf 0 hb (by rw [e']; exact hN)
  have one : ∀ {b l'}, Leads x b l' → b = 0 ∧ l' = l := fun {b l'} hl' => by
    obtain rfl := (base_odd ho).1 hl'.1
    exact ⟨rfl, lead_one h5 hc hl' hl⟩
  have hray : x l = onWay 0 Ξ (signalFor col x 0 Ξ a.1) s := (ray_iff ho hn col hle hc a (inn a) ra.1 ra.2).2 hr
  refine ⟨hN, .inl ⟨⟨?_, fun f hf => ⟨rfl, ?_⟩, fun b l' hl' => ?_⟩, fun b l' hl' => ?_⟩, fun b l' hl' hno h0 => ?_⟩
  · obtain ⟨f, f', hf, hf', hcc⟩ := SevenCalledEnds.two_foll h2 htw l
    exact ⟨f, f', foll_of (inn ⟨f, hf⟩), foll_of (inn ⟨f', hf'⟩), hcc⟩
  · have hfl := inn' f hf
    rcases hV ⟨f, hfl⟩ with h | h | ⟨h1, h3, h4⟩
    · exact .inl ⟨rfl, .inl h⟩
    · exact .inl ⟨rfl, .inr h⟩
    · have rf := (geo ho hn col hle).rank ⟨f, hfl⟩
      exact .inr ⟨h1.le, le_rfl, h3.le, 0, l, hl, own_zero _, (sig_iff ho hn col hle hc ⟨f, hfl⟩ (inn ⟨f, hfl⟩) rf.1 rf.2).2 h4, rfl⟩
  · obtain ⟨rfl, rfl⟩ := one hl'
    exact ⟨a.1, foll_of (inn a), own_zero _, s, s, s0, s1, s0, s1, hray, hray, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨rfl, rfl⟩ := one hl'
    have key : OrdAt col x 0 Ξ (x l') := by
      rw [hray]
      refine ordAt_ray hT hb (foll_of (inn a)) (own_zero _) s0 s1 fun h0 f hf _ hlt => ?_
      rw [sub_zero, sub_zero] at hlt
      have hfl := inn' f hf
      refine hclear h0 ⟨f, hfl⟩ ?_
      show |place e f| < |place e a.1|
      rw [inner_at h5 hc (inn a), inner_at h5 hc (inn ⟨f, hfl⟩)] at hlt; exact hlt
    exact ⟨key, key⟩
  · obtain ⟨rfl, rfl⟩ := one hl'
    have : s = 0 := by
      have b := (hr.box ra.1 ra.2 s0 s1).2.2.1
      rw [h0, mul_zero] at b
      exact (mul_eq_zero.1 b.symm).resolve_right ((geo ho hn col hle).pos a _ ra.1 ra.2).1.ne'
    rw [hr.2, this, zero_mul, sub_zero]
    exact Six.Service.row_card_le _ _

/-! ## The looks of the program -/

/-- The places of an orderly final phase are places of the final phase of the program. -/
theorem inFinal_of (hF : Finish col x y Ξ) (hL : Six.Service.NotLow col x Ξ) :
    InFinal n (palette col) (Finset.univ.image fun j => (x j, col j)) Ξ := by
  obtain ⟨h1, h2⟩ := orderly_inFinal hF
  refine ⟨h1, fun b hb q hq hw => ?_⟩
  rcases h2 b hb q hq hw with a | a | a | ⟨a, a' | ⟨c1, c2, c3⟩⟩
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl a))
  · exact .inr (.inr (.inr ⟨a, .inl a'⟩))
  · refine .inr (.inr (.inr ⟨a, .inr ⟨c1, c2, ?_, c3⟩⟩))
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
    exact hL b l ⟨hb, hw⟩ (fun f hf => c1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ f)) hf) c2

/-- **The new target of the leader after a sound view.** -/
theorem lead_sees (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hF : ¬ FinX col x) {c : Fin m} (hcK : c ∈ palette col)
    (hS : Sound n (palette col) (Finset.univ.image fun j => (x j, if j = l then c else col j)))
    {σ q : ℝ} {Q : GridView m} {t : ℝ × ℝ} (hQ : Sight (lower (x l).2 x) col l Q)
    (hs : GridStep σ n (palette col) Q (x l).1 t) (hT : SevenOver.Toward q (x l) (y' l) t) :
    ∃ Ξ, (geo ho hn col hle).Sees (fun f => (x f.1).2) (x l) (y' l) Ξ := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have inn : ∀ f : Team' l, Inner n (x f.1).1 := fun f => (inner_ne ho h5 hc hl).2 f.2
  obtain ⟨hN, Ξ, hSn⟩ := sound_snd ho hn hle hc hl hF (view_lead x l hcK) hS (v := none) fun f _ => f.2
  have hV : ∀ f : Team' l, (x f.1).2 = Ξ ∨ (x f.1).2 = (geo ho hn col hle).ro Ξ f ∨ (geo ho hn col hle).ro Ξ f < (x f.1).2 ∧ (x f.1).2 < Ξ ∧
      (geo ho hn col hle).Ray (x l) Ξ f ((geo ho hn col hle).r f) 1 := fun f => by
    obtain ⟨k, -, h1, h⟩ := hSn.valid f
    obtain rfl := h1 (by simp)
    exact h
  have hfit : (geo ho hn col hle).Fit (fun f => (x f.1).2) (x l) Ξ := by
    obtain ⟨f, k, s, -, h1, hs, hr, h⟩ := hSn.ray
    obtain rfl := h1 (by simp)
    exact ⟨hV, f, s, hs, hr, fun h0 g hg => h h0 g hg (by simp)⟩
  have hI := (order_fit ho hn hle hc h2 htw hl hfit).2
  have hTm := team_near h5 ho hc h2 htw hl hN
  have inn' : ∀ f, Foll n (x f).1 → f ≠ l := fun f hf e' => hf 0 hb (by rw [e']; exact hN)
  obtain ⟨β, b0, b1, hz, -⟩ := hT
  have hI' := Six.Service.inOrder_shift (x l).2 hI
  have hTm' := Six.Service.team_shift hTm (x l).2
  have h0 : (lower (x l).2 x l).2 = 0 := sub_self _
  have hs' := (look_six (σ := σ) hTm' hI' hQ h0).1 hs
  have hO := Six.Service.inOrder_look (y' := Function.update (lower (x l).2 x) l (partWay (lower (x l).2 x l) t β)) hTm' hI' hQ h0 hs' rfl
    b0 b1 (Function.update_self ..) (fun j hj => Function.update_of_ne hj ..)
  refine ⟨Ξ, hV, ?_⟩
  rcases hO.1 with ⟨hSv, hOr⟩ | hFi
  · obtain ⟨f, hf, -, u, u', u0, u1, u0', u1', ex, ey, hout, hin⟩ := hSv.lead 0 l hl
    have hfl := inn' f hf
    have rf := (geo ho hn col hle).rank ⟨f, hfl⟩
    have clear : 0 < u ∨ 0 < u' → ∀ g : Team' l, |place e g.1| < |place e f| → (x g.1).2 = rowOf col Ξ g.1 := fun h g hg => by
      have hC : Clear col (lower (x l).2 x) 0 (Ξ - (x l).2) f := by
        obtain ⟨o1, o2⟩ := hOr 0 l hl
        rcases h with h | h
        · exact o1 f hf (own_zero _) u h u1 ex
        · exact o2 f hf (own_zero _) u' h u1' ey
      have := hC g.1 (foll_of (inn g)) (own_zero _) (by
        rw [sub_zero, sub_zero]; show |(x g.1).1| < |(x f).1|
        rw [inner_at h5 hc (inn g), inner_at h5 hc (inn ⟨f, hfl⟩)]; exact hg)
      rw [rowOf_shift] at this
      have : (x g.1).2 - (x l).2 = _ := this
      linarith
    rw [Six.Service.way_lower] at ex ey
    have ex := Six.Service.lower_inj (v := (x l).2) (z := x l) ex
    have ey : y' l = onWay 0 Ξ (signalFor col x 0 Ξ f) u' := by
      refine Six.Service.lower_inj (v := (x l).2) ?_
      rw [← ey, Function.update_self, hz]
      unfold partWay lower
      exact Prod.ext rfl (by simp only; ring)
    refine ⟨⟨f, hfl⟩, u, u', ⟨u0, u1⟩, ⟨u0', u1'⟩, (ray_iff ho hn col hle hc ⟨f, hfl⟩ (inn ⟨f, hfl⟩) rf.1 rf.2).1 ex,
      (ray_iff ho hn col hle hc ⟨f, hfl⟩ (inn ⟨f, hfl⟩) rf.1 rf.2).1 ey, fun h h' => hout h ?_, fun h => ?_, clear⟩
    · have h' : (x f).2 = rowOf col Ξ f := h'
      rw [rowOf_shift, ← h']; rfl
    · have h := hin h
      rw [rowOf_shift] at h
      have h : (x f).2 - (x l).2 = _ := h
      show (x f).2 = rowOf col Ξ f; linarith
  · refine absurd (.inl ⟨l, (x l).2, Finset.univ.image fun j => (lower (x l).2 x j, col j), Ξ - (x l).2, ⟨fun p hp => ?_, fun p hp => ?_, fun j => ?_⟩,
      inFinal_of hFi hO.2⟩) hF
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp; exact mem_palette col j
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp; exact ⟨j, rfl, fun _ _ => rfl⟩
    · exact ⟨col j, Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩, fun _ _ => rfl⟩

/-- **The new target of the leader in a break**, wherever it is. -/
theorem lead_breaks (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hW : ¬ ∃ h, WaitX x h) {σ q : ℝ} {Q : GridView m} {s : ℝ × ℝ}
    (hQ : Sight (lower (x l).2 x) col l Q) (hs : BreakMove σ n (palette col).card Q 0 (x l).1 s) (hl : Leads x 0 l)
    (hT : SevenOver.Toward q (x l) (y' l) s) : Breaks (fun f : Team' l => (x f.1).2) (x l) (y' l) := by
  obtain ⟨w, ⟨⟨p, hp, hf, hw⟩, hmin⟩, hB⟩ := hs
  have low : ∀ f, Inner n (x f).1 → w + (x l).2 ≤ (x f).2 := fun f hf => by
    have := hmin _ (SevenColumnFirst.tidy_mem ho hQ hf ((inner_ne ho hn hc hl).1 hf)) (foll_of hf)
    have : w ≤ (x f).2 - (x l).2 := this
    linarith
  obtain ⟨β, b0, b1, hz, -⟩ := hT
  have side : ∀ {r : ℝ}, 2 / 5 ≤ r → s = (0 + outward σ 0 (x l).1 * r, 0) → Breaks (fun f : Team' l => (x f.1).2) (x l) (y' l) := fun {r} hr hs => by
    left
    rw [hz, hs]
    refine ⟨by rw [part_snd]; show _ + β * (0 + (x l).2 - _) = _; ring, ?_⟩
    rw [part_fst]
    show 0 ≤ (x l).1 * ((x l).1 + β * (0 + outward σ 0 (x l).1 * r - (x l).1)) ∧ ∀ d : ℝ, 0 < d → d ≤ 2 / 5 → d ≤ |(x l).1| →
      d ≤ |(x l).1 + β * (0 + outward σ 0 (x l).1 * r - (x l).1)|
    by_cases hu : (x l).1 = 0
    · rw [hu, zero_mul]
      exact ⟨le_rfl, fun d d0 _ hd => by rw [abs_zero] at hd; linarith⟩
    · obtain ⟨a, a'⟩ := out_place (σ := σ) (r := r) hu (by linarith)
      refine ⟨by nlinarith [mul_nonneg b0 a, mul_nonneg (sub_nonneg.2 b1) (mul_self_nonneg (x l).1)], fun d d0 d1 hd => ?_⟩
      rw [abs_mix a b0 b1, a']
      exact mix_low b0 b1 hd (by linarith)
  unfold BreakAt at hB
  rw [offs_mid] at hB
  rcases hB with ⟨h0, ⟨⟨l', -, b', hb', hne, -⟩, -⟩ | ⟨-, ⟨h3, -⟩ | ⟨h3, h4⟩⟩⟩ | ⟨h0, ⟨h3, h4⟩ | ⟨h3, ⟨h4, h5⟩ | ⟨h4, h5⟩⟩⟩
  · exact absurd ((base_odd ho).1 hb') hne
  · refine absurd ⟨(x l).2, fun b l' hl' => ?_, fun f hf => by linarith [low f hf]⟩ hW
    obtain rfl := (base_odd ho).1 hl'.1
    rw [lead_one hn hc hl' hl, offs_mid]
    exact ⟨h0, rfl⟩
  · exact side (r := 1 / 2) (by norm_num) (by rw [h4, div_eq_mul_one_div])
  · exact side le_rfl h4
  · exact side (r := 1 / 2) (by norm_num) (by rw [h5, div_eq_mul_one_div])
  · right
    rw [hz, h5]
    refine ⟨by rw [part_fst]; show _ + β * ((x l).1 - _) = _; ring, ?_, fun hu f => ?_⟩
    · rw [part_snd]
      show (x l).2 + β * (w - 2 * ((palette col).card : ℝ) - 2 + (x l).2 - (x l).2) ≤ _
      nlinarith [mul_nonneg b0 (by linarith : (0 : ℝ) ≤ -(w - 2 * ((palette col).card : ℝ) - 2))]
    · have h6 : 0 ≤ w + 3 / 4 := by
        by_contra h
        exact h4 ⟨hu, not_le.1 h⟩
      have := low f.1 ((inner_ne ho hn hc hl).2 f.2)
      show (x l).2 ≤ (x f.1).2 + 3 / 4; linarith

/-- **What a look of the leader gives**: a homecoming, a service, or a break. -/
theorem lead_event (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hF : ¬ FinX col x)
    {σ q : ℝ} {Q : GridView m} {t : ℝ × ℝ} (hQ : Sight (lower (x l).2 x) col l Q)
    (hs : GridStep σ n (palette col) Q (x l).1 t) (hT : SevenOver.Toward q (x l) (y' l) t) :
    (∃ H, Home (fun f : Team' l => (x f.1).2) (x l) (y' l) H) ∨ (∃ Ξ, (geo ho hn col hle).Sees (fun f => (x f.1).2) (x l) (y' l) Ξ) ∨
      Breaks (fun f : Team' l => (x f.1).2) (x l) (y' l) ∧ ∀ Ξ, ¬ (geo ho hn col hle).Fit (fun f => (x f.1).2) (x l) Ξ := by
  have h5 : 5 ≤ n := by omega
  have hv := view_pts hQ
  by_cases hH : ∃ H, HomeAt n (Finset.univ.image x) H
  · left
    obtain ⟨H₀, hH₀⟩ := hH
    have hH₁ := (homeAt_iff (image_places x)).1 hH₀
    rcases hs with ⟨-, H, hh, ⟨hi, -⟩ | ⟨-, b, hb, -, rfl⟩⟩ | ⟨hno, -⟩
    · exact absurd hl.2 (hi 0 hl.1)
    · obtain rfl := (base_odd ho).1 hb
      obtain ⟨a1, a2, -⟩ := (homeAt_iff hv).1 hh
      obtain ⟨⟨a3, a4⟩, a5⟩ := a2 0 l hl
      rw [offs_mid] at a3 a4 a5
      obtain ⟨β, b0, b1, hz, -⟩ := hT
      refine ⟨H + (x l).2, fun f => a1 f.1 ((inner_ne ho h5 hc hl).2 f.2), a4, a5, ?_, ?_⟩ <;> rw [hz, part_snd]
      · exact mix_low b0 b1 (by linarith) le_rfl
      · exact mix_high b0 b1 le_rfl (by show H + (x l).2 ≤ _; linarith)
    · exact absurd ⟨H₀ + 0 - (x l).2, (homeAt_iff hv).2 (by rwa [sub_add_cancel])⟩ hno
  right
  by_cases hS : ∃ a ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = l then a else col j))
  · obtain ⟨c, hcK, hS⟩ := hS
    exact .inl (lead_sees ho hn hle hc h2 htw hl hF hcK hS hQ hs hT)
  · refine .inr ⟨lead_breaks ho h5 hc hW hQ (leader_breaks ho hW hQ hs hl hH hS) hl hT, fun Ξ hfit => hS ⟨col l, mem_palette col l, ?_⟩⟩
    obtain ⟨hN, hI⟩ := order_fit ho hn hle hc h2 htw hl hfit
    have := Six.Service.inOrder_sound (team_near h5 ho hc h2 htw hl hN) hI
    have e1 : (fun j => (x j, if j = l then col l else col j)) = fun j => (x j, col j) := funext fun j => by
      split_ifs with h
      · rw [h]
      · rfl
    rwa [e1]

/-- **What a look of a follower gives**: it stays, or it is called in a sound view. -/
theorem foll_event (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitX x h) (hF : ¬ FinX col x) {σ q : ℝ} (hq : 0 ≤ q) {Q : GridView m} {t : ℝ × ℝ} (i : Team' l)
    (hQ : Sight (lower (x i.1).2 x) col i.1 Q) (hs : GridStep σ n (palette col) Q (x i.1).1 t)
    (hT : SevenOver.Toward q (x i.1) (y' i.1) t) : (y' i.1).2 = (x i.1).2 ∨
      ∃ Ξ k Ξ', (geo ho hn col hle).Call (fun f => (x f.1).2) (fun f => (y' f.1).2) (x l) i Ξ k ∧
        (geo ho hn col hle).Snd (fun f => (x f.1).2) (x l) (some i) Ξ' := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have inn : ∀ f : Team' l, Inner n (x f.1).1 := fun f => (inner_ne ho h5 hc hl).2 f.2
  have hi := inn i
  have hvi : ∀ f : Team' l, some f ≠ some i → f.1 ≠ i.1 := fun f h h' => h (congrArg some (Subtype.ext h'))
  by_cases l0 : (x l).1 = 0
  · left
    have stay : t = ((x i.1).1, 0) → (y' i.1).2 = (x i.1).2 := fun e' => by
      rw [e'] at hT
      obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (x i.1).2) hq (by rwa [sub_self]) le_rfl
      exact le_antisymm c3 c2
    refine stay ?_
    have hv := view_pts hQ
    rcases hs with ⟨⟨H, hh⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hi', -⟩⟩⟩
    · obtain ⟨-, -, b, l', hl', hne⟩ := (homeAt_iff hv).1 hh
      obtain rfl := (base_odd ho).1 hl'.1
      rw [lead_one h5 hc hl' hl] at hne
      exact absurd l0 hne
    · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
    · rcases hs with ⟨hG, hs⟩ | ⟨-, hs⟩
      · rcases hs with ⟨⟨t', b, hb', q', hq', hN, Ξ, k, ⟨e1, k1, k2, -, hfo, -⟩, -⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c, hcK, Ξ, hR, -⟩ | ⟨-, ht⟩⟩⟩
        · exfalso
          obtain rfl := (base_odd ho).1 hb'
          have c3 := (SevenRow.sig_circle ho (onCol_of h5 hc hi) (foll_of hi) k1 k2 Ξ).2.2
          have e1 : q'.1 = sig n (palette col).card 0 Ξ (x i.1).1 k := e1
          rw [← e1] at c3
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq'
          obtain ⟨j, -, rfl⟩ := (hQ p).1 hp
          have c3 : (snap n ((x j).1, (x j).2 - (x i.1).2)).1 ≠ 0 := c3
          have hN : Near (snap n ((x j).1, (x j).2 - (x i.1).2)).1 0 := hN
          unfold snap at c3 hN
          split_ifs at c3 hN with hh
          · refine c3 ?_
            show home n (x j).1 = 0
            unfold home; rw [ite_eq_left ho]
          · have hj := lead_one h5 hc (show Leads x 0 j from ⟨hb, wide_of_near hN⟩) hl
            rw [hj] at c3; exact c3 l0
        · exact ht
        · refine absurd (.inr ⟨fun b l' hl' => ?_, i.1, Q, hi, hQ, hG, c, hcK, Ξ, hR⟩) hF
          obtain rfl := (base_odd ho).1 hl'.1
          rw [lead_one h5 hc hl' hl]; exact l0
        · exact ht
      · exact hs
    · exact absurd hi hi'
  · refine (foll_look hq ho h5 hc hl l0 hW hQ hs hT hi).imp id ?_
    rintro ⟨⟨Ξ, k, hk, h1, ⟨-, h3, h4⟩, h6⟩, hL⟩
    have hC : (geo ho hn col hle).Call (fun f => (x f.1).2) (fun f => (y' f.1).2) (x l) i Ξ k :=
      ⟨hk, (sig_iff ho hn col hle hc i hi hk.1 hk.2).1 h1, ⟨h3, h4⟩, fun g hg => h6 g.1 (fun h => hg (Subtype.ext h)) (inn g)⟩
    rcases hL with ⟨H, a1, a2, -⟩ | ⟨S, hV, hS⟩
    · exfalso
      obtain ⟨b1, b2, -, -⟩ := hC.sig.box hk.1 hk.2 zero_le_one le_rfl
      obtain ⟨⟨-, a4⟩, a5⟩ := a2 0 l hl
      have a3 := SevenRow.sig_circle ho (onCol_of h5 hc hi) (foll_of hi) hk.1 hk.2 Ξ
      rw [← h1] at a3
      have a6 : 0 ≤ offs 0 (x l).1 := by rw [offs_mid]; exact abs_nonneg _
      obtain ⟨g, hg⟩ : ∃ g : Team' l, g ≠ i := by
        obtain ⟨f, f1, -⟩ := (geo ho hn col hle).ex 1 (.inl rfl) 1 (.inl rfl)
        obtain ⟨g, g1, -⟩ := (geo ho hn col hle).ex (-1) (.inr rfl) 1 (.inl rfl)
        by_cases h : f = i
        · refine ⟨g, fun h' => ?_⟩
          rw [h, ← h', g1] at f1; norm_num at f1
        · exact ⟨f, h⟩
      have a7 := a1 g.1 (inn g)
      rcases hC.rest g hg with h | h
      · have h : (x g.1).2 = Ξ := h
        linarith [a3.2.1]
      · have h : (x g.1).2 = (geo ho hn col hle).ro Ξ g := h
        linarith [(geo ho hn col hle).ro_le (Z := Ξ) g]
    · obtain ⟨-, Ξ', hSn⟩ := sound_snd ho hn hle hc hl hF hV hS hvi
      exact ⟨Ξ, k, Ξ', hC, hSn⟩

end grid

/-! ## One event -/

section units

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i f g : Fin n} {col : Fin n → Fin m} {ρ Z q : ℝ}

/-- The heights of the followers. -/
def hts (l : Fin n) (x : Fin n → ℝ × ℝ) (f : Team' l) : ℝ := (x f.1).2

/-- One event of a run in folded units: nothing, a move, or a look. -/
def Evt (col : Fin n → Fin m) (q : ℝ) (x y x' y' : Fin n → ℝ × ℝ) : Prop := (x' = x ∧ y' = y) ∨
  (∃ i β, 0 ≤ β ∧ β ≤ 1 ∧ x' i = partWay (x i) (y i) β ∧ (∀ j, j ≠ i → x' j = x j) ∧ y' = y) ∨
  ∃ i, x' = x ∧ y i = x i ∧ (∀ j, j ≠ i → y' j = y j) ∧ ∃ Q σ s, Sight (lower (x i).2 x) col i Q ∧
    GridStep σ n (palette col) Q (x i).1 s ∧ SevenOver.Toward q (x i) (y' i) s

/-- **One event keeps the invariant**; the height never rises, and in the second phase it is fixed for ever, and a lost follower
stays lost. -/
theorem evt_step (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hF : ¬ FinX col x) (hq : 0 ≤ q)
    (h : (geo ho hn col hle).Inv ρ Z (hts l x) (hts l y) (x l) (y l)) (hE : Evt col q x y x' y') :
    ∃ Z' ≤ Z, (geo ho hn col hle).Inv ρ Z' (hts l x') (hts l y') (x' l) (y' l) ∧
      ((geo ho hn col hle).Two ρ Z (hts l x) (hts l y) (x l) (y l) → Z' = Z ∧
        (geo ho hn col hle).Two ρ Z (hts l x') (hts l y') (x' l) (y' l) ∧
        ((geo ho hn col hle).Lost ρ Z (hts l x) (hts l y) (x l) (y l) → (geo ho hn col hle).Lost ρ Z (hts l x') (hts l y') (x' l) (y' l))) := by
  set G := geo ho hn col hle with hG
  have h5 : 5 ≤ n := by omega
  -- a new state in the same phase with the same height
  have same : ∀ {X' Y' p' q'}, G.Base ρ Z X' Y' p' q' → (G.One ρ Z (hts l x) (hts l y) (x l) (y l) → G.One ρ Z X' Y' p' q') →
      (G.Two ρ Z (hts l x) (hts l y) (x l) (y l) → G.Two ρ Z X' Y' p' q') →
      (G.Lost ρ Z (hts l x) (hts l y) (x l) (y l) → G.Lost ρ Z X' Y' p' q') →
      ∃ Z' ≤ Z, G.Inv ρ Z' X' Y' p' q' ∧ (G.Two ρ Z (hts l x) (hts l y) (x l) (y l) → Z' = Z ∧ G.Two ρ Z X' Y' p' q' ∧
        (G.Lost ρ Z (hts l x) (hts l y) (x l) (y l) → G.Lost ρ Z X' Y' p' q')) := fun a b c d =>
    ⟨Z, le_rfl, ⟨a, h.2.imp b c⟩, fun t => ⟨rfl, c t, d⟩⟩
  rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hi, hne, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hs, hT⟩
  · exact same h.1 id id id
  · by_cases hil : i = l
    · subst hil
      have e1 : hts i x' = hts i x := funext fun f => by unfold hts; rw [hne f.1 f.2]
      have hM : Mix (x i) (y' i) (x' i) β := ⟨by rw [hi, part_fst], by rw [hi, part_snd]⟩
      obtain ⟨a, b, c⟩ := h.go hM b0 b1
      rw [e1]
      exact same a b c (·.go hM b0 b1)
    · have e1 : x' l = x l := hne l (Ne.symm hil)
      have key : ∀ f : Team' l, hts l x' f ≤ hts l x f ∧ hts l y' f ≤ hts l x' f := fun f =>
        SevenColumnFixed.move_foll (h.1.yx f) b0 b1 hi hne
      obtain ⟨a, b, c⟩ := h.fall (fun f => (key f).1) fun f => (key f).2
      rw [e1]
      exact same a b c (·.fall fun f => (key f).1)
  · by_cases hil : i = l
    · subst hil
      have e1 : hts i y' = hts i y := funext fun f => by unfold hts; rw [hne f.1 f.2]
      rw [e1]
      rw [hy] at h same ⊢
      by_cases h2' : G.Two ρ Z (hts i x') (hts i y) (x' i) (x' i)
      · have now : ∀ {z}, G.Base ρ Z (hts i x') (hts i y) (x' i) z → G.Two ρ Z (hts i x') (hts i y) (x' i) z →
            (G.Lost ρ Z (hts i x') (hts i y) (x' i) (x' i) → G.Lost ρ Z (hts i x') (hts i y) (x' i) z) →
            ∃ Z' ≤ Z, G.Inv ρ Z' (hts i x') (hts i y) (x' i) z ∧ (G.Two ρ Z (hts i x') (hts i y) (x' i) (x' i) → Z' = Z ∧
              G.Two ρ Z (hts i x') (hts i y) (x' i) z ∧
              (G.Lost ρ Z (hts i x') (hts i y) (x' i) (x' i) → G.Lost ρ Z (hts i x') (hts i y) (x' i) z)) := fun a b d =>
          ⟨Z, le_rfl, ⟨a, .inr b⟩, fun _ => ⟨rfl, b, d⟩⟩
        rcases lead_event ho hn hle hc h2 htw hl hW hF hQ hs hT with ⟨H, hH⟩ | ⟨Ξ, hS⟩ | ⟨hB, hno⟩
        · refine absurd ?_ (h2'.no_home h.1 hH)
          intro hp
          by_contra hcon
          push Not at hcon
          refine hW ⟨(x' i).2, fun b l' hl' => ?_, fun f hf => hcon ⟨f, (inner_ne ho h5 hc hl).1 hf⟩⟩
          obtain rfl := (base_odd ho).1 hl'.1
          rw [lead_one h5 hc hl' hl, offs_mid]; exact ⟨hp, rfl⟩
        · obtain ⟨a, b⟩ := h2'.look h.1 hS
          exact now a b fun hL => absurd hS (fun hS => hL.no_look h.1 h2'.1 hS)
        · obtain ⟨a, b, d⟩ := h2'.brk h.1 hB (hno Z)
          exact now a b fun _ => d
      · have h1 := h.2.resolve_right h2'
        rcases lead_event ho hn hle hc h2 htw hl hW hF hQ hs hT with ⟨H, hH⟩ | ⟨Ξ, hS⟩ | ⟨hB, -⟩
        · obtain ⟨a, b⟩ := h1.home h.1 hH
          exact ⟨Z, le_rfl, ⟨a, .inl b⟩, fun t => absurd t h2'⟩
        · obtain ⟨Z', hZ, a, b⟩ := h1.look h.1 hS
          exact ⟨Z', hZ, ⟨a, b⟩, fun t => absurd t h2'⟩
        · obtain ⟨a, b⟩ := h1.brk h.1 hB
          exact ⟨Z, le_rfl, ⟨a, .inl b⟩, fun t => absurd t h2'⟩
    · rw [hne l (Ne.symm hil)]
      have hj : ∀ j : Team' l, j ≠ ⟨i, hil⟩ → hts l y' j = hts l y j := fun j hj => by
        unfold hts; rw [hne j.1 fun h => hj (Subtype.ext h)]
      rcases foll_event ho hn hle hc hl hW hF hq ⟨i, hil⟩ hQ hs hT with hk | ⟨Ξ, k, Ξ', hC, hS⟩
      · have e1 : hts l y' = hts l y := funext fun j => by
          by_cases hji : j = ⟨i, hil⟩
          · rw [hji]; show (y' i).2 = (y i).2; rw [hk, hy]
          · exact hj j hji
        rw [e1]; exact same h.1 id id id
      · by_cases h2' : G.Two ρ Z (hts l x') (hts l y) (x' l) (y l)
        · obtain ⟨a, b⟩ := h2'.call h.1 hj hC
          exact ⟨Z, le_rfl, ⟨a, .inr b⟩, fun _ => ⟨rfl, b, fun hL => (hL.call h.1 h2'.1 hj hC).2⟩⟩
        · obtain ⟨Z', hZ, a, b⟩ := (h.2.resolve_right h2').call h.1 hj hC hS
          exact ⟨Z', hZ, ⟨a, .inl b⟩, fun t => absurd t h2'⟩

end units

/-! ## Runs -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {s t a : ℕ}

/-- From `s` to `t` no break is complete and no view of the final phase occurs (time `t` itself is not included). -/
def Open (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s t : ℕ) : Prop :=
  ∀ u, s ≤ u → u < t → (¬ ∃ h, WaitX (placesAt r α c u) h) ∧ ¬ FinX w.1.col (placesAt r α c u)

theorem Open.sub (h : Open r α c s t) (ha : a ≤ t) : Open r α c s a := fun u h1 h2 => h u h1 (by omega)

/-- **The height `Z` holds at time `t`**: it is at most `1/10` below `ρ`, no follower is above it, no target is above its place, and
the targets of all followers that are not next to the middle column are not below their right rows under `Z`. -/
structure Under (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ Z : ℝ) (t : ℕ) : Prop where
  low : ρ - 1 / 10 ≤ Z
  high : Z ≤ ρ
  foll : ∀ f, Inner w.1.n (placesAt r α c t f).1 → (aimsAt r α c t f).2 ≤ (placesAt r α c t f).2 ∧ (placesAt r α c t f).2 ≤ Z
  row : ∀ f, Inner w.1.n (placesAt r α c t f).1 → 1 < |(placesAt r α c t f).1| → rowOf w.1.col Z f ≤ (aimsAt r α c t f).2

/-- **The height `Z` is fixed at time `t`**: it holds, both followers `±2` rest on their rows under `Z`, and those next to the middle
are not above their rows. -/
structure FixedAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ Z : ℝ) (t : ℕ) : Prop extends Under r α c ρ Z t where
  two : ∀ f, Inner w.1.n (placesAt r α c t f).1 → |(placesAt r α c t f).1| = 2 →
    (placesAt r α c t f).2 = rowOf w.1.col Z f ∧ (aimsAt r α c t f).2 = rowOf w.1.col Z f
  one : ∀ f, Inner w.1.n (placesAt r α c t f).1 → |(placesAt r α c t f).1| = 1 → (placesAt r α c t f).2 ≤ rowOf w.1.col Z f

/-- The data of a run after a dropped row: the cells, the leader and the invariant at all times. -/
theorem run_held (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) :
    ∃ (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (hle : ((e l : ℕ) : ℝ) = half w.1.n),
      (∀ t ≥ s, Cells (placesAt r α c t) e ∧ Leads (placesAt r α c t) 0 l ∧ Evt w.1.col (δ / α) (placesAt r α c t) (aimsAt r α c t)
        (placesAt r α c (t + 1)) (aimsAt r α c (t + 1))) ∧
      (∀ t ≥ s, Open r α c s t → ∃ Z, (geo ho hn w.1.col hle).Inv ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t))
        (placesAt r α c t l) (aimsAt r α c t l)) := by
  have h5 : 5 ≤ w.1.n := by omega
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr h5 h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr h5 h2 hFr
  obtain ⟨b, l, hl⟩ := lead_ex h5 (hc s le_rfl)
  obtain rfl := (base_odd ho).1 hl.1
  have hle : ((e l : ℕ) : ℝ) = half w.1.n := by linarith [((lead_iff h5 (hc s le_rfl)).1 hl).2]
  have hL : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead h5 (hc s le_rfl) (hc t ht) hl
  have hE : ∀ t ≥ s, Evt w.1.col (δ / α) (placesAt r α c t) (aimsAt r α c t) (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) :=
    fun t ht => (unit_event hδ hr h5 h2 (fr t ht)).2.1
  refine ⟨e, l, hle, fun t ht => ⟨hc t ht, hL t ht, hE t ht⟩, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base =>
    intro _
    set G := geo ho hn w.1.col hle
    obtain ⟨⟨d1, d2⟩, d3⟩ := hD
    obtain ⟨p1, -⟩ := d1 l hl
    have hf : ∀ f : Team' l, ρ - 1 / 10 ≤ hts l (aimsAt r α c s) f ∧ hts l (aimsAt r α c s) f ≤ hts l (placesAt r α c s) f ∧
        hts l (placesAt r α c s) f ≤ ρ := fun f => d2 f.1 ((inner_ne ho h5 (hc s le_rfl) hl).2 f.2)
    rw [(d3 l hl).1]
    obtain ⟨g, -, hg⟩ := G.ex 1 (.inl rfl) 1 (.inl rfl)
    refine ⟨ρ, ⟨by linarith, le_rfl, fun f => (hf f).2.1, fun f => (hf f).2.2, fun f _ => ?_, by linarith, by linarith⟩, .inl
      ⟨fun f _ => (hf f).1, .inr (.inr ⟨⟨g, hg, (hf g).1⟩, fun f _ h => absurd (hf f).1 (not_le.2 h), .inl ⟨le_rfl, fun _ _ h => h⟩⟩)⟩⟩
    linarith [(hf f).1, G.ro_le (Z := ρ) f]
  | succ t ht ih =>
    intro hO
    obtain ⟨Z, hZ⟩ := ih (hO.sub (Nat.le_succ t))
    obtain ⟨hW, hF⟩ := hO t ht (Nat.lt_succ_self t)
    obtain ⟨Z', -, h, -⟩ := evt_step ho hn hle (hc t ht) h2 w.2.2.2 (hL t ht) hW hF (div_pos hδ hFr.1).le hZ (hE t ht)
    exact ⟨Z', h⟩

section read

variable {n m : ℕ} {e : Fin n ≃ Fin n} {l f : Fin n} {x : Fin n → ℝ × ℝ}

theorem col_dist (ho : Odd n) (hn : 7 ≤ n) (col : Fin n → Fin m) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e)
    (hf : Inner n (x f).1) (h : f ≠ l) : |(x f).1| = |(geo ho hn col hle).u ⟨f, h⟩| := by
  rw [inner_at (by omega) hc hf]; rfl

theorem under_of (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) {e : Fin w.1.n ≃ Fin w.1.n} {l : Fin w.1.n} (hle : ((e l : ℕ) : ℝ) = half w.1.n)
    (hc : Cells (placesAt r α c t) e) (hl : Leads (placesAt r α c t) 0 l) {Z : ℝ}
    (h : (geo ho hn w.1.col hle).Inv ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l)) :
    Under r α c ρ Z t := by
  have hne : ∀ f, Inner w.1.n (placesAt r α c t f).1 → f ≠ l := fun f hf => (inner_ne ho (by omega) hc hl).1 hf
  refine ⟨h.1.low, h.1.high, fun f hf => ⟨h.1.yx ⟨f, hne f hf⟩, h.1.xZ ⟨f, hne f hf⟩⟩, fun f hf h1 => h.1.tgt ⟨f, hne f hf⟩ ?_⟩
  rw [col_dist ho hn w.1.col hle hc hf (hne f hf)] at h1
  rcases (geo ho hn w.1.col hle).cols ⟨f, hne f hf⟩ with h | h | h <;> linarith

theorem fixed_of (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) {e : Fin w.1.n ≃ Fin w.1.n} {l : Fin w.1.n} (hle : ((e l : ℕ) : ℝ) = half w.1.n)
    (hc : Cells (placesAt r α c t) e) (hl : Leads (placesAt r α c t) 0 l) {Z : ℝ}
    (h : (geo ho hn w.1.col hle).Inv ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l))
    (h' : (geo ho hn w.1.col hle).Two ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l)) :
    FixedAt r α c ρ Z t := by
  have hne : ∀ f, Inner w.1.n (placesAt r α c t f).1 → f ≠ l := fun f hf => (inner_ne ho (by omega) hc hl).1 hf
  refine ⟨under_of ho hn hle hc hl h, fun f hf h1 => ?_, fun f hf h1 => ?_⟩ <;>
    rw [col_dist ho hn w.1.col hle hc hf (hne f hf)] at h1
  · have a := h'.1 ⟨f, hne f hf⟩ h1
    have b := h.1.yx ⟨f, hne f hf⟩
    have d := h.1.tgt ⟨f, hne f hf⟩ h1.ge
    rw [a] at b
    exact ⟨a, le_antisymm b d⟩
  · exact h'.2.1 ⟨f, hne f hf⟩ h1

end read

/-- **The corrected count, for all odd `n ≥ 7`.**  From a dropped row on, as long as no break is complete and no view of the final
phase occurs, there is at each time a height `Z`, at most `1/10` below the row, such that only the followers next to the middle
column can have a target below their right row under `Z`. -/
theorem heights (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ht : s ≤ t) (hO : Open r α c s t) : ∃ Z, Under r α c ρ Z t := by
  obtain ⟨e, l, hle, h1, h3⟩ := run_held hδ hr ho hn h2 hFr hD
  obtain ⟨Z, h⟩ := h3 t ht hO
  exact ⟨Z, under_of ho hn hle (h1 t ht).1 (h1 t ht).2.1 h⟩

/-- **At most two targets are below the right rows**, both of followers next to the middle column. -/
theorem count (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ht : s ≤ t) (hO : Open r α c s t) : ∃ Z, Under r α c ρ Z t ∧
      (∀ f, Inner w.1.n (placesAt r α c t f).1 → (aimsAt r α c t f).2 < rowOf w.1.col Z f → |(placesAt r α c t f).1| = 1) ∧
      (Finset.univ.filter fun f => Inner w.1.n (placesAt r α c t f).1 ∧ (aimsAt r α c t f).2 < rowOf w.1.col Z f).card ≤ 2 := by
  obtain ⟨e, l, hle, h1, h3⟩ := run_held hδ hr ho hn h2 hFr hD
  obtain ⟨Z, h⟩ := h3 t ht hO
  obtain ⟨hc, hl, -⟩ := h1 t ht
  have hU := under_of ho hn hle hc hl h
  have key : ∀ f, Inner w.1.n (placesAt r α c t f).1 → (aimsAt r α c t f).2 < rowOf w.1.col Z f → |(placesAt r α c t f).1| = 1 := fun f hf hlt => by
    have hne := (inner_ne ho (by omega) hc hl).1 hf
    have h4 : ¬ 1 < |(placesAt r α c t f).1| := fun h => absurd (hU.row f hf h) (not_le.2 hlt)
    rw [col_dist ho hn w.1.col hle hc hf hne] at h4 ⊢
    rcases (geo ho hn w.1.col hle).cols ⟨f, hne⟩ with h | h | h
    · exact h
    · exact absurd (by rw [h]; norm_num) h4
    · exact absurd (by linarith) h4
  refine ⟨Z, hU, key, ?_⟩
  refine (Finset.card_le_card_of_injOn (t := {(1 : ℝ), -1}) (fun f => (placesAt r α c t f).1) (fun f hf => ?_) fun f hf g hg hfg => ?_).trans
    Finset.card_le_two
  · obtain ⟨-, a, b⟩ := Finset.mem_filter.1 hf
    rcases (abs_eq zero_le_one).1 (key f a b) with h | h <;> simp [h]
  · exact SevenSideEnds.same_col (by omega) hc (Finset.mem_filter.1 hf).2.1 (Finset.mem_filter.1 hg).2.1 hfg

/-- **A follower at distance at least `3` is called at time `a`**: it has a target more than `1/10` below `ρ`, or it gets a new one. -/
def FarCall (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ : ℝ) (a : ℕ) : Prop := ∃ g, Inner w.1.n (placesAt r α c a g).1 ∧
  2 < |(placesAt r α c a g).1| ∧ ((aimsAt r α c a g).2 < ρ - 1 / 10 ∨ (aimsAt r α c (a + 1) g).2 ≠ (aimsAt r α c a g).2)

/-- The second phase begins at the latest with a call of a follower at distance at least `3`, and it lasts. -/
theorem run_fixed (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hO : Open r α c s (a + 1)) (hC : FarCall r α c ρ a) :
    ∃ (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (hle : ((e l : ℕ) : ℝ) = half w.1.n) (Z : ℝ),
      (∀ t ≥ s, Cells (placesAt r α c t) e ∧ Leads (placesAt r α c t) 0 l ∧ Evt w.1.col (δ / α) (placesAt r α c t) (aimsAt r α c t)
        (placesAt r α c (t + 1)) (aimsAt r α c (t + 1))) ∧
      ∀ t ≥ a, Open r α c s t → (geo ho hn w.1.col hle).Inv ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t))
          (placesAt r α c t l) (aimsAt r α c t l) ∧
        (geo ho hn w.1.col hle).Two ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) ∧
        ∀ u, a ≤ u → u ≤ t → (geo ho hn w.1.col hle).Lost ρ Z (hts l (placesAt r α c u)) (hts l (aimsAt r α c u)) (placesAt r α c u l) (aimsAt r α c u l) →
          (geo ho hn w.1.col hle).Lost ρ Z (hts l (placesAt r α c t)) (hts l (aimsAt r α c t)) (placesAt r α c t l) (aimsAt r α c t l) := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq := (div_pos hδ hFr.1).le
  obtain ⟨e, l, hle, h1, h3⟩ := run_held hδ hr ho hn h2 hFr hD
  obtain ⟨Z, h⟩ := h3 a ha (hO.sub (Nat.le_succ a))
  obtain ⟨hc, hl, hE⟩ := h1 a ha
  obtain ⟨hW, hF⟩ := hO a ha (Nat.lt_succ_self a)
  have two : (geo ho hn w.1.col hle).Two ρ Z (hts l (placesAt r α c a)) (hts l (aimsAt r α c a)) (placesAt r α c a l) (aimsAt r α c a l) := by
    refine h.2.resolve_left fun h1 => ?_
    obtain ⟨g, hg, hg2, hg3⟩ := hC
    have hne := (inner_ne ho h5 hc hl).1 hg
    have hu : 3 ≤ |(geo ho hn w.1.col hle).u ⟨g, hne⟩| := by
      rw [col_dist ho hn w.1.col hle hc hg hne] at hg2
      rcases (geo ho hn w.1.col hle).cols ⟨g, hne⟩ with h | h | h <;> linarith
    rcases hg3 with hg3 | hg3
    · exact absurd (h1.1 ⟨g, hne⟩ hu) (not_le.2 hg3)
    · rcases hE with ⟨-, h4⟩ | ⟨-, -, -, -, -, -, h4⟩ | ⟨i, -, hy, h4, Q, σ, s', hQ, hs, hT⟩
      · exact hg3 (by rw [h4])
      · exact hg3 (by rw [h4])
      · by_cases hgi : g = i
        · subst hgi
          rcases foll_event ho hn hle hc hl hW hF hq ⟨g, hne⟩ hQ hs hT with hk | ⟨Ξ, k, Ξ', hC, hS⟩
          · exact hg3 (by rw [hy]; exact hk)
          · exact h1.not_far h.1 hC hS hu
        · exact hg3 (by rw [h4 g hgi])
  refine ⟨e, l, hle, Z, h1, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => ⟨h, two, fun u h1 h2 hL => by obtain rfl := le_antisymm h2 h1; exact hL⟩
  | succ t ht ih =>
    intro hO'
    obtain ⟨i1, i2, i3⟩ := ih (hO'.sub (Nat.le_succ t))
    obtain ⟨hc, hl, hE⟩ := h1 t (ha.trans ht)
    obtain ⟨hW, hF⟩ := hO' t (ha.trans ht) (Nat.lt_succ_self t)
    obtain ⟨Z', -, a1, a2⟩ := evt_step ho hn hle hc h2 w.2.2.2 hl hW hF hq i1 hE
    obtain ⟨rfl, a3, a4⟩ := a2 i2
    refine ⟨a1, a3, fun u h1 h2 hL => ?_⟩
    rcases h2.lt_or_eq with h | rfl
    · exact a4 (i3 u h1 (by omega) hL)
    · exact hL

/-- **A call of a follower at distance at least `3` fixes the height**, for odd `n ≥ 7`: at that time both followers `±2` are at rest on
their rows under one height `Z`, and they stay there; the same `Z` holds at all later times, as long as no break is complete and no
view of the final phase occurs. -/
theorem far_call_fixes (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hO : Open r α c s (a + 1)) (hC : FarCall r α c ρ a) :
    ∃ Z, ∀ t ≥ a, Open r α c s t → FixedAt r α c ρ Z t := by
  obtain ⟨e, l, hle, Z, h1, h⟩ := run_fixed hδ hr ho hn h2 hFr hD ha hO hC
  exact ⟨Z, fun t ht hO => fixed_of ho hn hle (h1 t (ha.trans ht)).1 (h1 t (ha.trans ht)).2.1 (h t ht hO).1 (h t ht hO).2.1⟩

/-- **After the height is fixed, the leader does not come back from a break**, for odd `n ≥ 7`: after its first look without a good view
it has no good view again, as long as no break is complete and no view of the final phase occurs. -/
theorem no_return (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hO : Open r α c s (a + 1)) (hC : FarCall r α c ρ a)
    {b : ℕ} (hab : a ≤ b) {l : Fin w.1.n} (hl : Leads (placesAt r α c b) 0 l) (hb : r.Looks b l) (hno : ¬ Sees r α c b l) (hbt : b < t)
    (hO' : Open r α c s (t + 1)) : ¬ Sees r α c t l := by
  have h5 : 5 ≤ w.1.n := by omega
  obtain ⟨e, l', hle, Z, h1, h⟩ := run_fixed hδ hr ho hn h2 hFr hD ha hO hC
  have sb := ha.trans hab
  obtain ⟨hc, hl', -⟩ := h1 b sb
  obtain rfl := lead_one h5 hc hl hl'
  obtain ⟨hWb, hFb⟩ := hO' b sb (by omega)
  obtain ⟨i1, i2, -⟩ := h b hab (hO'.sub (by omega))
  -- a place that fits is a good view
  have sees : ∀ u ≥ s, ∀ Ξ, (geo ho hn w.1.col hle).Fit (hts l (placesAt r α c u)) (placesAt r α c u l) Ξ → Sees r α c u l := fun u hu Ξ hfit => by
    obtain ⟨hc, hl, -⟩ := h1 u hu
    obtain ⟨hN, hI⟩ := order_fit ho hn hle hc h2 w.2.2.2 hl hfit
    have := Six.Service.inOrder_sound (SevenSideEnds.team_near h5 ho hc h2 w.2.2.2 hl hN) hI
    refine .inr ⟨w.1.col l, mem_palette w.1.col l, ?_⟩
    have e1 : (fun j => (placesAt r α c u j, if j = l then w.1.col l else w.1.col j)) = fun j => (placesAt r α c u j, w.1.col j) := funext fun j => by
      split_ifs with h
      · rw [h]
      · rfl
    exact e1 ▸ this
  have lost : (geo ho hn w.1.col hle).Lost ρ Z (hts l (placesAt r α c (b + 1))) (hts l (aimsAt r α c (b + 1))) (placesAt r α c (b + 1) l)
      (aimsAt r α c (b + 1) l) := by
    obtain ⟨q1, q2, q3, Q, σ, s', hQ, hs, hT⟩ := (unit_event hδ hr h5 h2 (p2_frame δ hδ w r hr h5 h2 α c s hFr b sb)).2.2 l hb
    have e1 : hts l (aimsAt r α c (b + 1)) = hts l (aimsAt r α c b) := funext fun f => by unfold hts; rw [q3 f.1 f.2]
    rw [q1, e1]
    rw [q2] at i1 i2
    rcases lead_event ho hn hle hc h2 w.2.2.2 hl hWb hFb hQ hs hT with ⟨H, hH⟩ | ⟨Ξ, hS⟩ | ⟨hB, hno'⟩
    · refine absurd ?_ (i2.no_home i1.1 hH)
      intro hp
      by_contra hcon
      push Not at hcon
      refine hWb ⟨(placesAt r α c b l).2, fun b' l' hl' => ?_, fun f hf => hcon ⟨f, (inner_ne ho h5 hc hl).1 hf⟩⟩
      obtain rfl := (base_odd ho).1 hl'.1
      rw [lead_one h5 hc hl' hl, offs_mid]; exact ⟨hp, rfl⟩
    · obtain ⟨hV, f, s₀, s₁, hs, -, hr, -, -, -, hr'⟩ := hS
      exact absurd (sees b sb Ξ ⟨hV, f, s₀, hs, hr, fun h => hr' (.inl h)⟩) hno
    · exact (i2.brk i1.1 hB (hno' Z)).2.2
  obtain ⟨j1, j2, j3⟩ := h t (by omega) (hO'.sub (by omega))
  have hL := j3 (b + 1) (by omega) hbt lost
  obtain ⟨hct, hlt, -⟩ := h1 t (by omega)
  obtain ⟨hWt, hFt⟩ := hO' t (by omega) (Nat.lt_succ_self t)
  -- the state as if the leader were at rest
  have hB := j1.1.sink (z := placesAt r α c t l) j1.1.low le_rfl j1.1.xZ j1.1.hp
  have hL' := hL.still
  rintro (⟨H, hH⟩ | ⟨a', haK, hS⟩)
  · obtain ⟨c1, c2, -⟩ := (homeAt_iff (image_places _)).1 hH
    obtain ⟨⟨c3, c4⟩, c5⟩ := c2 0 l hlt
    rw [offs_mid] at c3 c4 c5
    refine Geo.Two.no_home (z := placesAt r α c t l) hB ⟨j2.1, j2.2.1, .inr hL'⟩
      ⟨fun f => c1 f.1 ((inner_ne ho h5 hct hlt).2 f.2), c4, c5, by rw [show (placesAt r α c t l).2 = _ from c5]; linarith, le_rfl⟩ fun hp => ?_
    by_contra hcon
    push Not at hcon
    refine hWt ⟨(placesAt r α c t l).2, fun b' l' hl' => ?_, fun f hf => hcon ⟨f, (inner_ne ho h5 hct hlt).1 hf⟩⟩
    obtain rfl := (base_odd ho).1 hl'.1
    rw [lead_one h5 hct hl' hlt, offs_mid]; exact ⟨hp, rfl⟩
  · obtain ⟨-, Ξ, hSn⟩ := sound_snd ho hn hle hct hlt hFt (view_lead _ l haK) hS (v := none) fun f _ => f.2
    refine hL'.no_look (z := placesAt r α c t l) (Ξ := Ξ) hB j2.1 ⟨fun f => ?_, ?_⟩
    · obtain ⟨k, -, k1, k2⟩ := hSn.valid f
      obtain rfl := k1 (by simp)
      exact k2
    · obtain ⟨f, k, s, -, k1, hs, hr, hr'⟩ := hSn.ray
      obtain rfl := k1 (by simp)
      exact ⟨f, s, s, hs, hs, hr, hr, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _), fun h g hg => hr' (h.elim id id) g hg (by simp)⟩

end SevenColumnHeight

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
