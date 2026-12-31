module

public import MobilityMatters.Survey.Separation.Async.SevenOddLate

@[expose] public section

/-!
# Seventh revision for `separation/async`: late signals are right and held, odd `n ≥ 7`

Hub task 7237, which continues 7231 (`Async/SevenOddLate.lean`), items 1, 2 and 4 of its list.  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the
final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**Eight epochs without a last signal end the start** (`over_of_calm`), for any number of colours, with services, final phases and
homecomings in any order.  So `SevenSeen.InsideEnds` can fail for odd `n ≥ 7` only if last signals are obeyed again and again, with
no eight epochs free of them that are followed by `69 · size` epochs of the stretch.  This case is left: **`SevenSeen.InsideEnds` and `SevenOddLate.LateServiceFirst` stay OPEN**.

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN**, not used |
| ours: from `C` epochs on, services come first | `SevenOddLate.LateServiceFirst` | **OPEN**, not used |
| ours: the conclusion of `InsideEnds` for odd `n ≥ 7` | `SevenOddRest.over_of_calm` | PROVED (CONDITIONAL: `Seen`, `Inside`, `NoLast` in the first 8 epochs; then `69 · size` epochs) |
| pp. 187-188: a late signal has the right rank, and the leader is at the signal point, place and target | `SevenOddRest.right_of_late` | PROVED (CONDITIONAL: `Part`, `NoLast`, 4 epochs) |
| pp. 187-188: late, each pending move of a follower has the leader at its signal point | `SevenOddRest.held_of_late` | PROVED (CONDITIONAL: `Part`, `NoLast`, 7 epochs) |
| p. 188: a late final phase seen from the middle column is `SevenOddLate.Quiet` | `SevenOddRest.quiet_of_late` | PROVED (CONDITIONAL: the same) |
| p. 188: after one seen from off this column the leader sees only final phases | `SevenOddRest.final_of_late` | PROVED (CONDITIONAL: the same, no `Quiet` from there on) |
| p. 188: the first last signal after a calm time finds all followers at rest on their rows | `SevenOddRest.rest_of_last` | PROVED (CONDITIONAL: `Part`, `NoLast` before it, 8 epochs, no `Quiet` after the first 7) |
| ours: the same as `over_of_calm` for a `Part` | `SevenOddRest.over_of_part` | PROVED (CONDITIONAL: `Part`, `NoLast` in the first 8 epochs) |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `Seen` and `Inside`: the hypotheses of `InsideEnds`, see `Async/SevenOddService.lean`.  With odd `n ≥ 7` they give `Part`.
* `SevenOddLate.Part`: an admitted run in a frame, odd `n ≥ 7`, two colours; the leader is less than `1/3` from the middle column,
  place and target, and each of its *Looks* sees a homecoming, a service or a final phase.
* `NoLast`: no last signal is obeyed.  Signals of a service are not restricted.

## Why

`X` is the reading of the leader's last *Look*, `Y` that of a signal for `f`; `K` is the number of colours, `R = K + 1/2`, and
`ρ g = rank + 1/2` is the depth of the row of `g`.  Without last signals heights only fall.

1. **A wrong signal** (`wrong`) has `X < Y ≤ X + 5/12`.  Every `c ≠ f` was on `X` at that *Look* and is now on its row under `Y`, so it
   obeyed a signal before, under some `Z` with `Z - R ≤ Y - ρ c`.
2. If that one was right, `c` is a closest follower besides `f`, because the closer ones were on their rows and so below `X`.  A side
   of the middle column has three followers, so **on each side one follower `c` had a wrong last signal**.
3. A leader does not change its side on a leg (`Walk.same_side`), so the two wrong signals, for `x` and later for `y`, belong to
   different legs.  By 1 for both, `2 ρ x + ρ g ≤ R + 5/6` for all `g` other than `x`, `y`.  But the ranks `K`, `K - 1`, `K - 2` are not
   all on `y` and the leader (`rank_many`).  So late signals are right (`Walk.reading`).
4. **Held.**  A right signal is given up only if the moves of all other followers were pending (`Walk.hold`).  Then all of them were
   still on `X` (`Walk.all_wait`).  One of them, `c`, is not a closest one; its own signal was given up too, so at that signal all
   others waited, but the closer ones were on their rows (`Walk.one_rests`).
5. So late at most one move is pending, and the leader is then at a signal point, off the middle column.  This gives `Quiet`.  A last
   signal needs the leader on the middle column, so nothing is pending; the reading of its follower shows all others on their rows.

## What is left (a flat list)

1. Stretches in which every eight epochs contain a last signal, each of them obeyed before a quiet final phase was seen.  A last signal
   lifts a follower by up to `1/4`, so heights do not only fall, and step 3 has a slack of only `1/6`.
2. Item 4 of task 7231, a lower bound on the heights, is not proved.  After eight calm epochs it is not needed.
3. Whether a run from a frame reaches the wrong signals of the first epochs.

## Search: evidence, not a proof

Done before the proof.  Exact arithmetic (integer vectors over a basis of a real cyclotomic field), best first and not exhaustive;
`(n, colours) = (7, 2), (7, 3), (7, 4), (9, 2)`, about 11 CPU-minutes of useful runs.  Signals at which **no** other follower had the
height of the leader's last *Look*, and signals with a wrong rank: only in the first epoch, from planted states.  In the one run that
keeps clean states, 792 signals were obeyed in later epochs, none of them such a signal.  One planted run: colours `3221313`, the last
robot leads, all followers on `0` with old targets `1.5` to `3.45` lower, the leader on its home line at `(0.275, 0.069)`; it sees the
homecoming, the others come to their rows under `0.257`, and the fifth obeys a signal for rank `1`.  Control `n = 5`: such signals in
the first two epochs.  Limits: runs from idle frames reached homecomings but no signal at all, so they say nothing about signals.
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

namespace SevenOddRest

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenNoSink (Moves looks_same)
open SevenSeenInside (seenBy lev)
open SevenSeenOver (off_ray)
open SevenSeenOdd (Solo Raw not_wait not_out inner_of own_mid foll_ne mix_mem solo_of)
open SevenSeenService (On Seen1 View Obeyed SeesFinal LastSignal halfOf mem_half sigA sigD below far row_at signal_at same_half
  view_of on_iff)
open SevenSeenService.Sys (split_epoch look_in)
open SevenOddService (Geo geo_of home_look home_stay call_of over_of_raw Busy)
open SevenOddLate (Aim See Part Held sigA_ne part_of)

/-! ## The leader and its followers as numbers -/

section numbers

variable {N : ℕ} {H : Finset (Fin N)} {a d ρ κ h h₁ : Fin N → ℝ} {X Y p v p' v' z' β : ℝ} {f c : Fin N}

/-- **One *Look* of the leader with the reading `X`**, and with the order of the service: if a point of the new leg is the
signal point of `f` under `X`, all closer followers are on their rows. -/
structure Sight (H : Finset (Fin N)) (a d ρ κ h : Fin N → ℝ) (X p v p' v' : ℝ) : Prop where
  see : See H a d ρ h X p v p' v'
  order : ∀ f ∈ H, ∀ β, 0 ≤ β → β ≤ 1 → On (a f) (d f) X 1 (p + β * (p' - p)) (v + β * (v' - v)) →
    ∀ g ∈ H, κ g < κ f → h g = X - ρ g

theorem Sight.of_view (G : Geo H a d ρ κ) (V : View H a d ρ κ h X p v p' v') : Sight H a d ρ κ h X p v p' v' := by
  refine ⟨.of_view G V, fun f hf β b0 b1 e => ?_⟩
  obtain ⟨-, g, hg, s, s', s0, s1, s0', s1', e1, e2, -, -, c3⟩ := V
  have hs := mix_mem b0 b1 ⟨s0, s1⟩ ⟨s0', s1'⟩
  have e3 : On (a g) (d g) X (s + β * (s' - s)) (p + β * (p' - p)) (v + β * (v' - v)) :=
    ⟨by rw [e1.1, e2.1]; ring, by rw [e1.2, e2.2]; ring⟩
  obtain ⟨es, rfl⟩ := G.ray hf hg one_pos hs.1 e e3
  refine c3 ?_
  by_contra hx
  push Not at hx
  have h1 : s = 0 := le_antisymm hx.1 s0
  have h2 : s' = 0 := le_antisymm hx.2 s0'
  rw [h1, h2] at es
  norm_num at es

/-- The leader does not change its side on a leg. -/
theorem side (A : Aim H a d X p v p' v') : 0 ≤ p * p' := by
  rcases A with ⟨g, -, s, s', ⟨s0, -⟩, ⟨s0', -⟩, e1, e2⟩ | ⟨-, -, -, h4, -⟩
  · rw [e1.1, e2.1]
    have : s * a g * (s' * a g) = s * s' * a g ^ 2 := by ring
    rw [this]; positivity
  · exact h4

/-- **A wrong signal**: all other followers waited at the last *Look* of the leader and are now on their rows under `Y`. -/
theorem wrong (G : Geo H a d ρ κ) (S : See H a d ρ h X p v p' v') (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (O : Obeyed H a d ρ h₁ f Y (p + β * (p' - p)) (v + β * (v' - v)) z') (low : ∀ g ∈ H, h₁ g ≤ h g) (hne : Y ≠ X) :
    X < Y ∧ Y ≤ X + 5 / 12 ∧ ∀ c ∈ H, c ≠ f → h c = X ∧ h₁ c = Y - ρ c := by
  have key := fun c (hc : c ∈ H) (hcf : c ≠ f) => mt (S.kept G b0 b1 O hc hcf) hne
  obtain ⟨A, D, W, hD, hn, hp, hv, ho, -⟩ := O
  obtain ⟨c1, c2⟩ := (S.aim.seg b0 b1).circle G hD hn hp hv
  have lt := lt_of_le_of_ne c1 (Ne.symm hne)
  refine ⟨lt, c2, fun c hc hcf => ?_⟩
  have hρ := G.row c hc
  have l1 := low c hc
  have h1 := ho c hc hcf
  rcases S.fit c hc with h2 | h2 | ⟨h2, h3, h4⟩
  · exact ⟨h2, h1.resolve_left fun h => by linarith⟩
  · exfalso; rcases h1 with h1 | h1 <;> linarith
  · exfalso
    have h5 := S.stay c hc h4 h2.ne'
    exact hne (G.at_point hc (p := p + β * (p' - p)) (v := v + β * (v' - v))
      ⟨by rw [h4.1, h5.1]; ring, by rw [h4.2, h5.2]; ring⟩ hD hn hp hv)

end numbers

/-! ## The events as sequences of numbers -/

section walk

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {H : Finset (Fin w.1.n)} {q : Fin w.1.n}
  {a d ρ κ : Fin w.1.n → ℝ} {h z : ℕ → Fin w.1.n → ℝ} {p v p' v' : ℕ → ℝ} {R : ℝ} {s T : ℕ}

/-- **The events of the leader `q` and its followers `H`** from `s` to `T`, without last signals.  `h`, `z` are the heights of
places and targets of the followers, `(p, v)` and `(p', v')` place and target of the leader.  The leader sees something with a
reading (`Sight`), or it stays on the middle column.  A signal is obeyed only while the leader is off this column and on the side
of the follower, and it sends the follower at most `R` below its reading. -/
structure Walk (r : SepERun (axesAt δ) program w.1 w.junk) (H : Finset (Fin w.1.n)) (q : Fin w.1.n) (a d ρ κ : Fin w.1.n → ℝ)
    (h z : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (R : ℝ) (s T : ℕ) : Prop where
  geo : Geo H a d ρ κ
  out : q ∉ H
  off : ∀ g ∈ H, a g ≠ 0
  key : ∀ g ∈ H, ∀ g' ∈ H, κ g = κ g' → 0 < a g * a g' → g = g'
  two : ∀ f, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ g ∈ H, ∃ g' ∈ H, g ≠ f ∧ g' ≠ f ∧ g ≠ g' ∧ 0 < σ * a g ∧ 0 < σ * a g'
  many : ∀ x ∈ H, ∀ y ∈ H, ∃ g ∈ H, g ≠ x ∧ g ≠ y ∧ R + 5 / 6 < 2 * ρ x + ρ g
  look : ∀ t, s ≤ t → t < T → r.Looks t q → p (t + 1) = p t ∧ v (t + 1) = v t ∧
    ((p t = 0 ∧ p' (t + 1) = 0) ∨ ∃ X, Sight H a d ρ κ (h t) X (p t) (v t) (p' (t + 1)) (v' (t + 1)))
  go : ∀ t, s ≤ t → t < T → ¬ r.Looks t q → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p (t + 1) = p t + β * (p' t - p t) ∧
    v (t + 1) = v t + β * (v' t - v t) ∧ p' (t + 1) = p' t ∧ v' (t + 1) = v' t
  foll : ∀ t, s ≤ t → t < T → ∀ g ∈ H,
    (¬ r.Looks t g ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ h (t + 1) g = h t g + β * (z t g - h t g) ∧ z (t + 1) g = z t g) ∨
    (r.Looks t g ∧ h (t + 1) g = h t g ∧ (z (t + 1) g = h t g ∨ (p t ≠ 0 ∧ ∃ Y, Obeyed H a d ρ (h t) g Y (p t) (v t) (z (t + 1) g) ∧
      Y - R ≤ z (t + 1) g ∧ 0 < p t * a g)))

/-- The last time before `k` at which `P` holds, if there is one from `u₀` on. -/
theorem last_such {P : ℕ → Prop} {u₀ k : ℕ} (hex : ∃ u, u₀ ≤ u ∧ u < k ∧ P u) :
    ∃ u, u₀ ≤ u ∧ u < k ∧ P u ∧ ∀ j, u < j → j < k → ¬ P j := by
  obtain ⟨u, u1, u2, u3⟩ := hex
  induction k, (show u + 1 ≤ k from u2) using Nat.le_induction with
  | base => exact ⟨u, u1, u2, u3, fun j j1 j2 => by omega⟩
  | succ k k1 ih =>
    by_cases hk : P k
    · exact ⟨k, by omega, by omega, hk, fun j j1 j2 => by omega⟩
    · obtain ⟨v, v1, v2, v3, v4⟩ := ih (by omega)
      refine ⟨v, v1, by omega, v3, fun j j1 j2 => ?_⟩
      rcases (Nat.lt_succ_iff.1 j2).eq_or_lt with rfl | j2
      · exact hk
      · exact v4 j j1 j2

/-- **A right signal for `f` under `X`** at the time `t`: the leader is at the signal point of `f`, place and target, the new target
of `f` is not below its row, the others are on `X` or on their rows, and the closer ones are on their rows. -/
structure Good (H : Finset (Fin w.1.n)) (a d ρ κ : Fin w.1.n → ℝ) (h z : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (X : ℝ) (t : ℕ)
    (f : Fin w.1.n) : Prop where
  place : On (a f) (d f) X 1 (p t) (v t)
  aim : On (a f) (d f) X 1 (p' t) (v' t)
  low : X - ρ f ≤ z (t + 1) f
  top : h t f ≤ X
  rest : ∀ g ∈ H, g ≠ f → h t g = X ∨ h t g = X - ρ g
  order : ∀ g ∈ H, κ g < κ f → h t g = X - ρ g

namespace Walk

variable (S : Walk r H q a d ρ κ h z p v p' v' R s T)

include S

/-- After one epoch every target of a follower is at or below its place. -/
theorem down {u : ℕ} (hE : r.Epoch s u) (hu : u ≤ T) : ∀ t, u ≤ t → t ≤ T → ∀ g ∈ H, z t g ≤ h t g := by
  intro t h1 h2 g hg
  refine SevenSeenOver.settle (P := fun t => z t g ≤ h t g) hE g hu (fun t t1 t2 hP => ?_) t h1 h2
  show z (t + 1) g ≤ h (t + 1) g
  rcases S.foll t t1 t2 g hg with ⟨hl, β, b0, b1, e1, e2⟩ | ⟨-, e1, hz | ⟨-, Y, ⟨A, D, W, -, -, -, -, -, -, -, -, hz⟩, -⟩⟩
  · have := hP.resolve_right hl
    rw [e1, e2]; nlinarith
  · rw [e1, hz]
  · rw [e1]; exact hz

/-- **Heights only fall.** -/
theorem fall {c : Fin w.1.n} (hc : c ∈ H) {u t : ℕ} (hu : s ≤ u) (ut : u ≤ t) (ht : t ≤ T)
    (hd : ∀ k, u ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g) : h t c ≤ h u c := by
  induction t, ut using Nat.le_induction with
  | base => exact le_rfl
  | succ t ut ih =>
    refine le_trans ?_ (ih (by omega))
    have := hd t ut (by omega) c hc
    rcases S.foll t (by omega) (by omega) c hc with ⟨-, β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
    · rw [e1]; nlinarith
    · exact e1.le

/-- A target stays while its owner does not look, and the place does not pass it. -/
theorem waits {c : Fin w.1.n} (hc : c ∈ H) {u t : ℕ} (hu : s ≤ u) (ut : u ≤ t) (ht : t ≤ T) (hl : ∀ k, u ≤ k → k < t → ¬ r.Looks k c)
    (h0 : z u c ≤ h u c) : z t c = z u c ∧ z u c ≤ h t c := by
  induction t, ut using Nat.le_induction with
  | base => exact ⟨rfl, h0⟩
  | succ t ut ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun k h1 h2 => hl k h1 (by omega)
    rcases S.foll t (by omega) (by omega) c hc with ⟨-, β, b0, b1, e1, e2⟩ | ⟨hx, -⟩
    · rw [e1, e2, i1]; exact ⟨rfl, by nlinarith⟩
    · exact absurd hx (hl t ut (by omega))

/-- Between two *Looks* the leader is on the way to its target. -/
theorem seg {u t : ℕ} (hu : s ≤ u) (ut : u ≤ t) (ht : t ≤ T) (hn : ∀ k, u ≤ k → k < t → ¬ r.Looks k q) :
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p t = p u + β * (p' u - p u) ∧ v t = v u + β * (v' u - v u) ∧ p' t = p' u ∧ v' t = v' u := by
  induction t, ut using Nat.le_induction with
  | base => exact ⟨0, le_rfl, zero_le_one, by ring, by ring, rfl, rfl⟩
  | succ t ut ih =>
    obtain ⟨β, b0, b1, e1, e2, e3, e4⟩ := ih (by omega) fun k h1 h2 => hn k h1 (by omega)
    obtain ⟨β', b0', b1', x1, x2, x3, x4⟩ := S.go t (by omega) (by omega) (hn t ut (by omega))
    refine ⟨β + β' * (1 - β), by nlinarith, by nlinarith, ?_, ?_, x3.trans e3, x4.trans e4⟩
    · rw [x1, e1, e3]; ring
    · rw [x2, e2, e4]; ring

/-- After a *Look* at the time `u` the leader is on the way from its place there to its new target. -/
theorem seg' {u t : ℕ} (hu : s ≤ u) (ut : u < t) (ht : t ≤ T) (hq : r.Looks u q) (hn : ∀ k, u < k → k < t → ¬ r.Looks k q) :
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p t = p u + β * (p' (u + 1) - p u) ∧ v t = v u + β * (v' (u + 1) - v u) ∧
      p' t = p' (u + 1) ∧ v' t = v' (u + 1) := by
  obtain ⟨β, b0, b1, e1, e2, e3, e4⟩ := S.seg (u := u + 1) (by omega) ut ht fun k k1 k2 => hn k (by omega) k2
  obtain ⟨x1, x2, -⟩ := S.look u hu (by omega) hq
  rw [x1] at e1
  rw [x2] at e2
  exact ⟨β, b0, b1, e1, e2, e3, e4⟩

/-- **A leader off the middle column is on a leg with a reading.** -/
theorem leg {u₀ t : ℕ} (h0 : s ≤ u₀) (ht : t ≤ T) (hex : ∃ u, u₀ ≤ u ∧ u < t ∧ r.Looks u q) (hp : p t ≠ 0) :
    ∃ u X, u₀ ≤ u ∧ u < t ∧ r.Looks u q ∧ (∀ k, u < k → k < t → ¬ r.Looks k q) ∧
      Sight H a d ρ κ (h u) X (p u) (v u) (p' (u + 1)) (v' (u + 1)) := by
  obtain ⟨u, u1, u2, u3, u4⟩ := last_such hex
  rcases (S.look u (by omega) (by omega) u3).2.2 with ⟨k1, k2⟩ | ⟨X, V⟩
  · obtain ⟨β, -, -, e1, -⟩ := S.seg' (by omega) u2 ht u3 u4
    exact absurd (by rw [e1, k1, k2]; ring) hp
  · exact ⟨u, X, u1, u2, u3, u4, V⟩

/-- On one leg the leader is on one side. -/
theorem same_side {u k t : ℕ} {X : ℝ} (hu : s ≤ u) (uk : u < k) (kt : k ≤ t) (ht : t ≤ T) (hq : r.Looks u q)
    (hn : ∀ k, u < k → k < t → ¬ r.Looks k q) (V : Sight H a d ρ κ (h u) X (p u) (v u) (p' (u + 1)) (v' (u + 1)))
    (h1 : p k ≠ 0) (h2 : p t ≠ 0) : 0 < p k * p t := by
  obtain ⟨β, b0, b1, e1, -, e3, -⟩ := S.seg' hu uk (by omega) hq fun j j1 j2 => hn j j1 (by omega)
  obtain ⟨γ, c0, c1, f1, -, -, -⟩ := S.seg (by omega) kt ht fun j j1 j2 => hn j (by omega) j2
  have i1 := side V.see.aim
  have i2 : 0 ≤ p k * p' k := by
    rw [e3, e1]
    have : (p u + β * (p' (u + 1) - p u)) * p' (u + 1) = (1 - β) * (p u * p' (u + 1)) + β * p' (u + 1) ^ 2 := by ring
    rw [this]
    exact add_nonneg (mul_nonneg (by linarith) i1) (mul_nonneg b0 (sq_nonneg _))
  refine lt_of_le_of_ne ?_ (mul_ne_zero h1 h2).symm
  rw [f1]
  have : p k * (p k + γ * (p' k - p k)) = (1 - γ) * p k ^ 2 + γ * (p k * p' k) := by ring
  rw [this]
  exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg c0 i2)

/-- A leader whose place is its target stays there until its next *Look*. -/
theorem stands {u t : ℕ} {A D X : ℝ} (hu : s ≤ u) (ut : u ≤ t) (ht : t ≤ T) (hn : ∀ k, u ≤ k → k < t → ¬ r.Looks k q)
    (h1 : On A D X 1 (p u) (v u)) (h2 : On A D X 1 (p' u) (v' u)) : On A D X 1 (p t) (v t) ∧ On A D X 1 (p' t) (v' t) := by
  obtain ⟨β, -, -, e1, e2, e3, e4⟩ := S.seg hu ut ht hn
  rw [e1, e2, e3, e4, h1.1, h1.2, h2.1, h2.2]
  exact ⟨⟨by ring, by ring⟩, rfl, rfl⟩

/-- **A signal under the reading of the leg that moves its follower is right.** -/
theorem good {u t : ℕ} {f : Fin w.1.n} {X : ℝ} (hu : s ≤ u) (ut : u < t) (ht : t ≤ T) (hq : r.Looks u q)
    (hn : ∀ k, u < k → k < t → ¬ r.Looks k q) (V : Sight H a d ρ κ (h u) X (p u) (v u) (p' (u + 1)) (v' (u + 1)))
    (hd : ∀ k, u ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g) (hf : f ∈ H)
    (O : Obeyed H a d ρ (h t) f X (p t) (v t) (z (t + 1) f)) (hm : z (t + 1) f ≠ h t f) :
    Good H a d ρ κ h z p v p' v' X t f := by
  have G := S.geo
  obtain ⟨β, b0, b1, e1, e2, e3, e4⟩ := S.seg' hu ut ht hq hn
  have O' := O
  rw [e1, e2] at O'
  obtain ⟨g1, g2, g3, g4⟩ := V.see.right G b0 b1 O'
  obtain ⟨-, -, -, -, -, -, -, ho, -, htop, -⟩ := O
  have g5 := g4.resolve_right fun hx => hm (le_antisymm g3 (by
    have := S.fall hf hu ut.le ht hd
    linarith))
  refine ⟨by rw [e1, e2]; exact g1, by rw [e3, e4]; exact g5, g2, htop, ho, fun g hg hlt => ?_⟩
  have h1 := V.order f hf β b0 b1 g1 g hg hlt
  have h2 := S.fall hg hu ut.le ht hd
  have h3 := G.row g hg
  exact (ho g hg fun hx => by subst hx; exact lt_irrefl _ hlt).resolve_left fun h => by linarith

/-- A move that is still pending at `t`, one epoch after `m`, comes from a *Look* after `m`. -/
theorem source {m m' t : ℕ} (hm : s ≤ m) (E : r.Epoch m m') (h1 : m' ≤ t) (ht : t ≤ T)
    (hd : ∀ k, m ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g) {c : Fin w.1.n} (hc : c ∈ H) (hp : z t c < h t c) :
    ∃ k Y, m ≤ k ∧ k < t ∧ r.Looks k c ∧ z t c = z (k + 1) c ∧ z (k + 1) c ≠ h k c ∧ p k ≠ 0 ∧ 0 < p k * a c ∧
      Y - R ≤ z (k + 1) c ∧ Obeyed H a d ρ (h k) c Y (p k) (v k) (z (k + 1) c) := by
  obtain ⟨k₀, a1, a2, a3⟩ := look_in E c
  obtain ⟨k, k1, k2, k3, k4⟩ := last_such (P := fun k => r.Looks k c) (k := t) ⟨k₀, a1, by omega, a3⟩
  obtain ⟨e1, e2⟩ := S.waits hc (by omega) (show k + 1 ≤ t from k2) ht (fun j j1 j2 => k4 j (by omega) j2)
    (hd (k + 1) (by omega) (by omega) c hc)
  have hh := S.fall hc (by omega) (show k + 1 ≤ t from k2) ht fun j j1 j2 => hd j (by omega) j2
  rcases S.foll k (by omega) (by omega) c hc with ⟨hx, -⟩ | ⟨-, f1, f2⟩
  · exact absurd k3 hx
  have hne : z (k + 1) c ≠ h k c := fun hx => by rw [e1, hx, ← f1] at hp; linarith
  obtain ⟨f3, Y, O, f4, f5⟩ := f2.resolve_left hne
  exact ⟨k, Y, k1, k2, k3, e1, hne, f3, f5, f4, O⟩

/-- **A follower whose height changed after an epoch obeyed a signal before**, and it is not below the target of its last one. -/
theorem moved {m m' a₀ t : ℕ} (hm : s ≤ m) (E : r.Epoch m m') (h1 : m' ≤ a₀) (h2 : a₀ ≤ t) (ht : t ≤ T)
    (hd : ∀ k, m ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g) {c : Fin w.1.n} (hc : c ∈ H) (hp : h t c ≠ h a₀ c) :
    ∃ k Y, m ≤ k ∧ k < t ∧ r.Looks k c ∧ z (k + 1) c ≤ h t c ∧ z (k + 1) c ≠ h k c ∧ p k ≠ 0 ∧ 0 < p k * a c ∧
      Y - R ≤ z (k + 1) c ∧ Obeyed H a d ρ (h k) c Y (p k) (v k) (z (k + 1) c) := by
  have mm := E.1
  -- the last time at which a move was pending
  have hex : ∃ j, a₀ ≤ j ∧ j < t ∧ z j c < h j c := by
    by_contra hno
    push Not at hno
    refine hp ?_
    clear hp
    induction t, h2 using Nat.le_induction with
    | base => rfl
    | succ t t1 ih =>
      rw [← ih (by omega) fun j j1 j2 => hno j j1 (by omega)]
      have e0 := le_antisymm (hd t (by omega) (by omega) c hc) (hno t t1 (by omega))
      rcases S.foll t (by omega) (by omega) c hc with ⟨-, β, -, -, e1, -⟩ | ⟨-, e1, -⟩
      · rw [e1, e0]; ring
      · exact e1
  obtain ⟨j, j1, j2, j3, j4⟩ := last_such hex
  obtain ⟨k, Y, k1, k2, k3, k4, k5⟩ := S.source hm E (h1.trans j1) (by omega) hd hc j3
  refine ⟨k, Y, k1, by omega, k3, ?_, k5⟩
  rw [← k4]
  have e1 : z j c ≤ h (j + 1) c := by
    rcases S.foll j (by omega) (by omega) c hc with ⟨-, β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
    · rw [e1]; nlinarith
    · rw [e1]; exact j3.le
  refine e1.trans (le_of_eq ?_)
  have : ∀ i, j + 1 ≤ i → i ≤ t → h i c = h (j + 1) c := by
    intro i i1
    induction i, i1 using Nat.le_induction with
    | base => intro _; rfl
    | succ i i1 ih =>
      intro i2
      rw [← ih (by omega)]
      have e0 := le_antisymm (hd i (by omega) (by omega) c hc) (not_lt.1 (j4 i (by omega) (by omega)))
      rcases S.foll i (by omega) (by omega) c hc with ⟨-, β, -, -, e1, -⟩ | ⟨-, e1, -⟩
      · rw [e1, e0]; ring
      · exact e1
  exact (this t j2 le_rfl).symm

/-- **Late signals are right**, for any number of colours: after three epochs a signal is read under the leader's own `X`.  Here
`a₀` is the last *Look* of the leader before the signal at the time `t`. -/
theorem reading {s₁ s₂ s₃ : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) {a₀ : ℕ}
    (h₀ : s₃ ≤ a₀) (hq : r.Looks a₀ q) {X : ℝ}
    (V : Sight H a d ρ κ (h a₀) X (p a₀) (v a₀) (p' (a₀ + 1)) (v' (a₀ + 1))) :
    ∀ t, a₀ < t → t < T → (∀ k, a₀ < k → k < t → ¬ r.Looks k q) → ∀ f ∈ H, ∀ Y x,
      Obeyed H a d ρ (h t) f Y (p t) (v t) x → Y = X := by
  have G := S.geo
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro at' tT hn f hf Y x O
  by_contra hne
  have hd := S.down E₁ (by omega)
  obtain ⟨β, b0, b1, p1, p2, -⟩ := S.seg' (by omega) at' tT.le hq hn
  have O₁ := O
  rw [p1, p2] at O₁
  obtain ⟨lt, up, W⟩ := wrong G V.see b0 b1 O₁
    (fun g hg => S.fall hg (by omega) at'.le tT.le fun j j1 j2 => hd j (by omega) j2) hne
  -- the last signal of each other follower came before `a₀`
  have early : ∀ c ∈ H, c ≠ f → ∃ k Z, s₂ ≤ k ∧ k < a₀ ∧ r.Looks k c ∧ z (k + 1) c ≤ Y - ρ c ∧ z (k + 1) c ≠ h k c ∧ p k ≠ 0 ∧
      0 < p k * a c ∧ Z - R ≤ z (k + 1) c ∧ Obeyed H a d ρ (h k) c Z (p k) (v k) (z (k + 1) c) := by
    intro c hc hcf
    obtain ⟨w1, w2⟩ := W c hc hcf
    have hρ := G.row c hc
    obtain ⟨k, Z, k1, k2, k3, k4, k5, k6, k7, k8, O'⟩ := S.moved (by omega) E₃ h₀ at'.le tT.le (fun j j1 j2 => hd j (by omega) j2) hc
      (by rw [w1, w2]; intro hx; linarith)
    refine ⟨k, Z, k1, ?_, k3, by rw [← w2]; exact k4, k5, k6, k7, k8, O'⟩
    by_contra hk
    rcases (not_lt.1 hk).eq_or_lt with rfl | h4
    · exact S.out (looks_same k3 hq ▸ hc)
    have hn' : ∀ j, a₀ < j → j < k → ¬ r.Looks j q := fun j j1 j2 => hn j j1 (by omega)
    obtain rfl := ih k k2 h4 (by omega) hn' c hc Z _ O'
    have g := S.good (by omega) h4 (by omega) hq hn' V (fun j j1 j2 => hd j (by omega) j2) hc O' k5
    obtain ⟨A, D, W', hD, hN, hp, hv, -⟩ := O
    exact hne (G.at_point hc (S.stands (by omega) k2.le tT.le (fun j j1 j2 => hn j (by omega) j2) g.place g.aim).1 hD hN hp hv)
  -- a follower whose last signal was right is a closest one
  have near : ∀ c ∈ H, c ≠ f → (∃ g ∈ H, g ≠ f ∧ κ g < κ c) → ∃ k u Z X', s₁ ≤ u ∧ u < k ∧ k < a₀ ∧ r.Looks u q ∧ r.Looks k c ∧
      (∀ j, u < j → j < k → ¬ r.Looks j q) ∧ Sight H a d ρ κ (h u) X' (p u) (v u) (p' (u + 1)) (v' (u + 1)) ∧
      p k ≠ 0 ∧ 0 < p k * a c ∧ Z ≤ X' + 5 / 12 ∧ Z - R ≤ X + 5 / 12 - ρ c ∧ ∀ g ∈ H, g ≠ c → h u g = X' ∧ h k g = Z - ρ g := by
    intro c hc hcf ⟨g, hg, hgf, hlt⟩
    obtain ⟨k, Z, k1, k2, k3, k4, k5, k6, k7, k8, O'⟩ := early c hc hcf
    obtain ⟨u₀, v1, v2, v3⟩ := look_in E₂ q
    obtain ⟨u, X', u1, u2, u3, u4, V'⟩ := S.leg (u₀ := s₁) (by omega) (show k ≤ T by omega) ⟨u₀, v1, by omega, v3⟩ k6
    have hZ : Z ≠ X' := by
      rintro rfl
      have gd := S.good (by omega) u2 (by omega) u3 u4 V' (fun j j1 j2 => hd j (by omega) j2) hc O' k5
      have h1 := gd.order g hg hlt
      have h2 := gd.low
      have h3 := S.fall hg (by omega) k2.le (by omega) fun j j1 j2 => hd j (by omega) j2
      rw [(W g hg hgf).1] at h3
      have := G.row g hg
      linarith
    obtain ⟨γ, c0, c1, q1, q2, -⟩ := S.seg' (by omega) u2 (by omega) u3 u4
    rw [q1, q2] at O'
    obtain ⟨-, w2, w3⟩ := wrong G V'.see c0 c1 O' (fun g hg => S.fall hg (by omega) u2.le (by omega)
      fun j j1 j2 => hd j (by omega) j2) hZ
    exact ⟨k, u, Z, X', u1, u2, k2, u3, k3, u4, V', k6, k7, w2, by linarith, w3⟩
  -- on each side one follower had a wrong last signal
  have far : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ c ∈ H, c ≠ f ∧ 0 < σ * a c ∧ ∃ g ∈ H, g ≠ f ∧ κ g < κ c := by
    intro σ hσ
    obtain ⟨g, hg, g', hg', n1, n2, n3, s1, s2⟩ := S.two f σ hσ
    have ss : 0 < a g * a g' := by
      have := mul_pos s1 s2
      have e : σ * a g * (σ * a g') = σ ^ 2 * (a g * a g') := by ring
      rw [e] at this
      rcases hσ with rfl | rfl <;> norm_num at this <;> exact this
    rcases lt_trichotomy (κ g) (κ g') with hlt | he | hlt
    · exact ⟨g', hg', n2, s2, g, hg, n1, hlt⟩
    · exact absurd (S.key g hg g' hg' he ss) n3
    · exact ⟨g, hg, n1, s1, g', hg', n2, hlt⟩
  obtain ⟨c, hc, hcf, hc1, hc2⟩ := far 1 (.inl rfl)
  obtain ⟨c', hc', hcf', hc1', hc2'⟩ := far (-1) (.inr rfl)
  obtain ⟨k, u, Z, X₁, u1, u2, k1, u3, k3, u4, V₁, k4, k5, k6, k7, k8⟩ := near c hc hcf hc2
  obtain ⟨k', u', Z', X₁', u1', u2', k1', u3', k3', u4', V₁', k4', k5', k6', k7', k8'⟩ := near c' hc' hcf' hc2'
  -- two wrong signals to opposite sides, the one for `x` before the one for `y`
  have clash : ∀ {x y : Fin w.1.n} {k k' u' : ℕ} {Z Z' X' : ℝ}, x ∈ H → y ∈ H → x ≠ f → a x * a y < 0 → k < k' → s₁ ≤ k →
      s₁ ≤ u' → u' < k' → k' < a₀ → r.Looks u' q → r.Looks k x → (∀ j, u' < j → j < k' → ¬ r.Looks j q) →
      Sight H a d ρ κ (h u') X' (p u') (v u') (p' (u' + 1)) (v' (u' + 1)) → p k ≠ 0 → 0 < p k * a x → p k' ≠ 0 → 0 < p k' * a y →
      Z - R ≤ X + 5 / 12 - ρ x → (∀ g ∈ H, g ≠ x → h k g = Z - ρ g) → Z' ≤ X' + 5 / 12 →
      (∀ g ∈ H, g ≠ y → h u' g = X' ∧ h k' g = Z' - ρ g) → False := by
    intro x y k k' u' Z Z' X' hx hy hxf hopp kk hk hu' uk ka hlu hlx hno V' n1 n2 n3 n4 z1 z2 z3 z4
    have hxy : x ≠ y := by rintro rfl; nlinarith [mul_self_nonneg (a x)]
    have hku : k < u' := by
      by_contra hcon
      rcases (not_lt.1 hcon).eq_or_lt with rfl | hlt
      · exact S.out (looks_same hlx hlu ▸ hx)
      have := S.same_side (by omega) hlt kk.le (by omega) hlu hno V' n1 n3
      have h1 := mul_pos (mul_pos n2 n4) this
      have h2 : p k * a x * (p k' * a y) * (p k * p k') = (p k * p k') ^ 2 * (a x * a y) := by ring
      rw [h2] at h1
      nlinarith [sq_nonneg (p k * p k')]
    obtain ⟨g, hg, g1, g2, g3⟩ := S.many x hx y hy
    have i1 := (z4 g hg g2).1
    have i2 := z2 g hg g1
    have i3 := S.fall hg (by omega) hku.le (by omega) fun j j1 j2 => hd j (by omega) j2
    have i4 := (z4 x hx hxy).2
    have i5 := S.fall hx (by omega) ka.le (by omega) fun j j1 j2 => hd j (by omega) j2
    rw [(W x hx hxf).1] at i5
    linarith
  have opp : a c * a c' < 0 := by nlinarith [mul_pos hc1 hc1']
  rcases Nat.lt_trichotomy k k' with hkk | rfl | hkk
  · exact clash hc hc' hcf opp hkk (by omega) u1' u2' k1' u3' k3 u4' V₁' k4 k5 k4' k5' k7 (fun g hg hne => (k8 g hg hne).2)
      k6' k8'
  · obtain rfl := looks_same k3 k3'
    nlinarith [mul_self_nonneg (a c)]
  · exact clash hc' hc hcf' (by rw [mul_comm]; exact opp) hkk (by omega) u1 u2 k1 u3 k3' u4 V₁ k4' k5' k4 k5 k7'
      (fun g hg hne => (k8' g hg hne).2) k6 k8

/-- **After four epochs every signal that moves a follower is right.** -/
theorem right {m t : ℕ} (hE : r.EpochsBetween 4 s m) (h1 : m ≤ t) (h2 : t < T) {f : Fin w.1.n} (hf : f ∈ H) {Y : ℝ} (hp : p t ≠ 0)
    (O : Obeyed H a d ρ (h t) f Y (p t) (v t) (z (t + 1) f)) (hm : z (t + 1) f ≠ h t f) : Good H a d ρ κ h z p v p' v' Y t f := by
  obtain ⟨s₁, E₁, hE, -⟩ := split_epoch hE
  obtain ⟨s₂, E₂, hE, -⟩ := split_epoch hE
  obtain ⟨s₃, E₃, hE, -⟩ := split_epoch hE
  obtain ⟨s₄, E₄, -, l4⟩ := split_epoch hE
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have e4 := E₄.1
  obtain ⟨u₀, v1, v2, v3⟩ := look_in E₄ q
  obtain ⟨u, X, u1, u2, u3, u4, V⟩ := S.leg (u₀ := s₃) (by omega) h2.le ⟨u₀, v1, by omega, v3⟩ hp
  obtain rfl := S.reading E₁ E₂ E₃ u1 u3 V t u2 h2 u4 f hf Y _ O
  exact S.good (by omega) u2 h2.le u3 u4 V (fun j j1 j2 => S.down E₁ (by omega) j (by omega) j2) hf O hm

/-- **A right signal is held while one other follower `c` has no pending move**: until a *Look* sees `f` on its row. -/
theorem hold {t u : ℕ} (h1 : s ≤ t) (h2 : t ≤ u) (h3 : u ≤ T) {f c : Fin w.1.n} {X : ℝ} (hf : f ∈ H) (hc : c ∈ H) (hcf : c ≠ f)
    (i1 : On (a f) (d f) X 1 (p t) (v t)) (i2 : On (a f) (d f) X 1 (p' t) (v' t)) (i3 : h t c = X ∨ h t c = X - ρ c)
    (i4 : z t c = h t c) : (On (a f) (d f) X 1 (p u) (v u) ∧ On (a f) (d f) X 1 (p' u) (v' u) ∧ (h u c = X ∨ h u c = X - ρ c) ∧
      z u c = h u c) ∨ ∃ j, t ≤ j ∧ j < u ∧ h j f = X - ρ f := by
  have G := S.geo
  induction u, h2 using Nat.le_induction with
  | base => exact .inl ⟨i1, i2, i3, i4⟩
  | succ u hu ih =>
    rcases ih (by omega) with ⟨j1, j2, j3, j4⟩ | ⟨j, a1, a2, a3⟩
    swap
    · exact .inr ⟨j, a1, by omega, a3⟩
    by_cases hx : h u f = X - ρ f
    · exact .inr ⟨u, hu, by omega, hx⟩
    left
    have hh : h (u + 1) c = h u c ∧ z (u + 1) c = h u c := by
      rcases S.foll u (by omega) (by omega) c hc with ⟨-, β, -, -, e1, e2⟩ | ⟨-, e1, e2 | ⟨-, Y, ⟨A, D, W, hD, hN, hp, hv, -, hdec, -⟩, -⟩⟩
      · rw [e1, e2, j4]; exact ⟨by ring, rfl⟩
      · exact ⟨e1, e2⟩
      · obtain rfl := G.at_point hf j1 hD hN hp hv
        exact absurd (hdec f hf (by linarith [j1.1]) (by linarith [j1.2])).1.symm hcf
    refine ⟨?_, ?_, by rw [hh.1]; exact j3, by rw [hh.1, hh.2]⟩
    · by_cases hq : r.Looks u q
      · obtain ⟨x1, x2, -⟩ := S.look u (by omega) (by omega) hq
        rw [x1, x2]; exact j1
      · obtain ⟨β, -, -, x1, x2, -⟩ := S.go u (by omega) (by omega) hq
        rw [x1, x2, j1.1, j1.2, j2.1, j2.2]; exact ⟨by ring, by ring⟩
    · by_cases hq : r.Looks u q
      · rcases (S.look u (by omega) (by omega) hq).2.2 with ⟨k1, -⟩ | ⟨X', V⟩
        · exact absurd (by have := j1.1; rw [k1, one_mul] at this; exact this.symm) (S.off f hf)
        · exact V.see.hold G hf j1 hc j3 hx
      · obtain ⟨β, -, -, -, -, x3, x4⟩ := S.go u (by omega) (by omega) hq
        rw [x3, x4]; exact j2

section late

variable {m m₁ m₂ m₃ : ℕ} (hE : r.EpochsBetween 4 s m) (E₁ : r.Epoch m m₁)

include hE

theorem down' : ∀ k, m ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g := by
  obtain ⟨s₁, F₁, hE, -⟩ := split_epoch hE
  have := epochs_le hE
  exact fun k k1 k2 => S.down F₁ (by omega) k (by omega) k2

include E₁

/-- A pending move, five epochs after the start, comes from a right signal. -/
theorem source' {t : ℕ} (h1 : m₁ ≤ t) (ht : t ≤ T) {c : Fin w.1.n} (hc : c ∈ H) (hp : z t c < h t c) :
    ∃ k X, m ≤ k ∧ k < t ∧ z t c = z (k + 1) c ∧ r.Looks k c ∧ Good H a d ρ κ h z p v p' v' X k c := by
  have sm := epochs_le hE
  obtain ⟨k, Y, k1, k2, k3, k4, k5, k6, -, -, O⟩ := S.source sm E₁ h1 ht (S.down' hE) hc hp
  exact ⟨k, Y, k1, k2, k4, k3, S.right hE k1 (by omega) hc k6 O k5⟩

/-- If at a right signal for `f` the moves of all others are pending, all of them still are on `X`. -/
theorem all_wait {t : ℕ} (h1 : m₁ ≤ t) (ht : t ≤ T) {f : Fin w.1.n} {X : ℝ}
    (hr : ∀ g ∈ H, g ≠ f → h t g = X ∨ h t g = X - ρ g) (hp : ∀ g ∈ H, g ≠ f → z t g < h t g) :
    ∀ c ∈ H, c ≠ f → h t c = X := by
  have G := S.geo
  have sm := epochs_le hE
  have hd := S.down' hE
  intro c hc hcf
  refine (hr c hc hcf).resolve_right fun hx => ?_
  have below : ∀ {c X₁ k}, c ∈ H → m ≤ k → k < t → Good H a d ρ κ h z p v p' v' X₁ k c → ∀ g ∈ H, h t g ≤ X₁ := by
    intro c X₁ k hc k1 k2 gd g hg
    refine (S.fall hg (by omega) k2.le ht fun j j1 j2 => hd j (by omega) j2).trans ?_
    by_cases hgc : g = c
    · rw [hgc]; exact gd.top
    · have := G.row g hg
      rcases gd.rest g hg hgc with h | h <;> linarith
  obtain ⟨k, X₁, k1, k2, k3, -, gd⟩ := S.source' hE E₁ h1 ht hc (hp c hc hcf)
  have l1 : X₁ < X := by
    have := hp c hc hcf
    have := gd.low
    linarith
  have rows : ∀ g ∈ H, g ≠ f → h t g = X - ρ g := fun g hg hgf =>
    (hr g hg hgf).resolve_left fun h => by linarith [below hc k1 k2 gd g hg]
  obtain ⟨g, hg, g', hg', n1, n2, n3, s1, s2⟩ := S.two f 1 (.inl rfl)
  have pair : ∀ {g g'}, g ∈ H → g' ∈ H → g ≠ f → g' ≠ f → κ g' < κ g → False := by
    intro g g' hg hg' n1 n2 hlt
    obtain ⟨k, X₂, k1, k2, k3, -, gd⟩ := S.source' hE E₁ h1 ht hg (hp g hg n1)
    have i1 := hp g hg n1
    have i2 := gd.low
    have i3 := gd.order g' hg' hlt
    have i4 := S.fall hg' (by omega) k2.le ht fun j j1 j2 => hd j (by omega) j2
    linarith [rows g hg n1, rows g' hg' n2]
  rcases lt_trichotomy (κ g) (κ g') with hlt | he | hlt
  · exact pair hg' hg n2 n1 hlt
  · exact n3 (S.key g hg g' hg' he (by rw [one_mul] at s1 s2; exact mul_pos s1 s2))
  · exact pair hg hg' n1 n2 hlt

variable (E₂ : r.Epoch m₁ m₂)

include E₂

/-- **Six epochs after the start, at every right signal some other follower has no pending move.** -/
theorem one_rests {t : ℕ} (h1 : m₂ ≤ t) (ht : t ≤ T) {f : Fin w.1.n} (hf : f ∈ H) {X : ℝ} (gd : Good H a d ρ κ h z p v p' v' X t f) :
    ∃ c ∈ H, c ≠ f ∧ z t c = h t c := by
  have G := S.geo
  have sm := epochs_le hE
  have e1 := E₁.1
  have e2 := E₂.1
  have hd := S.down' hE
  by_contra hno
  push Not at hno
  have hp : ∀ g ∈ H, g ≠ f → z t g < h t g := fun g hg hgf => lt_of_le_of_ne (hd t (by omega) ht g hg) (hno g hg hgf)
  have pair : ∀ {c g}, c ∈ H → g ∈ H → c ≠ f → g ≠ f → κ g < κ c → False := by
    intro c g hc hg n1 n2 hlt
    obtain ⟨k, Y, k1, k2, k3, k4, k5, k6, -, -, O⟩ := S.source (by omega) E₂ h1 ht (fun j j1 j2 => hd j (by omega) j2) hc (hp c hc n1)
    have gk := S.right hE (by omega) (by omega) hc k6 O k5
    have hgc : g ≠ c := by rintro rfl; exact lt_irrefl _ hlt
    by_cases hall : ∀ g ∈ H, g ≠ c → z k g < h k g
    · have h2 := S.all_wait hE E₁ k1 (by omega) gk.rest hall g hg hgc
      have h3 := gk.order g hg hlt
      have := G.row g hg
      linarith
    · push Not at hall
      obtain ⟨g₁, hg₁, n3, h4⟩ := hall
      rcases S.hold (by omega) k2.le ht hc hg₁ n3 gk.place gk.aim (gk.rest g₁ hg₁ n3) (le_antisymm (hd k (by omega) (by omega) g₁ hg₁) h4)
        with ⟨o1, -⟩ | ⟨j, j1, j2, j3⟩
      · obtain rfl := G.at_point hc o1 (G.pos f hf) (G.norm f hf) (by rw [gd.place.1, one_mul]) (by rw [gd.place.2, one_mul])
        exact n1 (G.ray hc hf one_pos zero_le_one o1 gd.place).2
      · have i1 := gk.low
        have i2 := S.fall hc (by omega) j2.le ht fun i i1 i2 => hd i (by omega) i2
        have i3 := hp c hc n1
        linarith
  obtain ⟨g, hg, g', hg', n1, n2, n3, s1, s2⟩ := S.two f 1 (.inl rfl)
  rcases lt_trichotomy (κ g) (κ g') with hlt | he | hlt
  · exact pair hg' hg n2 n1 hlt
  · exact n3 (S.key g hg g' hg' he (by rw [one_mul] at s1 s2; exact mul_pos s1 s2))
  · exact pair hg hg' n1 n2 hlt

variable (E₃ : r.Epoch m₂ m₃)

include E₃

/-- **Seven epochs after the start every pending move is held**: the leader is at the signal point of that follower, place and
target, the new target is not below the row, and another follower is on `X` or on its row. -/
theorem held {t : ℕ} (h1 : m₃ ≤ t) (ht : t ≤ T) {f : Fin w.1.n} (hf : f ∈ H) (hp : z t f < h t f) :
    ∃ X, On (a f) (d f) X 1 (p t) (v t) ∧ On (a f) (d f) X 1 (p' t) (v' t) ∧ X - ρ f ≤ z t f ∧
      ∃ c ∈ H, c ≠ f ∧ (h t c = X ∨ h t c = X - ρ c) := by
  have sm := epochs_le hE
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have hd := S.down' hE
  obtain ⟨k, Y, k1, k2, k3, k4, k5, k6, -, -, O⟩ := S.source (by omega) E₃ h1 ht (fun j j1 j2 => hd j (by omega) j2) hf hp
  have gk := S.right hE (by omega) (by omega) hf k6 O k5
  obtain ⟨c, hc, hcf, h4⟩ := S.one_rests hE E₁ E₂ k1 (by omega) hf gk
  rcases S.hold (by omega) k2.le ht hf hc hcf gk.place gk.aim (gk.rest c hc hcf) h4 with ⟨o1, o2, o3, -⟩ | ⟨j, j1, j2, j3⟩
  · exact ⟨Y, o1, o2, by rw [k4]; exact gk.low, c, hc, hcf, o3⟩
  · have i1 := gk.low
    have i2 := S.fall hf (by omega) j2.le ht fun i i1 i2 => hd i (by omega) i2
    linarith

end late

/-- **All followers rest on their rows under `Ξ`**, and the leader is on a ray under `Ξ`, place and target. -/
def Rests (H : Finset (Fin w.1.n)) (a d ρ : Fin w.1.n → ℝ) (h z : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (Ξ : ℝ) (t : ℕ) : Prop :=
  (∀ g ∈ H, h t g = Ξ - ρ g ∧ z t g = h t g) ∧ ∃ f ∈ H, ∃ σ σ' : ℝ, (0 ≤ σ ∧ σ ≤ 1) ∧ (0 ≤ σ' ∧ σ' ≤ 1) ∧
    On (a f) (d f) Ξ σ (p t) (v t) ∧ On (a f) (d f) Ξ σ' (p' t) (v' t)

/-- **The rest lasts** as long as the leader does not look on the middle column. -/
theorem rests {t₀ u : ℕ} {Ξ : ℝ} (h0 : s ≤ t₀) (h1 : t₀ ≤ u) (h2 : u ≤ T) (I : Rests H a d ρ h z p v p' v' Ξ t₀)
    (hN : ∀ u, t₀ ≤ u → u < T → r.Looks u q → Rests H a d ρ h z p v p' v' Ξ u → p u ≠ 0) : Rests H a d ρ h z p v p' v' Ξ u := by
  have G := S.geo
  induction u, h1 using Nat.le_induction with
  | base => exact I
  | succ u hu ih =>
    have I := ih (by omega)
    obtain ⟨i1, f, hf, σ, σ', ⟨s0, s1⟩, ⟨s0', s1'⟩, o1, o2⟩ := I
    refine ⟨fun g hg => ?_, ?_⟩
    · obtain ⟨j1, j2⟩ := i1 g hg
      rcases S.foll u (by omega) (by omega) g hg with ⟨-, β, -, -, e1, e2⟩ | ⟨-, e1, e2 | ⟨-, Y, O, -⟩⟩
      · rw [e1, e2, j2, j1]; exact ⟨by ring, by ring⟩
      · rw [e1, e2]; exact ⟨j1, rfl⟩
      · rw [e1]
        refine ⟨j1, ?_⟩
        obtain ⟨A, D, W, hD, hN', hp, hv, ho, hdec, -, z1, z2⟩ := O
        obtain ⟨c1, -, c3⟩ := G.circle hf s0 s1 o1 hD hN' hp hv
        obtain ⟨g', hg', hne⟩ := G.other g
        have hρ := G.row g' hg'
        have k1 := (i1 g' hg').1
        have : Y = Ξ := by rcases ho g' hg' hne with h | h <;> linarith
        obtain ⟨-, ha, hd⟩ := c3 this
        obtain ⟨-, rfl⟩ := hdec f hf ha hd
        obtain ⟨rfl, -⟩ := hdec f hf ha hd
        rw [this] at z1
        exact le_antisymm z2 (by linarith)
    · by_cases hq : r.Looks u q
      · obtain ⟨x1, x2, hs⟩ := S.look u (by omega) (by omega) hq
        have hp0 := hN u hu (by omega) hq ⟨i1, f, hf, σ, σ', ⟨s0, s1⟩, ⟨s0', s1'⟩, o1, o2⟩
        rw [x1, x2]
        obtain ⟨X, V⟩ := hs.resolve_left fun h => hp0 h.1
        have b := G.band hf s0 s1 o1
        have hX : X = Ξ := by
          have hρ := G.row f hf
          have k1 := (i1 f hf).1
          have hv : v u ≤ X + 1 / 12 := by
            rcases V.see.aim with ⟨g, hg, τ, -, ⟨t0, t1⟩, -, e1, -⟩ | ⟨k2, k3, -⟩
            · have := (G.band hg t0 t1 e1).1; linarith
            · linarith
          rcases V.see.fit f hf with h | h | ⟨h3, -, h5⟩
          · linarith
          · linarith
          · have := (G.circle hf s0 s1 o1 (G.pos f hf) (G.norm f hf) (by rw [h5.1, one_mul]) (by rw [h5.2, one_mul])).1
            linarith
        subst hX
        rcases V.see.aim with ⟨g, hg, τ, τ', ht, ht', e1, e2⟩ | ⟨-, k3, -⟩
        · exact ⟨g, hg, τ, τ', ht, ht', e1, e2⟩
        · exact absurd (abs_eq_zero.1 (le_antisymm (by linarith [b.1]) (abs_nonneg _))) hp0
      · obtain ⟨β, b0, b1, x1, x2, x3, x4⟩ := S.go u (by omega) (by omega) hq
        refine ⟨f, hf, σ + β * (σ' - σ), σ', mix_mem b0 b1 ⟨s0, s1⟩ ⟨s0', s1'⟩, ⟨s0', s1'⟩, ⟨?_, ?_⟩, ?_⟩
        · rw [x1, o1.1, o2.1]; ring
        · rw [x2, o1.2, o2.2]; ring
        · rw [x3, x4]; exact o2

end Walk
end walk

/-! ## From places to numbers -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l f : Fin n} {Ξ : ℝ}

/-- A signal point is on the side of its follower. -/
theorem sig_side (h : Team x col e) (ho : Odd n) (hf : Foll n (x f).1) {κ k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ κ) :
    0 < (sig n κ 0 Ξ (x f).1 k).1 * (x f).1 := by
  obtain ⟨i, σ, hi, hi2, hσ, e1⟩ := col_offset ((base_odd ho).2 rfl) (h.onCol hf) (own_mid _) hf
  obtain ⟨t0, t1⟩ := theta_mem hi hi2 k1 k2
  have hc : 0 < Real.cos (theta n κ i k) := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  rw [e1, sig_eval n κ 0 Ξ k hi hσ]
  simp only [zero_add]
  have : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have e2 : σ * (Real.cos (theta n κ i k) / 3) * (σ * i) = σ ^ 2 * (Real.cos (theta n κ i k) / 3 * i) := by ring
  rw [e2, this, one_mul]; positivity

theorem sigA_side (h : Team x col e) (ho : Odd n) (hf : Foll n (x f).1) : 0 < sigA col x 0 f * (x f).1 := by
  have := sig_side (Ξ := 0) h ho hf (rk_pos (mem_palette col f)) (rk_le (palette col) (col f))
  unfold sigA signalFor
  rwa [sub_zero]

theorem mul_side {a b x : ℝ} (h1 : 0 < a * x) (h2 : 0 < b * x) : 0 < a * b := by
  have h3 := mul_pos h1 h2
  have e : a * x * (b * x) = a * b * x ^ 2 := by ring
  rw [e] at h3
  by_contra h
  nlinarith [sq_nonneg x]

/-- **Three followers on each side**: besides `f` there are two more. -/
theorem side_two (h : Team x col e) (ho : Odd n) (hn : 7 ≤ n) (f : Fin n) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ g g', Foll n (x g).1 ∧ Foll n (x g').1 ∧ g ≠ f ∧ g' ≠ f ∧ g ≠ g' ∧ 0 < σ * sigA col x 0 g ∧ 0 < σ * sigA col x 0 g' := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hr : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have three : ∃ g : Fin 3 → Fin n, Function.Injective g ∧ ∀ i, Foll n (x (g i)).1 ∧ 0 < σ * (x (g i)).1 := by
    have at' : ∀ i : Fin 3, ∃ g, Foll n (x g).1 ∧ (x g).1 = σ * (half n - (i : ℕ)) := by
      intro i
      have hi : ((i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hi3 := i.isLt
      rcases hσ with rfl | rfl
      · obtain ⟨g, hg, eg⟩ := h.foll_at (i := n - 1 - i) (by omega) (by
          rw [base_odd ho, hh, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; intro e'; linarith)
        refine ⟨g, hg, ?_⟩
        rw [eg, hh, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      · obtain ⟨g, hg, eg⟩ := h.foll_at (i := i) (by omega) (by rw [base_odd ho, hh]; intro e'; linarith)
        exact ⟨g, hg, by rw [eg]; ring⟩
    choose g hg eg using at'
    have h2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    refine ⟨g, fun i j hij => ?_, fun i => ⟨hg i, ?_⟩⟩
    · have := eg i
      rw [hij, eg j] at this
      have h3 : σ * (σ * (half n - (j : ℕ))) = σ * (σ * (half n - (i : ℕ))) := by rw [this]
      rw [← mul_assoc, ← mul_assoc, h2, one_mul, one_mul] at h3
      exact Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = (j : ℕ)))
    · have hi : ((i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      rw [eg i, ← mul_assoc, h2, one_mul, hh]; linarith
  obtain ⟨g, inj, hg⟩ := three
  have pos : ∀ i, 0 < σ * sigA col x 0 (g i) := fun i => by
    have := mul_side (sigA_side (col := col) h ho (hg i).1) (hg i).2
    linarith
  obtain ⟨i, j, h1, h2, h3⟩ : ∃ i j, g i ≠ f ∧ g j ≠ f ∧ i ≠ j := by
    by_cases a0 : g 0 = f
    · exact ⟨1, 2, fun h => absurd (inj (h.trans a0.symm)) (by decide), fun h => absurd (inj (h.trans a0.symm)) (by decide), by decide⟩
    by_cases a1 : g 1 = f
    · exact ⟨0, 2, a0, fun h => absurd (inj (h.trans a1.symm)) (by decide), by decide⟩
    · exact ⟨0, 1, a0, a1, by decide⟩
  exact ⟨g i, g j, (hg i).1, (hg j).1, h1, h2, fun e' => h3 (inj e'), pos i, pos j⟩

theorem rk_onto (K : Finset (Fin m)) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ K.card) : ∃ c ∈ K, rk K c = k := by
  have himg : K.image (rk K) = Finset.Icc 1 K.card := by
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.mem_Icc.2 ⟨rk_pos hc, rk_le K c⟩
    · rw [Nat.card_Icc, Finset.card_image_of_injOn fun a ha b hb h => rk_inj ha hb h]
      omega
  exact Finset.mem_image.1 (himg ▸ Finset.mem_Icc.2 ⟨h1, h2⟩)

/-- **Not all high ranks are on `x`, `y` and the leader.** -/
theorem rank_many (hn : 7 ≤ n) (l x y : Fin n) : ∃ g, g ≠ l ∧ g ≠ x ∧ g ≠ y ∧
    (palette col).card ≤ 2 * rk (palette col) (col x) + rk (palette col) (col g) := by
  have px := rk_pos (mem_palette col x)
  by_cases hK : (palette col).card ≤ 2 * rk (palette col) (col x) + 1
  · obtain ⟨g, hg⟩ : ∃ g, g ∉ ({l, x, y} : Finset (Fin n)) := by
      by_contra hno
      push Not at hno
      have h1 := Finset.card_le_card (fun g _ => hno g : (Finset.univ : Finset (Fin n)) ⊆ {l, x, y})
      have h2 : ({l, x, y} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    have := rk_pos (mem_palette col g)
    exact ⟨g, hg.1, hg.2.1, hg.2.2, by omega⟩
  · push Not at hK
    have at' : ∀ i : Fin 3, ∃ g, rk (palette col) (col g) = (palette col).card - i := fun i => by
      have hi := i.isLt
      obtain ⟨c, hc, h1⟩ := rk_onto (palette col) (k := (palette col).card - i) (by omega) (by omega)
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hc
      exact ⟨g, h1⟩
    choose g hg using at'
    have inj : ∀ i j, g i = g j → i = j := fun i j hij => by
      have h1 := hg i
      have h2 := hg j
      have hi := i.isLt
      have hj := j.isLt
      rw [hij] at h1
      exact Fin.ext (by omega)
    have nx : ∀ i, g i ≠ x := fun i hi => by
      have h1 := hg i
      have := i.isLt
      rw [hi] at h1
      omega
    obtain ⟨i, h1, h2⟩ : ∃ i, g i ≠ l ∧ g i ≠ y := by
      by_contra hno
      push Not at hno
      by_cases a0 : g 0 = l
      · have b1 : g 1 = y := hno 1 fun h => absurd (inj _ _ (h.trans a0.symm)) (by decide)
        have b2 : g 2 = y := hno 2 fun h => absurd (inj _ _ (h.trans a0.symm)) (by decide)
        exact absurd (inj _ _ (b1.trans b2.symm)) (by decide)
      · have b0 := hno 0 a0
        by_cases a1 : g 1 = l
        · have b2 : g 2 = y := hno 2 fun h => absurd (inj _ _ (h.trans a1.symm)) (by decide)
          exact absurd (inj _ _ (b0.trans b2.symm)) (by decide)
        · exact absurd (inj _ _ (b0.trans (hno 1 a1).symm)) (by decide)
    have := hg i
    have := i.isLt
    exact ⟨g i, h1, nx i, h2, by omega⟩

/-- **A final view of the leader from a ray, built**: all followers are on their rows under `Ξ`. -/
theorem final_ray (h : Team x col e) (ho : Odd n) (hl : Leads x 0 l) (h1 : ∀ j, j ≠ l → (x j).2 = Ξ - below col j) (hf : f ≠ l)
    {σ : ℝ} (s0 : 0 ≤ σ) (s1 : σ ≤ 1) (hx : x l = onWay 0 Ξ (signalFor col x 0 Ξ f) σ) :
    ∃ a ∈ palette col, ∃ Ξ, InFinal n (palette col) (seenBy col x l a) Ξ := by
  have foll : ∀ {j}, Foll n (x j).1 ↔ j ≠ l := foll_ne h ho hl
  have right : ∀ q ∈ seenBy col x l (col l), Foll n q.1.1 → Right (palette col) Ξ q := fun q hq hqf => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    have hj : j ≠ l := foll.1 hqf
    rw [ite_eq_right hj]
    show (x j).2 = _
    rw [h1 j hj]; rfl
  refine ⟨col l, mem_palette col l, Ξ, fun q hq hqf => ?_, fun b hb q hq hw => ?_⟩
  · have : off (palette col) Ξ q = 0 := sub_eq_zero.2 (right q hq hqf)
    rw [this, abs_zero]
    exact ⟨by norm_num, fun h => absurd rfl h⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
    obtain rfl := (base_odd ho).1 hb
    obtain rfl := h.lead_one ⟨hb, hw⟩ hl
    refine .inr (.inr (.inr ⟨right, .inl (.inr ⟨(x f, col f), SevenSeenInside.mem_seenBy hf, foll.2 hf, own_mid _,
      ⟨σ, s0, s1, ?_, ?_⟩, fun q' hq' hf' _ _ => right q' hq' hf'⟩)⟩))
    · show (x k).1 - 0 = σ * ((signalFor col x 0 Ξ f).1 - 0)
      rw [hx]; unfold onWay; simp only; ring
    · show (x k).2 - Ξ = σ * ((signalFor col x 0 Ξ f).2 - Ξ)
      rw [hx]; unfold onWay; simp only; ring

end places

/-! ## Stretches without last signals -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l : Fin w.1.n} {s T : ℕ}

/-- **Every *Look* of the leader has a reading**, and closer followers are served first; not for a final phase seen from the middle
column. -/
theorem sight (P : Part r α c e l s T) {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hl : r.Looks t l)
    (hp : (plc r α c t l).1 ≠ 0 ∨ ¬ SeesFinal r α c t l) :
    ∃ X, Sight (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col)
      (far (plc r α c s) 0) (fun g => (plc r α c t g).2) X ((plc r α c t l).1 - 0) (plc r α c t l).2
      ((tgt r α c (t + 1) l).1 - 0) (tgt r α c (t + 1) l).2 := by
  have D := P.solo
  have h₀ := P.team le_rfl (h1.trans h2.le)
  have h := P.team h1 h2.le
  have G := P.geo (h1.trans h2.le)
  obtain ⟨-, -, hT⟩ := D.look hl
  obtain ⟨X, V⟩ := P.see h1 h2 hl hp
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · -- on the home line there is no signal point
    obtain ⟨X₀, β₀, hX, c0, c1, hz⟩ := home_look D.team.n5 (D.lead t) hT hH
    have hC := call_of h₀ h D.odd (D.lead t) (P.near t h1 h2.le).1 hX
    refine ⟨X, V, fun f hf β b0 b1 e1 g hg hlt => ?_⟩
    exfalso
    have hv := hC.2.2.2
    have hpz := hC.2.1
    have hab := abs_pos.2 hpz
    have hlow := hC.1
    have d1 := G.pos f hf
    have d2 := G.le hf
    -- the reading is that of the homecoming
    have eX : X = X₀ := by
      rcases V.fit f hf with k | k | ⟨-, -, k⟩
      · exact k.symm.trans (hlow f hf)
      · have := G.row f hf
        have k2 := hC.2.2.1
        have hk : (plc r α c t f).2 = X₀ := hlow f hf
        rw [hk] at k
        have hb : X - 1 / 3 ≤ (plc r α c t l).2 := by
          rcases V.aim with ⟨g, hg, τ, -, ⟨t0, t1⟩, -, e1, -⟩ | ⟨-, k3, -⟩
          · exact (G.band hg t0 t1 e1).2
          · linarith
        linarith
      · exfalso
        obtain ⟨g', hg', hne⟩ := G.other f
        rcases V.fit g' hg' with k' | k' | ⟨-, -, k'⟩
        · have hk : (plc r α c t g').2 = X₀ := hlow g' hg'
          rw [hk] at k'
          have := k.2
          linarith
        · have hk : (plc r α c t g').2 = X₀ := hlow g' hg'
          rw [hk] at k'
          have := k.2
          have := G.row g' hg'
          have := hC.2.2.1
          linarith
        · exact hne (G.ray hg' hf one_pos zero_le_one k' k).2
    subst eX
    have e2 := e1.2
    rw [hz] at e2
    unfold partWay at e2
    simp only at e2
    have t1 : 0 ≤ (plc r α c t l).2 - X := by linarith
    have t2 : β * β₀ ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 t2) t1]
  · by_cases hF : SeesFinal r α c t l
    · have hx := hp.resolve_right fun h => h hF
      obtain ⟨a, ha, Ξ, hI⟩ := hF
      have foll : ∀ {j}, Foll w.1.n (plc r α c t j).1 ↔ j ≠ l := foll_ne h D.odd (D.lead t)
      obtain ⟨ex, f₀, hf₀, -, σ, s0, s1, e0⟩ := off_ray hI (fun f hf => foll.1 hf) (D.lead t) hx
      have hf₀H := P.mem h1 h2.le (foll.1 hf₀)
      have o1 : On (sigA w.1.col (plc r α c s) 0 f₀) (sigD w.1.col (plc r α c s) 0 f₀) Ξ σ ((plc r α c t l).1 - 0)
          (plc r α c t l).2 := by
        rw [on_iff, ← h₀.same_signal h (mem_half.1 hf₀H).1]; exact e0
      have row : ∀ g ∈ halfOf (plc r α c s) 0, (plc r α c t g).2 = Ξ - below w.1.col g := fun g hg => by
        have := ex g ((same_half h₀ h).1 hg).1
        unfold gap at this
        rw [row_at] at this
        linarith
      have eX : X = Ξ := by
        have b := G.band hf₀H s0 s1 o1
        have hρ := G.row f₀ hf₀H
        have k1 := row f₀ hf₀H
        have hv : (plc r α c t l).2 ≤ X + 1 / 12 := by
          rcases V.aim with ⟨g, hg, τ, -, ⟨t0, t1⟩, -, e1, -⟩ | ⟨k2, k3, -⟩
          · have := (G.band hg t0 t1 e1).1; linarith
          · linarith
        rcases V.fit f₀ hf₀H with k | k | ⟨k3, -, k5⟩
        · linarith
        · linarith
        · have := (G.circle hf₀H s0 s1 o1 (G.pos f₀ hf₀H) (G.norm f₀ hf₀H) (by rw [k5.1, one_mul]) (by rw [k5.2, one_mul])).1
          linarith
      subst eX
      exact ⟨X, V, fun f hf β b0 b1 e1 g hg _ => row g hg⟩
    · obtain ⟨a, Ξ, hI⟩ := ((P.view t h1 h2 hl).resolve_left hH).resolve_right hF
      obtain ⟨S, O⟩ := SevenSeenService.lead_look h (D.lead t) hT hI hF
      have V := view_of h₀ h (D.lead t) S O fun j hj => Function.update_of_ne hj _ _
      rw [Function.update_self] at V
      exact ⟨Ξ, .of_view G V⟩

/-- **A *Look* that moves a follower while the leader is off the middle column**: the signal is on the side of the follower and
sends it at most to the row of the last colour. -/
theorem obeyed (P : Part r α c e l s T) {t : ℕ} (h1 : s ≤ t) (h2 : t < T) {f : Fin w.1.n} (hf : f ≠ l) (hm : Moves r α c t f)
    (hp : (plc r α c t l).1 ≠ 0) :
    ∃ Y, Obeyed (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col)
      (fun g => (plc r α c t g).2) f Y ((plc r α c t l).1 - 0) (plc r α c t l).2 (tgt r α c (t + 1) f).2 ∧
      Y - ((palette w.1.col).card + 1 / 2) ≤ (tgt r α c (t + 1) f).2 ∧
      0 < ((plc r α c t l).1 - 0) * sigA w.1.col (plc r α c s) 0 f := by
  have D := P.solo
  have h₀ := P.team le_rfl (h1.trans h2.le)
  have h := P.team h1 h2.le
  obtain ⟨hlf, hne⟩ := hm
  obtain ⟨-, -, hT⟩ := D.look hlf
  have hff := (foll_ne h D.odd (D.lead t)).2 hf
  have hfo : Own 0 (plc r α c t f).1 := own_mid _
  have hff₀ := (h₀.same_foll h).1 hff
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · exact absurd (home_stay (inner_of h hff) hT hH) hne
  rcases SevenSeenService.foll_look h (not_wait D (P.near t h1 h2.le).1) hH hff hT with
    h3 | h3 | ⟨b₁, l₁, hl₁, ho₁, Ξ, k, k1, k2, h4, h5, h6, h7, h8⟩
  · exact absurd h3 hne
  · exact absurd (h3 0 l (D.lead t)) hp
  · obtain rfl := (base_odd D.odd).1 hl₁.1
    obtain rfl := h.lead_one (D.lead t) hl₁
    obtain ⟨σ, a, d, hσ, ha, hd, hn, -, hs⟩ := sig_form (D.lead t).1 (h.onCol hff) hfo hff k1 k2
    have hs' := h4.trans (hs Ξ)
    refine ⟨Ξ, ⟨σ * a, d, k + 1 / 2, hd, ?_, by simp only [hs']; ring, by simp only [hs'], fun g hg hgf => ?_,
      fun g hg h9 h10 => ?_, h6, h7, h8⟩, ?_, ?_⟩
    · have : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [mul_pow, this, one_mul, hn]
    · obtain ⟨a1, a2⟩ := (same_half h₀ h).1 hg
      exact h5 g a1 a2 hgf
    · obtain ⟨a1, a2⟩ := (same_half h₀ h).1 hg
      obtain ⟨-, e1, e2⟩ := h.way_decode (Ξ := Ξ) (D.lead t).1 a1 a2 hff hfo zero_le_one le_rfl k1 k2 (by
        rw [onWay_one, h₀.same_signal h (mem_half.1 hg).1, signal_at, h9, h10, hs Ξ])
      subst e1
      exact ⟨rfl, by unfold below; rw [e2]⟩
    · have hk : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
      refine le_trans ?_ h7
      unfold row; linarith
    · refine mul_side (x := (plc r α c t f).1) ?_ ?_
      · rw [h4, sub_zero]; exact sig_side h D.odd hff k1 k2
      · rw [h₀.same_abs h hff₀]; exact sigA_side h₀ D.odd hff₀

/-- After a final phase seen from the middle column the leader stays on this column. -/
theorem mid_target (P : Part r α c e l s T) {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hl : r.Looks t l) (hx : (plc r α c t l).1 = 0)
    (hF : SeesFinal r α c t l) : (tgt r α c (t + 1) l).1 = 0 := by
  have D := P.solo
  have hN := (P.near t h1 h2.le).1
  have := SevenSeenOdd.lead_nearer (P.team h1 h2.le) D.odd D.n7 (D.lead t) (D.look hl).2.2 (not_wait D hN) (not_out hN) (.inr hF)
  rw [hx, abs_zero, zero_sub, max_eq_left (neg_nonpos.2 (div_nonneg D.step_pos.le (Nat.cast_nonneg _)))] at this
  exact abs_nonpos_iff.1 this

/-- **The events of a stretch without last signals are those of `Walk`.** -/
theorem walk (P : Part r α c e l s T) (hsT : s ≤ T) (hL : ∀ t, s ≤ t → t < T → ∀ g, ¬ LastSignal r α c t g) :
    Walk r (halfOf (plc r α c s) 0) l (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col)
      (far (plc r α c s) 0) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2) (fun t => (plc r α c t l).1 - 0)
      (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - 0) (fun t => (tgt r α c t l).2)
      ((palette w.1.col).card + 1 / 2) s T := by
  have D := P.solo
  have h₀ := P.team le_rfl hsT
  have ne : ∀ g ∈ halfOf (plc r α c s) 0, g ≠ l := fun g hg => (foll_ne h₀ D.odd (D.lead s)).1 (mem_half.1 hg).1
  refine ⟨P.geo hsT, fun hm => h₀.not_foll (D.lead s) (mem_half.1 hm).1, fun g hg => sigA_ne h₀ D.odd (mem_half.1 hg).1,
    fun g hg g' hg' h1 h2 => ?_, fun f σ hσ => ?_, fun x hx y hy => ?_, fun t h1 h2 hl => ?_, fun t h1 h2 hl => ?_, fun t h1 h2 g hg => ?_⟩
  · have f1 := (mem_half.1 hg).1
    have f2 := (mem_half.1 hg').1
    have a1 := sigA_side (col := w.1.col) h₀ D.odd f1
    have a2 := sigA_side (col := w.1.col) h₀ D.odd f2
    refine h₀.foll_inj f1 f2 ?_
    unfold SevenSeenService.far at h1
    rw [sub_zero, sub_zero] at h1
    rcases abs_eq_abs.1 h1 with h3 | h3
    · exact h3
    · exfalso
      have h4 := mul_pos a1 a2
      rw [h3] at h4
      have : sigA w.1.col (plc r α c s) 0 g * -(plc r α c s g').1 * (sigA w.1.col (plc r α c s) 0 g' * (plc r α c s g').1) =
        -(sigA w.1.col (plc r α c s) 0 g * sigA w.1.col (plc r α c s) 0 g' * (plc r α c s g').1 ^ 2) := by ring
      rw [this] at h4
      nlinarith [mul_nonneg h2.le (sq_nonneg (plc r α c s g').1)]
  · obtain ⟨g, g', f1, f2, n1, n2, n3, s1, s2⟩ := side_two (col := w.1.col) h₀ D.odd D.n7 f hσ
    exact ⟨g, mem_half.2 ⟨f1, own_mid _⟩, g', mem_half.2 ⟨f2, own_mid _⟩, n1, n2, n3, s1, s2⟩
  · obtain ⟨g, n1, n2, n3, h1⟩ := rank_many (col := w.1.col) D.n7 l x y
    refine ⟨g, P.mem le_rfl hsT n1, n2, n3, ?_⟩
    have : ((palette w.1.col).card : ℝ) ≤ 2 * rk (palette w.1.col) (w.1.col x) + rk (palette w.1.col) (w.1.col g) := by
      exact_mod_cast h1
    unfold below; linarith
  · obtain ⟨-, x2, hT⟩ := D.look hl
    refine ⟨by simp only [x2], by simp only [x2], ?_⟩
    by_cases hv : (plc r α c t l).1 ≠ 0 ∨ ¬ SeesFinal r α c t l
    · exact .inr (sight P h1 h2 hl hv)
    · push Not at hv
      obtain ⟨hx, hF⟩ := hv
      have := mid_target P h1 h2 hl hx hF
      exact .inl ⟨by simp only [hx, sub_zero], by simp only [this, sub_zero]⟩
  · obtain ⟨β, b0, b1, x1, x2⟩ := (D.team.one t l).resolve_right hl
    refine ⟨β, b0, b1, ?_, ?_, by simp only [x2], by simp only [x2]⟩
    · simp only [x1]; unfold partWay; simp only; ring
    · simp only [x1]; unfold partWay; simp only
  · by_cases hl : r.Looks t g
    · obtain ⟨-, x2, -⟩ := D.look hl
      refine .inr ⟨hl, by simp only [x2], ?_⟩
      by_cases hm : tgt r α c (t + 1) g = plc r α c t g
      · exact .inl (by simp only [hm])
      right
      have hp : (plc r α c t l).1 ≠ 0 := fun h0 => hL t h1 h2 g
        ⟨((same_half h₀ (P.team h1 h2.le)).1 hg).1, ⟨hl, hm⟩, fun β p hp => by
          obtain rfl := (base_odd D.odd).1 hp.1
          obtain rfl := (P.team h1 h2.le).lead_one hp (D.lead t)
          exact h0⟩
      exact ⟨by simpa using hp, obeyed P h1 h2 (ne g hg) ⟨hl, hm⟩ hp⟩
    · obtain ⟨β, b0, b1, x1, x2⟩ := (D.team.one t g).resolve_right hl
      refine .inl ⟨hl, β, b0, b1, ?_, by simp only [x2]⟩
      simp only [x1]; unfold partWay; simp only

/-- **No last signal is obeyed** from `s` to `T`. -/
def NoLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∀ t, s ≤ t → t < T → ∀ g, ¬ LastSignal r α c t g

/-- **Late signals are right and held**: four epochs after the start `s` of a stretch without last signals, every signal that a
follower `f` obeys is given at the signal point for the true colour of `f`, place and target of the leader; the new target is
between the place and the row of `f`, and every other follower is on `Ξ` or on its row. -/
theorem right_of_late (P : Part r α c e l s T) (hL : NoLast r α c s T) {m t : ℕ} (hE : r.EpochsBetween 4 s m) (h1 : m ≤ t)
    (h2 : t < T) {f : Fin w.1.n} (hf : f ≠ l) (hm : Moves r α c t f) :
    ∃ Ξ, Held r α c l f Ξ t ∧ (rowOf w.1.col Ξ f ≤ (tgt r α c (t + 1) f).2 ∧ (tgt r α c (t + 1) f).2 ≤ (plc r α c t f).2) ∧
      ∀ g, g ≠ l → g ≠ f → (plc r α c t g).2 = Ξ ∨ (plc r α c t g).2 = rowOf w.1.col Ξ g := by
  have D := P.solo
  have sm := epochs_le hE
  have h := P.team (sm.trans h1) h2.le
  have hp : (plc r α c t l).1 ≠ 0 := fun h0 => hL t (by omega) h2 f ⟨(foll_ne h D.odd (D.lead t)).2 hf, hm, fun β p hp => by
    obtain rfl := (base_odd D.odd).1 hp.1
    obtain rfl := h.lead_one hp (D.lead t)
    exact h0⟩
  obtain ⟨Y, O, -⟩ := obeyed P (by omega) h2 hf hm hp
  have S := walk P (by omega) hL
  have hx : (tgt r α c (t + 1) f).2 ≠ (plc r α c t f).2 := fun h3 => by
    have h' := P.team (show s ≤ t + 1 by omega) h2
    have hff := (foll_ne h D.odd (D.lead t)).2 hf
    refine hm.2 (Prod.ext ?_ h3)
    have hc : Settle.Cells (tgt r α c (t + 1)) e := fun j => ((D.team.stay (t + 1)).2 j).2
    have hi := inner_of h hff
    rw [Settle.inner_at D.team.n5 hc (Settle.same_inner D.team.n5 (D.team.cells t) hc hi),
      Settle.inner_at D.team.n5 (D.team.cells t) hi]
  have fH := P.mem (sm.trans h1) h2.le hf
  have gd := S.right hE h1 h2 fH (by simpa using hp) O hx
  refine ⟨Y, ⟨(P.on_at (by omega) h2.le hf).1 gd.place, (P.on_at (by omega) h2.le hf).1 gd.aim⟩, ⟨gd.low, ?_⟩,
    fun g hg hgf => gd.rest g (P.mem (sm.trans h1) h2.le hg) hgf⟩
  obtain ⟨A, D', W, -, -, -, -, -, -, -, -, z2⟩ := O
  exact z2

/-- **Every pending move is held**, seven epochs after the start of a stretch without last signals: if the target of `f` is not at
its height, the leader is at the signal point of `f`, place and target, and the target is between the row and the place.  So at
most one follower has a pending move, and none if the leader is on the middle column. -/
theorem held_of_late (P : Part r α c e l s T) (hL : NoLast r α c s T) {m t : ℕ} (hE : r.EpochsBetween 7 s m) (h1 : m ≤ t)
    (h2 : t ≤ T) {f : Fin w.1.n} (hf : f ≠ l) (hp : (tgt r α c t f).2 ≠ (plc r α c t f).2) :
    ∃ Ξ, Held r α c l f Ξ t ∧ (rowOf w.1.col Ξ f ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 < (plc r α c t f).2) ∧
      ∃ g, g ≠ l ∧ g ≠ f ∧ ((plc r α c t g).2 = Ξ ∨ (plc r α c t g).2 = rowOf w.1.col Ξ g) := by
  have sm := epochs_le hE
  obtain ⟨m₀, E₀, hE⟩ := epochs_add 4 (b := 3) hE
  obtain ⟨m₁, E₁, hE, -⟩ := split_epoch hE
  obtain ⟨m₂, E₂, hE, -⟩ := split_epoch hE
  obtain ⟨m₃, E₃, -, l3⟩ := split_epoch hE
  have := E₁.1
  have := E₂.1
  have := E₃.1
  have S := walk P (by omega) hL
  have hsT : s ≤ T := by omega
  have fH := P.mem (sm.trans h1) h2 hf
  have hlt : (tgt r α c t f).2 < (plc r α c t f).2 := lt_of_le_of_ne (S.down' E₀ t (by omega) h2 f fH) hp
  obtain ⟨X, o1, o2, o3, g, hg, hgf, o4⟩ := S.held E₀ E₁ E₂ E₃ (by omega) h2 fH hlt
  exact ⟨X, ⟨(P.on_at (by omega) h2 hf).1 o1, (P.on_at (by omega) h2 hf).1 o2⟩, ⟨o3, hlt⟩, g,
    (foll_ne (P.team le_rfl hsT) P.solo.odd (P.solo.lead s)).1 (mem_half.1 hg).1, hgf, o4⟩

/-- **A late final phase seen from the middle column is quiet.** -/
theorem quiet_of_late (P : Part r α c e l s T) (hL : NoLast r α c s T) {m t : ℕ} (hE : r.EpochsBetween 7 s m) (h1 : m ≤ t)
    (h2 : t < T) (hl : r.Looks t l) (hF : SeesFinal r α c t l) (hx : (plc r α c t l).1 = 0) : SevenOddLate.Quiet r α c l t := by
  have sm := epochs_le hE
  refine ⟨hl, hF, hx, fun j hj => ?_⟩
  by_cases hp : (tgt r α c t j).2 = (plc r α c t j).2
  · rw [hp, sub_self, abs_zero]; norm_num
  · obtain ⟨Ξ, ⟨i1, -⟩, -⟩ := held_of_late P hL hE h1 h2.le hj hp
    have h := P.team (sm.trans h1) h2.le
    have := ((P.on_at (sm.trans h1) h2.le hj).2 i1).1
    rw [hx, sub_zero, one_mul] at this
    exact absurd this.symm (sigA_ne (P.team le_rfl (by omega)) P.solo.odd (mem_half.1 (P.mem (sm.trans h1) h2.le hj)).1)

/-- **After a late final phase seen from off the middle column** the leader sees only final phases, until it sees a quiet one. -/
theorem final_of_late (P : Part r α c e l s T) (hL : NoLast r α c s T) {m t₀ : ℕ} (hE : r.EpochsBetween 7 s m) (h1 : m ≤ t₀)
    (hl : r.Looks t₀ l) (hF : SeesFinal r α c t₀ l) (hx : (plc r α c t₀ l).1 ≠ 0)
    (hQ : ∀ t, t₀ ≤ t → t < T → ¬ SevenOddLate.Quiet r α c l t) : ∀ t, t₀ ≤ t → t < T → r.Looks t l → SeesFinal r α c t l := by
  intro t a1 a2 hlt
  have D := P.solo
  have sm := epochs_le hE
  have hsT : s ≤ T := by omega
  have S := walk P hsT hL
  have h₀ := P.team le_rfl hsT
  have h := P.team (show s ≤ t₀ by omega) (show t₀ ≤ T by omega)
  have G := S.geo
  obtain ⟨a, ha, Ξ, hI⟩ := hF
  have foll : ∀ {j}, Foll w.1.n (plc r α c t₀ j).1 ↔ j ≠ l := foll_ne h D.odd (D.lead t₀)
  obtain ⟨ex, f₀, hf₀, -, σ, s0, s1, e0⟩ := off_ray hI (fun f hf => foll.1 hf) (D.lead t₀) hx
  have hf₀H := P.mem (show s ≤ t₀ by omega) (show t₀ ≤ T by omega) (foll.1 hf₀)
  have o1 : On (sigA w.1.col (plc r α c s) 0 f₀) (sigD w.1.col (plc r α c s) 0 f₀) Ξ σ ((plc r α c t₀ l).1 - 0)
      (plc r α c t₀ l).2 := by
    rw [on_iff, ← h₀.same_signal h (mem_half.1 hf₀H).1]; exact e0
  have row : ∀ g ∈ halfOf (plc r α c s) 0, (plc r α c t₀ g).2 = Ξ - below w.1.col g := fun g hg => by
    have := ex g ((same_half h₀ h).1 hg).1
    unfold gap at this
    rw [row_at] at this
    linarith
  -- at the final phase no move is pending
  have I : Walk.Rests (w := w) (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0)
      (below w.1.col) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2) (fun t => (plc r α c t l).1 - 0)
      (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - 0) (fun t => (tgt r α c t l).2) Ξ t₀ := by
    refine ⟨fun g hg => ⟨row g hg, ?_⟩, f₀, hf₀H, σ, σ, ⟨s0, s1⟩, ⟨s0, s1⟩, o1, by simp only [(D.look hl).1]; exact o1⟩
    by_contra hp
    have hgl : g ≠ l := (foll_ne h₀ D.odd (D.lead s)).1 (mem_half.1 hg).1
    obtain ⟨X, ⟨i1, -⟩, ⟨i2, i3⟩, g', n1, n2, i4⟩ := held_of_late P hL hE h1 (show t₀ ≤ T by omega) hgl hp
    have hg'H := P.mem (show s ≤ t₀ by omega) (show t₀ ≤ T by omega) n1
    have o2 := (P.on_at (show s ≤ t₀ by omega) (show t₀ ≤ T by omega) hgl).2 i1
    have c1 := (G.circle hf₀H s0 s1 o1 (G.pos g hg) (G.norm g hg) (by rw [o2.1, one_mul]) (by rw [o2.2, one_mul])).1
    have k1 := row g hg
    have k2 := row g' hg'H
    have k3 := G.row g' hg'H
    rw [row_at] at i2 i4
    rcases i4 with i4 | i4 <;> linarith
  -- so all looks see a final phase
  have see : ∀ u, t₀ ≤ u → u < T → r.Looks u l → Walk.Rests (w := w) (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0)
      (sigD w.1.col (plc r α c s) 0) (below w.1.col) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2)
      (fun t => (plc r α c t l).1 - 0) (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - 0) (fun t => (tgt r α c t l).2) Ξ u →
      SeesFinal r α c u l := by
    rintro u u1 u2 - ⟨i1, f, hf, τ, -, ⟨t0, t1⟩, -, o1, -⟩
    have hu := P.team (show s ≤ u by omega) u2.le
    refine final_ray hu D.odd (D.lead u) (fun j hj => (i1 j (P.mem (by omega) u2.le hj)).1)
      ((foll_ne h₀ D.odd (D.lead s)).1 (mem_half.1 hf).1) t0 t1 ?_
    rw [← on_iff, on_iff, h₀.same_signal hu (mem_half.1 hf).1, ← on_iff]
    exact o1
  refine see t a1 a2 hlt (S.rests (by omega) a1 a2.le I fun u u1 u2 hlu Iu h0 => ?_)
  have hF := see u u1 u2 hlu Iu
  simp only [sub_zero] at h0
  exact hQ u u1 u2 (quiet_of_late P hL hE (by omega) u2 hlu hF h0)

/-- **From a rest on the middle column on the leader sees only final phases**: at the time `s` it is on this column, place and target,
the followers read `Ξ₀`, and no target is more than `1/4` away from its place.  This is `SevenOddLate.Part.mid_of_quiet` without the
*Look* at the time `s`; last signals are allowed. -/
theorem mid_of_rest (P : Part r α c e l s T) (hsT : s ≤ T) (h0 : (plc r α c s l).1 = 0 ∧ (tgt r α c s l).1 = 0) {Ξ₀ : ℝ}
    (hR₀ : SevenSeenOdd.Reads w.1.col (plc r α c s) l l Ξ₀)
    (hnear : ∀ j, j ≠ l → |SevenSeenOdd.G r α c s j - SevenSeenOdd.L r α c s j| ≤ 1 / 4) :
    ∀ u, s ≤ u → u ≤ T → SevenSeenOdd.Mid r α c e l s u := by
  have D := P.solo
  intro u hu
  induction u, hu using Nat.le_induction with
  | base =>
    intro _
    refine ⟨D, fun t h1 h2 => ?_, fun t h1 h2 => by omega⟩
    obtain rfl := le_antisymm h2 h1
    exact h0
  | succ u hu ih =>
    intro huT
    have M := ih (by omega)
    obtain ⟨m1, m2⟩ := M.home u hu le_rfl
    have hF : r.Looks u l → SeesFinal r α c u l := fun hlu => by
      rcases P.view u hu huT hlu with ⟨H, hH⟩ | ⟨a', Ξ', hS⟩ | h
      · obtain ⟨-, -, b, k, hk, hne⟩ := hH
        obtain rfl := (base_odd D.odd).1 hk.1
        obtain rfl := (P.team hu (by omega)).lead_one hk (D.lead u)
        exact absurd m1 hne
      · refine SevenOddLate.final_of_band (P.team hu (by omega)) D.odd (D.lead u) m1 hS fun j k hj hk => ?_
        have b1 := (SevenOddLate.band M hu hR₀ hnear u hu le_rfl j hj).1.1.2
        have b2 := (SevenOddLate.band M hu hR₀ hnear u hu le_rfl k hk).1.1.1
        have b3 : SevenSeenOdd.L r α c u j ≤ SevenSeenOdd.L r α c u k + 3 / 4 := by linarith
        exact b3
      · exact h
    refine ⟨D, fun t h1 h2 => ?_, fun t h1 h2 hlt => ?_⟩
    · rcases h2.eq_or_lt with rfl | h2
      swap
      · exact M.home t h1 (by omega)
      rcases D.team.one u l with ⟨β, -, -, x1, x2⟩ | hlu
      · rw [x2]
        refine ⟨?_, m2⟩
        rw [x1]; unfold partWay; simp only; rw [m1, m2]; ring
      · exact ⟨by rw [(D.look hlu).2.1]; exact m1, mid_target P hu (by omega) hlu m1 (hF hlu)⟩
    · rcases (Nat.lt_succ_iff.1 h2).eq_or_lt with rfl | h2
      · exact hF hlt
      · exact M.view t h1 h2 hlt

/-- **The first last signal after a calm time finds all followers at rest on their rows** under one `Ξ`, and the leader on the
middle column, place and target; unless the leader saw a quiet final phase before. -/
theorem rest_of_last (P : Part r α c e l s T) {t : ℕ} (h2 : t < T) (hL : NoLast r α c s t) {m m₁ : ℕ}
    (hE : r.EpochsBetween 7 s m) (E : r.Epoch m m₁) (h1 : m₁ ≤ t) (hQ : ∀ u, m ≤ u → u < t → ¬ SevenOddLate.Quiet r α c l u)
    {i : Fin w.1.n} (hi : LastSignal r α c t i) :
    ((plc r α c t l).1 = 0 ∧ (tgt r α c t l).1 = 0) ∧ ∃ Ξ, ∀ j, j ≠ l → (plc r α c t j).2 = Ξ - below w.1.col j ∧
      (tgt r α c t j).2 = (plc r α c t j).2 := by
  have D := P.solo
  have sm := epochs_le hE
  have mm := E.1
  have P' : Part r α c e l s t := P.mono le_rfl h2.le
  have hsT : s ≤ t := by omega
  have S := walk P' hsT hL
  have G := S.geo
  have h₀ := P.team le_rfl (show s ≤ T by omega)
  have h := P.team hsT h2.le
  obtain ⟨hif, hm, hb⟩ := hi
  have hp0 : (plc r α c t l).1 = 0 := hb 0 l (D.lead t)
  have hil : i ≠ l := (foll_ne h D.odd (D.lead t)).1 hif
  obtain ⟨u₀, v1, v2, v3⟩ := look_in E l
  obtain ⟨a₀, a1, a2, a3, a4⟩ := last_such (P := fun u => r.Looks u l) (k := t) ⟨u₀, v1, by omega, v3⟩
  -- a leader that stands at a signal point would not be on the middle column at `t`
  have away : ∀ {X : ℝ} {g : Fin w.1.n} {k : ℕ}, a₀ + 1 ≤ k → k ≤ t → g ∈ halfOf (plc r α c s) 0 →
      On (sigA w.1.col (plc r α c s) 0 g) (sigD w.1.col (plc r α c s) 0 g) X 1 ((plc r α c k l).1 - 0) (plc r α c k l).2 →
      On (sigA w.1.col (plc r α c s) 0 g) (sigD w.1.col (plc r α c s) 0 g) X 1 ((tgt r α c k l).1 - 0) (tgt r α c k l).2 → False := by
    intro X g k k1 k2 hg o1 o2
    have := (S.stands (by omega) k2 le_rfl (fun j j1 j2 => a4 j (by omega) j2) o1 o2).1.1
    simp only [hp0, sub_zero, one_mul] at this
    exact S.off g hg this.symm
  have quiet : ∀ k, a₀ + 1 ≤ k → k ≤ t → ∀ g, g ≠ l → (tgt r α c k g).2 = (plc r α c k g).2 := by
    intro k k1 k2 g hg
    by_contra hp
    obtain ⟨X, ⟨i1, i2⟩, -⟩ := held_of_late P' hL hE (show m ≤ k by omega) k2 hg hp
    exact away k1 k2 (P'.mem le_rfl hsT hg) ((P'.on_at (by omega) k2 hg).2 i1) ((P'.on_at (by omega) k2 hg).2 i2)
  have same : ∀ g, g ≠ l → (plc r α c t g).2 = (plc r α c a₀ g).2 := by
    intro g hg
    have : ∀ k, a₀ + 1 ≤ k → k ≤ t → (plc r α c k g).2 = (plc r α c a₀ g).2 := by
      intro k k1
      induction k, k1 using Nat.le_induction with
      | base => intro _; rw [(D.look a3).2.1]
      | succ k k1 ih =>
        intro k2
        rw [← ih (by omega)]
        rcases D.team.one k g with ⟨β, -, -, x1, -⟩ | hlg
        · rw [x1]; unfold partWay; simp only; rw [quiet k k1 (by omega) g hg]; ring
        · rw [(D.look hlg).2.1]
    exact this t (by omega) le_rfl
  have hv : (plc r α c a₀ l).1 ≠ 0 ∨ ¬ SeesFinal r α c a₀ l := by
    by_contra hx
    push Not at hx
    exact hQ a₀ a1 a2 (quiet_of_late P' hL hE a1 a2 a3 hx.2 hx.1)
  obtain ⟨X, V⟩ := sight P' (by omega) a2 a3 hv
  obtain ⟨β, b0, b1, p1, p2, p3, p4⟩ := S.seg' (by omega) a2 le_rfl a3 a4
  -- the leader is at `(0, X)`
  have hvX : (plc r α c t l).2 = X := by
    rcases V.see.aim.seg b0 b1 with ⟨g, hg, σ, -, -, -, o1, -⟩ | ⟨-, k2, -⟩
    · rw [← p1, ← p2] at o1
      have h3 := o1.1
      rw [hp0, sub_zero] at h3
      have : σ = 0 := (mul_eq_zero.1 h3.symm).resolve_right (S.off g hg)
      rw [o1.2, this]; ring
    · rw [← p1, ← p2, hp0, sub_zero, abs_zero] at k2
      rw [k2]; ring
  -- each follower waits on `X` or is on its row
  have two : ∀ g, g ≠ l → (plc r α c t g).2 = X ∨ (plc r α c t g).2 = X - below w.1.col g := by
    intro g hg
    have gH := P'.mem le_rfl hsT hg
    rw [same g hg]
    rcases V.see.fit g gH with k | k | ⟨k1, -, k3⟩
    · exact .inl k
    · exact .inr k
    · exfalso
      have k4 := V.see.stay g gH k3 k1.ne'
      refine away le_rfl a2 gH (X := X) ?_ k4
      rw [(D.look a3).2.1]; exact k3
  -- the last signal says that all are on their rows
  have rows : ∀ g, g ≠ l → (plc r α c t g).2 = X - below w.1.col g := by
    obtain ⟨-, -, hT⟩ := D.look hm.1
    rcases SevenSeenOdd.foll_look h D.odd D.n7 (D.lead t) hp0 hil hT with ⟨hz, -⟩ | ⟨Ξ, a, ha, hR, hM, hz⟩
    · exact absurd hz hm.2
    obtain ⟨j₁, j1, j2, -, j3⟩ := hR.spare h D.odd (D.lead t) D.n7
    have elev : ∀ j, lev w.1.col (plc r α c t) j = (plc r α c t j).2 + below w.1.col j := fun j => by unfold lev below; ring
    have big : ∀ j, (3 : ℝ) / 2 ≤ below w.1.col j := fun j => by
      have : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast rk_pos (mem_palette w.1.col j)
      unfold below; linarith
    have ra : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos ha
    rw [elev] at j3
    rcases two j₁ j1 with k1 | k1
    · -- all others wait on `X`, and `i` would not move
      exfalso
      have eΞ : Ξ = X + below w.1.col j₁ := by linarith
      rcases two i hil with k2 | k2
      · have ea : rk (palette w.1.col) a = rk (palette w.1.col) (w.1.col j₁) := by
          rw [k2, eΞ] at hM
          unfold below at hM
          rcases Nat.lt_trichotomy (rk (palette w.1.col) a) (rk (palette w.1.col) (w.1.col j₁)) with hlt | he | hlt
          · have : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col j₁) := by exact_mod_cast hlt
            linarith [hM.1]
          · exact he
          · have : (rk (palette w.1.col) (w.1.col j₁) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast hlt
            linarith [hM.2]
        have nw : ¬ SevenSeenOdd.Wants w.1.col (plc r α c t) l i Ξ a := fun ⟨c1, c2, _⟩ => c2 (by
          rw [elev, hvX, eΞ]; unfold below; rw [c1, ea])
        rcases hz with ⟨-, hw, -⟩ | ⟨d, γ, -, -, hz, -, ⟨-, hw, -⟩ | ⟨rfl, -⟩⟩
        · exact nw hw
        · exact nw hw
        · refine hm.2 (hz.trans (Prod.ext rfl ?_))
          simp only
          rw [k2, eΞ, ea]; unfold below; ring
      · -- on its row it would fit no colour
        rw [k2, eΞ] at hM
        unfold below at hM
        have i1 : ((rk (palette w.1.col) a : ℕ) : ℝ) < (rk (palette w.1.col) (w.1.col i) + rk (palette w.1.col) (w.1.col j₁) + 1 : ℕ) := by
          push_cast; linarith [hM.2]
        have i2 : ((rk (palette w.1.col) (w.1.col i) + rk (palette w.1.col) (w.1.col j₁) : ℕ) : ℝ) < (rk (palette w.1.col) a : ℕ) := by
          push_cast; linarith [hM.1]
        have i1 := Nat.cast_lt.1 i1
        have i2 := Nat.cast_lt.1 i2
        omega
    · have eΞ : Ξ = X := by linarith
      intro g hg
      refine (two g hg).resolve_left fun k => ?_
      by_cases hgi : g = i
      · subst hgi
        rw [k, eΞ] at hM
        linarith [hM.2]
      · have := (hR.1 g hg hgi).2
        rw [elev, k, eΞ] at this
        linarith [big g]
  refine ⟨⟨hp0, ?_⟩, X, fun j hj => ⟨rows j hj, quiet t (by omega) le_rfl j hj⟩⟩
  by_cases hpa : (plc r α c a₀ l).1 = 0
  · -- then the leader saw a quiet final phase
    exfalso
    have ha := P'.team (show s ≤ a₀ by omega) a2.le
    have hva : (plc r α c a₀ l).2 = X := by
      rcases V.see.aim with ⟨g, hg, σ, -, -, -, o1, -⟩ | ⟨-, k2, -⟩
      · have h3 := o1.1
        rw [hpa, sub_zero] at h3
        have : σ = 0 := (mul_eq_zero.1 h3.symm).resolve_right (S.off g hg)
        rw [o1.2, this]; ring
      · rw [hpa, sub_zero, abs_zero] at k2
        rw [k2]; ring
    refine hv.resolve_left (fun h => h hpa) (final_ray ha D.odd (D.lead a₀) (Ξ := X) (f := i) (σ := 0)
      (fun j hj => by rw [← same j hj]; exact rows j hj) hil le_rfl zero_le_one ?_)
    unfold onWay
    exact Prod.ext (by simp only [hpa]; ring) (by simp only [hva]; ring)
  · -- the leader changed no side, so it arrived
    have hs := side V.see.aim
    simp only [sub_zero] at hs p1 p3
    rw [p3]
    rw [hp0] at p1
    have e1 : 0 = (1 - β) * (plc r α c a₀ l).1 ^ 2 + β * ((plc r α c a₀ l).1 * (tgt r α c (a₀ + 1) l).1) := by
      linear_combination (plc r α c a₀ l).1 * p1
    have sq := pow_pos (abs_pos.2 hpa) 2
    rw [sq_abs] at sq
    have n1 := mul_nonneg b0 hs
    have hβ : β = 1 := by
      by_contra hne
      have : 0 < 1 - β := sub_pos.2 (lt_of_le_of_ne b1 hne)
      nlinarith [mul_pos this sq]
    rw [hβ] at p1
    linarith

/-- **Eight epochs without last signals end the start** within `69 · size` more epochs; last signals after these eight epochs are
allowed. -/
theorem over_of_part (P : Part r α c e l s T) (hr : EAdmitted (axesAt δ) w.1 r)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {m₁ : ℕ} (hE₀ : r.EpochsBetween 8 s m₁) (hL₀ : NoLast r α c s m₁)
    (hE : r.EpochsBetween (69 * SevenStartEnds.size δ w.1) m₁ T) : ∃ u ≤ T, Over r α c u := by
  have D := P.solo
  have hp := SevenSeen.size_pos D.pos w
  obtain ⟨m, E₁, E₁'⟩ := epochs_add 7 (b := 1) hE₀
  obtain ⟨m₂, E₁', -, l0⟩ := split_epoch E₁'
  obtain ⟨m', E₂, E₃⟩ := epochs_add 27 (b := 21 * SevenStartEnds.size δ w.1 + 21 * SevenStartEnds.size δ w.1)
    (epochs_fewer hE (by omega))
  obtain ⟨v, E₃, E₄⟩ := epochs_add (21 * SevenStartEnds.size δ w.1) E₃
  have e0 := E₁'.1
  have e1 := epochs_le E₁
  have e2 := epochs_le E₂
  have e3 := epochs_le E₃
  have e4 := epochs_le E₄
  by_cases hQ : ∃ t₁, s ≤ t₁ ∧ t₁ < v ∧ SevenOddLate.Quiet r α c l t₁
  · obtain ⟨t₁, a1, a2, hQ⟩ := hQ
    have R : Raw r α c e l v T := ⟨D, fun t h1 h2 => P.near t (by omega) h2,
      fun t h1 h2 hl => .inr (P.final_of_quiet a1 hQ (by omega) h2 hl)⟩
    exact over_of_raw hr hF R E₄
  push Not at hQ
  by_cases hU : ∃ t, s ≤ t ∧ t < v ∧ ∃ g, LastSignal r α c t g
  · -- the first last signal
    have h1 := Nat.find_spec hU
    have h2 := fun k (hk : k < Nat.find hU) => Nat.find_min hU hk
    generalize Nat.find hU = t at h1 h2
    obtain ⟨a1, a2, g, hg⟩ := h1
    have hL : NoLast r α c s t := fun k k1 k2 g' hg' => h2 k k2 ⟨k1, by omega, g', hg'⟩
    have mt : m₁ ≤ t := by
      by_contra hlt
      exact hL₀ t a1 (by omega) g hg
    obtain ⟨h0, Ξ, hrow⟩ := rest_of_last P (by omega) hL E₁ E₁' (by omega) (fun u u1 u2 => hQ u (by omega) (by omega)) hg
    have elev : ∀ j, j ≠ l → lev w.1.col (plc r α c t) j = Ξ := fun j hj => by
      have := (hrow j hj).1
      unfold below at this
      unfold lev; linarith
    have M := mid_of_rest (P.mono a1 le_rfl) (by omega) h0 (Ξ₀ := Ξ)
      ⟨fun j hj _ => by rw [elev j hj]; constructor <;> linarith, fun j _ hj _ _ _ hne => absurd (elev j hj) hne⟩
      (fun j hj => by
        have : SevenSeenOdd.G r α c t j - SevenSeenOdd.L r α c t j = (tgt r α c t j).2 - (plc r α c t j).2 := by
          unfold SevenSeenOdd.G SevenSeenOdd.L lev; ring
        rw [this, (hrow j hj).2, sub_self, abs_zero]; norm_num) T (by omega) le_rfl
    have R : Raw r α c e l v T := ⟨D, fun t h1 h2 => P.near t (by omega) h2, fun t' h1 h2 hl => .inr (M.view t' (by omega) h2 hl)⟩
    exact over_of_raw hr hF R E₄
  push Not at hU
  have P' : Part r α c e l s v := P.mono le_rfl e4
  have hL : NoLast r α c s v := hU
  by_cases hx : ∃ t, m₁ ≤ t ∧ t < m' ∧ r.Looks t l ∧ SeesFinal r α c t l
  · obtain ⟨t, a1, a2, hl, hs⟩ := hx
    have h0 : (plc r α c t l).1 ≠ 0 := fun h0 => hQ t (by omega) (by omega) (quiet_of_late P' hL E₁ (by omega) (by omega) hl hs h0)
    have hf := final_of_late P' hL E₁ (by omega) hl hs h0 fun t₁ b1 b2 => hQ t₁ (by omega) b2
    have R : Raw r α c e l m' v := ⟨D, fun t h1 h2 => P'.near t (by omega) h2, fun t' h1 h2 hl => .inr (hf t' (by omega) h2 hl)⟩
    obtain ⟨u, hu, hO⟩ := over_of_raw hr hF R E₃
    exact ⟨u, by omega, hO⟩
  · push Not at hx
    have B : Busy r α c e l m₁ m' := ⟨D, fun t h1 h2 => P.near t (by omega) (by omega), fun t h1 h2 hl =>
      (P.view t (by omega) (by omega) hl).imp_right fun h => ⟨h.resolve_right (hx t h1 h2 hl), hx t h1 h2 hl⟩,
      fun t h1 h2 => hL t (by omega) (by omega)⟩
    obtain ⟨u, hu, hO⟩ := B.ends le_rfl E₂
    exact ⟨u, by omega, hO⟩

end runs

/-- **The conclusion of `SevenSeen.InsideEnds` for odd `n ≥ 7`, if eight epochs pass without a last signal**: the eight epochs from
`s` to `m` are free of last signals, and `C · size` epochs follow, in which last signals are allowed. -/
theorem over_of_calm : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 7 ≤ w.1.n → Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween 8 s m →
    r.EpochsBetween (C * SevenStartEnds.size δ w.1) m T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    NoLast r α c s m → ∃ u ≤ T, Over r α c u := by
  refine ⟨69, fun δ hδ w hn ho h2 r hr α c hF s m T hE₀ hE ⟨hS, hI⟩ hL => ?_⟩
  obtain ⟨e, l, D⟩ := solo_of hδ hr hn ho h2 hF
  exact over_of_part (part_of D hS hI) hr hF hE₀ hL hE

end SevenOddRest

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
