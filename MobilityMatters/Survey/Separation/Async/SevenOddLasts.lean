module

public import MobilityMatters.Survey.Separation.Async.SevenOddRest

@[expose] public section

/-!
# Seventh revision for `separation/async`: stretches with last signals, odd `n ≥ 7`

Hub task 7251, which continues 7237 (`Async/SevenOddRest.lean`), item 1 of its list.  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the
final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

`Async/SevenOddRest.lean` ends the start if eight epochs pass without a last signal.  Here last signals are allowed, under one of two
conditions:

* **At most `N` of them** in the first `8 (N + 1)` epochs (`inside_of_few`).
* **Any number of them, but every leg keeps a height** for fifteen epochs (`inside_of_kept`).  A *leg* goes from one *Look* of the
  leader to any time up to its next *Look*.  `Kept`: at the end of each leg that ends off the middle column, for each follower `f`, some
  other follower has the height that it had at the start of the leg.

So for odd `n ≥ 7` the start can fail to end in time only if again and again all followers but at most one change their heights on one
leg.  That this stops is `LateKept`, which is not proved: **`SevenSeen.InsideEnds` stays OPEN**, also for odd `n ≥ 7`.  By
`oddInside_iff` its odd part is equivalent to `LateKept`, so `LateKept` says what is left; it is not a weaker statement.

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN**; hypothesis of `lateKept_of` only |
| ours: its part for odd `n ≥ 7` | `SevenOddLasts.OddInside` | **STATED ONLY, OPEN** |
| ours: the start is over, or fifteen epochs in a row are `Kept` | `SevenOddLasts.LateKept` | **STATED ONLY, OPEN** |
| ours: the last two are equivalent | `SevenOddLasts.oddInside_iff` | PROVED |
| ours: `InsideEnds` contains `LateKept` | `SevenOddLasts.lateKept_of` | PROVED (CONDITIONAL: `SevenSeen.InsideEnds`) |
| ours: the conclusion of `InsideEnds`, few last signals | `SevenOddLasts.inside_of_few` | PROVED (CONDITIONAL: `Seen`, `Inside`, at most `N` times with a last signal in `8 (N + 1)` epochs; then `69 · size` epochs) |
| ours: the same, any number of last signals | `SevenOddLasts.inside_of_kept` | PROVED (CONDITIONAL: `Seen`, `Inside`, `Kept` for 15 epochs; then `69 · size` epochs) |
| ours: the same for one stretch, from the weaker `KeptSome` | `SevenOddLasts.over_of_some` | PROVED (CONDITIONAL: `Part`, `KeptSome` for 15 epochs; then `69 · size` epochs) |
| p. 188: what one last signal leaves behind | `SevenOddLasts.leaves` | PROVED (CONDITIONAL: `Part`) |
| pp. 187-188: each pending move of more than `1/4` has the leader at the true signal point, place and target | `SevenOddLasts.held_of_kept` | PROVED (CONDITIONAL: `Part`, `Kept`, 3 epochs) |
| p. 188: so none is pending at a last signal | `SevenOddLasts.small_of_kept` | PROVED (CONDITIONAL: the same) |
| p. 188: from places and targets within `1/4` of the rows the leader sees only final phases | `SevenOddLasts.mid_of_near` | PROVED (CONDITIONAL: `Part`, leader on the middle column, place and target) |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `Seen` and `Inside`: the hypotheses of `InsideEnds`, see `Async/SevenOddService.lean`.  With odd `n ≥ 7` they give `Part`.
* `SevenOddLate.Part`: an admitted run in a frame, odd `n ≥ 7`, two colours; the leader is less than `1/3` from the middle column,
  place and target, and each of its *Looks* sees a homecoming, a service or a final phase.
* `Kept`: above.  `KeptSome` asks the same at two kinds of events only, and it is enough: `trek_some`, `held_of_some`, `small_of_some`
  and `over_of_some` have it in place of `Kept`.  The theorems about `Trek`, the run in numbers, have it as the fields `kept` and
  `kept_look`.  (Changed for hub task 7323, which uses it in `Async/SevenCleanBlocks.lean`: before, `Trek.kept` was `Kept`.  For this
  `Trek.right` and `Trek.no_signal` ask that the follower looks and gets a new target, and `Trek.turn` that the leader has its target at
  the signal point too.  The statements about runs did not change.)

## Why

1. **What a last signal leaves behind** (`leaves`).  The others are at most `1/4` below their rows under a reading `Ξ`.  The follower
   that obeys is at most `1/4` below the row of some colour, perhaps not its own, and moves by at most `1/4`.
2. **`Kept` replaces the ranks.**  A follower that still has the height seen by the leader ties the reading of a signal to that of the
   leader.  So signals have the right rank, and a signal is not given up while its follower is on its way: after three epochs every
   pending move is at most `1/4`, or the leader is at the signal point, place and target (`Trek.fine`).
3. **What starts the next service** (`Trek.kinds`).  A leg with a last signal began at a *Look* that saw all followers on their rows,
   or all on one height with all but one of one colour.  In the first case the leader comes to rest on the middle column with all
   levels in a band of width `1/2`, and from there it sees only final phases (`mid_of_near`).
4. In the second case, no last signal comes after a signal of a service (`Trek.calm_after`), and without such signals the last signals
   stop after four epochs (`Trek.calm_before`).  So eight epochs are calm, and `SevenOddRest.over_of_part` ends the start.
5. **Few last signals** (`over_of_few`): among `N + 1` blocks of eight epochs one is calm.

## What is left (a flat list)

1. `LateKept`.  A leg that is not `Kept` changes the heights of all followers but at most one.  Followers that rise on it by last
   signals are the case without a proof.
2. A bound on the number of last signals, for `inside_of_few`; and a lower bound on the heights (item 4 of task 7231).
3. Whether a run from a frame reaches last signals or wrong signals before the final phase at all.
4. Which signal can be wrong after exactly one last signal: no theorem here, only cases of the search.  `leaves` says nothing about the
   target of the leader or the pending targets of the other followers.

## Search: evidence, not a proof

Done before the proof.  Exact arithmetic (integer vectors over a basis of a real cyclotomic field), sampled and not exhaustive;
`(n, colours) = (7, 2), (7, 3), (7, 4), (9, 2)`, 9 runs, about 12 CPU-minutes.  From planted states: 51000 last signals, all in
epochs 0 and 1.  Another follower was more than `1/4` from its target at 11931 of them in epoch 0, at 1110 in epoch 1, at none later.
Signals of a service after exactly one last signal: 77, all with three colours and `n = 7`, in epoch 0, and all with a wrong rank; after
two or more last signals: none.  No recurrence was found.  Control `n = 5`: 174 such last signals in epoch 1, and signals after one and
after two last signals.  Limits: runs from idle frames reached homecomings but no signal at all, so they say nothing about late times;
clean states were not expanded.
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

namespace SevenOddLasts

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenNoSink (Moves looks_same)
open SevenSeenInside (seenBy lev)
open SevenSeenOdd (Solo Raw Reads Mid L G Front not_wait not_out inner_of own_mid foll_ne mix_mem solo_of go)
open SevenSeenService (On Seen1 Obeyed SeesFinal LastSignal halfOf mem_half sigA sigD below far row_at signal_at same_half on_iff)
open SevenSeenService.Sys (split_epoch look_in)
open SevenOddService (Geo over_of_raw)
open SevenOddLate (Aim See Part sigA_ne part_of)
open SevenOddRest (NoLast last_such final_ray mid_target over_of_part)

/-! ## The events as sequences of numbers -/

section numbers

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {H : Finset (Fin w.1.n)} {q : Fin w.1.n}
  {a d ρ κ : Fin w.1.n → ℝ} {h z : ℕ → Fin w.1.n → ℝ} {p v p' v' : ℕ → ℝ} {R lam : ℝ} {s T : ℕ}

/-- **A last signal in numbers**: `g` reads `Ξ` from the others, takes a row of depth `ρ'` for its own, and gets the target `z'` on the
way to this row, or to `1/4` below it if `ρ'` is the depth `lam` of the colour of the leader. -/
def Lifted {N : ℕ} (H : Finset (Fin N)) (ρ h : Fin N → ℝ) (R lam : ℝ) (g : Fin N) (z' : ℝ) : Prop :=
  ∃ Ξ ρ' β e : ℝ, (∀ j ∈ H, j ≠ g → Ξ - 1 / 4 ≤ h j + ρ j ∧ h j + ρ j ≤ Ξ) ∧ (∃ j ∈ H, j ≠ g ∧ h j + ρ j = Ξ) ∧
    (Ξ - 1 / 4 ≤ h g + ρ' ∧ h g + ρ' ≤ Ξ) ∧ 3 / 2 ≤ ρ' ∧ ρ' ≤ R ∧ (∀ j ∈ H, ρ' = ρ j ∨ 1 ≤ |ρ' - ρ j|) ∧ 0 ≤ β ∧ β ≤ 1 ∧
    z' = h g + β * (Ξ + e - (h g + ρ')) ∧ ((e = -(1 / 4) ∧ lam = ρ') ∨ e = 0)

/-- A last signal gives a target at most `1/4` away. -/
theorem Lifted.small {N : ℕ} {H : Finset (Fin N)} {ρ h : Fin N → ℝ} {R lam : ℝ} {g : Fin N} {z' : ℝ}
    (I : Lifted H ρ h R lam g z') : |z' - h g| ≤ 1 / 4 := by
  obtain ⟨Ξ, ρ', β, e, -, -, ⟨i1, i2⟩, -, -, -, b0, b1, rfl, he⟩ := I
  have h1 : -(1 / 4) ≤ Ξ + e - (h g + ρ') ∧ Ξ + e - (h g + ρ') ≤ 1 / 4 := by
    rcases he with ⟨rfl, -⟩ | rfl <;> constructor <;> linarith
  rw [abs_le]
  constructor <;> nlinarith

/-- **`t` is on the leg of the leader `q` that starts at `u`**: `u` is its last *Look* before `t`. -/
def Leg (r : SepERun (axesAt δ) program w.1 w.junk) (q : Fin w.1.n) (u t : ℕ) : Prop :=
  r.Looks u q ∧ u < t ∧ ∀ k, u < k → k < t → ¬ r.Looks k q

theorem Leg.exists {u₀ t : ℕ} (hex : ∃ u, u₀ ≤ u ∧ u < t ∧ r.Looks u q) : ∃ u, u₀ ≤ u ∧ Leg r q u t := by
  obtain ⟨u, h1, h2, h3, h4⟩ := last_such hex
  exact ⟨u, h1, h3, h2, h4⟩

theorem Leg.cut {u k t : ℕ} (I : Leg r q u t) (h1 : u < k) (h2 : k ≤ t) : Leg r q u k :=
  ⟨I.1, h1, fun j j1 j2 => I.2.2 j j1 (by omega)⟩

theorem Leg.unique {u u' t : ℕ} (I : Leg r q u t) (I' : Leg r q u' t) : u = u' := by
  rcases lt_trichotomy u u' with h | h | h
  · exact absurd I'.1 (I.2.2 u' h I'.2.1)
  · exact h
  · exact absurd I.1 (I'.2.2 u h I.2.1)

/-- **The events of the leader `q` and its followers `H`** from `s` to `T`, with last signals.  `h`, `z` are the heights of places and
targets of the followers, `(p, v)` and `(p', v')` place and target of the leader.  The last two fields say that some follower other than
`f` has the height that it had at the start of the leg, at two kinds of events only: `f` gets a new target while the leader is off the
middle column (`kept`); or the leader looks while it holds the signal of `f`, and `f` is not on its row (`kept_look`). -/
structure Trek (r : SepERun (axesAt δ) program w.1 w.junk) (H : Finset (Fin w.1.n)) (q : Fin w.1.n) (a d ρ κ : Fin w.1.n → ℝ)
    (h z : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (R lam : ℝ) (s T : ℕ) : Prop where
  geo : Geo H a d ρ κ
  out : q ∉ H
  off : ∀ g ∈ H, a g ≠ 0
  disc : ∀ g ∈ H, ∀ g' ∈ H, ρ g = ρ g' ∨ 1 ≤ |ρ g - ρ g'|
  mixed : ∀ i ∈ H, ∀ j ∈ H, (∀ g ∈ H, g ≠ i → ρ g = ρ j) → ρ i ≠ ρ j ∧ R ≤ 5 / 2 ∧ lam = ρ i
  many : ∀ i j : Fin w.1.n, ∃ g ∈ H, g ≠ i ∧ g ≠ j
  look : ∀ t, s ≤ t → t < T → r.Looks t q → p (t + 1) = p t ∧ v (t + 1) = v t ∧
    (∀ g ∈ H, h (t + 1) g = h t g ∧ z (t + 1) g = z t g) ∧
    ((p t = 0 ∧ p' (t + 1) = 0) ∨ ∃ X, See H a d ρ (h t) X (p t) (v t) (p' (t + 1)) (v' (t + 1)))
  go : ∀ t, s ≤ t → t < T → ¬ r.Looks t q → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p (t + 1) = p t + β * (p' t - p t) ∧
    v (t + 1) = v t + β * (v' t - v t) ∧ p' (t + 1) = p' t ∧ v' (t + 1) = v' t
  foll : ∀ t, s ≤ t → t < T → ∀ g ∈ H,
    (¬ r.Looks t g ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ h (t + 1) g = h t g + β * (z t g - h t g) ∧ z (t + 1) g = z t g) ∨
    (r.Looks t g ∧ h (t + 1) g = h t g ∧ (z (t + 1) g = h t g ∨
      (p t ≠ 0 ∧ ∃ Y, Obeyed H a d ρ (h t) g Y (p t) (v t) (z (t + 1) g)) ∨
      (p t = 0 ∧ Lifted H ρ (h t) R lam g (z (t + 1) g))))
  kept : ∀ u t, s ≤ u → t < T → Leg r q u t → p t ≠ 0 → ∀ f ∈ H, r.Looks t f → z (t + 1) f ≠ h t f →
    ∃ k ∈ H, k ≠ f ∧ h t k = h u k
  kept_look : ∀ u t X, s ≤ u → t < T → Leg r q u t → r.Looks t q → See H a d ρ (h u) X (p u) (v u) (p' (u + 1)) (v' (u + 1)) →
    ∀ f ∈ H, On (a f) (d f) X 1 (p t) (v t) → On (a f) (d f) X 1 (p' t) (v' t) → h t f ≠ X - ρ f → ∃ k ∈ H, k ≠ f ∧ h t k = h u k

namespace Trek

variable (S : Trek r H q a d ρ κ h z p v p' v' R lam s T)

/-- The leader has the reading `X` at its *Look* at the time `u`. -/
abbrev Sees (H : Finset (Fin w.1.n)) (a d ρ : Fin w.1.n → ℝ) (h : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (u : ℕ) (X : ℝ) : Prop :=
  See H a d ρ (h u) X (p u) (v u) (p' (u + 1)) (v' (u + 1))

include S

/-- Not all rows have one depth. -/
theorem not_level (x : ℝ) : ¬ ∀ g ∈ H, ρ g = x := fun hx => by
  obtain ⟨g, hg, -⟩ := S.geo.far
  exact (S.mixed g hg g hg fun k hk _ => (hx k hk).trans (hx g hg).symm).1 rfl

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

/-- On a leg the leader is on the way from its place at the start to its new target. -/
theorem leg {u t : ℕ} (hu : s ≤ u) (ht : t ≤ T) (I : Leg r q u t) :
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p t = p u + β * (p' (u + 1) - p u) ∧ v t = v u + β * (v' (u + 1) - v u) ∧
      p' t = p' (u + 1) ∧ v' t = v' (u + 1) := by
  have := I.2.1
  obtain ⟨β, b0, b1, e1, e2, e3, e4⟩ := S.seg (u := u + 1) (by omega) I.2.1 ht fun k k1 k2 => I.2.2 k (by omega) k2
  obtain ⟨x1, x2, -⟩ := S.look u hu (by omega) I.1
  rw [x1] at e1
  rw [x2] at e2
  exact ⟨β, b0, b1, e1, e2, e3, e4⟩

/-- A leader whose place is its target stays there until its next *Look*. -/
theorem stands {u t : ℕ} {A D X : ℝ} (hu : s ≤ u) (ut : u ≤ t) (ht : t ≤ T) (hn : ∀ k, u ≤ k → k < t → ¬ r.Looks k q)
    (h1 : On A D X 1 (p u) (v u)) (h2 : On A D X 1 (p' u) (v' u)) : On A D X 1 (p t) (v t) ∧ On A D X 1 (p' t) (v' t) := by
  obtain ⟨β, -, -, e1, e2, e3, e4⟩ := S.seg hu ut ht hn
  rw [e1, e2, e3, e4, h1.1, h1.2, h2.1, h2.2]
  exact ⟨⟨by ring, by ring⟩, rfl, rfl⟩

theorem on_off {f : Fin w.1.n} (hf : f ∈ H) {X x y : ℝ} (o : On (a f) (d f) X 1 x y) : x ≠ 0 := by
  rw [o.1, one_mul]; exact S.off f hf

/-- A leader off the middle column is on a leg with a reading. -/
theorem sees {u t : ℕ} (hu : s ≤ u) (ht : t ≤ T) (I : Leg r q u t) (hp : p t ≠ 0) : ∃ X, Sees H a d ρ h p v p' v' u X := by
  have := I.2.1
  refine (S.look u hu (by omega) I.1).2.2.2.resolve_left fun ⟨k1, k2⟩ => hp ?_
  obtain ⟨β, -, -, e1, -⟩ := S.leg hu ht I
  rw [e1, k1, k2]; ring

/-- **A signal is right**: it is read under the reading of the leg.  Here `f` looks at `t` and gets a new target (`hl`, `hz`). -/
theorem right {u t : ℕ} (hu : s ≤ u) (ht : t < T) (I : Leg r q u t) {X : ℝ} (V : Sees H a d ρ h p v p' v' u X) {f : Fin w.1.n}
    (hf : f ∈ H) (hp : p t ≠ 0) {Y x : ℝ} (O : Obeyed H a d ρ (h t) f Y (p t) (v t) x) (hl : r.Looks t f)
    (hz : z (t + 1) f ≠ h t f) :
    On (a f) (d f) X 1 (p t) (v t) ∧ X - ρ f ≤ x ∧ x ≤ h t f ∧ h t f ≤ X ∧
      (∀ g ∈ H, g ≠ f → h t g = X ∨ h t g = X - ρ g) ∧ (On (a f) (d f) X 1 (p' t) (v' t) ∨ h u f = X - ρ f) := by
  obtain ⟨β, b0, b1, e1, e2, e3, e4⟩ := S.leg hu ht.le I
  obtain ⟨k, hk, hkf, hr⟩ := S.kept u t hu ht I hp f hf hl hz
  have O' := O
  rw [e1, e2] at O'
  obtain rfl := V.kept S.geo b0 b1 O' hk hkf hr
  obtain ⟨g1, g2, g3, g4⟩ := V.right S.geo b0 b1 O'
  obtain ⟨-, -, -, -, -, -, -, ho, -, htop, -⟩ := O
  exact ⟨by rw [e1, e2]; exact g1, g2, g3, htop, ho, by rw [e3, e4]; exact g4⟩

/-- After one epoch no target is more than `1/4` above its place. -/
theorem up {u : ℕ} (E : r.Epoch s u) (hu : u ≤ T) : ∀ t, u ≤ t → t ≤ T → ∀ g ∈ H, z t g ≤ h t g + 1 / 4 := by
  intro t h1 h2 g hg
  refine SevenSeenOver.settle (P := fun t => z t g ≤ h t g + 1 / 4) E g hu (fun t t1 t2 hP => ?_) t h1 h2
  show z (t + 1) g ≤ h (t + 1) g + 1 / 4
  rcases S.foll t t1 t2 g hg with ⟨hl, β, b0, b1, e1, e2⟩ | ⟨-, e1, e2 | ⟨-, Y, ⟨A, D, W, -, -, -, -, -, -, -, -, hz⟩⟩ | ⟨-, I⟩⟩
  · have := hP.resolve_right hl
    rw [e1, e2]; nlinarith
  · rw [e1, e2]; linarith
  · rw [e1]; linarith
  · rw [e1]; have := (abs_le.1 I.small).2; linarith

/-- If the leader is at the signal point of `f`, but its target is not, then it did not leave this point on this leg. -/
theorem start_at {u k t : ℕ} (hu : s ≤ u) (ht : t ≤ T) (I : Leg r q u t) {X : ℝ} (V : Sees H a d ρ h p v p' v' u X) {f : Fin w.1.n}
    (hf : f ∈ H) (o : On (a f) (d f) X 1 (p t) (v t)) (no : ¬ On (a f) (d f) X 1 (p' t) (v' t)) (h1 : u < k) (h2 : k ≤ t) :
    p k ≠ 0 := by
  have G := S.geo
  obtain ⟨β, b0, b1, e1, e2, e3, e4⟩ := S.leg hu (by omega) (I.cut h1 h2)
  obtain ⟨γ, c0, c1, f1, f2, f3, f4⟩ := S.seg (u := k) (by omega) h2 ht fun j j1 j2 => I.2.2 j (by omega) j2
  have A := V.aim.seg b0 b1
  rw [← e1, ← e2, ← e3, ← e4] at A
  rw [f3, f4] at no
  rcases A with ⟨g, hg, x, x', ⟨x0, x1⟩, ⟨y0, y1⟩, o1, o2⟩ | ⟨-, k2, -, -, k5⟩
  · have hx := mix_mem c0 c1 ⟨x0, x1⟩ ⟨y0, y1⟩
    have o3 : On (a g) (d g) X (x + γ * (x' - x)) (p t) (v t) :=
      ⟨by rw [f1, o1.1, o2.1]; ring, by rw [f2, o1.2, o2.2]; ring⟩
    obtain ⟨es, rfl⟩ := G.ray hf hg one_pos hx.1 o o3
    have hx' : x' < 1 := lt_of_le_of_ne y1 fun h => no (h ▸ o2)
    have : x = 1 := by
      by_contra hne
      have hlt := lt_of_le_of_ne x1 hne
      rcases c1.eq_or_lt with rfl | hc
      · linarith
      · nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 hlt), mul_nonneg c0 (sub_nonneg.2 y1)]
    subst this
    exact S.on_off hf o1
  · exfalso
    have n1 := abs_nonneg (p k)
    have n2 := abs_nonneg (p' k)
    have := G.pos f hf
    have := o.2
    rw [f2, k2, k5] at this
    nlinarith [mul_nonneg (sub_nonneg.2 c1) n1, mul_nonneg c0 n2]

/-- In this case a follower seen on its row is at most `1/4` above it at the signal. -/
theorem low_up {u₀ u t : ℕ} (E : r.Epoch s u₀) (hu : u₀ ≤ u) (ht : t ≤ T) (I : Leg r q u t) {X : ℝ}
    (V : Sees H a d ρ h p v p' v' u X) {f : Fin w.1.n} (hf : f ∈ H) (o : On (a f) (d f) X 1 (p t) (v t))
    (no : ¬ On (a f) (d f) X 1 (p' t) (v' t)) (hr : h u f = X - ρ f) : h t f ≤ X - ρ f + 1 / 4 := by
  have e0 := E.1
  have ut := I.2.1
  have key : ∀ k, u ≤ k → k ≤ t → h k f ≤ X - ρ f + 1 / 4 ∧ z k f ≤ X - ρ f + 1 / 4 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      have := S.up E (by omega) u hu (by omega) f hf
      rw [hr] at this ⊢
      exact ⟨by linarith, this⟩
    | succ k hk ih =>
      intro hkt
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases S.foll k (by omega) (by omega) f hf with ⟨-, β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2 | ⟨-, Y, ⟨A, D, W, -, -, -, -, -, -, -, -, hz⟩⟩ | ⟨h0, -⟩⟩
      · rw [e1, e2]; exact ⟨by nlinarith, i2⟩
      · rw [e1, e2]; exact ⟨i1, i1⟩
      · rw [e1]; exact ⟨i1, hz.trans i1⟩
      · rcases hk.eq_or_lt with rfl | hlt
        · exact absurd (looks_same hl I.1 ▸ hf) S.out
        · exact absurd h0 (S.start_at (by omega) ht I V hf o no hlt (by omega))
  exact (key t ut.le le_rfl).1

/-- **A *Look* at a held signal**, place `o` and target `o'` at the signal point: the reading stays, and so does the leader, unless `f`
is on its row. -/
theorem turn {u t : ℕ} (hu : s ≤ u) (ht : t < T) (I : Leg r q u t) (hq : r.Looks t q) {X : ℝ}
    (V : Sees H a d ρ h p v p' v' u X) {f : Fin w.1.n} (hf : f ∈ H) (o : On (a f) (d f) X 1 (p t) (v t))
    (o' : On (a f) (d f) X 1 (p' t) (v' t)) (hn : h t f ≠ X - ρ f) : Sees H a d ρ h p v p' v' t X ∧ On (a f) (d f) X 1 (p' (t + 1)) (v' (t + 1)) := by
  have G := S.geo
  have hp := S.on_off hf o
  obtain ⟨X', V'⟩ := (S.look t (by have := I.2.1; omega) ht hq).2.2.2.resolve_left fun h => hp h.1
  obtain ⟨k, hk, hkf, hr⟩ := S.kept_look u t X hu ht I hq V f hf o o' hn
  obtain ⟨β, b0, b1, e1, e2, -⟩ := S.leg hu ht.le I
  have fit : h t k = X ∨ h t k = X - ρ k := by
    rw [hr]
    rcases V.fit k hk with h | h | ⟨h1, -, h3⟩
    · exact .inl h
    · exact .inr h
    · exfalso
      have h4 := V.stay k hk h3 h1.ne'
      have : On (a k) (d k) X 1 (p t) (v t) := ⟨by rw [e1, h3.1, h4.1]; ring, by rw [e2, h3.2, h4.2]; ring⟩
      exact hkf (G.ray hk hf one_pos zero_le_one this o).2
  obtain ⟨c1, c2⟩ := V'.aim.circle G (Y := X) (G.pos f hf) (G.norm f hf) (by rw [o.1, one_mul]) (by rw [o.2, one_mul])
  have hρ := G.row k hk
  have e : X' = X := by
    rcases V'.fit k hk with h2 | h2 | ⟨-, -, h4⟩
    · rcases fit with h1 | h1 <;> linarith
    · rcases fit with h1 | h1 <;> linarith
    · exact G.at_point hf o (G.pos k hk) (G.norm k hk) (by rw [h4.1, one_mul]) (by rw [h4.2, one_mul])
  subst e
  exact ⟨V', V'.stay f hf o hn⟩

/-- **The move of `f` is small or held**: its target is at most `1/4` away, or the leader is at the signal point of `f`, place and
target, under the reading of the leg that starts at `u`. -/
def Fine (H : Finset (Fin w.1.n)) (a d ρ : Fin w.1.n → ℝ) (h z : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (u t : ℕ)
    (f : Fin w.1.n) : Prop :=
  |z t f - h t f| ≤ 1 / 4 ∨ ∃ X, Sees H a d ρ h p v p' v' u X ∧ On (a f) (d f) X 1 (p t) (v t) ∧ On (a f) (d f) X 1 (p' t) (v' t) ∧
    X - ρ f ≤ z t f ∧ z t f ≤ h t f

/-- **After three epochs every move is small or held.** -/
theorem fine {s₁ s₂ s₃ : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) {f : Fin w.1.n} (hf : f ∈ H) :
    ∀ t, s₃ ≤ t → t ≤ T → ∀ u, s₁ ≤ u → Leg r q u t → Fine H a d ρ h z p v p' v' u t f := by
  intro t h1 h2
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  refine SevenSeenOver.settle (P := fun t => ∀ u, s₁ ≤ u → Leg r q u t → Fine H a d ρ h z p v p' v' u t f) E₃ f (by omega)
    (fun t t1 t2 hP u hu I => ?_) t h1 h2
  have ut := I.2.1
  by_cases hq : r.Looks t q
  · -- the leader looks
    obtain rfl : u = t := by
      by_contra hne
      exact I.2.2 t (by omega) t.lt_succ_self hq
    have hP := hP.resolve_right fun hl => S.out (looks_same hl hq ▸ hf)
    obtain ⟨k₀, k1, k2, k3⟩ := look_in E₂ q
    obtain ⟨u₀, u1, I₀⟩ := Leg.exists (t := u) ⟨k₀, k1, by omega, k3⟩
    obtain ⟨y1, y2, y3, -⟩ := S.look u (by omega) (by omega) hq
    obtain ⟨y3, y4⟩ := y3 f hf
    rcases hP u₀ u1 I₀ with hs | ⟨X, V, o1, o2, o3, o4⟩
    · left; rw [y3, y4]; exact hs
    · by_cases hx : h u f = X - ρ f
      · left
        rw [y3, y4, le_antisymm o4 (by linarith), sub_self, abs_zero]; norm_num
      · obtain ⟨V', o5⟩ := S.turn (by omega) (by omega) I₀ hq V hf o1 o2 hx
        exact .inr ⟨X, V', by rw [y1, y2]; exact o1, o5, by rw [y4]; exact o3, by rw [y3, y4]; exact o4⟩
  · have hut : u ≠ t := fun h => hq (h ▸ I.1)
    have I' := I.cut (k := t) (by omega) t.le_succ
    obtain ⟨γ, c0, c1, g1, g2, g3, g4⟩ := S.go t (by omega) t2 hq
    rcases S.foll t (by omega) t2 f hf with ⟨hl, β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2 | ⟨h0, Y, O⟩ | ⟨-, J⟩⟩
    · rcases hP.resolve_right hl u hu I' with hs | ⟨X, V, o1, o2, o3, o4⟩
      · left
        rw [e1, e2]
        have := abs_le.1 hs
        rw [abs_le]; constructor <;> nlinarith
      · refine .inr ⟨X, V, ?_, by rw [g3, g4]; exact o2, by rw [e2]; exact o3, by rw [e1, e2]; nlinarith⟩
        rw [g1, g2, o1.1, o1.2, o2.1, o2.2]; exact ⟨by ring, by ring⟩
    · left; rw [e1, e2, sub_self, abs_zero]; norm_num
    · by_cases hz : z (t + 1) f = h t f
      · left; rw [e1, hz, sub_self, abs_zero]; norm_num
      obtain ⟨X, V⟩ := S.sees (by omega) (by omega) I' h0
      obtain ⟨o1, o2, o3, -, -, o6⟩ := S.right (by omega) t2 I' V hf h0 O hl hz
      by_cases ho : On (a f) (d f) X 1 (p' t) (v' t)
      · refine .inr ⟨X, V, ?_, by rw [g3, g4]; exact ho, o2, by rw [e1]; exact o3⟩
        rw [g1, g2, o1.1, o1.2, ho.1, ho.2]; exact ⟨by ring, by ring⟩
      · left
        have := S.low_up E₁ (by omega) (by omega) I' V hf o1 ho (o6.resolve_left ho)
        rw [e1, abs_le]; constructor <;> linarith
    · left; rw [e1]; exact J.small

/-- **A last signal is obeyed** by `g` at the time `t`. -/
def Last (r : SepERun (axesAt δ) program w.1 w.junk) (h z : ℕ → Fin w.1.n → ℝ) (p : ℕ → ℝ) (t : ℕ) (g : Fin w.1.n) : Prop :=
  r.Looks t g ∧ p t = 0 ∧ z (t + 1) g ≠ h t g

/-- **A signal of a service is obeyed** by `g` at the time `t`. -/
def Signal (r : SepERun (axesAt δ) program w.1 w.junk) (h z : ℕ → Fin w.1.n → ℝ) (p : ℕ → ℝ) (t : ℕ) (g : Fin w.1.n) : Prop :=
  r.Looks t g ∧ p t ≠ 0 ∧ z (t + 1) g ≠ h t g

omit S in
/-- While a follower obeys nothing it stays in each interval that holds its place and its target. -/
theorem keep (S : Trek r H q a d ρ κ h z p v p' v' R lam s T) {u t : ℕ} (hu : s ≤ u) (ut : u ≤ t) (ht : t ≤ T) {g : Fin w.1.n}
    (hg : g ∈ H) (hn : ∀ k, u ≤ k → k < t → r.Looks k g → z (k + 1) g = h k g) {x y : ℝ} (h1 : x ≤ h u g ∧ h u g ≤ y)
    (h2 : x ≤ z u g ∧ z u g ≤ y) : (x ≤ h t g ∧ h t g ≤ y) ∧ (x ≤ z t g ∧ z t g ≤ y) := by
  induction t, ut using Nat.le_induction with
  | base => exact ⟨h1, h2⟩
  | succ t ut ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun k k1 k2 => hn k k1 (by omega)
    rcases S.foll t (by omega) (by omega) g hg with ⟨-, β, b0, b1, e1, e2⟩ | ⟨hl, e1, -⟩
    · rw [e1, e2]; exact ⟨mix_mem b0 b1 i1 i2, i2⟩
    · rw [hn t ut (by omega) hl, e1]; exact ⟨i1, i1⟩

variable {s₁ s₂ s₃ : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃)

/-- On a leg that ends on the middle column a signal is obeyed only by a follower that was seen on its row. -/
theorem no_signal {u k t : ℕ} (hu : s ≤ u) (ht : t ≤ T) (I : Leg r q u t) (h1 : u < k) (h2 : k < t) (h0 : p t = 0) {X : ℝ}
    (V : Sees H a d ρ h p v p' v' u X) {f : Fin w.1.n} (hf : f ∈ H) (hp : p k ≠ 0) {Y x : ℝ}
    (O : Obeyed H a d ρ (h k) f Y (p k) (v k) x) (hl : r.Looks k f) (hz : z (k + 1) f ≠ h k f) :
    h u f = X - ρ f ∧ X - ρ f ≤ x ∧ x ≤ h k f := by
  obtain ⟨o1, o2, o3, -, -, o6⟩ := S.right hu (by omega) (I.cut h1 h2.le) V hf hp O hl hz
  refine ⟨o6.resolve_left fun ho => ?_, o2, o3⟩
  exact S.on_off hf (S.stands (by omega) h2.le ht (fun j j1 j2 => I.2.2 j (by omega) j2) o1 ho).1 h0

include E₁ E₂ E₃

/-- **At a *Look* that starts a leg to the middle column** every follower is on `X` or on its row, and has a small move. -/
theorem at_look {u t : ℕ} (hu : s₃ ≤ u) (ht : t ≤ T) (I : Leg r q u t) (h0 : p t = 0) {X : ℝ}
    (V : Sees H a d ρ h p v p' v' u X) {f : Fin w.1.n} (hf : f ∈ H) :
    (h u f = X ∨ h u f = X - ρ f) ∧ h (u + 1) f = h u f ∧ |z (u + 1) f - h u f| ≤ 1 / 4 := by
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have ut := I.2.1
  obtain ⟨y1, y2, y3, -⟩ := S.look u (by omega) (by omega) I.1
  have no : ∀ {g Y}, g ∈ H → On (a g) (d g) Y 1 (p (u + 1)) (v (u + 1)) → On (a g) (d g) Y 1 (p' (u + 1)) (v' (u + 1)) → False :=
    fun hg o1 o2 => S.on_off hg (S.stands (by omega) I.2.1 ht (fun j j1 j2 => I.2.2 j (by omega) j2) o1 o2).1 h0
  refine ⟨?_, (y3 f hf).1, ?_⟩
  · rcases V.fit f hf with k | k | ⟨k1, -, k3⟩
    · exact .inl k
    · exact .inr k
    · exact (no hf (by rw [y1, y2]; exact k3) (V.stay f hf k3 k1.ne')).elim
  · rcases S.fine E₁ E₂ E₃ hf (u + 1) (by omega) (by omega) u (by omega) (I.cut u.lt_succ_self ut) with k | ⟨Y, -, o1, o2, -⟩
    · rwa [(y3 f hf).1] at k
    · exact (no hf o1 o2).elim

/-- **Until the first last signal of a leg to the middle column** no height changes by more than `1/4`. -/
theorem drift {u t : ℕ} (hu : s₃ ≤ u) (ht : t ≤ T) (I : Leg r q u t) (h0 : p t = 0) {X : ℝ}
    (V : Sees H a d ρ h p v p' v' u X) (hn : ∀ k, u < k → k < t → ∀ g ∈ H, ¬ Last r h z p k g) {f : Fin w.1.n} (hf : f ∈ H) :
    (h u f - 1 / 4 ≤ h t f ∧ h t f ≤ h u f + 1 / 4) ∧ (h u f - 1 / 4 ≤ z t f ∧ z t f ≤ h u f + 1 / 4) := by
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  obtain ⟨-, i2, i3⟩ := S.at_look E₁ E₂ E₃ hu ht I h0 V hf
  have i3 := abs_le.1 i3
  have key : ∀ k, u + 1 ≤ k → k ≤ t → (h u f - 1 / 4 ≤ h k f ∧ h k f ≤ h u f + 1 / 4) ∧
      (h u f - 1 / 4 ≤ z k f ∧ z k f ≤ h u f + 1 / 4) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [i2]; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    | succ k hk ih =>
      intro hkt
      obtain ⟨j1, j2⟩ := ih (by omega)
      rcases S.foll k (by omega) (by omega) f hf with ⟨-, β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2 | ⟨hp, Y, O⟩ | ⟨hp, -⟩⟩
      · rw [e1, e2]; exact ⟨mix_mem b0 b1 j1 j2, j2⟩
      · rw [e1, e2]; exact ⟨j1, j1⟩
      · by_cases hz : z (k + 1) f = h k f
        · rw [e1, hz]; exact ⟨j1, j1⟩
        obtain ⟨k1, k2, k3⟩ := S.no_signal (by omega) ht I (by omega) (by omega) h0 V hf hp O hl hz
        rw [e1]; exact ⟨j1, by linarith, by linarith [j1.2]⟩
      · by_cases hz : z (k + 1) f = h k f
        · rw [e1, hz]; exact ⟨j1, j1⟩
        · exact absurd ⟨hl, hp, hz⟩ (hn k (by omega) (by omega) f hf)
  exact key t I.2.1 le_rfl

/-- **What the leader saw before the first last signal of a leg**: all followers on their rows; or all followers on one height `X`,
and all but one, `o`, have one colour.  In the second case the next service starts. -/
theorem kinds {u t : ℕ} (hu : s₃ ≤ u) (ht : t < T) (I : Leg r q u t) {X : ℝ} (V : Sees H a d ρ h p v p' v' u X)
    (hn : ∀ k, u < k → k < t → ∀ g ∈ H, ¬ Last r h z p k g) {i : Fin w.1.n} (hi : i ∈ H) (hL : Last r h z p t i) :
    (∀ g ∈ H, h u g = X - ρ g) ∨
      ((∀ g ∈ H, h u g = X) ∧ ∃ o ∈ H, ∃ ρ₀, ρ o ≠ ρ₀ ∧ lam ≠ ρ₀ ∧ ∀ g ∈ H, g ≠ o → ρ g = ρ₀) := by
  have G := S.geo
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  obtain ⟨hl, h0, hz⟩ := hL
  have ut := I.2.1
  have at' := fun g (hg : g ∈ H) => (S.at_look E₁ E₂ E₃ hu ht.le I h0 V hg).1
  have dr := fun g (hg : g ∈ H) => (S.drift E₁ E₂ E₃ hu ht.le I h0 V hn hg).1
  obtain ⟨Ξ, ρ', β, e, l1, -, ⟨l3, l4⟩, l5, l6, l7, -⟩ : Lifted H ρ (h t) R lam i (z (t + 1) i) := by
    rcases S.foll t (by omega) ht i hi with ⟨hx, -⟩ | ⟨-, -, k | ⟨k, -⟩ | ⟨-, k⟩⟩
    · exact absurd hl hx
    · exact absurd k hz
    · exact absurd h0 k
    · exact k
  obtain ⟨j, hj, hji, -⟩ := S.many i i
  have dj := dr j hj
  have di := dr i hi
  have lj := l1 j hj hji
  have rj := G.row j hj
  have ri := G.row i hi
  rcases at' j hj with hjX | hjX
  · -- all others wait on `X`
    have oth : ∀ g ∈ H, g ≠ i → h u g = X ∧ ρ g = ρ j := fun g hg hgi => by
      have dg := dr g hg
      have lg := l1 g hg hgi
      rcases at' g hg with k | k
      · refine ⟨k, (S.disc g hg j hj).resolve_right fun hx => ?_⟩
        rw [k] at dg; rw [hjX] at dj
        rcases le_abs.1 hx with hx | hx <;> linarith [dg.1, dg.2, dj.1, dj.2, lg.1, lg.2, lj.1, lj.2]
      · exfalso
        rw [k] at dg; rw [hjX] at dj
        linarith [dg.1, dg.2, dj.1, dj.2, lg.1, lg.2, lj.1, lj.2]
    obtain ⟨m1, m2, m3⟩ := S.mixed i hi j hj fun g hg hgi => (oth g hg hgi).2
    have hiX : h u i = X := (at' i hi).resolve_right fun k => by
      rw [k] at di; rw [hjX] at dj
      have : 1 ≤ |ρ i - ρ j| := (S.disc i hi j hj).resolve_left m1
      have : 4 ≤ ρ i + ρ j := by rcases le_abs.1 this with h | h <;> linarith
      linarith [di.1, di.2, dj.1, dj.2, lj.1, lj.2]
    refine .inr ⟨fun g hg => ?_, i, hi, ρ j, m1, by rw [m3]; exact m1, fun g hg hgi => (oth g hg hgi).2⟩
    by_cases hgi : g = i
    · rw [hgi]; exact hiX
    · exact (oth g hg hgi).1
  · -- all are on their rows
    left
    intro g hg
    refine (at' g hg).resolve_left fun k => ?_
    have dg := dr g hg
    rw [k] at dg; rw [hjX] at dj
    have rg := G.row g hg
    by_cases hgi : g = i
    · subst hgi
      linarith [dg.1, dg.2, dj.1, dj.2, lj.1, lj.2]
    · have lg := l1 g hg hgi
      linarith [dg.1, dg.2, dj.1, dj.2, lg.1, lg.2, lj.1, lj.2]

/-- **The next service**: if the leader saw all followers on `X`, and all but `o` have one colour, then until it looks again or leaves
the middle column all heights stay within `1/4` of `X`, no signal is obeyed, and each last signal moves `o` towards the height of
another follower. -/
theorem level_leg {u t : ℕ} (hu : s₃ ≤ u) (ht : t ≤ T) (I : Leg r q u t) (h0 : p t = 0) {X : ℝ}
    (V : Sees H a d ρ h p v p' v' u X) (hX : ∀ g ∈ H, h u g = X) {o : Fin w.1.n} (ho : o ∈ H) {ρ₀ : ℝ} (o1 : ρ o ≠ ρ₀)
    (o2 : lam ≠ ρ₀) (o3 : ∀ g ∈ H, g ≠ o → ρ g = ρ₀) : ∀ k, u + 1 ≤ k → k ≤ t →
      (∀ g ∈ H, (X - 1 / 4 ≤ h k g ∧ h k g ≤ X + 1 / 4) ∧ (X - 1 / 4 ≤ z k g ∧ z k g ≤ X + 1 / 4)) ∧
      (k < T → ∀ g ∈ H, Last r h z p k g → g = o ∧ ∃ j ∈ H, j ≠ o ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z (k + 1) o = h k o + β * (h k j - h k o)) := by
  have G := S.geo
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have gap : 1 ≤ |ρ o - ρ₀| := by
    obtain ⟨j, hj, hjo, -⟩ := S.many o o
    have := (S.disc o ho j hj).resolve_left (by rw [o3 j hj hjo]; exact o1)
    rwa [o3 j hj hjo] at this
  -- one last signal
  have one : ∀ k, u + 1 ≤ k → k < T → (∀ g ∈ H, X - 1 / 4 ≤ h k g ∧ h k g ≤ X + 1 / 4) → ∀ g ∈ H, Last r h z p k g →
      g = o ∧ ∃ j ∈ H, j ≠ o ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z (k + 1) o = h k o + β * (h k j - h k o) := by
    intro k k1 k2 hk g hg ⟨hl, hp, hz⟩
    obtain ⟨Ξ, ρ', β, e, l1, ⟨j, hj, hjg, l2⟩, ⟨l3, l4⟩, l5, l6, l7, b0, b1, l8, l9⟩ : Lifted H ρ (h k) R lam g (z (k + 1) g) := by
      rcases S.foll k (by omega) k2 g hg with ⟨hx, -⟩ | ⟨-, -, k | ⟨k, -⟩ | ⟨-, k⟩⟩
      · exact absurd hl hx
      · exact absurd k hz
      · exact absurd hp k
      · exact k
    have hgo : g = o := by
      by_contra hgo
      obtain ⟨g', hg', n1, n2⟩ := S.many g o
      have a1 := l1 o ho (Ne.symm hgo)
      have a2 := l1 g' hg' n1
      rw [o3 g' hg' n2] at a2
      have b1 := hk o ho
      have b2 := hk g' hg'
      rcases le_abs.1 gap with h | h <;> linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]
    subst hgo
    rw [o3 j hj hjg] at l2
    have b1' := hk g hg
    have b2 := hk j hj
    have e' : ρ' = ρ₀ := by
      rcases l7 j hj with h | h
      · rw [h, o3 j hj hjg]
      · rw [o3 j hj hjg] at h
        exfalso
        rcases le_abs.1 h with h | h <;> linarith [b1'.1, b1'.2, b2.1, b2.2]
    have e0 : e = 0 := l9.resolve_left fun h => o2 (h.2.trans e')
    refine ⟨rfl, j, hj, hjg, β, b0, b1, ?_⟩
    rw [l8, e', e0, ← l2]; ring
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro ht'
    have b : ∀ g ∈ H, (X - 1 / 4 ≤ h (u + 1) g ∧ h (u + 1) g ≤ X + 1 / 4) ∧ (X - 1 / 4 ≤ z (u + 1) g ∧ z (u + 1) g ≤ X + 1 / 4) := by
      intro g hg
      obtain ⟨-, i2, i3⟩ := S.at_look E₁ E₂ E₃ hu ht I h0 V hg
      have i3 := abs_le.1 i3
      rw [i2]; rw [hX g hg] at i3 ⊢
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    exact ⟨b, fun hT => one (u + 1) le_rfl hT fun g hg => (b g hg).1⟩
  | succ k hk ih =>
    intro hkt
    obtain ⟨i1, i2⟩ := ih (by omega)
    have b : ∀ g ∈ H, (X - 1 / 4 ≤ h (k + 1) g ∧ h (k + 1) g ≤ X + 1 / 4) ∧ (X - 1 / 4 ≤ z (k + 1) g ∧ z (k + 1) g ≤ X + 1 / 4) := by
      intro g hg
      obtain ⟨j1, j2⟩ := i1 g hg
      rcases S.foll k (by omega) (by omega) g hg with ⟨-, β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2 | ⟨hp, Y, O⟩ | ⟨hp, -⟩⟩
      · rw [e1, e2]; exact ⟨mix_mem b0 b1 j1 j2, j2⟩
      · rw [e1, e2]; exact ⟨j1, j1⟩
      · by_cases hz : z (k + 1) g = h k g
        · rw [e1, hz]; exact ⟨j1, j1⟩
        have := (S.no_signal (by omega) ht I (by omega) (by omega) h0 V hg hp O hl hz).1
        rw [hX g hg] at this
        linarith [G.row g hg]
      · by_cases hz : z (k + 1) g = h k g
        · rw [e1, hz]; exact ⟨j1, j1⟩
        · obtain ⟨rfl, j, hj, -, β, b0, b1, e2⟩ := i2 (by omega) g hg ⟨hl, hp, hz⟩
          rw [e1, e2]; exact ⟨j1, mix_mem b0 b1 j1 (i1 j hj).1⟩
    exact ⟨b, fun hT => one (k + 1) (by omega) hT fun g hg => (b g hg).1⟩

/-- **A final phase on the way in**: if the leader saw, from off the middle column, all followers on their rows under `X`, then at the
first last signal of the leg it rests on this column, and all places and targets are within `1/4` of the rows. -/
theorem rows_end {u t : ℕ} (hu : s₃ ≤ u) (ht : t < T) (I : Leg r q u t) {X : ℝ} (V : Sees H a d ρ h p v p' v' u X)
    (hr : ∀ g ∈ H, h u g = X - ρ g) (hp : p u ≠ 0) {i : Fin w.1.n} (hi : i ∈ H) (hL : Last r h z p t i) :
    ∃ k, u < k ∧ k ≤ t ∧ p k = 0 ∧ p' k = 0 ∧ ∀ g ∈ H, (X - 1 / 4 ≤ h k g + ρ g ∧ h k g + ρ g ≤ X + 1 / 4) ∧
      (X - 1 / 4 ≤ z k g + ρ g ∧ z k g + ρ g ≤ X + 1 / 4) := by
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have hex : ∃ k, u < k ∧ k ≤ t ∧ ∃ g ∈ H, Last r h z p k g := ⟨t, I.2.1, le_rfl, i, hi, hL⟩
  obtain ⟨k1, k2, g₀, hg₀, hk⟩ := Nat.find_spec hex
  have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
  generalize Nat.find hex = k at k1 k2 hk hmin
  have I' := I.cut k1 k2
  have h0 := hk.2.1
  refine ⟨k, k1, k2, h0, ?_, fun g hg => ?_⟩
  · obtain ⟨β, b0, b1, e1, -, e3, -⟩ := S.leg (by omega) (by omega) I'
    have hs := SevenOddRest.side V.aim
    rw [h0] at e1
    rw [e3]
    have e4 : 0 = (1 - β) * p u ^ 2 + β * (p u * p' (u + 1)) := by linear_combination p u * e1
    have sq : 0 < p u ^ 2 := by positivity
    have n1 := mul_nonneg b0 hs
    have hβ : β = 1 := by
      by_contra hne
      have : 0 < 1 - β := sub_pos.2 (lt_of_le_of_ne b1 hne)
      nlinarith [mul_pos this sq]
    rw [hβ] at e1
    linarith
  · obtain ⟨⟨j1, j2⟩, j3, j4⟩ := S.drift E₁ E₂ E₃ hu (by omega) I' h0 V
      (fun j j1 j2 g hg hj => hmin j j2 ⟨j1, by omega, g, hg, hj⟩) hg
    rw [hr g hg] at j1 j2 j3 j4
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

variable {n₀ : ℕ} (hn₀ : s₃ ≤ n₀) (hS : ∀ u, n₀ ≤ u → u < T → r.Looks u q → ∃ X, Sees H a d ρ h p v p' v' u X)
  (hF : ∀ u t X, n₀ ≤ u → t < T → Leg r q u t → Sees H a d ρ h p v p' v' u X → ∀ i ∈ H, Last r h z p t i →
    ¬ ∀ g ∈ H, h u g = X - ρ g)

include hn₀ hS hF

/-- **Every last signal comes before the next service**, if none comes after a final phase on the way in. -/
theorem level {u t : ℕ} (hu : n₀ ≤ u) (ht : t < T) (I : Leg r q u t) {i : Fin w.1.n} (hi : i ∈ H) (hL : Last r h z p t i) :
    ∃ X, Sees H a d ρ h p v p' v' u X ∧ (∀ g ∈ H, h u g = X) ∧ ∃ o ∈ H, ∃ ρ₀, ρ o ≠ ρ₀ ∧ lam ≠ ρ₀ ∧ ∀ g ∈ H, g ≠ o → ρ g = ρ₀ := by
  obtain ⟨X, V⟩ := hS u hu (by have := I.2.1; omega) I.1
  have hex : ∃ k, u < k ∧ k ≤ t ∧ ∃ g ∈ H, Last r h z p k g := ⟨t, I.2.1, le_rfl, i, hi, hL⟩
  obtain ⟨k1, k2, g₀, hg₀, hk⟩ := Nat.find_spec hex
  have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
  generalize Nat.find hex = k at k1 k2 hk hmin
  have I' := I.cut k1 k2
  rcases S.kinds E₁ E₂ E₃ (by omega) (by omega) I' V (fun j j1 j2 g hg hj => hmin j j2 ⟨j1, by omega, g, hg, hj⟩) hg₀ hk with b | b
  · exact absurd b (hF u k X hu (by omega) I' V g₀ hg₀ hk)
  · exact ⟨X, V, b⟩

/-- **After a signal no last signal is obeyed.** -/
theorem calm_after {m k : ℕ} (E : r.Epoch n₀ m) (hk : m ≤ k) {f : Fin w.1.n} (hf : f ∈ H) (hs : Signal r h z p k f) :
    ∀ t, k < t → t < T → ∀ i ∈ H, ¬ Last r h z p t i := by
  have G := S.geo
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E.1
  obtain ⟨c, c1, c2, c3⟩ := look_in E q
  have obey : ∀ {k g}, s ≤ k → k < T → g ∈ H → Signal r h z p k g → ∃ Y, Obeyed H a d ρ (h k) g Y (p k) (v k) (z (k + 1) g) := by
    intro k g k1 k2 hg ⟨l1, l2, l3⟩
    rcases S.foll k k1 k2 g hg with ⟨hx, -⟩ | ⟨-, -, k | ⟨-, k⟩ | ⟨k, -⟩⟩
    · exact absurd l1 hx
    · exact absurd k l3
    · exact k
    · exact absurd k l2
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro hkt htT i hi hL
  obtain ⟨u, u1, I⟩ := Leg.exists (t := t) ⟨c, c1, by omega, c3⟩
  obtain ⟨X, V, hX, -⟩ := S.level E₁ E₂ E₃ hn₀ hS hF u1 htT I hi hL
  have h0 := hL.2.1
  have ut := I.2.1
  have hku : k < u := by
    by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with rfl | hlt
    · exact S.out (looks_same hs.1 I.1 ▸ hf)
    · obtain ⟨Y, O⟩ := obey (by omega) (by omega) hf hs
      have := (S.no_signal (by omega) htT.le I hlt hkt h0 V hf hs.2.1 O hs.1 hs.2.2).1
      rw [hX f hf] at this
      linarith [G.row f hf]
  -- the last signal before the leg
  obtain ⟨k', k1, k2, ⟨g, hg, hs'⟩, k4⟩ := last_such (P := fun k => ∃ g ∈ H, Signal r h z p k g) ⟨k, le_rfl, hku, f, hf, hs⟩
  have quiet : ∀ x, k' < x → x < u → ∀ j ∈ H, r.Looks x j → z (x + 1) j = h x j := by
    intro x x1 x2 j hj hl
    by_contra hz
    by_cases hp : p x = 0
    · exact ih x (by omega) (by omega) (by omega) j hj ⟨hl, hp, hz⟩
    · exact k4 x x1 x2 ⟨j, hj, hl, hp, hz⟩
  obtain ⟨b, b1, Ib⟩ := Leg.exists (t := k') ⟨c, c1, by omega, c3⟩
  obtain ⟨Y, O⟩ := obey (by omega) (by omega) hg hs'
  obtain ⟨X', V'⟩ := S.sees (by omega) (by omega) Ib hs'.2.1
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := S.right (by omega) (by omega) Ib V' hg hs'.2.1 O hs'.1 hs'.2.2
  have nq : ¬ r.Looks k' q := fun hq => S.out (looks_same hs'.1 hq ▸ hg)
  have eh : h (k' + 1) g = h k' g := by
    rcases S.foll k' (by omega) (by omega) g hg with ⟨hx, -⟩ | ⟨-, e, -⟩
    · exact absurd hs'.1 hx
    · exact e
  have rg := G.row g hg
  -- the others keep their heights up to `1/4`
  have oth : ∀ j ∈ H, j ≠ g → h k' j - 1 / 4 ≤ X ∧ X ≤ h k' j + 1 / 4 := by
    intro j hj hjg
    have hs := abs_le.1 ((S.fine E₁ E₂ E₃ hj k' (by omega) (by omega) b (by omega) Ib).resolve_right fun ⟨Z, _, q1, _⟩ => by
      obtain rfl := G.at_point hg o1 (G.pos j hj) (G.norm j hj) (by rw [q1.1, one_mul]) (by rw [q1.2, one_mul])
      exact hjg (G.ray hj hg one_pos zero_le_one q1 o1).2)
    have := (S.keep (u := k') (t := u) (by omega) k2.le (by omega) hj (fun x x1 x2 hl => by
      rcases x1.eq_or_lt with rfl | x1
      · exact absurd (looks_same hl hs'.1) hjg
      · exact quiet x x1 x2 j hj hl) (x := h k' j - 1 / 4) (y := h k' j + 1 / 4) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩).1
    rwa [hX j hj] at this
  -- the called one comes to its row
  have own : X' - ρ g ≤ X ∧ X ≤ X' - ρ g + 1 / 4 := by
    by_cases ho : On (a g) (d g) X' 1 (p' k') (v' k')
    · have band : ∀ x, k' + 1 ≤ x → x ≤ u → X' - ρ g ≤ z x g ∧ z x g ≤ h x g := by
        intro x hx
        induction x, hx using Nat.le_induction with
        | base => intro _; rw [eh]; exact ⟨o2, o3⟩
        | succ x hx ih' =>
          intro hxu
          obtain ⟨j1, j2⟩ := ih' (by omega)
          rcases S.foll x (by omega) (by omega) g hg with ⟨-, β, b0, b1, e1, e2⟩ | ⟨hl, e1, -⟩
          · rw [e1, e2]; exact ⟨j1, by nlinarith⟩
          · rw [quiet x (by omega) (by omega) g hg hl, e1]; exact ⟨j1.trans j2, le_rfl⟩
      have hj : ∃ j, k' + 1 ≤ j ∧ j ≤ u ∧ h j g = X' - ρ g := by
        by_contra hno
        push Not at hno
        have st : ∀ x, k' + 1 ≤ x → x ≤ u → On (a g) (d g) X' 1 (p x) (v x) ∧ On (a g) (d g) X' 1 (p' x) (v' x) ∧
            ∃ b', s ≤ b' ∧ Leg r q b' x ∧ Sees H a d ρ h p v p' v' b' X' := by
          intro x hx
          induction x, hx using Nat.le_induction with
          | base =>
            intro _
            obtain ⟨γ, -, -, g1, g2, g3, g4⟩ := S.go k' (by omega) (by omega) nq
            refine ⟨?_, by rw [g3, g4]; exact ho, b, by omega, ⟨Ib.1, by have := Ib.2.1; omega, fun j j1 j2 => ?_⟩, V'⟩
            · rw [g1, g2, o1.1, o1.2, ho.1, ho.2]; exact ⟨by ring, by ring⟩
            · rcases (Nat.lt_succ_iff.1 j2).eq_or_lt with rfl | j2
              · exact nq
              · exact Ib.2.2 j j1 j2
          | succ x hx ih' =>
            intro hxu
            obtain ⟨q1, q2, b', b2, Ib', V₁⟩ := ih' (by omega)
            by_cases hq : r.Looks x q
            · obtain ⟨V₂, q3⟩ := S.turn b2 (by omega) Ib' hq V₁ hg q1 q2 (hno x hx (by omega))
              obtain ⟨y1, y2, -⟩ := S.look x (by omega) (by omega) hq
              exact ⟨by rw [y1, y2]; exact q1, q3, x, by omega, ⟨hq, x.lt_succ_self, fun j j1 j2 => by omega⟩, V₂⟩
            · obtain ⟨γ, -, -, g1, g2, g3, g4⟩ := S.go x (by omega) (by omega) hq
              refine ⟨?_, by rw [g3, g4]; exact q2, b', b2, ⟨Ib'.1, by have := Ib'.2.1; omega, fun j j1 j2 => ?_⟩, V₁⟩
              · rw [g1, g2, q1.1, q1.2, q2.1, q2.2]; exact ⟨by ring, by ring⟩
              · rcases (Nat.lt_succ_iff.1 j2).eq_or_lt with rfl | j2
                · exact hq
                · exact Ib'.2.2 j j1 j2
        obtain ⟨q1, q2, b', b2, Ib', V₁⟩ := st u (by omega) le_rfl
        obtain ⟨-, q3⟩ := S.turn b2 (by omega) Ib' I.1 V₁ hg q1 q2 (hno u (by omega) le_rfl)
        obtain ⟨y1, y2, -⟩ := S.look u (by omega) (by omega) I.1
        exact S.on_off hg (S.stands (u := u + 1) (by omega) ut htT.le (fun j j1 j2 => I.2.2 j (by omega) j2)
          (by rw [y1, y2]; exact q1) q3).1 h0
      obtain ⟨j, j1, j2, j3⟩ := hj
      obtain ⟨j4, j5⟩ := band j j1 j2
      have := (S.keep (u := j) (t := u) (by omega) j2 (by omega) hg (fun x x1 x2 hl => quiet x (by omega) x2 g hg hl)
        (x := X' - ρ g) (y := X' - ρ g) ⟨j3.ge, j3.le⟩ ⟨j4, j5.trans j3.le⟩).1
      rw [hX g hg] at this
      exact ⟨this.1, by linarith [this.2]⟩
    · have hr := o6.resolve_left ho
      have lu := S.low_up E₁ (by omega) (by omega) Ib V' hg o1 ho hr
      have := (S.keep (u := k' + 1) (t := u) (by omega) k2 (by omega) hg (fun x x1 x2 hl => quiet x (by omega) x2 g hg hl)
        (x := X' - ρ g) (y := X' - ρ g + 1 / 4) (by rw [eh]; exact ⟨o2.trans o3, lu⟩) ⟨o2, o3.trans lu⟩).1
      rwa [hX g hg] at this
  refine S.not_level (ρ g) fun j hj => ?_
  by_cases hjg : j = g
  · rw [hjg]
  obtain ⟨j1, j2⟩ := oth j hj hjg
  refine (S.disc j hj g hg).resolve_right fun hx => ?_
  rcases o5 j hj hjg with k | k
  · linarith [own.1, own.2]
  · rcases le_abs.1 hx with hx | hx <;> linarith [own.1, own.2]

/-- **Without signals last signals stop**, four epochs later. -/
theorem calm_before {m m₁ m₂ m₃ t : ℕ} (E : r.Epoch n₀ m) (F₁ : r.Epoch m m₁) (F₂ : r.Epoch m₁ m₂) (F₃ : r.Epoch m₂ m₃)
    (h3 : m₃ ≤ t) (htT : t < T) (hno : ∀ k, m ≤ k → k < t → ∀ g ∈ H, ¬ Signal r h z p k g) : ∀ i ∈ H, ¬ Last r h z p t i := by
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E.1
  have y1 := F₁.1
  have y2 := F₂.1
  have y3 := F₃.1
  intro i hi hL
  obtain ⟨c, c1, c2, c3⟩ := look_in E q
  obtain ⟨c', c1', c2', c3'⟩ := look_in F₃ q
  obtain ⟨u, u1, I⟩ := Leg.exists (t := t) ⟨c', c1', by omega, c3'⟩
  have ut := I.2.1
  obtain ⟨X, V, hX, o, ho, ρ₀, o1, o2, o3⟩ := S.level E₁ E₂ E₃ hn₀ hS hF (by omega) htT I hi hL
  -- every last signal is for `o`
  have at' : ∀ k g, m ≤ k → k < T → g ∈ H → Last r h z p k g → g = o ∧ ∃ j ∈ H, j ≠ o ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧
      z (k + 1) o = h k o + β * (h k j - h k o) := by
    intro k g k1 k2 hg hk
    obtain ⟨b, b1, Ib⟩ := Leg.exists (t := k) ⟨c, c1, by omega, c3⟩
    obtain ⟨X', V', hX', o', ho', ρ', q1, q2, q3⟩ := S.level E₁ E₂ E₃ hn₀ hS hF b1 k2 Ib hg hk
    obtain ⟨rfl, hj⟩ := (S.level_leg E₁ E₂ E₃ (by omega) k2.le Ib hk.2.1 V' hX' ho' q1 q2 q3 k Ib.2.1 le_rfl).2 k2 g hg hk
    have : g = o := by
      by_contra hne
      obtain ⟨j, hj, n1, n2⟩ := S.many o g
      exact q1 ((o3 g hg hne).trans ((o3 j hj n1).symm.trans (q3 j hj n2)))
    subst this
    exact ⟨rfl, hj⟩
  have calm : ∀ j ∈ H, j ≠ o → ∀ k, m ≤ k → k < t → r.Looks k j → z (k + 1) j = h k j := by
    intro j hj hjo k k1 k2 hl
    by_contra hz
    by_cases hp : p k = 0
    · exact hjo (at' k j k1 (by omega) hj ⟨hl, hp, hz⟩).1
    · exact hno k k1 k2 j hj ⟨hl, hp, hz⟩
  -- so the others stand on `X`
  have std : ∀ j ∈ H, j ≠ o → ∀ k, m₁ ≤ k → k ≤ t → h k j = X := by
    intro j hj hjo
    have rest := SevenSeenOver.settle (P := fun k => z k j = h k j) F₁ j (T := t) (by omega) (fun k k1 k2 hP => by
      rcases S.foll k (by omega) (by omega) j hj with ⟨hl, β, -, -, e1, e2⟩ | ⟨hl, e1, -⟩
      · have := hP.resolve_right hl
        show z (k + 1) j = h (k + 1) j
        rw [e1, e2, this]; ring
      · show z (k + 1) j = h (k + 1) j
        rw [calm j hj hjo k k1 k2 hl, e1])
    have con : ∀ k, m₁ ≤ k → k ≤ t → h k j = h m₁ j := fun k k1 k2 => by
      have := (S.keep (by omega) k1 (by omega) hj (fun x x1 x2 hl => calm j hj hjo x (by omega) (by omega) hl)
        ⟨le_rfl, le_rfl⟩ ⟨(rest m₁ le_rfl (by omega)).ge, (rest m₁ le_rfl (by omega)).le⟩).1
      exact le_antisymm this.2 this.1
    intro k k1 k2
    rw [con k k1 k2, ← con u (by omega) (by omega), hX j hj]
  -- and `o` rests on `X` at the last *Look* of the leader
  obtain ⟨c₀, d1, d2, d3⟩ := look_in F₂ o
  obtain ⟨k, k1, k2, k3, k4⟩ := last_such (P := fun k => r.Looks k o) (k := u) ⟨c₀, d1, by omega, d3⟩
  have wait : ∀ x, k + 1 ≤ x → x ≤ u → z x o = z (k + 1) o ∧ ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ h x o = h k o + γ * (z (k + 1) o - h k o) := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base =>
      intro _
      rcases S.foll k (by omega) (by omega) o ho with ⟨hl, -⟩ | ⟨-, e1, -⟩
      · exact absurd k3 hl
      · exact ⟨rfl, 0, le_rfl, zero_le_one, by rw [e1]; ring⟩
    | succ x hx ih =>
      intro hxu
      obtain ⟨j1, γ, g0, g1, j2⟩ := ih (by omega)
      rcases S.foll x (by omega) (by omega) o ho with ⟨-, β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
      · refine ⟨e2.trans j1, γ + β * (1 - γ), by nlinarith, by nlinarith, ?_⟩
        rw [e1, j1, j2]; ring
      · exact absurd hl (k4 x (by omega) (by omega))
  have zX : z u o = X := by
    obtain ⟨j1, γ, g0, g1, j2⟩ := wait u k2 le_rfl
    rw [hX o ho] at j2
    rw [j1]
    by_cases hz : z (k + 1) o = h k o
    · rw [hz] at j2 ⊢; linarith
    have hp : p k = 0 := by
      by_contra hp
      exact hno k (by omega) (by omega) o ho ⟨k3, hp, hz⟩
    obtain ⟨-, j, hj, hjo, β, b0, b1, e⟩ := at' k o (by omega) (by omega) ho ⟨k3, hp, hz⟩
    rw [std j hj hjo k k1 (by omega)] at e
    rw [e] at j2 ⊢
    have h1 : (X - h k o) * (1 - γ * β) = 0 := by linear_combination j2
    rcases mul_eq_zero.1 h1 with h1 | h1
    · linear_combination (β - 1) * h1
    · have : β = 1 := le_antisymm b1 (by nlinarith)
      rw [this]; ring
  have stay : ∀ k, u ≤ k → k ≤ t → h k o = X ∧ z k o = X := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact ⟨hX o ho, zX⟩
    | succ k hk ih =>
      intro hkt
      obtain ⟨j1, j2⟩ := ih (by omega)
      rcases S.foll k (by omega) (by omega) o ho with ⟨-, β, -, -, e1, e2⟩ | ⟨hl, e1, -⟩
      · rw [e1, e2, j1, j2]; exact ⟨by ring, rfl⟩
      · refine ⟨e1.trans j1, ?_⟩
        by_contra hz
        rw [← j1] at hz
        have hp : p k = 0 := by
          by_contra hp
          exact hno k (by omega) (by omega) o ho ⟨hl, hp, hz⟩
        obtain ⟨-, j, hj, hjo, β, -, -, e⟩ := at' k o (by omega) (by omega) ho ⟨hl, hp, hz⟩
        rw [std j hj hjo k (by omega) (by omega), j1] at e
        exact hz (by rw [e, j1]; ring)
  obtain ⟨rfl, j, hj, hjo, β, -, -, e⟩ := at' t i (by omega) htT hi hL
  rw [std j hj hjo t (by omega) le_rfl, (stay t ut.le le_rfl).1] at e
  exact hL.2.2 (by rw [e, (stay t ut.le le_rfl).1]; ring)

end Trek
end numbers

/-! ## The runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l : Fin w.1.n} {s T : ℕ}

/-- **What one last signal leaves behind.**  The leader is on the middle column.  The other followers read `Ξ`: each is at most `1/4`
below its row, and those that are not on it have one colour and one distance to the middle column.  The follower `i` that obeys is at
most `1/4` below the row of some colour `a`, which need not be its own, and so is its new target, which is at most `1/4` away. -/
theorem leaves (P : Part r α c e l s T) {t : ℕ} (h1 : s ≤ t) (h2 : t < T) {i : Fin w.1.n} (hL : LastSignal r α c t i) :
    (plc r α c t l).1 = 0 ∧ i ≠ l ∧ ∃ Ξ, ∃ a ∈ palette w.1.col, Reads w.1.col (plc r α c t) l i Ξ ∧
      (Ξ - 1 / 4 ≤ (plc r α c t i).2 + rk (palette w.1.col) a + 1 / 2 ∧ (plc r α c t i).2 + rk (palette w.1.col) a + 1 / 2 ≤ Ξ) ∧
      (Ξ - 1 / 4 ≤ (tgt r α c (t + 1) i).2 + rk (palette w.1.col) a + 1 / 2 ∧
        (tgt r α c (t + 1) i).2 + rk (palette w.1.col) a + 1 / 2 ≤ Ξ) ∧
      |(tgt r α c (t + 1) i).2 - (plc r α c t i).2| ≤ 1 / 4 := by
  have D := P.solo
  have h := P.team h1 h2.le
  obtain ⟨hif, hm, hb⟩ := hL
  have hp0 : (plc r α c t l).1 = 0 := hb 0 l (D.lead t)
  have hil : i ≠ l := (foll_ne h D.odd (D.lead t)).1 hif
  obtain ⟨-, -, hT⟩ := D.look hm.1
  refine ⟨hp0, hil, ?_⟩
  rcases SevenSeenOdd.foll_look h D.odd D.n7 (D.lead t) hp0 hil hT with ⟨hz, -⟩ | ⟨Ξ, a, ha, hR, hM, ⟨hz, -⟩ | ⟨x, β, b0, b1, hz, -, hx⟩⟩
  · exact absurd hz hm.2
  · exact absurd hz hm.2
  have hx' : x = -(1 / 4) ∨ x = 0 := hx.imp And.left And.left
  have e1 : (tgt r α c (t + 1) i).2 = (plc r α c t i).2 + β * (Ξ + x - ((plc r α c t i).2 + rk (palette w.1.col) a + 1 / 2)) := by
    rw [hz]
  have m := mix_mem b0 b1 hM (A := Ξ - 1 / 4) (B := Ξ) (q := Ξ + x) (by rcases hx' with rfl | rfl <;> constructor <;> linarith)
  refine ⟨Ξ, a, ha, hR, hM, ⟨by linarith [m.1], by linarith [m.2]⟩, ?_⟩
  rw [abs_le]
  constructor <;> linarith [m.1, m.2, hM.1, hM.2]

/-- **On every leg some other follower keeps its height**: for each leg of the leader from its *Look* at `a` to the time `t`, at which it
is off the middle column, and each follower `f`, some follower other than `f` has at `t` the height that it had at `a`. -/
def Kept (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (s T : ℕ) : Prop :=
  ∀ a t, s ≤ a → a < t → t ≤ T → r.Looks a l → (∀ u, a < u → u < t → ¬ r.Looks u l) → (plc r α c t l).1 ≠ 0 →
    ∀ f, f ≠ l → ∃ k, k ≠ l ∧ k ≠ f ∧ (plc r α c t k).2 = (plc r α c a k).2

theorem Kept.mono {s' T' : ℕ} (K : Kept r α c l s T) (h : s ≤ s') (h' : T' ≤ T) : Kept r α c l s' T' :=
  fun a t a1 a2 a3 => K a t (h.trans a1) a2 (a3.trans h')

/-- **The same at two kinds of events only**, weaker than `Kept`: some follower other than `f` has the height that it had at the last
*Look* of the leader, at `a`, whenever `f` moves on a signal at `t`; and whenever the leader looks at `t` while it holds the signal of `f`
under a reading `X` of its *Look* at `a`, and `f` is not on its row. -/
def KeptSome (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (s T : ℕ) : Prop :=
  (∀ a t f, s ≤ a → t < T → Leg r l a t → (plc r α c t l).1 ≠ 0 → f ≠ l → Moves r α c t f →
    ∃ k, k ≠ l ∧ k ≠ f ∧ (plc r α c t k).2 = (plc r α c a k).2) ∧
  ∀ a t f X, s ≤ a → t < T → Leg r l a t → (plc r α c t l).1 ≠ 0 → f ≠ l → r.Looks t l →
    (∀ j, j ≠ l → (plc r α c a j).2 = X ∨ (plc r α c a j).2 = rowOf w.1.col X j ∨
      (rowOf w.1.col X j < (plc r α c a j).2 ∧ (plc r α c a j).2 < X)) →
    plc r α c t l = signalFor w.1.col (plc r α c t) 0 X f → tgt r α c t l = plc r α c t l → (plc r α c t f).2 ≠ rowOf w.1.col X f →
    ∃ k, k ≠ l ∧ k ≠ f ∧ (plc r α c t k).2 = (plc r α c a k).2

theorem Kept.some (K : Kept r α c l s T) : KeptSome r α c l s T :=
  ⟨fun a t f h1 h2 I hp hf _ => K a t h1 I.2.1 h2.le I.1 I.2.2 hp f hf,
    fun a t f _ h1 h2 I hp hf _ _ _ _ _ => K a t h1 I.2.1 h2.le I.1 I.2.2 hp f hf⟩

/-- **The events of a stretch are those of `Trek`**, if some other follower keeps its height at the events of `KeptSome`. -/
theorem trek_some (P : Part r α c e l s T) (hsT : s ≤ T) (K : KeptSome r α c l s T) :
    Trek r (halfOf (plc r α c s) 0) l (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col)
      (far (plc r α c s) 0) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2) (fun t => (plc r α c t l).1 - 0)
      (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - 0) (fun t => (tgt r α c t l).2)
      ((palette w.1.col).card + 1 / 2) (below w.1.col l) s T := by
  have D := P.solo
  have h₀ := P.team le_rfl hsT
  have ne : ∀ g ∈ halfOf (plc r α c s) 0, g ≠ l := fun g hg => (foll_ne h₀ D.odd (D.lead s)).1 (mem_half.1 hg).1
  have me : ∀ g, g ≠ l → g ∈ halfOf (plc r α c s) 0 := fun g hg => P.mem le_rfl hsT hg
  have rank : ∀ {x y : ℕ}, (x : ℝ) + 1 / 2 = y + 1 / 2 ∨ 1 ≤ |((x : ℝ) + 1 / 2) - (y + 1 / 2)| := fun {x y} => by
    rcases Nat.lt_trichotomy x y with h | h | h
    · right
      have : (x : ℝ) + 1 ≤ y := by exact_mod_cast h
      exact le_abs.2 (.inr (by linarith))
    · exact .inl (by rw [h])
    · right
      have : (y : ℝ) + 1 ≤ x := by exact_mod_cast h
      exact le_abs.2 (.inl (by linarith))
  have same : ∀ {i j : Fin w.1.n}, below w.1.col i = below w.1.col j → w.1.col i = w.1.col j := fun {i j} h => by
    unfold below at h
    have h' : ((rk (palette w.1.col) (w.1.col i) : ℕ) : ℝ) = rk (palette w.1.col) (w.1.col j) := by linarith
    exact rk_inj (mem_palette w.1.col i) (mem_palette w.1.col j) (by exact_mod_cast h')
  refine ⟨P.geo hsT, fun hm => h₀.not_foll (D.lead s) (mem_half.1 hm).1, fun g hg => sigA_ne h₀ D.odd (mem_half.1 hg).1,
    fun g _ g' _ => rank, fun i hi j hj hall => ?_, fun i j => ?_, fun t h1 h2 hl => ?_, fun t h1 h2 hl => ?_,
    fun t h1 h2 g hg => ?_, fun u t h1 h2 I hp f hf hl hz => ?_, fun u t X h1 h2 I hl V f hf o o' hr => ?_⟩
  · have hc : ∀ g, g ≠ l → g ≠ i → w.1.col g = w.1.col j := fun g hg hgi => same (hall g (me g hg) hgi)
    have hil := ne i hi
    obtain ⟨k, hk, ek⟩ := h₀.twice l
    have cij : w.1.col i ≠ w.1.col j := fun hij => by
      have all : ∀ g, w.1.col g = w.1.col j := fun g => by
        have foll : ∀ g, g ≠ l → w.1.col g = w.1.col j := fun g hg => by
          by_cases hgi : g = i
          · rw [hgi]; exact hij
          · exact hc g hg hgi
        by_cases hg : g = l
        · rw [hg, ← ek]; exact foll k hk
        · exact foll g hg
      obtain ⟨x, y, hxy⟩ := h₀.two
      exact hxy ((all x).trans (all y).symm)
    have cl : w.1.col l = w.1.col i := by
      by_cases hki : k = i
      · rw [← ek, hki]
      · exfalso
        obtain ⟨k', hk', ek'⟩ := h₀.twice i
        by_cases hkl : k' = l
        · rw [hkl, ← ek, hc k hk hki] at ek'; exact cij ek'.symm
        · rw [hc k' hkl hk'] at ek'; exact cij ek'.symm
    refine ⟨fun h => cij (same h), ?_, by unfold below; rw [cl]⟩
    have : (palette w.1.col).card ≤ 2 := by
      refine (Finset.card_le_card (t := {w.1.col i, w.1.col j}) fun x hx => ?_).trans Finset.card_le_two
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hgi : g = i
      · exact .inl (by rw [hgi])
      by_cases hgl : g = l
      · exact .inl (by rw [hgl, cl])
      · exact .inr (hc g hgl hgi)
    have : ((palette w.1.col).card : ℝ) ≤ 2 := by exact_mod_cast this
    linarith
  · obtain ⟨g, g1, g2, -, g3⟩ := SevenSeenOdd.spare h₀ D.odd (D.lead s) D.n7 (fun k => k = j) i
      fun k k' _ _ _ _ a b => by rw [a, b]
    exact ⟨g, me g g1, g2, g3⟩
  · obtain ⟨-, x2, -⟩ := D.look hl
    refine ⟨by simp only [x2], by simp only [x2], fun g hg => ⟨by simp only [x2], ?_⟩, ?_⟩
    · obtain ⟨-, -, -, -, x3⟩ := (D.team.one t g).resolve_right fun h => ne g hg (looks_same h hl)
      simp only [x3]
    by_cases hv : (plc r α c t l).1 ≠ 0 ∨ ¬ SeesFinal r α c t l
    · exact .inr (P.see h1 h2 hl hv)
    · push Not at hv
      obtain ⟨hx, hF⟩ := hv
      have := mid_target P h1 h2 hl hx hF
      exact .inl ⟨by simp only [hx, sub_zero], by simp only [this, sub_zero]⟩
  · obtain ⟨β, b0, b1, x1, x2⟩ := (D.team.one t l).resolve_right hl
    refine ⟨β, b0, b1, ?_, ?_, by simp only [x2], by simp only [x2]⟩
    · simp only [x1]; unfold partWay; simp only; ring
    · simp only [x1]; unfold partWay; simp only
  · by_cases hl : r.Looks t g
    · obtain ⟨-, x2, hT⟩ := D.look hl
      refine .inr ⟨hl, by simp only [x2], ?_⟩
      by_cases hm : tgt r α c (t + 1) g = plc r α c t g
      · exact .inl (by simp only [hm])
      right
      by_cases hp : (plc r α c t l).1 = 0
      · right
        refine ⟨by simp only [hp, sub_zero], ?_⟩
        have h := P.team h1 h2.le
        rcases SevenSeenOdd.foll_look h D.odd D.n7 (D.lead t) hp (ne g hg) hT with ⟨hz, -⟩ | ⟨Ξ, a, ha, hR, hM, ⟨hz, -⟩ | ⟨x, β, b0, b1, hz, -, hx⟩⟩
        · exact absurd hz hm
        · exact absurd hz hm
        have elev : ∀ j, lev w.1.col (plc r α c t) j = (plc r α c t j).2 + below w.1.col j := fun j => by unfold lev below; ring
        obtain ⟨j₁, j1, j2, -, j3⟩ := hR.spare h D.odd (D.lead t) D.n7
        have k1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos ha
        have k2 : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le (palette w.1.col) a
        refine ⟨Ξ, rk (palette w.1.col) a + 1 / 2, β, x, fun j hj hjg => ?_, ⟨j₁, me j₁ j1, j2, by rw [← elev]; exact j3⟩,
          ⟨by linarith [hM.1], by linarith [hM.2]⟩, by linarith, by linarith, fun j _ => rank, b0, b1, ?_, ?_⟩
        · have := hR.1 j (ne j hj) hjg
          rwa [elev] at this
        · simp only [hz]; ring
        · rcases hx with ⟨hx, hw, -⟩ | ⟨hx, -⟩
          · exact .inl ⟨hx, by unfold below; rw [hw.1]⟩
          · exact .inr hx
      · left
        obtain ⟨Y, O⟩ := P.obeyed h1 h2 (ne g hg) ⟨hl, hm⟩ hp
        exact ⟨by simpa using hp, Y, O⟩
    · obtain ⟨β, b0, b1, x1, x2⟩ := (D.team.one t g).resolve_right hl
      refine .inl ⟨hl, β, b0, b1, ?_, by simp only [x2]⟩
      simp only [x1]; unfold partWay; simp only
  · obtain ⟨k, k1, k2, k3⟩ := K.1 u t f h1 h2 I (by simpa using hp) (ne f hf) ⟨hl, fun h => hz (by simp only [h])⟩
    exact ⟨k, me k k1, k2, k3⟩
  · have ut := I.2.1
    have hfl := ne f hf
    have hp : (plc r α c t l).1 ≠ 0 := fun h0 => by
      have h1' := o.1
      beta_reduce at h1'
      rw [h0, sub_zero, one_mul] at h1'
      exact sigA_ne h₀ D.odd (mem_half.1 hf).1 h1'.symm
    have q1 := (P.on_at (show s ≤ t by omega) h2.le hfl).1 o
    have q2 := (P.on_at (show s ≤ t by omega) h2.le hfl).1 o'
    obtain ⟨k, k1, k2, k3⟩ := K.2 u t f X h1 h2 I hp hfl hl (fun j hj => by
      rcases V.fit j (me j hj) with h | h | ⟨h3, h4, -⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨h3, h4⟩)) q1 (q2.trans q1.symm) hr
    exact ⟨k, me k k1, k2, k3⟩

/-- **The events of a stretch are those of `Trek`**, if on every leg some other follower keeps its height. -/
theorem trek (P : Part r α c e l s T) (hsT : s ≤ T) (K : Kept r α c l s T) :
    Trek r (halfOf (plc r α c s) 0) l (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col)
      (far (plc r α c s) 0) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2) (fun t => (plc r α c t l).1 - 0)
      (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - 0) (fun t => (tgt r α c t l).2)
      ((palette w.1.col).card + 1 / 2) (below w.1.col l) s T :=
  trek_some P hsT K.some

/-- **Every long move is held**, three epochs after the start, with any number of last signals: if the target of `f` is more than `1/4`
away from its place, the leader is at the signal point for the true colour of `f`, place and target. -/
theorem held_of_some (P : Part r α c e l s T) (K : KeptSome r α c l s T) {m t : ℕ} (hE : r.EpochsBetween 3 s m) (h1 : m ≤ t) (h2 : t ≤ T)
    {f : Fin w.1.n} (hf : f ≠ l) (hp : 1 / 4 < |(tgt r α c t f).2 - (plc r α c t f).2|) :
    ∃ Ξ, SevenOddLate.Held r α c l f Ξ t ∧ rowOf w.1.col Ξ f ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ (plc r α c t f).2 := by
  have sm := epochs_le hE
  obtain ⟨s₁, E₁, hE, -⟩ := split_epoch hE
  obtain ⟨s₂, E₂, hE, -⟩ := split_epoch hE
  obtain ⟨s₃, E₃, -, l3⟩ := split_epoch hE
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have S := trek_some P (by omega) K
  obtain ⟨k, k1, k2, k3⟩ := look_in E₂ l
  obtain ⟨u, u1, I⟩ := Leg.exists (t := t) ⟨k, k1, by omega, k3⟩
  obtain ⟨X, -, o1, o2, o3, o4⟩ := (S.fine E₁ E₂ E₃ (P.mem (by omega) h2 hf) t (by omega) h2 u u1 I).resolve_left (not_le.2 hp)
  exact ⟨X, ⟨(P.on_at (by omega) h2 hf).1 o1, (P.on_at (by omega) h2 hf).1 o2⟩, o3, o4⟩

/-- `held_of_some` under `Kept`. -/
theorem held_of_kept (P : Part r α c e l s T) (K : Kept r α c l s T) {m t : ℕ} (hE : r.EpochsBetween 3 s m) (h1 : m ≤ t) (h2 : t ≤ T)
    {f : Fin w.1.n} (hf : f ≠ l) (hp : 1 / 4 < |(tgt r α c t f).2 - (plc r α c t f).2|) :
    ∃ Ξ, SevenOddLate.Held r α c l f Ξ t ∧ rowOf w.1.col Ξ f ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ (plc r α c t f).2 :=
  held_of_some P K.some hE h1 h2 hf hp

/-- So no move is long while the leader is on the middle column, in particular at a last signal. -/
theorem small_of_some (P : Part r α c e l s T) (K : KeptSome r α c l s T) {m t : ℕ} (hE : r.EpochsBetween 3 s m) (h1 : m ≤ t)
    (h2 : t ≤ T) (h0 : (plc r α c t l).1 = 0) {f : Fin w.1.n} (hf : f ≠ l) : |(tgt r α c t f).2 - (plc r α c t f).2| ≤ 1 / 4 := by
  have sm := epochs_le hE
  by_contra hp
  obtain ⟨Ξ, ⟨i1, -⟩, -⟩ := held_of_some P K hE h1 h2 hf (not_le.1 hp)
  have := ((P.on_at (sm.trans h1) h2 hf).2 i1).1
  rw [h0, sub_zero, one_mul] at this
  exact sigA_ne (P.team le_rfl (by omega)) P.solo.odd (mem_half.1 (P.mem (sm.trans h1) h2 hf)).1 this.symm

/-- `small_of_some` under `Kept`. -/
theorem small_of_kept (P : Part r α c e l s T) (K : Kept r α c l s T) {m t : ℕ} (hE : r.EpochsBetween 3 s m) (h1 : m ≤ t) (h2 : t ≤ T)
    (h0 : (plc r α c t l).1 = 0) {f : Fin w.1.n} (hf : f ≠ l) : |(tgt r α c t f).2 - (plc r α c t f).2| ≤ 1 / 4 :=
  small_of_some P K.some hE h1 h2 h0 hf

/-- **The band, from places near the rows**: if at the time `s` all levels of places and targets are within `1/4` of `Ξ₀`, they stay
between `Ξ₀ - 1/2` and `Ξ₀ + 1/4`, as long as the leader stays on the middle column and sees only final phases. -/
theorem band_near (M : SevenSeenOdd.Mid r α c e l s T) {Ξ₀ : ℝ} (hsT : s ≤ T) (near : ∀ j, j ≠ l →
    (Ξ₀ - 1 / 4 ≤ L r α c s j ∧ L r α c s j ≤ Ξ₀ + 1 / 4) ∧ (Ξ₀ - 1 / 4 ≤ G r α c s j ∧ G r α c s j ≤ Ξ₀ + 1 / 4)) :
    ∀ t, s ≤ t → t ≤ T → ∀ j, j ≠ l →
      ((Ξ₀ - 1 / 2 ≤ L r α c t j ∧ L r α c t j ≤ Ξ₀ + 1 / 4) ∧ (Ξ₀ - 1 / 2 ≤ G r α c t j ∧ G r α c t j ≤ Ξ₀ + 1 / 4)) ∧
      (¬ Front w.1.col (plc r α c s) l j → Ξ₀ - 1 / 4 ≤ L r α c t j ∧ Ξ₀ - 1 / 4 ≤ G r α c t j) := by
  have D := M.solo
  refine SevenSeen.Team.keeps (s := s) (fun t h1 h2 hP j hj => ?_) le_rfl fun j hj => ?_
  · obtain ⟨⟨a1, a2⟩, a3⟩ := hP j hj
    by_cases hl : r.Looks t j
    swap
    · rcases go D t j with ⟨β, b0, b1, x1, x2⟩ | ⟨hl', -⟩
      · rw [x1, x2]
        exact ⟨⟨mix_mem b0 b1 a1 a2, a2⟩, fun h => ⟨(mix_mem b0 b1 ⟨(a3 h).1, a1.2⟩ ⟨(a3 h).2, a2.2⟩).1, (a3 h).2⟩⟩
      · exact absurd hl' hl
    have x2 : L r α c (t + 1) j = L r α c t j := by unfold L; rw [(D.look hl).2.1]
    rw [x2]
    rcases M.read h1 h2 hj hl with ⟨hz, -⟩ | ⟨Ξ, M', hR, -, -, hTr⟩
    · rw [hz]; exact ⟨⟨a1, a1⟩, fun h => ⟨(a3 h).1, (a3 h).1⟩⟩
    obtain ⟨j₁, q1, q2, q3, -⟩ := SevenSeenOdd.spare (M.team le_rfl hsT) D.odd (D.lead s) D.n7 (fun _ => False) j
      fun _ _ _ _ _ _ h => h.elim
    obtain ⟨j₂, q5, q6, q7, q8⟩ := M.spare_at h1 h2.le hR
    have g1 := ((hP j₁ q1).2 q3).1
    have g2 : L r α c t j₁ ≤ Ξ := (hR.1 j₁ q1 q2).2
    have g3 := (hP j₂ q5).1.1.2
    have hTr := hTr ⟨by linarith [a1.1], by linarith [a1.2]⟩
    refine ⟨⟨a1, ?_⟩, fun h => ⟨(a3 h).1, ((a3 h).1).trans (M.true_up (fun hf => h
      (M.front h1 h2.le le_rfl hsT hj hf)) hTr).1⟩⟩
    obtain ⟨-, hb, ⟨h, -⟩ | ⟨x, β, b0, b1, h, -, hd⟩⟩ := hTr
    · rw [h]; exact a1
    · rw [h]
      have : x = -(1 / 4) ∨ x = 0 := hd.imp And.left And.left
      refine mix_mem b0 b1 a1 ?_
      rcases this with rfl | rfl <;> constructor <;> linarith
  · obtain ⟨⟨b1, b2⟩, b3, b4⟩ := near j hj
    exact ⟨⟨⟨by linarith, b2⟩, by linarith, b4⟩, fun _ => ⟨b1, b3⟩⟩

/-- **From places near the rows on the leader sees only final phases**, if it is on the middle column, place and target. -/
theorem mid_of_near (P : Part r α c e l s T) (h0 : (plc r α c s l).1 = 0 ∧ (tgt r α c s l).1 = 0) {Ξ₀ : ℝ}
    (near : ∀ j, j ≠ l → (Ξ₀ - 1 / 4 ≤ L r α c s j ∧ L r α c s j ≤ Ξ₀ + 1 / 4) ∧
      (Ξ₀ - 1 / 4 ≤ G r α c s j ∧ G r α c s j ≤ Ξ₀ + 1 / 4)) : ∀ u, s ≤ u → u ≤ T → SevenSeenOdd.Mid r α c e l s u := by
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
        have b1 := (band_near M hu near u hu le_rfl j hj).1.1.2
        have b2 := (band_near M hu near u hu le_rfl k hk).1.1.1
        have b3 : L r α c u j ≤ L r α c u k + 3 / 4 := by linarith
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

/-- Epochs may be counted from an earlier time. -/
theorem earlier {k m m' T : ℕ} (h : r.EpochsBetween k m T) (hm : m' ≤ m) : r.EpochsBetween k m' T := by
  cases k with
  | zero => exact hm.trans h
  | succ k =>
    obtain ⟨u, ⟨h1, h2⟩, h3⟩ := h
    refine ⟨u, ⟨hm.trans h1, fun i => ?_⟩, h3⟩
    obtain ⟨a, b, q1, q2⟩ := h2 i
    exact ⟨a, b, hm.trans q1, q2⟩

/-- **Fifteen epochs with `KeptSome` end the start**, within `69 · size` more epochs.  Services, final phases, homecomings and last
signals come in any order and any number, and nothing is asked of the legs after the fifteen epochs. -/
theorem over_of_some (P : Part r α c e l s T) (hr : EAdmitted (axesAt δ) w.1 r)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {m : ℕ} (hE₀ : r.EpochsBetween 15 s m) (K : KeptSome r α c l s m)
    (hE : r.EpochsBetween (69 * SevenStartEnds.size δ w.1) m T) : ∃ u ≤ T, Over r α c u := by
  have D := P.solo
  have mT := epochs_le hE
  have sm := epochs_le hE₀
  obtain ⟨m₃, hE₀, E₈⟩ := epochs_add 7 (b := 8) hE₀
  have m3 := epochs_le E₈
  have h3 := hE₀
  obtain ⟨s₁, E₁, hE₀, -⟩ := split_epoch hE₀
  obtain ⟨s₂, E₂, hE₀, -⟩ := split_epoch hE₀
  obtain ⟨n₀, E₃, hE₀, -⟩ := split_epoch hE₀
  obtain ⟨m₀, E₄, hE₀, -⟩ := split_epoch hE₀
  obtain ⟨m₁, F₁, hE₀, -⟩ := split_epoch hE₀
  obtain ⟨m₂, F₂, hE₀, -⟩ := split_epoch hE₀
  obtain ⟨m₃', F₃, -, l3⟩ := split_epoch hE₀
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E₄.1
  have y1 := F₁.1
  have y2 := F₂.1
  have y3 := F₃.1
  have E33 : r.EpochsBetween 3 s n₀ := ⟨s₁, E₁, s₂, E₂, n₀, E₃, le_refl n₀⟩
  have P' : Part r α c e l s m := P.mono le_rfl mT
  have S := trek_some P' sm K
  have h₀ := P.team le_rfl (show s ≤ T by omega)
  have ne : ∀ g ∈ halfOf (plc r α c s) 0, g ≠ l := fun g hg => (foll_ne h₀ D.odd (D.lead s)).1 (mem_half.1 hg).1
  have fin : ∀ {t₀}, t₀ ≤ m → (∀ t, t₀ ≤ t → t < T → r.Looks t l → SeesFinal r α c t l) → s ≤ t₀ → ∃ u ≤ T, Over r α c u :=
    fun h1 h2 h3 => over_of_raw hr hF ⟨D, fun t a b => P.near t (by omega) b, fun t a b hl => .inr (h2 t (by omega) b hl)⟩
      (earlier (epochs_fewer hE (by omega)) h1)
  by_cases hQ : ∃ u, n₀ ≤ u ∧ u < m ∧ r.Looks u l ∧ SeesFinal r α c u l ∧ (plc r α c u l).1 = 0
  · obtain ⟨u, u1, u2, u3, u4, u5⟩ := hQ
    exact fin u2.le (fun t a b hl => P.final_of_quiet (by omega)
      ⟨u3, u4, u5, fun j hj => small_of_some P' K E33 u1 u2.le u5 hj⟩ a b hl) (by omega)
  push Not at hQ
  have hS : ∀ u, n₀ ≤ u → u < m → r.Looks u l → ∃ X, Trek.Sees (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0)
      (sigD w.1.col (plc r α c s) 0) (below w.1.col) (fun t g => (plc r α c t g).2) (fun t => (plc r α c t l).1 - 0)
      (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - 0) (fun t => (tgt r α c t l).2) u X := fun u u1 u2 hl =>
    P'.see (by omega) u2 hl (by
      by_contra hx
      push Not at hx
      exact hQ u u1 u2 hl hx.2 hx.1)
  by_cases hB : ∃ u t X, n₀ ≤ u ∧ t < m ∧ Leg r l u t ∧ Trek.Sees (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0)
      (sigD w.1.col (plc r α c s) 0) (below w.1.col) (fun t g => (plc r α c t g).2) (fun t => (plc r α c t l).1 - 0)
      (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - 0) (fun t => (tgt r α c t l).2) u X ∧
      (∃ i ∈ halfOf (plc r α c s) 0, Trek.Last r (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2)
        (fun t => (plc r α c t l).1 - 0) t i) ∧ ∀ g ∈ halfOf (plc r α c s) 0, (plc r α c u g).2 = X - below w.1.col g
  · obtain ⟨u, t, X, u1, u2, I, V, ⟨i, hi, hL⟩, hrow⟩ := hB
    have ut := I.2.1
    have hp : (plc r α c u l).1 ≠ 0 := fun h0 => by
      have hv : (plc r α c u l).2 = X := by
        rcases V.aim with ⟨g, hg, σ, -, -, -, o1, -⟩ | ⟨-, k2, -⟩
        · have h3 : (plc r α c u l).1 - 0 = σ * sigA w.1.col (plc r α c s) 0 g := o1.1
          have h4 : (plc r α c u l).2 = _ := o1.2
          rw [h0, sub_zero] at h3
          have : σ = 0 := (mul_eq_zero.1 h3.symm).resolve_right (S.off g hg)
          rw [h4, this]; ring
        · beta_reduce at k2
          rw [h0, sub_zero, abs_zero] at k2
          rw [k2]; ring
      refine hQ u u1 (by omega) I.1 (final_ray (P.team (show s ≤ u by omega) (by omega)) D.odd (D.lead u) (Ξ := X) (f := i) (σ := 0)
        (fun j hj => hrow j (P.mem le_rfl (by omega) hj)) (ne i hi) le_rfl zero_le_one ?_) h0
      unfold onWay
      exact Prod.ext (by simp only [h0]; ring) (by simp only [hv]; ring)
    obtain ⟨k, k1, k2, k3, k4, k5⟩ := S.rows_end E₁ E₂ E₃ u1 u2 I V hrow (by simpa using hp) hi hL
    have M := mid_of_near (P.mono (show s ≤ k by omega) le_rfl) ⟨by simpa using k3, by simpa using k4⟩ (Ξ₀ := X) (fun j hj => by
      have := k5 j (P.mem le_rfl (by omega) hj)
      unfold L G lev
      unfold below at this
      exact ⟨⟨by linarith [this.1.1], by linarith [this.1.2]⟩, by linarith [this.2.1], by linarith [this.2.2]⟩) T (by omega) le_rfl
    exact fin (t₀ := k) (by omega) (fun t a b hl => M.view t a b hl) (by omega)
  have hF' := fun u t X (a1 : n₀ ≤ u) (a2 : t < m) a3 a4 i hi hL hrow => hB ⟨u, t, X, a1, a2, a3, a4, ⟨i, hi, hL⟩, hrow⟩
  refine over_of_part (P.mono (show s ≤ m₃ by omega) le_rfl) hr hF E₈ (fun t t1 t2 g hg => ?_) hE
  obtain ⟨hgf, ⟨hl, hne⟩, hb⟩ := hg
  have h := P.team (show s ≤ t by omega) (show t ≤ T by omega)
  have hgl : g ≠ l := (foll_ne h D.odd (D.lead t)).1 hgf
  have gH := P.mem le_rfl (show s ≤ T by omega) hgl
  have hx : (tgt r α c (t + 1) g).2 ≠ (plc r α c t g).2 := fun h3 => by
    refine hne (Prod.ext ?_ h3)
    have hc : Settle.Cells (tgt r α c (t + 1)) e := fun j => ((D.team.stay (t + 1)).2 j).2
    have hi := inner_of h hgf
    rw [Settle.inner_at D.team.n5 hc (Settle.same_inner D.team.n5 (D.team.cells t) hc hi),
      Settle.inner_at D.team.n5 (D.team.cells t) hi]
  have hL : Trek.Last r (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2) (fun t => (plc r α c t l).1 - 0) t g :=
    ⟨hl, by simp only [hb 0 l (D.lead t), sub_zero], hx⟩
  by_cases hs : ∃ k, m₀ ≤ k ∧ k < t ∧ ∃ f ∈ halfOf (plc r α c s) 0, Trek.Signal r (fun t g => (plc r α c t g).2)
      (fun t g => (tgt r α c t g).2) (fun t => (plc r α c t l).1 - 0) k f
  · obtain ⟨k, k1, k2, f, hf, hk⟩ := hs
    exact S.calm_after E₁ E₂ E₃ le_rfl hS hF' E₄ k1 hf hk t k2 t2 g gH hL
  · push Not at hs
    exact S.calm_before E₁ E₂ E₃ le_rfl hS hF' E₄ F₁ F₂ F₃ (by omega) t2 (fun k k1 k2 f hf => hs k k1 k2 f hf) g gH hL

/-- **Fifteen epochs in which every leg keeps some height end the start**, within `69 · size` more epochs: `over_of_some` under `Kept`. -/
theorem over_of_kept (P : Part r α c e l s T) (hr : EAdmitted (axesAt δ) w.1 r)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {m : ℕ} (hE₀ : r.EpochsBetween 15 s m) (K : Kept r α c l s m)
    (hE : r.EpochsBetween (69 * SevenStartEnds.size δ w.1) m T) : ∃ u ≤ T, Over r α c u :=
  over_of_some P hr hF hE₀ K.some hE

/-- **A bounded number of last signals ends the start**: if last signals are obeyed at no more than `N` times of the first
`8 (N + 1)` epochs, the start is over within `69 · size` more epochs. -/
theorem over_of_few (hr : EAdmitted (axesAt δ) w.1 r) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {m : ℕ}
    (hE : r.EpochsBetween (69 * SevenStartEnds.size δ w.1) m T) : ∀ (N s : ℕ), Part r α c e l s T →
      r.EpochsBetween (8 * (N + 1)) s m →
      (∀ Q : Finset ℕ, (∀ t ∈ Q, s ≤ t ∧ t < m ∧ ∃ g, LastSignal r α c t g) → Q.card ≤ N) → ∃ u ≤ T, Over r α c u := by
  intro N
  induction N with
  | zero =>
    intro s P hE₀ hQ
    refine over_of_part P hr hF hE₀ (fun t h1 h2 g hg => ?_) hE
    have := hQ {t} fun x hx => by rw [Finset.mem_singleton.1 hx]; exact ⟨h1, h2, g, hg⟩
    simp at this
  | succ N ih =>
    intro s P hE₀ hQ
    obtain ⟨s', A, B⟩ := epochs_add 8 (b := 8 * (N + 1)) (epochs_fewer hE₀ (by omega))
    have a1 := epochs_le A
    have a2 := epochs_le B
    have a3 := epochs_le hE
    by_cases hx : ∃ t, s ≤ t ∧ t < s' ∧ ∃ g, LastSignal r α c t g
    · obtain ⟨t, t1, t2, g, hg⟩ := hx
      refine ih s' (P.mono a1 le_rfl) B fun Q hq => ?_
      have hn : t ∉ Q := fun h => by have := (hq t h).1; omega
      have := hQ (insert t Q) fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨t1, by omega, g, hg⟩
        · obtain ⟨b1, b2, b3⟩ := hq x hx
          exact ⟨by omega, b2, b3⟩
      rw [Finset.card_insert_of_notMem hn] at this
      omega
    · push Not at hx
      refine over_of_part P hr hF A (fun t h1 h2 g hg => hx t h1 h2 g hg) ?_
      exact earlier hE (by omega)

end runs

/-! ## The statements for all runs -/

/-- **A bounded number of last signals**, for all runs: the conclusion of `SevenSeen.InsideEnds` for odd `n ≥ 7`, if last signals are
obeyed at no more than `N` times of the first `8 (N + 1)` epochs.  The constant does not depend on `N`.  With `N = 0` this is
`SevenOddRest.over_of_calm`. -/
theorem inside_of_few : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 7 ≤ w.1.n → Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ N s m T, r.EpochsBetween (8 * (N + 1)) s m →
    r.EpochsBetween (C * SevenStartEnds.size δ w.1) m T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    (∀ Q : Finset ℕ, (∀ t ∈ Q, s ≤ t ∧ t < m ∧ ∃ g, LastSignal r α c t g) → Q.card ≤ N) → ∃ u ≤ T, Over r α c u := by
  refine ⟨69, fun δ hδ w hn ho h2 r hr α c hF N s m T hE₀ hE ⟨hS, hI⟩ hQ => ?_⟩
  obtain ⟨e, l, D⟩ := solo_of hδ hr hn ho h2 hF
  exact over_of_few hr hF hE N s (part_of D hS hI) hE₀ hQ

/-- **Any number of last signals**, for all runs: the conclusion of `SevenSeen.InsideEnds` for odd `n ≥ 7`, if on every leg of the
first fifteen epochs some other follower keeps its height. -/
theorem inside_of_kept : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 7 ≤ w.1.n → Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween 15 s m →
    r.EpochsBetween (C * SevenStartEnds.size δ w.1) m T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    (∀ l, Leads (plc r α c s) 0 l → Kept r α c l s m) → ∃ u ≤ T, Over r α c u := by
  refine ⟨69, fun δ hδ w hn ho h2 r hr α c hF s m T hE₀ hE ⟨hS, hI⟩ hK => ?_⟩
  obtain ⟨e, l, D⟩ := solo_of hδ hr hn ho h2 hF
  exact over_of_kept (part_of D hS hI) hr hF hE₀ (hK l (D.lead s)) hE

/-- **`SevenSeen.InsideEnds` for odd `n ≥ 7`**, STATED ONLY. -/
def OddInside : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 7 ≤ w.1.n → Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) → ∃ u ≤ T, Over r α c u

/-- **What is left of it**, STATED ONLY, OPEN: the start is over in time, or some fifteen epochs in a row have only legs on which some
other follower keeps its height. -/
def LateKept : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 7 ≤ w.1.n → Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  (∃ u ≤ T, Over r α c u) ∨
    ∃ a m, s ≤ a ∧ m ≤ T ∧ r.EpochsBetween 15 a m ∧ ∀ l, Leads (plc r α c a) 0 l → Kept r α c l a m

/-- **The odd part of `InsideEnds` is the same as `LateKept`.** -/
theorem oddInside_iff : OddInside ↔ LateKept := by
  refine ⟨fun ⟨C, h⟩ => ⟨C, fun δ hδ w hn ho h2 r hr α c hF s T hE hS =>
    .inl (h δ hδ w hn ho h2 r hr α c hF s T hE hS)⟩, fun ⟨C, h⟩ => ⟨C + 69, fun δ hδ w hn ho h2 r hr α c hF s T hE hS => ?_⟩⟩
  rw [add_mul] at hE
  obtain ⟨v, E₁, E₂⟩ := epochs_add _ hE
  have vT := epochs_le E₂
  rcases h δ hδ w hn ho h2 r hr α c hF s v E₁ ⟨fun l t a b => hS.1 l t a (b.trans_le vT), fun t a b => hS.2 t a (b.trans vT)⟩ with
    ⟨u, hu, hO⟩ | ⟨a, m, sa, mv, E, K⟩
  · exact ⟨u, hu.trans vT, hO⟩
  · obtain ⟨e, l, D⟩ := solo_of hδ hr hn ho h2 hF
    exact over_of_kept ((part_of D hS.1 hS.2).mono sa le_rfl) hr hF E (K l (D.lead a)) (earlier E₂ mv)

/-- `SevenSeen.InsideEnds` contains `LateKept`. -/
theorem lateKept_of (h : SevenSeen.InsideEnds) : LateKept := by
  obtain ⟨C, h⟩ := h
  exact oddInside_iff.1 ⟨C, fun δ hδ w hn _ h2 r hr α c hF s T hE hS => h δ hδ w (by omega) h2 r hr α c hF s T hE hS⟩

end SevenOddLasts

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
