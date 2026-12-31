module

public import MobilityMatters.Survey.Separation.Async.SevenRiseTogether

@[expose] public section

/-!
# Seventh revision for `separation/async`: signals on a leg from the middle column, and `n = 7`, odd `n ≥ 7`

Hub task 7312, which continues 7281 (`Async/SevenRiseTogether.lean`), items 1 to 3 of its list.  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final
phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113),
never the printed one.  Nothing here says anything about the printed program, and no survey row is booked.

## Setting

`Part r α c e l s T`: for odd `n ≥ 7` the leader `l` stays near the middle column from `s` to `T`.  A *leg* `Leg r l u t` starts with the
*Look* of the leader at `u` and has no further one before `t`.  A leg may start **on** the middle column (`SevenKeptLegs.FromMid`): this is
the normal start of a service.  `Async/SevenRiseTogether.lean` had to exclude signals on such legs, and had the exit `Few` for `n = 7`.

* `TurnedSignal`: a follower moves on a signal, and every other follower has another height than at the start of the leg.  Unlike
  `SevenRiseTogether.Turned` it does not ask where the leg starts.
* `TurnedLook`: the same at a *Look* of the leader that holds the signal of a follower which is not yet on its row.
* `Clean m t`: neither of the two happens from `m` to `t`.

## Status

| statement | status | hypotheses |
| --- | --- | --- |
| `flow`: the events of a part of a run in numbers, with the exact rows of each last signal | PROVED | `Part` |
| `Flow.column`: a leg that leaves the middle column | PROVED | `Flow`, `KeepS`, `KeepL` (no turned event before) |
| `Flow.no_rise`, `Flow.no_fall`: four followers neither rise nor fall together on a leg | PROVED | as named there |
| `from_mid`: what a signal on a leg from the middle column needs before it, and that it is right (item 1) | PROVED | `Part`, `Clean` |
| `uses_up`: a turned signal needs an earlier turned signal or turned *Look* | PROVED | `Part`, leg five epochs after `s` |
| `uses_up_seven`: the same for `SevenRiseTogether.Turned`, `n = 7` included, without the exit `Few` (item 2) | PROVED | the same |
| `never_again`, `right_for_ever`: after a window without turned event no signal is turned, all are right | PROVED | `Part`, `Clean` |
| `block_holds`: each block of six epochs before a turned signal holds a turned event | PROVED | `Part` |
| a late window without turned event exists (item 3) | NOT PROVED, not stated | |
| a bound on the number of signals on legs from the middle column | NOT PROVED, not stated | |

No open `Prop` of other files is used, neither as a hypothesis nor as a result.

## Why

Let a signal be turned at `t`, on a leg from `u`, with no turned event before it.  All followers but one have changed their heights.  Every
move that was pending at `u` is held by the leader, or it comes from a last signal, or from a signal given while its follower was seen on
its row (`Src`).  So at least four followers rise by at most `1/4`, or fall by at most `1/4`.

*Rise* (`Flow.no_rise`).  Each riser obeyed a last signal before `u`, and a last signal reads exact rows: of any three other followers one
is exactly on its row.  With at least six followers this leaves no room for four risers.

*Fall* (`Flow.no_fall`).  The latest source among the four is a last signal (`Flow.late_source`), so the leader was on the middle column and
left it at some `e ≤ u`.  Then somebody waits at the reading, for otherwise the leader had seen a final phase (`Flow.wait`), and the other
followers that fall wait on the same height and have one colour.  All of them but the earliest obeyed last signals too.  A last signal
sends a follower down only with the colour of the leader, and of this colour only the at most two callers.

## Search before the proof

A search in exact arithmetic (`n = 5, 7, 9`; C++ outside the library, posted on the task) is evidence and no part of any proof.  In idle
runs there were 39,411 signals, 19,837 of them on legs from the middle column, in epochs 0 to 15, and no turned event.  From planted
pending moves turned signals occur, but only in epoch 0.  So signals on legs from the middle column do not stop, and it is the turned
event, not such a leg, that has to be excluded.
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

namespace SevenMidLegs

open SevenSpan (plc tgt)
open SevenNoSink (Moves looks_same)
open SevenSeenInside (lev)
open SevenSeenOdd (foll_ne mix_mem two_abs Reads)
open SevenSeenService (On Obeyed LastSignal SeesFinal halfOf mem_half sigA sigD below far)
open SevenSeenService.Sys (look_in)
open SevenOddLate (Part Held)
open SevenOddRest (last_such final_ray mid_target)
open SevenOddLasts (Leg Lifted Kept trek)
open SevenKeptLegs (Track Fits Misread FromMid track fits_of)

/-! ## The events as numbers, with the exact rows of a last signal -/

section numbers

/-- **What a last signal of `g` says**, in numbers.  `g` reads `Ξ` and takes a row of depth `ρ'` for its own.  All others are at most
`1/4` below their rows under `Ξ`, and of any three others one is exactly on its row.  If the target `z'` is below the place, then `ρ'` is
the depth `lam` of the row of the leader, and `g` is in the set `Fr` of the callers if this is also its own depth. -/
def Told {N : ℕ} (H Fr : Finset (Fin N)) (ρ h : Fin N → ℝ) (R lam : ℝ) (g : Fin N) (z' : ℝ) : Prop :=
  ∃ Ξ ρ' : ℝ, (∀ j ∈ H, j ≠ g → Ξ - 1 / 4 ≤ h j + ρ j ∧ h j + ρ j ≤ Ξ) ∧
    (∀ K ⊆ H, g ∉ K → 2 < K.card → ∃ j ∈ K, h j + ρ j = Ξ) ∧ (Ξ - 1 / 4 ≤ h g + ρ' ∧ h g + ρ' ≤ Ξ) ∧ 3 / 2 ≤ ρ' ∧ ρ' ≤ R ∧
    (∀ j ∈ H, ρ' = ρ j ∨ 1 ≤ |ρ' - ρ j|) ∧ (∀ i ∈ H, ∀ j ∈ H, ρ i + ρ j - ρ' ≤ -(1 / 4) ∨ 1 / 2 ≤ ρ i + ρ j - ρ') ∧
    (Ξ - 1 / 4 - ρ' ≤ z' ∧ z' ≤ Ξ - ρ') ∧ (z' < h g → ρ' = lam ∧ (ρ' = ρ g → g ∈ Fr))

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {H Fr : Finset (Fin w.1.n)} {q : Fin w.1.n}
  {a d ρ κ : Fin w.1.n → ℝ} {h z : ℕ → Fin w.1.n → ℝ} {p v p' v' : ℕ → ℝ} {R lam : ℝ} {s T : ℕ}

/-- **The events of the leader `q` and its followers `H`** from `s` to `T`: `SevenKeptLegs.Track`, with at least six followers, the
exact rows of each last signal (`told`), and somebody that waits at the reading whenever the leader is sent off the middle column. -/
structure Flow (r : SepERun (axesAt δ) program w.1 w.junk) (H Fr : Finset (Fin w.1.n)) (q : Fin w.1.n) (a d ρ κ : Fin w.1.n → ℝ)
    (h z : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (R lam : ℝ) (s T : ℕ) : Prop where
  trk : Track r H q a d ρ κ h z p v p' v' R lam s T
  off : ∀ g ∈ H, a g ≠ 0
  disc : ∀ g ∈ H, ∀ g' ∈ H, ρ g = ρ g' ∨ 1 ≤ |ρ g - ρ g'|
  mixed : ∀ i ∈ H, ∀ j ∈ H, (∀ g ∈ H, g ≠ i → ρ g = ρ j) → ρ i ≠ ρ j ∧ R ≤ 5 / 2 ∧ lam = ρ i
  big : 6 ≤ H.card
  few : Fr.card ≤ 2
  told : ∀ t, s ≤ t → t < T → ∀ g ∈ H, r.Looks t g → z (t + 1) g ≠ h t g → p t = 0 → Told H Fr ρ (h t) R lam g (z (t + 1) g)
  wait : ∀ u, s ≤ u → u < T → r.Looks u q → p u = 0 → p' (u + 1) ≠ 0 → ∀ X, Track.Sees H a d ρ κ h p v p' v' u X → ∃ g ∈ H, h u g = X

/-- **No turned signal** from `m` to `t`: whenever a follower `f` moves on a signal, another one has its height of the last *Look* of
the leader. -/
def KeepS (r : SepERun (axesAt δ) program w.1 w.junk) (H : Finset (Fin w.1.n)) (q : Fin w.1.n) (h z : ℕ → Fin w.1.n → ℝ) (p : ℕ → ℝ)
    (m t : ℕ) : Prop :=
  ∀ u k, m ≤ k → k < t → Leg r q u k → ∀ f ∈ H, r.Looks k f → z (k + 1) f ≠ h k f → p k ≠ 0 → ∃ c ∈ H, c ≠ f ∧ h k c = h u c

/-- **No turned *Look*** from `m` to `t`: the same whenever the leader looks while it holds the signal of `f`. -/
def KeepL (r : SepERun (axesAt δ) program w.1 w.junk) (H : Finset (Fin w.1.n)) (q : Fin w.1.n) (a d ρ κ : Fin w.1.n → ℝ)
    (h : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (m t : ℕ) : Prop :=
  ∀ u k X, m ≤ k → k < t → Leg r q u k → r.Looks k q → ∀ f ∈ H, Track.Sees H a d ρ κ h p v p' v' u X →
    On (a f) (d f) X 1 (p k) (v k) → On (a f) (d f) X 1 (p' k) (v' k) → h k f ≠ X - ρ f → ∃ c ∈ H, c ≠ f ∧ h k c = h u c

/-- **Where a pending move down of `j` comes from**, if no leader holds it: its last *Look* at `k` obeyed a last signal, or a signal that
was given while `j` was seen on its row. -/
def Src (r : SepERun (axesAt δ) program w.1 w.junk) (H : Finset (Fin w.1.n)) (ρ : Fin w.1.n → ℝ) (h z : ℕ → Fin w.1.n → ℝ) (p : ℕ → ℝ)
    (k τ : ℕ) (j : Fin w.1.n) : Prop :=
  r.Looks k j ∧ (∀ i, k < i → i < τ → ¬ r.Looks i j) ∧ ((p k = 0 ∧ z (k + 1) j ≠ h k j) ∨ (p k ≠ 0 ∧ ∃ X,
    (∀ g ∈ H, g ≠ j → h k g = X ∨ h k g = X - ρ g) ∧ X - ρ j ≤ z (k + 1) j ∧ z (k + 1) j ≤ h k j ∧ h k j ≤ X - ρ j + 1 / 4))

/-- **The kinds of pending moves** of `j` at the time `τ`: not down; held by the leader; or `Src`. -/
def Kind (r : SepERun (axesAt δ) program w.1 w.junk) (H : Finset (Fin w.1.n)) (q : Fin w.1.n) (a d ρ κ : Fin w.1.n → ℝ)
    (h z : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (s₁ s₂ τ : ℕ) (j : Fin w.1.n) : Prop :=
  h τ j ≤ z τ j ∨ (∀ u, s₁ ≤ u → Leg r q u τ → ∃ X, Track.Sees H a d ρ κ h p v p' v' u X ∧ On (a j) (d j) X 1 (p τ) (v τ) ∧
    On (a j) (d j) X 1 (p' τ) (v' τ) ∧ X - ρ j ≤ z τ j) ∨ ∃ k, s₂ ≤ k ∧ k < τ ∧ Src r H ρ h z p k τ j

theorem Told.small {N : ℕ} {H Fr : Finset (Fin N)} {ρ h : Fin N → ℝ} {R lam z' : ℝ} {g : Fin N} (I : Told H Fr ρ h R lam g z') :
    h g - 1 / 4 ≤ z' ∧ z' ≤ h g + 1 / 4 := by
  obtain ⟨Ξ, ρ', -, -, ⟨i1, i2⟩, -, -, -, -, ⟨i3, i4⟩, -⟩ := I
  constructor <;> linarith

namespace Flow

variable (F : Flow r H Fr q a d ρ κ h z p v p' v' R lam s T)

include F

theorem on_off {f : Fin w.1.n} (hf : f ∈ H) {X x y : ℝ} (o : On (a f) (d f) X 1 x y) : x ≠ 0 := by
  rw [o.1, one_mul]; exact F.off f hf

theorem not_q {f : Fin w.1.n} (hf : f ∈ H) {k : ℕ} (h1 : r.Looks k f) (h2 : r.Looks k q) : False :=
  F.trk.out (looks_same h1 h2 ▸ hf)

/-- A leader whose place is its target stays there until its next *Look*. -/
theorem stands {u t : ℕ} {A D X : ℝ} (hu : s ≤ u) (ut : u ≤ t) (ht : t ≤ T) (hn : ∀ k, u ≤ k → k < t → ¬ r.Looks k q)
    (h1 : On A D X 1 (p u) (v u)) (h2 : On A D X 1 (p' u) (v' u)) : On A D X 1 (p t) (v t) ∧ On A D X 1 (p' t) (v' t) := by
  obtain ⟨β, -, -, e1, e2, e3, e4⟩ := F.trk.seg hu ut ht hn
  rw [e1, e2, e3, e4, h1.1, h1.2, h2.1, h2.2]
  exact ⟨⟨by ring, by ring⟩, rfl, rfl⟩

/-- At a signal point a *Look* has one reading. -/
theorem same_reading {u : ℕ} {X X₀ : ℝ} (V : Track.Sees H a d ρ κ h p v p' v' u X) (V₀ : Track.Sees H a d ρ κ h p v p' v' u X₀)
    {j : Fin w.1.n} (hj : j ∈ H) (o : On (a j) (d j) X₀ 1 (p u) (v u)) : X₀ = X := by
  have G := F.trk.geo
  have o1 : p u = a j := by rw [o.1, one_mul]
  have o2 : v u = X₀ - d j := by rw [o.2, one_mul]
  obtain ⟨c1, c2⟩ := V.see.aim.circle G (G.pos j hj) (G.norm j hj) o1 o2
  obtain ⟨c, hc, hcj⟩ := G.other j
  have hρ := G.row c hc
  rcases V.see.fit c hc with h1 | h1 | ⟨-, -, h1⟩
  · rcases V₀.see.fit c hc with h2 | h2 | ⟨-, -, h2⟩
    · linarith
    · linarith
    · exact absurd (G.ray hc hj one_pos zero_le_one h2 o).2 hcj
  · rcases V₀.see.fit c hc with h2 | h2 | ⟨-, -, h2⟩
    · linarith
    · linarith
    · exact absurd (G.ray hc hj one_pos zero_le_one h2 o).2 hcj
  · exact G.at_point hc h1 (G.pos j hj) (G.norm j hj) o1 o2

/-- **A signal that is not turned is right.** -/
theorem right {u k : ℕ} (hu : s ≤ u) (hk : k < T) (I : Leg r q u k) {X : ℝ} (V : Track.Sees H a d ρ κ h p v p' v' u X) {f : Fin w.1.n}
    {Y x : ℝ} (O : Obeyed H a d ρ (h k) f Y (p k) (v k) x) (hK : ∃ c ∈ H, c ≠ f ∧ h k c = h u c) :
    On (a f) (d f) X 1 (p k) (v k) ∧ X - ρ f ≤ x ∧ x ≤ h k f ∧ (∀ g ∈ H, g ≠ f → h k g = X ∨ h k g = X - ρ g) ∧
      (On (a f) (d f) X 1 (p' k) (v' k) ∨ h u f = X - ρ f) := by
  obtain ⟨β, b0, b1, e1, e2, e3, e4⟩ := F.trk.leg hu hk.le I
  obtain ⟨c, hc, hcf, hr⟩ := hK
  have O' := O
  rw [e1, e2] at O'
  obtain rfl := V.see.kept F.trk.geo b0 b1 O' hc hcf hr
  obtain ⟨g1, g2, g3, g4⟩ := V.see.right F.trk.geo b0 b1 O'
  obtain ⟨-, -, -, -, -, -, -, ho, -⟩ := O
  exact ⟨by rw [e1, e2]; exact g1, g2, g3, ho, by rw [e3, e4]; exact g4⟩

/-- A follower seen on its row is at most `1/4` above it at a signal for it, if the target of the leader is not this signal point. -/
theorem low_up {u₀ u k : ℕ} (E : r.Epoch s u₀) (hu : u₀ ≤ u) (hk : k ≤ T) (I : Leg r q u k) {X : ℝ}
    (V : Track.Sees H a d ρ κ h p v p' v' u X) {f : Fin w.1.n} (hf : f ∈ H) (o : On (a f) (d f) X 1 (p k) (v k))
    (no : ¬ On (a f) (d f) X 1 (p' k) (v' k)) (hr : h u f = X - ρ f) : h k f ≤ X - ρ f + 1 / 4 := by
  have G := F.trk.geo
  have e0 := E.1
  have uk := I.2.1
  have hp := F.on_off hf o
  by_cases h0 : p u = 0
  · exfalso
    obtain ⟨β, b0, b1, e1, e2, e3, e4⟩ := F.trk.leg (by omega) hk I
    rcases V.see.aim with ⟨g, hg, x, x', ⟨x0, x1⟩, ⟨y0, y1⟩, o1, o2⟩ | ⟨-, k2, -, -, k5⟩
    · have hx := mix_mem b0 b1 ⟨x0, x1⟩ ⟨y0, y1⟩
      have o3 : On (a g) (d g) X (x + β * (x' - x)) (p k) (v k) :=
        ⟨by rw [e1, o1.1, o2.1]; ring, by rw [e2, o1.2, o2.2]; ring⟩
      obtain ⟨es, rfl⟩ := G.ray hf hg one_pos hx.1 o o3
      have x00 : x = 0 := (mul_eq_zero.1 (o1.1.symm.trans h0)).resolve_right (F.off f hf)
      subst x00
      have : x' = 1 := by nlinarith
      subst this
      exact no (by rw [e3, e4]; exact o2)
    · have := G.pos f hf
      have o2 := o.2
      rw [e2, k2, k5] at o2
      nlinarith [mul_nonneg (sub_nonneg.2 b1) (abs_nonneg (p u)), mul_nonneg b0 (abs_nonneg (p' (u + 1)))]
  · have := F.trk.up E (by omega) u hu (by omega) f hf
    exact (F.trk.cap (by omega) uk.le hk (fun j j1 j2 => F.trk.off (by omega) hk I h0 hp j1 j2.le) hf
      (B := X - ρ f + 1 / 4) (by linarith) (by linarith)).1

/-- **A *Look* at a held signal, not turned**: the reading stays, and so does the leader, unless `f` is on its row. -/
theorem turn {u t : ℕ} (hu : s ≤ u) (ht : t < T) (I : Leg r q u t) (hq : r.Looks t q) {X : ℝ}
    (V : Track.Sees H a d ρ κ h p v p' v' u X) {f : Fin w.1.n} (hf : f ∈ H) (o : On (a f) (d f) X 1 (p t) (v t))
    (hn : h t f ≠ X - ρ f) (hK : ∃ c ∈ H, c ≠ f ∧ h t c = h u c) :
    Track.Sees H a d ρ κ h p v p' v' t X ∧ On (a f) (d f) X 1 (p' (t + 1)) (v' (t + 1)) := by
  have G := F.trk.geo
  have hp := F.on_off hf o
  obtain ⟨X', V'⟩ := (F.trk.look t (by have := I.2.1; omega) ht hq).2.2.2.resolve_left fun h => hp h.1
  obtain ⟨k, hk, hkf, hr⟩ := hK
  obtain ⟨β, b0, b1, e1, e2, -⟩ := F.trk.leg hu ht.le I
  have fit : h t k = X ∨ h t k = X - ρ k := by
    rw [hr]
    rcases V.see.fit k hk with h | h | ⟨h1, -, h3⟩
    · exact .inl h
    · exact .inr h
    · exfalso
      have h4 := V.see.stay k hk h3 h1.ne'
      have : On (a k) (d k) X 1 (p t) (v t) := ⟨by rw [e1, h3.1, h4.1]; ring, by rw [e2, h3.2, h4.2]; ring⟩
      exact hkf (G.ray hk hf one_pos zero_le_one this o).2
  obtain ⟨c1, c2⟩ := V'.see.aim.circle G (Y := X) (G.pos f hf) (G.norm f hf) (by rw [o.1, one_mul]) (by rw [o.2, one_mul])
  have hρ := G.row k hk
  have e : X' = X := by
    rcases V'.see.fit k hk with h2 | h2 | ⟨-, -, h4⟩
    · rcases fit with h1 | h1 <;> linarith
    · rcases fit with h1 | h1 <;> linarith
    · exact G.at_point hf o (G.pos k hk) (G.norm k hk) (by rw [h4.1, one_mul]) (by rw [h4.2, one_mul])
  subst e
  exact ⟨V', V'.see.stay f hf o hn⟩

/-- **After three epochs every pending move is of one of the three kinds**, as long as there was no turned signal and no turned
*Look*. -/
theorem kinds {s₁ s₂ s₃ t : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (ht : t ≤ T)
    (hS : KeepS r H q h z p s₂ t) (hL : KeepL r H q a d ρ κ h p v p' v' s₂ t) {j : Fin w.1.n} (hj : j ∈ H) :
    ∀ τ, s₃ ≤ τ → τ ≤ t → Kind r H q a d ρ κ h z p v p' v' s₁ s₂ τ j := by
  intro τ h1 h2
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  refine SevenSeenOver.settle (P := fun τ => Kind r H q a d ρ κ h z p v p' v' s₁ s₂ τ j) E₃ j (by omega)
    (fun τ t1 t2 hP => ?_) τ h1 h2
  have S := F.trk
  obtain ⟨k₀, k1, k2, k3⟩ := look_in E₂ q
  by_cases hq : r.Looks τ q
  · have hP := hP.resolve_right fun hl => F.not_q hj hl hq
    obtain ⟨u₀, u1, I₀⟩ := Leg.exists (t := τ) ⟨k₀, k1, by omega, k3⟩
    obtain ⟨y1, y2, y3, -⟩ := S.look τ (by omega) (by omega) hq
    obtain ⟨y3, y4⟩ := y3 j hj
    rcases hP with hs | hs | ⟨k, k1, k2, a1, a2, a3⟩
    · left; rw [y3, y4]; exact hs
    · obtain ⟨X, V, o1, o2, o3⟩ := hs u₀ u1 I₀
      by_cases hx : h τ j = X - ρ j
      · left; rw [y3, y4, hx]; exact o3
      · obtain ⟨V', o5⟩ := F.turn (by omega) (by omega) I₀ hq V hj o1 hx (hL u₀ τ X t1 t2 I₀ hq j hj V o1 o2 hx)
        refine .inr (.inl fun u _ I => ?_)
        obtain rfl : u = τ := by
          by_contra hne
          have := I.2.1
          exact I.2.2 τ (by omega) τ.lt_succ_self hq
        exact ⟨X, V', by rw [y1, y2]; exact o1, o5, by rw [y4]; exact o3⟩
    · refine .inr (.inr ⟨k, k1, by omega, a1, fun i i1 i2 => ?_, a3⟩)
      rcases (Nat.lt_succ_iff.1 i2).eq_or_lt with rfl | i2
      · exact fun hl => F.not_q hj hl hq
      · exact a2 i i1 i2
  · obtain ⟨γ, c0, c1, g1, g2, g3, g4⟩ := S.go τ (by omega) (by omega) hq
    have cut : ∀ {u}, Leg r q u (τ + 1) → Leg r q u τ := fun {u} I => by
      have hut : u ≠ τ := fun h => hq (h ▸ I.1)
      have := I.2.1
      exact I.cut (by omega) τ.le_succ
    rcases S.foll τ (by omega) (by omega) j hj with ⟨hl, β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2⟩
    · rcases hP.resolve_right hl with hs | hs | ⟨k, k1, k2, a1, a2, a3⟩
      · left; rw [e1, e2]; nlinarith
      · refine .inr (.inl fun u hu I => ?_)
        obtain ⟨X, V, o1, o2, o3⟩ := hs u hu (cut I)
        refine ⟨X, V, ?_, by rw [g3, g4]; exact o2, by rw [e2]; exact o3⟩
        rw [g1, g2, o1.1, o1.2, o2.1, o2.2]; exact ⟨by ring, by ring⟩
      · refine .inr (.inr ⟨k, k1, by omega, a1, fun i i1 i2 => ?_, a3⟩)
        rcases (Nat.lt_succ_iff.1 i2).eq_or_lt with rfl | i2
        · exact hl
        · exact a2 i i1 i2
    · by_cases hz : z (τ + 1) j = h τ j
      · left; rw [e1, hz]
      have none : ∀ i, τ < i → i < τ + 1 → ¬ r.Looks i j := fun i i1 i2 => by omega
      rcases e2 with e2 | ⟨h0, Y, O⟩ | ⟨h0, -⟩
      · exact absurd e2 hz
      · obtain ⟨u, u1, I⟩ := Leg.exists (t := τ) ⟨k₀, k1, by omega, k3⟩
        obtain ⟨X, V⟩ := S.sees (by omega) (by omega) I h0
        obtain ⟨o1, o2, o3, o4, o6⟩ := F.right (by omega) (by omega) I V O (hS u τ t1 t2 I j hj hl hz h0)
        by_cases ho : On (a j) (d j) X 1 (p' τ) (v' τ)
        · refine .inr (.inl fun u' hu' I' => ?_)
          obtain rfl := (cut I').unique I
          refine ⟨X, V, ?_, by rw [g3, g4]; exact ho, o2⟩
          rw [g1, g2, o1.1, o1.2, ho.1, ho.2]; exact ⟨by ring, by ring⟩
        · exact .inr (.inr ⟨τ, t1, τ.lt_succ_self, hl, none, .inr ⟨h0, X, o4, o2, o3,
            F.low_up E₁ (by omega) (by omega) I V hj o1 ho (o6.resolve_left ho)⟩⟩)
      · exact .inr (.inr ⟨τ, t1, τ.lt_succ_self, hl, none, .inl ⟨h0, hz⟩⟩)

/-- **A move from a source `k`**, until the next *Look*: the target is that of `k`, at most `1/4` away. -/
theorem src {k τ : ℕ} (hk : s ≤ k) (h1 : k < τ) (hτ : τ ≤ T) {j : Fin w.1.n} (hj : j ∈ H) (I : Src r H ρ h z p k τ j) :
    h (k + 1) j = h k j ∧ (h k j - 1 / 4 ≤ z (k + 1) j ∧ z (k + 1) j ≤ h k j + 1 / 4) ∧ z τ j = z (k + 1) j := by
  obtain ⟨a1, a2, a3⟩ := I
  have e : h (k + 1) j = h k j := by
    rcases F.trk.foll k hk (by omega) j hj with ⟨hx, -⟩ | ⟨-, e, -⟩
    · exact absurd a1 hx
    · exact e
  refine ⟨e, ?_, (F.trk.glide (u := k + 1) (by omega) h1 hτ hj fun i i1 i2 => a2 i (by omega) i2).1⟩
  rcases a3 with ⟨h0, hz⟩ | ⟨-, X, -, x1, x2, x3⟩
  · exact (F.told k hk (by omega) j hj a1 hz h0).small
  · constructor <;> linarith

/-- **While a move down is pending** from a *Look* at `k`, the follower is at most `1/4` above its later height, and not below it. -/
theorem falls {k τ τ' : ℕ} (hk : s ≤ k) (h1 : k ≤ τ) (h2 : τ ≤ τ') (h3 : k < τ') (hτ : τ' ≤ T) {j : Fin w.1.n} (hj : j ∈ H)
    (I : Src r H ρ h z p k τ' j) (hz : z τ' j < h τ' j) : h τ' j ≤ h τ j ∧ h τ j < h τ' j + 1 / 4 := by
  obtain ⟨e1, ⟨e2, -⟩, e3⟩ := F.src hk h3 hτ hj I
  have a2 := I.2.1
  rw [e3] at hz
  have top : z (k + 1) j < h k j := by
    obtain ⟨-, γ, g0, g1, e⟩ := F.trk.glide (u := k + 1) (t := τ') (by omega) h3 hτ hj fun i i1 i2 => a2 i (by omega) i2
    rw [e1] at e
    by_contra hx
    nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 (not_lt.1 hx))]
  rcases h1.eq_or_lt with rfl | h1
  · obtain ⟨-, γ, g0, g1, e⟩ := F.trk.glide (u := k + 1) (t := τ') (by omega) h3 hτ hj fun i i1 i2 => a2 i (by omega) i2
    rw [e1] at e
    exact ⟨by nlinarith [mul_nonneg g0 (sub_nonneg.2 top.le)], by linarith⟩
  · obtain ⟨b1, γ, g0, g1, e⟩ := F.trk.glide (u := k + 1) (t := τ) (by omega) h1 (by omega) hj fun i i1 i2 => a2 i (by omega) (by omega)
    obtain ⟨-, η, n0, n1, e'⟩ := F.trk.glide (u := τ) (t := τ') (by omega) h2 hτ hj fun i i1 i2 => a2 i (by omega) i2
    rw [e1] at e
    rw [b1] at e'
    have m1 : z (k + 1) j ≤ h τ j := by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 top.le)]
    have m2 : h τ j ≤ h k j := by nlinarith [mul_nonneg g0 (sub_nonneg.2 top.le)]
    exact ⟨by nlinarith [mul_nonneg n0 (sub_nonneg.2 m1)], by linarith⟩

/-- **Heights and targets stay between two bounds** if every *Look* that moves the follower is on a signal and not below them. -/
theorem env {u τ : ℕ} {lo hi : ℝ} (hu : s ≤ u) (ut : u ≤ τ) (hτ : τ ≤ T) {j : Fin w.1.n} (hj : j ∈ H) (h1 : lo ≤ h u j ∧ h u j ≤ hi)
    (h2 : lo ≤ z u j ∧ z u j ≤ hi) (hL : ∀ k, u ≤ k → k < τ → r.Looks k j → z (k + 1) j ≠ h k j → p k ≠ 0 ∧ lo ≤ z (k + 1) j) :
    (lo ≤ h τ j ∧ h τ j ≤ hi) ∧ (lo ≤ z τ j ∧ z τ j ≤ hi) := by
  induction τ, ut using Nat.le_induction with
  | base => exact ⟨h1, h2⟩
  | succ τ ut ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun k k1 k2 => hL k k1 (by omega)
    rcases F.trk.foll τ (by omega) (by omega) j hj with ⟨-, β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2⟩
    · rw [e1, e2]; exact ⟨mix_mem b0 b1 i1 i2, i2⟩
    · rw [e1]
      refine ⟨i1, ?_⟩
      by_cases hz : z (τ + 1) j = h τ j
      · rw [hz]; exact i1
      obtain ⟨h0, l1⟩ := hL τ ut (by omega) hl hz
      rcases e2 with e2 | ⟨-, Y, ⟨A, D, W, -, -, -, -, -, -, -, -, hy⟩⟩ | ⟨h0', -⟩
      · exact absurd e2 hz
      · exact ⟨l1, hy.trans i1.2⟩
      · exact absurd h0' h0

/-- After three epochs no pending move is longer than `1/4` while the leader is on the middle column. -/
theorem small {s₁ s₂ s₃ t : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (ht : t ≤ T)
    (hS : KeepS r H q h z p s₂ t) (hL : KeepL r H q a d ρ κ h p v p' v' s₂ t) {τ : ℕ} (h1 : s₃ ≤ τ) (h2 : τ ≤ t) (h0 : p τ = 0)
    {j : Fin w.1.n} (hj : j ∈ H) : h τ j - 1 / 4 ≤ z τ j ∧ z τ j ≤ h τ j + 1 / 4 := by
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  refine ⟨?_, F.trk.up E₁ (by omega) τ (by omega) (by omega) j hj⟩
  rcases F.kinds E₁ E₂ E₃ ht hS hL hj τ h1 h2 with hk | hk | ⟨k, k1, k2, hk⟩
  · linarith
  · obtain ⟨k₀, k1, k2, k3⟩ := look_in E₂ q
    obtain ⟨u, u1, I⟩ := Leg.exists (t := τ) ⟨k₀, k1, by omega, k3⟩
    obtain ⟨X, -, o, -⟩ := hk u u1 I
    exact absurd h0 (F.on_off hj o)
  · by_contra hx
    have := F.falls (by omega) k2.le le_rfl k2 (by omega) hj hk (by linarith)
    have hz := F.src (by omega) k2 (by omega) hj hk
    have := (F.falls (by omega) (le_refl k) k2.le k2 (by omega) hj hk (by linarith)).1
    linarith [hz.2.1.1, hz.2.2]

/-- On a leg from the middle column the leader does not come back to it. -/
theorem mid_before {u i k : ℕ} (hu : s ≤ u) (hk : k ≤ T) (I : Leg r q u k) (h0 : p u = 0) (hp : p k = 0) (h1 : u ≤ i) (h2 : i ≤ k) :
    p i = 0 := by
  rcases h1.eq_or_lt with rfl | h1
  · exact h0
  obtain ⟨γ, g0, g1, e1, -, e3, -⟩ := F.trk.leg hu (by omega) (I.cut h1 h2)
  obtain ⟨β, b0, b1, f1, -⟩ := F.trk.seg (u := i) (by omega) h2 hk fun j j1 j2 => I.2.2 j (by omega) j2
  rw [f1, e3, e1, h0] at hp
  have e : p' (u + 1) * (γ + β * (1 - γ)) = 0 := by linear_combination hp
  rw [e1, h0]
  rcases mul_eq_zero.1 e with e | e
  · rw [e]; ring
  · have : γ = 0 := le_antisymm (by nlinarith [mul_nonneg b0 (sub_nonneg.2 g1)]) g0
    rw [this]; ring

/-- **A leg that leaves the middle column.**  Somebody waits at the reading `X`.  Then no last signal is obeyed on this leg, unless all
followers wait on `X`, all but one, `o`, have one colour, and this is not the colour of the leader; then only `o` obeys last signals. -/
theorem column {s₁ s₂ s₃ t : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (ht : t ≤ T)
    (hS : KeepS r H q h z p s₂ t) (hL : KeepL r H q a d ρ κ h p v p' v' s₂ t) {u τ : ℕ} (hu : s₃ ≤ u) (I : Leg r q u τ) (hτ : τ ≤ t)
    (h0 : p u = 0) (hP : p' (u + 1) ≠ 0) {X : ℝ} (V : Track.Sees H a d ρ κ h p v p' v' u X) :
    (∃ g ∈ H, h u g = X) ∧ (∀ j ∈ H, h u j = X ∨ h u j = X - ρ j) ∧
    ((∀ k, u < k → k < τ → ∀ g ∈ H, r.Looks k g → z (k + 1) g ≠ h k g → p k ≠ 0) ∨
      ((∀ j ∈ H, h u j = X) ∧ ∃ o ∈ H, ∃ ρ₀, lam ≠ ρ₀ ∧ (∀ j ∈ H, j ≠ o → ρ j = ρ₀) ∧
        ∀ k, u < k → k < τ → ∀ g ∈ H, r.Looks k g → z (k + 1) g ≠ h k g → p k = 0 → g = o)) := by
  have G := F.trk.geo
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have uτ := I.2.1
  have exact' : ∀ j ∈ H, h u j = X ∨ h u j = X - ρ j := fun j hj => by
    rcases V.see.fit j hj with k | k | ⟨-, -, k⟩
    · exact .inl k
    · exact .inr k
    · exact absurd h0 (F.on_off hj k)
  have W := F.wait u (by omega) (by omega) I.1 h0 hP X V
  have sm := fun j (hj : j ∈ H) => F.small E₁ E₂ E₃ ht hS hL hu (by omega) h0 hj
  refine ⟨W, exact', ?_⟩
  by_cases hex : ∃ k, u < k ∧ k < τ ∧ ∃ g ∈ H, r.Looks k g ∧ z (k + 1) g ≠ h k g ∧ p k = 0
  swap
  · push Not at hex
    exact .inl fun k k1 k2 g hg a b => hex k k1 k2 g hg a b
  right
  obtain ⟨k1, k2, i, hi, i1, i2, i3⟩ := Nat.find_spec hex
  have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
  generalize Nat.find hex = k at k1 k2 i1 i2 i3 hmin
  have dev : ∀ j ∈ H, h u j - 1 / 4 ≤ h k j ∧ h k j ≤ h u j + 1 / 4 := fun j hj =>
    (F.env (by omega) k1.le (by omega) hj ⟨by linarith, by linarith⟩ (sm j hj) fun k' a1 a2 a3 a4 => by
      exfalso
      rcases a1.eq_or_lt with rfl | a1
      · exact F.not_q hj a3 I.1
      · exact hmin k' a2 ⟨a1, by omega, j, hj, a3, a4, F.mid_before (by omega) (by omega) (I.cut k1 k2.le) h0 i3 a1.le a2.le⟩).1
  obtain ⟨Ξ, ρ', l1, -, ⟨l3, l4⟩, l5, l6, l7, -⟩ := F.told k (by omega) (by omega) i hi i1 i2 i3
  have di := dev i hi
  -- another one than `i` waits
  obtain ⟨g, hg, hgi, hgX⟩ : ∃ g ∈ H, g ≠ i ∧ h u g = X := by
    obtain ⟨g, hg, hgX⟩ := W
    by_cases hgi : g = i
    swap
    · exact ⟨g, hg, hgi, hgX⟩
    subst hgi
    obtain ⟨j, hj, hjg⟩ := G.other g
    refine ⟨j, hj, hjg, (exact' j hj).resolve_right fun hr => ?_⟩
    have a1 := l1 j hj hjg
    have a2 := dev j hj
    rw [hr] at a2
    rw [hgX] at di
    linarith [a1.1, a2.2, di.1]
  have dg := dev g hg
  have lg := l1 g hg hgi
  have rg := G.row g hg
  rw [hgX] at dg
  have oth : ∀ j ∈ H, j ≠ i → h u j = X ∧ ρ j = ρ g := fun j hj hji => by
    have dj := dev j hj
    have lj := l1 j hj hji
    rcases exact' j hj with hX | hX
    · refine ⟨hX, (F.disc j hj g hg).resolve_right fun hx => ?_⟩
      rw [hX] at dj
      rcases le_abs.1 hx with hx | hx <;> linarith [dj.1, dj.2, dg.1, dg.2, lj.1, lj.2, lg.1, lg.2]
    · exfalso
      rw [hX] at dj
      linarith [dj.1, dj.2, dg.1, dg.2, lj.1, lj.2, lg.1, lg.2]
  obtain ⟨m1, m2, m3⟩ := F.mixed i hi g hg fun j hj hji => (oth j hj hji).2
  have gap : 1 ≤ |ρ i - ρ g| := (F.disc i hi g hg).resolve_left m1
  have ri := G.row i hi
  have hiX : h u i = X := (exact' i hi).resolve_right fun hr => by
    rw [hr] at di
    have : 4 ≤ ρ i + ρ g := by rcases le_abs.1 gap with h | h <;> linarith
    linarith [di.2, dg.1, lg.2]
  have all : ∀ j ∈ H, h u j = X := fun j hj => by
    by_cases hji : j = i
    · rw [hji]; exact hiX
    · exact (oth j hj hji).1
  refine ⟨all, i, hi, ρ g, by rw [m3]; exact m1, fun j hj hji => (oth j hj hji).2, ?_⟩
  -- one last signal, with all heights near `X`
  have one : ∀ k, u < k → k < τ → (∀ j ∈ H, X - 1 / 4 ≤ h k j ∧ h k j ≤ X + 1 / 4) → ∀ j ∈ H, r.Looks k j → z (k + 1) j ≠ h k j →
      p k = 0 → j = i ∧ X - 1 / 4 ≤ z (k + 1) j ∧ z (k + 1) j ≤ X + 1 / 4 := by
    intro k k1 k2 near j hj j1 j2 j3
    obtain ⟨Ξ, ρ', L1, L2, ⟨L3, L4⟩, L5, L6, L7, -, ⟨L8, L9⟩, L10⟩ := F.told k (by omega) (by omega) j hj j1 j2 j3
    have hji : j = i := by
      by_contra hji
      obtain ⟨c, hc⟩ : ((H.erase i).erase j).Nonempty := Finset.card_pos.1 (by
        have := F.big
        have := Finset.pred_card_le_card_erase (s := H) (a := i)
        have := Finset.pred_card_le_card_erase (s := H.erase i) (a := j)
        omega)
      obtain ⟨c1, c2⟩ := Finset.mem_erase.1 hc
      obtain ⟨c2, c3⟩ := Finset.mem_erase.1 c2
      have b1 := L1 c c3 c1
      have b2 := L1 i hi (Ne.symm hji)
      have b3 := near c c3
      have b4 := near i hi
      rw [(oth c c3 c2).2] at b1
      rcases le_abs.1 gap with h | h <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
    subst hji
    have b1 := L1 g hg hgi
    have b3 := near g hg
    have b4 := near j hi
    have eρ : ρ' = ρ g := (L7 g hg).resolve_right fun hx => by
      rcases le_abs.1 hx with h | h <;> linarith [b1.1, b1.2, b3.1, b3.2, b4.1, b4.2]
    obtain ⟨c, hc, ec⟩ := L2 (H.erase j) (Finset.erase_subset _ _) (Finset.notMem_erase _ _) (by
      have := F.big
      have := Finset.pred_card_le_card_erase (s := H) (a := j)
      omega)
    obtain ⟨c1, c2⟩ := Finset.mem_erase.1 hc
    have b5 := near c c2
    rw [(oth c c2 c1).2] at ec
    refine ⟨rfl, ?_, by linarith [b5.2]⟩
    by_contra hx
    push Not at hx
    exact m1 (m3.symm.trans ((L10 (by linarith [b4.1])).1.symm.trans eρ))
  have level : ∀ k, u + 1 ≤ k → k ≤ τ → p k = 0 → ∀ j ∈ H, (X - 1 / 4 ≤ h k j ∧ h k j ≤ X + 1 / 4) ∧
      (X - 1 / 4 ≤ z k j ∧ z k j ≤ X + 1 / 4) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _ _ j hj
      obtain ⟨-, -, y, -⟩ := F.trk.look u (by omega) (by omega) I.1
      rw [(y j hj).1, (y j hj).2]
      have := sm j hj
      rw [all j hj] at this ⊢
      exact ⟨⟨by linarith, by linarith⟩, this⟩
    | succ k hk ih =>
      intro hkτ hp j hj
      have pk := F.mid_before (by omega) (by omega) (I.cut (by omega) hkτ) h0 hp (show u ≤ k by omega) k.le_succ
      have ih := ih (by omega) pk
      obtain ⟨j1, j2⟩ := ih j hj
      rcases F.trk.foll k (by omega) (by omega) j hj with ⟨-, β, b0, b1, e1, e2⟩ | ⟨hl, e1, -⟩
      · rw [e1, e2]; exact ⟨mix_mem b0 b1 j1 j2, j2⟩
      · rw [e1]
        refine ⟨j1, ?_⟩
        by_cases hz : z (k + 1) j = h k j
        · rw [hz]; exact j1
        · exact (one k (by omega) (by omega) (fun j hj => (ih j hj).1) j hj hl hz pk).2
  exact fun k k1 k2 j hj j1 j2 j3 => (one k k1 k2 (fun c hc => (level k k1 k2.le j3 c hc).1) j hj j1 j2 j3).1

/-- **Who changes its height on a leg.**  At the time `t` the leader is off the middle column, at no signal point under the reading `X` of
its last *Look*, except perhaps that of `f`.  Then at least four followers other than `f` are on `X` or on their rows at `u`, and on the
leg they do no more than go on with a move that is pending at `u`; a move down has a source (`Src`).  At least five, unless these wait
on `X`, with one colour that is not the colour of the leader. -/
theorem crowd {s₁ s₂ s₃ u t : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (hu : s₃ ≤ u) (ht : t ≤ T)
    (hS : KeepS r H q h z p s₂ t) (hL : KeepL r H q a d ρ κ h p v p' v' s₂ t) (I : Leg r q u t) (hp : p t ≠ 0) {X : ℝ}
    (V : Track.Sees H a d ρ κ h p v p' v' u X) {f : Fin w.1.n} (hf : ∀ j ∈ H, On (a j) (d j) X 1 (p t) (v t) → j = f) :
    ∃ U ⊆ H, 4 ≤ U.card ∧ (5 ≤ U.card ∨ ∃ ρ₀, lam ≠ ρ₀ ∧ ∀ j ∈ U, ρ j = ρ₀) ∧ ∀ j ∈ U, j ≠ f ∧ (h u j = X ∨ h u j = X - ρ j) ∧
      (h u j ≤ z u j → h u j ≤ h t j ∧ h t j ≤ z u j ∧ z u j ≤ h u j + 1 / 4) ∧
      (z u j < h u j → h u j - 1 / 4 ≤ h t j ∧ h t j ≤ h u j ∧ ∃ k, s₂ ≤ k ∧ k < u ∧ Src r H ρ h z p k u j) := by
  have G := F.trk.geo
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have ut := I.2.1
  obtain ⟨y1, y2, y3, -⟩ := F.trk.look u (by omega) (by omega) I.1
  -- the leader does not stay at the signal point of another follower
  have go : ∀ {j k}, j ∈ H → j ≠ f → u < k → k ≤ t → On (a j) (d j) X 1 (p k) (v k) → On (a j) (d j) X 1 (p' k) (v' k) → False :=
    fun hj hjf k1 k2 o1 o2 => hjf (hf _ hj (F.stands (by omega) k2 ht (fun i i1 i2 => I.2.2 i (by omega) i2) o1 o2).1)
  have fit : ∀ j ∈ H, j ≠ f → h u j = X ∨ h u j = X - ρ j := fun j hj hjf => by
    rcases V.see.fit j hj with k | k | ⟨k1, -, k3⟩
    · exact .inl k
    · exact .inr k
    · exact (go hj hjf u.lt_succ_self ut (by rw [y1, y2]; exact k3) (V.see.stay j hj k3 k1.ne')).elim
  have source : ∀ j ∈ H, j ≠ f → z u j < h u j → ∃ k, s₂ ≤ k ∧ k < u ∧ Src r H ρ h z p k u j := fun j hj hjf hz => by
    rcases F.kinds E₁ E₂ E₃ ht hS hL hj u hu ut.le with hk | hk | hk
    · linarith
    · exfalso
      obtain ⟨k₀, k1, k2, k3⟩ := look_in E₂ q
      obtain ⟨u₀, u1, I₀⟩ := Leg.exists (t := u) ⟨k₀, k1, by omega, k3⟩
      obtain ⟨X₀, V₀, o1, o2, o3⟩ := hk u₀ u1 I₀
      have hx : h u j ≠ X₀ - ρ j := fun h => by linarith
      obtain ⟨V', o5⟩ := F.turn (by omega) (by omega) I₀ I.1 V₀ hj o1 hx (hL u₀ u X₀ (by omega) ut I₀ I.1 j hj V₀ o1 o2 hx)
      obtain rfl := F.same_reading V V' hj o1
      exact go hj hjf u.lt_succ_self ut (by rw [y1, y2]; exact o1) o5
    · exact hk
  -- who obeys no last signal on the leg
  have main : ∀ j ∈ H, j ≠ f → (∀ k, u < k → k < t → r.Looks k j → z (k + 1) j ≠ h k j → p k ≠ 0) →
      j ≠ f ∧ (h u j = X ∨ h u j = X - ρ j) ∧ (h u j ≤ z u j → h u j ≤ h t j ∧ h t j ≤ z u j ∧ z u j ≤ h u j + 1 / 4) ∧
      (z u j < h u j → h u j - 1 / 4 ≤ h t j ∧ h t j ≤ h u j ∧ ∃ k, s₂ ≤ k ∧ k < u ∧ Src r H ρ h z p k u j) := by
    intro j hj hjf hno
    have step : ∀ k, u ≤ k → k < t → r.Looks k j → z (k + 1) j ≠ h k j → p k ≠ 0 ∧ h u j ≤ z (k + 1) j := by
      intro k k1 k2 k3 k4
      have k1 : u < k := lt_of_le_of_ne k1 fun h => F.not_q hj k3 (h ▸ I.1)
      have pk := hno k k1 k2 k3 k4
      have I' := I.cut k1 k2.le
      refine ⟨pk, ?_⟩
      rcases F.trk.foll k (by omega) (by omega) j hj with ⟨hx, -⟩ | ⟨-, -, e | ⟨-, Y, O⟩ | ⟨e, -⟩⟩
      · exact absurd k3 hx
      · exact absurd e k4
      · obtain ⟨o1, o2, -, -, o6⟩ := F.right (by omega) (by omega) I' V O (hS u k (by omega) k2 I' j hj k3 k4 pk)
        rcases o6 with o6 | o6
        · exact (go hj hjf k1 k2.le o1 o6).elim
        · rw [o6]; exact o2
      · exact absurd e pk
    refine ⟨hjf, fit j hj hjf, fun hz => ?_, fun hz => ?_⟩
    · have := (F.env (by omega) ut.le ht hj ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ step).1
      exact ⟨this.1, this.2, F.trk.up E₁ (by omega) u (by omega) (by omega) j hj⟩
    · obtain ⟨k, k1, k2, hk⟩ := source j hj hjf hz
      have := (F.env (by omega) ut.le ht hj ⟨hz.le, le_rfl⟩ ⟨le_rfl, hz.le⟩ fun k k1 k2 k3 k4 =>
        ⟨(step k k1 k2 k3 k4).1, hz.le.trans (step k k1 k2 k3 k4).2⟩).1
      have a1 := (F.falls (by omega) (le_refl k) k2.le k2 (by omega) hj hk hz).1
      obtain ⟨-, a2, a3⟩ := F.src (by omega) k2 (by omega) hj hk
      exact ⟨by linarith [a2.1, this.1], this.2, k, k1, k2, hk⟩
  have big := F.big
  have c1 := Finset.pred_card_le_card_erase (s := H) (a := f)
  have small : (∀ k, u < k → k < t → ∀ g ∈ H, r.Looks k g → z (k + 1) g ≠ h k g → p k ≠ 0) → ∃ U ⊆ H, 4 ≤ U.card ∧
      (5 ≤ U.card ∨ ∃ ρ₀, lam ≠ ρ₀ ∧ ∀ j ∈ U, ρ j = ρ₀) ∧ ∀ j ∈ U, j ≠ f ∧ (h u j = X ∨ h u j = X - ρ j) ∧
      (h u j ≤ z u j → h u j ≤ h t j ∧ h t j ≤ z u j ∧ z u j ≤ h u j + 1 / 4) ∧
      (z u j < h u j → h u j - 1 / 4 ≤ h t j ∧ h t j ≤ h u j ∧ ∃ k, s₂ ≤ k ∧ k < u ∧ Src r H ρ h z p k u j) := fun hno =>
    ⟨H.erase f, Finset.erase_subset _ _, by omega, .inl (by omega), fun j hj => by
      obtain ⟨j1, j2⟩ := Finset.mem_erase.1 hj
      exact main j j2 j1 fun k k1 k2 => hno k k1 k2 j j2⟩
  by_cases h0 : p u = 0
  swap
  · exact small fun k k1 k2 _ _ _ _ => F.trk.off (by omega) ht I h0 hp k1.le k2.le
  have hP : p' (u + 1) ≠ 0 := fun hx => by
    obtain ⟨β, -, -, e1, -⟩ := F.trk.leg (by omega) ht I
    exact hp (by rw [e1, hx, h0]; ring)
  rcases (F.column E₁ E₂ E₃ ht hS hL hu I le_rfl h0 hP V).2.2 with hno | ⟨-, o, ho, ρ₀, o1, o2, o3⟩
  · exact small hno
  · have c2 := Finset.pred_card_le_card_erase (s := H.erase f) (a := o)
    refine ⟨(H.erase f).erase o, (Finset.erase_subset _ _).trans (Finset.erase_subset _ _), by omega,
      .inr ⟨ρ₀, o1, fun j hj => ?_⟩, fun j hj => ?_⟩
    · obtain ⟨j1, j2⟩ := Finset.mem_erase.1 hj
      exact o2 j (Finset.mem_of_mem_erase j2) j1
    · obtain ⟨j1, j2⟩ := Finset.mem_erase.1 hj
      obtain ⟨j2, j3⟩ := Finset.mem_erase.1 j2
      exact main j j3 j2 fun k k1 k2 k3 k4 k5 => j1 (o3 k k1 k2 j j3 k3 k4 k5)

/-- **Four followers do not rise together.**  At the time `u` the followers of `U` are on `X` or on their rows, each with a move up
pending.  At the latest of their last signals one of any three others is exactly on its row, and that is not high enough. -/
theorem no_rise {s₁ s₄ s₅ u : ℕ} (E₁ : r.Epoch s s₁) (h14 : s₁ ≤ s₄) (E₅ : r.Epoch s₄ s₅) (hu : s₅ ≤ u) (hT : u ≤ T) {X : ℝ}
    {U : Finset (Fin w.1.n)} (hU : U ⊆ H) (hc : 4 ≤ U.card) (hX : ∀ j ∈ U, h u j = X ∨ h u j = X - ρ j)
    (hz : ∀ j ∈ U, h u j < z u j) : False := by
  have G := F.trk.geo
  have x1 := E₁.1
  have x5 := E₅.1
  have src : ∀ j ∈ U, ∃ k, s₄ ≤ k ∧ k < u ∧ r.Looks k j ∧ p k = 0 ∧ z (k + 1) j ≠ h k j ∧ z u j = z (k + 1) j ∧
      ∀ τ, k ≤ τ → τ ≤ u → h u j - 1 / 4 < h τ j ∧ h τ j ≤ h u j := by
    intro j hj
    have jH := hU hj
    have hzj := hz j hj
    obtain ⟨k, k1, k2, k3, k4, k5, k6⟩ := F.trk.source (by omega) E₅ hu hT jH
    obtain ⟨a1, γ, g0, g1, a2⟩ := k6 u k2 le_rfl
    rw [a1] at hzj
    have hk : h k j < z (k + 1) j := by
      by_contra hx
      nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 (not_lt.1 hx))]
    have p0 : p k = 0 := by
      rcases F.trk.foll k (by omega) (by omega) j jH with ⟨hx, -⟩ | ⟨-, -, e | ⟨-, Y, ⟨A, D, W, -, -, -, -, -, -, -, -, hy⟩⟩ | ⟨e, -⟩⟩
      · exact absurd k3 hx
      · exact absurd e hk.ne'
      · exact absurd hy (not_le.2 hk)
      · exact e
    have hs := (F.told k (by omega) (by omega) j jH k3 hk.ne' p0).small.2
    refine ⟨k, k1, k2, k3, p0, hk.ne', a1, fun τ t1 t2 => ?_⟩
    rcases t1.eq_or_lt with rfl | t1
    · exact ⟨by linarith, by rw [a2]; nlinarith⟩
    · obtain ⟨b1, η, n0, n1, b2⟩ := k6 τ t1 t2
      obtain ⟨-, θ, m0, m1, b3⟩ := F.trk.glide (u := τ) (t := u) (by omega) t2 hT jH fun i i1 i2 => k4 i (by omega) i2
      rw [b1] at b3
      have c1 : h k j ≤ h τ j := by rw [b2]; nlinarith
      have c2 : h τ j ≤ z (k + 1) j := by rw [b2]; nlinarith [mul_nonneg (sub_nonneg.2 n1) (sub_nonneg.2 hk.le)]
      exact ⟨by linarith, by nlinarith [mul_nonneg m0 (sub_nonneg.2 c2)]⟩
  choose! K hK using src
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image U K (Finset.card_pos.1 (by omega))
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hK m hm
  have cm := Finset.card_erase_add_one hm
  obtain ⟨Ξ, ρ', -, l2, ⟨l3, l4⟩, l5, -, l7, lh, ⟨-, l9⟩, -⟩ := F.told (K m) (by omega) (by omega) m (hU hm) k3 k5 k4
  obtain ⟨j, hj, ej⟩ := l2 (U.erase m) ((Finset.erase_subset _ _).trans hU) (Finset.notMem_erase _ _) (by omega)
  obtain ⟨jm, jU⟩ := Finset.mem_erase.1 hj
  obtain ⟨j1, j2⟩ := (hK j jU).2.2.2.2.2.2 (K m) (hmax j jU) k2.le
  obtain ⟨m1, m2⟩ := k7 (K m) le_rfl k2.le
  have hzm := hz m hm
  rw [k6] at hzm
  have rj := G.row j (hU jU)
  have rm := G.row m (hU hm)
  have up : ∀ i ∈ U, ρ i - 1 < ρ' → ρ i ≤ ρ' := fun i hi hlt => by
    rcases l7 i (hU hi) with h | h
    · exact h.ge
    · rcases le_abs.1 h with h | h <;> linarith
  rcases hX j jU with hj' | hj' <;> rcases hX m hm with hm' | hm' <;> rw [hj'] at j1 j2 <;> rw [hm'] at m1 m2 hzm
  · have := up j jU (by linarith)
    linarith
  · rcases lh j (hU jU) m (hU hm) with h | h <;> linarith
  · linarith
  · have := up m hm (by linarith)
    linarith

/-- **A source that is a signal comes before the others.**  Let `m` and `j` have moves down pending at `e`, each from its last *Look*,
that of `j` before that of `m`.  If both are on `Y` or on their rows under `Y` at `e`, then `m` obeyed a last signal. -/
theorem late_source {k k' e : ℕ} (hk : s ≤ k') (h1 : k' < k) (h2 : k < e) (he : e ≤ T) {m j : Fin w.1.n} (hm : m ∈ H) (hj : j ∈ H)
    (I : Src r H ρ h z p k e m) (J : Src r H ρ h z p k' e j) (hzm : z e m < h e m) (hzj : z e j < h e j) {Y : ℝ}
    (ym : h e m = Y ∨ h e m = Y - ρ m) (yj : h e j = Y ∨ h e j = Y - ρ j) : p k = 0 ∧ z (k + 1) m ≠ h k m := by
  have G := F.trk.geo
  refine I.2.2.resolve_right fun ⟨_, X, x1, x2, _, x4⟩ => ?_
  have hjm : j ≠ m := fun h => J.2.1 k h1 h2 (h ▸ I.1)
  have e1 := (F.src (by omega) h2 he hm I).2.2
  have e2 := (F.falls (by omega) (le_refl k) h2.le h2 he hm I hzm).1
  obtain ⟨e3, e4⟩ := F.falls hk h1.le h2.le (by omega) he hj J hzj
  have rj := G.row j hj
  have rm := G.row m hm
  rw [e1] at hzm
  rcases x1 j hj hjm with h | h <;> rw [h] at e3 e4 <;> rcases ym with ym | ym <;> rcases yj with yj | yj <;> rw [ym] at e2 hzm <;>
    rw [yj] at e3 e4
  · linarith
  · linarith
  · linarith
  · linarith
  · rcases F.disc m hm j hj with h | h
    · linarith
    · rcases le_abs.1 h with h | h <;> linarith
  · linarith
  · linarith
  · linarith

/-- **Four followers do not fall together.**  The leader is off the middle column at `t`, on the leg from `u`.  At `u` the followers of
`U` are on `X` or on their rows, each with a move down pending that no leader holds.  Their latest source is a last signal.  When the
leader leaves the middle column after it, somebody waits, so the others of `U` wait too, on one height, with one colour.  If this is not
the colour of the leader, no last signal sends one of them down; if it is, only the two callers are sent down. -/
theorem no_fall {s₁ s₂ s₃ s₄ s₅ u t : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄)
    (E₅ : r.Epoch s₄ s₅) (hu : s₅ ≤ u) (ht : t ≤ T) (hS : KeepS r H q h z p s₂ t) (hL : KeepL r H q a d ρ κ h p v p' v' s₂ t)
    (I : Leg r q u t) (hp : p t ≠ 0) {X : ℝ} {U : Finset (Fin w.1.n)} (hU : U ⊆ H) (hc : 4 ≤ U.card)
    (hc' : 5 ≤ U.card ∨ ∃ ρ₀, lam ≠ ρ₀ ∧ ∀ j ∈ U, ρ j = ρ₀) (hX : ∀ j ∈ U, h u j = X ∨ h u j = X - ρ j) (hz : ∀ j ∈ U, z u j < h u j)
    (hs : ∀ j ∈ U, ∃ k, s₂ ≤ k ∧ k < u ∧ Src r H ρ h z p k u j) : False := by
  have G := F.trk.geo
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E₄.1
  have x5 := E₅.1
  have ut := I.2.1
  choose! K hK using hs
  have low : ∀ j ∈ U, s₄ ≤ K j := fun j hj => by
    obtain ⟨k, k1, k2, k3⟩ := look_in E₅ j
    obtain ⟨-, -, -, h1, -⟩ := hK j hj
    by_contra hx
    exact h1 k (by omega) (by omega) k3
  have inj : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → K i ≠ K j := fun i hi j hj hij h =>
    hij (looks_same (hK i hi).2.2.1 (h ▸ (hK j hj).2.2.1))
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image U K (Finset.card_pos.1 (by omega))
  have before : ∀ j ∈ U, j ≠ m → K j < K m := fun j hj hjm => lt_of_le_of_ne (hmax j hj) (inj j hj m hm hjm)
  have cm := Finset.card_erase_add_one hm
  have hKm := low m hm
  obtain ⟨-, k2, k3⟩ := hK m hm
  obtain ⟨j₀, hj₀⟩ : (U.erase m).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨j01, j02⟩ := Finset.mem_erase.1 hj₀
  have low₀ := low j₀ j02
  obtain ⟨k4, k5⟩ := F.late_source (by omega) (before j₀ j02 j01) k2 (by omega) (hU hm) (hU j02) k3 (hK j₀ j02).2.2 (hz m hm)
    (hz j₀ j02) (hX m hm) (hX j₀ j02)
  -- the leader leaves the middle column
  obtain ⟨τ, t1, t2, t3, t4⟩ := last_such (P := fun τ => p τ = 0) (u₀ := K m) (k := t) ⟨K m, le_rfl, by omega, k4⟩
  have p1 : p (τ + 1) ≠ 0 := by
    rcases (Nat.succ_le_of_lt t2).eq_or_lt with h | h
    · rw [show τ + 1 = t from h]; exact hp
    · exact t4 (τ + 1) τ.lt_succ_self h
  obtain ⟨b₀, b1, b2, b3⟩ := look_in E₄ q
  obtain ⟨e, e1, J⟩ := Leg.exists (t := τ + 1) ⟨b₀, b1, by omega, b3⟩
  have eτ := J.2.1
  have p0 : p e = 0 := by
    by_contra h0
    exact F.trk.off (by omega) (by omega) J h0 p1 (show e ≤ τ by omega) τ.le_succ t3
  have hP : p' (e + 1) ≠ 0 := fun hx => by
    obtain ⟨β, -, -, f1, -⟩ := F.trk.leg (by omega) (by omega) J
    exact p1 (by rw [f1, hx, p0]; ring)
  obtain ⟨Y, V⟩ := F.trk.sees (by omega) (by omega) J p1
  have eu : e ≤ u := by
    by_contra hx
    exact I.2.2 e (by omega) (by omega) J.1
  obtain ⟨⟨g, hg, hgY⟩, exact', alt⟩ := F.column E₁ E₂ E₃ ht hS hL e1 J (by omega) p0 hP V
  -- the pending moves, seen from the time `e`
  have at' : ∀ j ∈ U, K j < e → Src r H ρ h z p (K j) e j ∧ z e j < h e j := fun j hj hlt => by
    have l0 := low j hj
    obtain ⟨-, l1, l2⟩ := hK j hj
    have l3 : Src r H ρ h z p (K j) e j := ⟨l2.1, fun i i1 i2 => l2.2.1 i i1 (by omega), l2.2.2⟩
    have l4 := (F.src (by omega) l1 (by omega) (hU hj) l2).2.2
    have l5 := (F.src (by omega) hlt (by omega) (hU hj) l3).2.2
    have l6 := (F.falls (by omega) hlt.le eu l1 (by omega) (hU hj) l2 (hz j hj)).1
    have l7 := hz j hj
    exact ⟨l3, by rw [l5, ← l4]; linarith⟩
  have ne : K m ≠ e := fun h => F.not_q (hU hm) k3.1 (h ▸ J.1)
  -- all others wait on one height, with one colour
  obtain ⟨ρ₀, all, flag⟩ : ∃ ρ₀, (∀ j ∈ U, j ≠ m → K j < e ∧ h e j = Y ∧ ρ j = ρ₀) ∧ (5 ≤ U.card ∨ lam ≠ ρ₀) := by
    rcases ne.lt_or_gt with hlt | hlt
    · -- the leader leaves on a later leg
      obtain ⟨Ξ, ρ', l1, -, ⟨l3, l4⟩, l5, -⟩ := F.told (K m) (by omega) (by omega) m (hU hm) k3.1 k5 k4
      have win : ∀ j ∈ U, j ≠ m → (∀ i, K m ≤ i → i ≤ e → Ξ - 1 / 2 < h i j + ρ j ∧ h i j + ρ j ≤ Ξ) := fun j hj hjm i i1 i2 => by
        have o0 := low j hj
        have o := before j hj hjm
        obtain ⟨o1, o2⟩ := at' j hj (by omega)
        have o3 := F.falls (by omega) o.le hlt.le (by omega) (by omega) (hU hj) o1 o2
        have o4 := F.falls (by omega) (by omega) i2 (by omega) (by omega) (hU hj) o1 o2
        have o5 : h i j ≤ h (K m) j := by
          have o6 : Src r H ρ h z p (K j) i j := ⟨o1.1, fun i' a1 a2 => o1.2.1 i' a1 (by omega), o1.2.2⟩
          have o7 := (F.src (by omega) (by omega) (by omega) (hU hj) o1).2.2
          have o8 := (F.src (by omega) (by omega) (by omega) (hU hj) o6).2.2
          exact (F.falls (by omega) o.le i1 (by omega) (by omega) (hU hj) o6 (by rw [o8, ← o7]; linarith [o4.1])).1
        have o6 := l1 j (hU hj) hjm
        exact ⟨by linarith [o4.1], by linarith⟩
      have wait : ∀ j ∈ U, j ≠ m → h e j = Y := fun j hj hjm => (exact' j (hU hj)).resolve_right fun hr => by
        have w1 := win j hj hjm e hlt.le le_rfl
        rw [hr] at w1
        by_cases hgm : g = m
        · subst hgm
          obtain ⟨o1, o2⟩ := at' g hm hlt
          have := (F.falls (by omega) (le_refl (K g)) hlt.le hlt (by omega) hg o1 o2).1
          linarith [w1.1]
        by_cases hgU : g ∈ U
        · have w2 := win g hgU hgm e hlt.le le_rfl
          have := G.row g hg
          rw [hgY] at w2
          linarith [w1.1, w2.2]
        · -- no last signal lifts `g` to the height `Y`
          have key : ∀ i, K m ≤ i → i ≤ e → h i g ≤ Ξ - ρ g + 1 / 4 ∧ z i g ≤ Ξ - ρ g + 1 / 4 := by
            intro i hi
            induction i, hi using Nat.le_induction with
            | base =>
              intro _
              have := (l1 g hg hgm).2
              have := F.trk.up E₁ (by omega) (K m) (by omega) (by omega) g hg
              exact ⟨by linarith, by linarith⟩
            | succ i hi ih =>
              intro hie
              obtain ⟨i1, i2⟩ := ih (by omega)
              rcases F.trk.foll i (by omega) (by omega) g hg with ⟨-, β, b0, b1, c1, c2⟩ | ⟨hl, c1, c2⟩
              · rw [c1, c2]; exact ⟨by nlinarith, i2⟩
              · rw [c1]
                refine ⟨i1, ?_⟩
                by_cases hzz : z (i + 1) g = h i g
                · rw [hzz]; exact i1
                rcases c2 with c2 | ⟨-, Z, ⟨A, D, W, -, -, -, -, -, -, -, -, hy⟩⟩ | ⟨c2, -⟩
                · exact absurd c2 hzz
                · exact hy.trans i1
                · obtain ⟨Ξ', ρ'', -, n2, ⟨n3, n4⟩, -, -, n7, -, ⟨-, n9⟩, -⟩ := F.told i (by omega) (by omega) g hg hl hzz c2
                  obtain ⟨c, hc1, hc2⟩ := n2 (U.erase m) ((Finset.erase_subset _ _).trans hU)
                    (fun h => hgU (Finset.mem_of_mem_erase h)) (by omega)
                  obtain ⟨c3, c4⟩ := Finset.mem_erase.1 hc1
                  have w3 := win c c4 c3 i hi (by omega)
                  rw [hc2] at w3
                  have : ρ g ≤ ρ'' := by
                    rcases n7 g hg with h | h
                    · exact h.ge
                    · rcases le_abs.1 h with h | h <;> linarith [w3.1]
                  linarith [w3.2]
          have := (key e hlt.le le_rfl).1
          have := G.row g hg
          linarith [w1.1]
      have one : ∀ j ∈ U, j ≠ m → ρ j = ρ j₀ := fun j hj hjm => (F.disc j (hU hj) j₀ (hU j02)).resolve_right fun h => by
        have w1 := win j hj hjm e hlt.le le_rfl
        have w2 := win j₀ j02 j01 e hlt.le le_rfl
        rw [wait j hj hjm] at w1
        rw [wait j₀ j02 j01] at w2
        rcases le_abs.1 h with h | h <;> linarith [w1.1, w1.2, w2.1, w2.2]
      refine ⟨ρ j₀, fun j hj hjm => ⟨(before j hj hjm).trans hlt, wait j hj hjm, one j hj hjm⟩, hc'.imp_right fun ⟨ρ₁, f1, f2⟩ => ?_⟩
      rw [f2 j₀ j02]; exact f1
    · -- the last signal comes on the leg that leaves the middle column
      rcases alt with alt | ⟨a1, o, -, ρ₀, a2, a3, a4⟩
      · exact absurd k4 (alt (K m) hlt (by omega) m (hU hm) k3.1 k5)
      · obtain rfl := a4 (K m) hlt (by omega) m (hU hm) k3.1 k5 k4
        refine ⟨ρ₀, fun j hj hjm => ⟨?_, a1 j (hU hj), a3 j (hU hj) hjm⟩, .inr a2⟩
        by_contra hx
        have o := before j hj hjm
        have h1 := (hK j hj).2.2
        have h2 : K j ≠ e := fun h => F.not_q (hU hj) h1.1 (h ▸ J.1)
        have pj := F.mid_before (by omega) (by omega) (J.cut hlt (by omega)) p0 k4 (show e ≤ K j by omega) o.le
        rcases h1.2.2 with ⟨-, h3⟩ | ⟨h3, -⟩
        · exact hjm (a4 (K j) (by omega) (by omega) j (hU hj) h1.1 h3 pj)
        · exact h3 pj
  -- all of them but the earliest are callers, with the colour of the leader
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (U.erase m) K ⟨j₀, hj₀⟩
  obtain ⟨b1, b2⟩ := Finset.mem_erase.1 hb
  obtain ⟨hbe, hbY, hbρ⟩ := all b b2 b1
  have call : ∀ j ∈ (U.erase m).erase b, lam = ρ₀ ∧ j ∈ Fr := fun j hj => by
    obtain ⟨j1, j2⟩ := Finset.mem_erase.1 hj
    obtain ⟨j3, j4⟩ := Finset.mem_erase.1 j2
    have o := lt_of_le_of_ne (hmin j j2) (inj b b2 j j4 (Ne.symm j1))
    obtain ⟨c1, c2, c3⟩ := all j j4 j3
    obtain ⟨d1, d2⟩ := at' j j4 c1
    obtain ⟨d3, d4⟩ := at' b b2 hbe
    have lb := low b b2
    obtain ⟨f1, f2⟩ := F.late_source (by omega) o c1 (by omega) (hU j4) (hU b2) d1 d3 d2 d4 (.inl c2) (.inl hbY)
    obtain ⟨Ξ, ρ', l1, -, ⟨l3, l4⟩, -, -, l7, -, -, l10⟩ := F.told (K j) (by omega) (by omega) j (hU j4) d1.1 f2 f1
    have g1 := F.falls (by omega) (le_refl (K j)) c1.le c1 (by omega) (hU j4) d1 d2
    have g2 := F.falls (by omega) o.le c1.le (by omega) (by omega) (hU b2) d3 d4
    have g3 := l1 b (hU b2) (Ne.symm j1)
    rw [c2] at g1
    rw [hbY] at g2
    rw [hbρ] at g3
    have eρ : ρ' = ρ j := (l7 j (hU j4)).resolve_right fun h => by
      rw [c3] at h
      rcases le_abs.1 h with h | h <;> linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2]
    have e5 := (F.src (by omega) c1 (by omega) (hU j4) d1).2.2
    obtain ⟨m1, m2⟩ := l10 (by rw [← e5]; linarith [g1.1])
    exact ⟨by rw [← m1, eρ, c3], m2 eρ⟩
  have cb := Finset.card_erase_add_one hb
  rcases flag with flag | flag
  · have := Finset.card_le_card fun j hj => (call j hj).2
    have := F.few
    omega
  · obtain ⟨j, hj⟩ : ((U.erase m).erase b).Nonempty := Finset.card_pos.1 (by omega)
    exact flag (call j hj).1

/-- **No turned signal without an earlier turned event**, in numbers. -/
theorem no_turned_signal {s₁ s₂ s₃ s₄ s₅ u t : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄)
    (E₅ : r.Epoch s₄ s₅) (hu : s₅ ≤ u) (ht : t < T) (hS : KeepS r H q h z p s₂ t) (hL : KeepL r H q a d ρ κ h p v p' v' s₂ t)
    (I : Leg r q u t) (hp : p t ≠ 0) {f : Fin w.1.n} {Y x : ℝ} (O : Obeyed H a d ρ (h t) f Y (p t) (v t) x)
    (hN : ∀ j ∈ H, j ≠ f → h t j ≠ h u j) : False := by
  have G := F.trk.geo
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E₄.1
  have x5 := E₅.1
  obtain ⟨X, V⟩ := F.trk.sees (by omega) ht.le I hp
  obtain ⟨A, D, W, hD, hn, hA, hv, ho, hd, -⟩ := O
  obtain ⟨U, hU, c1, c2, hm⟩ := F.crowd E₁ E₂ E₃ (by omega) ht.le hS hL I hp V (f := f) fun j hj o => by
    obtain rfl := G.at_point hj o hD hn hA hv
    exact (hd j hj (by linarith [o.1]) (by linarith [o.2])).1
  obtain ⟨β, b0, b1, e1, e2, -⟩ := F.trk.leg (by omega) ht.le I
  obtain ⟨y1, y2⟩ := (V.see.aim.seg b0 b1).circle G hD hn (e1 ▸ hA) (e2 ▸ hv)
  refine F.no_rise E₁ (by omega) E₅ hu (by have := I.2.1; omega) hU c1 (fun j hj => (hm j hj).2.1) fun j hj => ?_
  obtain ⟨m1, m2, m3, m4⟩ := hm j hj
  by_contra hx
  have rj := G.row j (hU hj)
  have ne := hN j (hU hj) m1
  have ob := ho j (hU hj) m1
  have ⟨a1, a2⟩ : h u j - 1 / 4 ≤ h t j ∧ h t j ≤ h u j := by
    rcases (not_lt.1 hx).eq_or_lt with h | h
    · obtain ⟨a1, a2, -⟩ := m3 h.ge
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨a1, a2, -⟩ := m4 h
      exact ⟨a1, a2⟩
  have a3 := lt_of_le_of_ne a2 ne
  rcases m2 with h | h <;> rcases ob with h' | h' <;> rw [h, h'] at a1 a3 <;> linarith

/-- **No turned *Look* without an earlier turned event**, in numbers. -/
theorem no_turned_look {s₁ s₂ s₃ s₄ s₅ u t : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄)
    (E₅ : r.Epoch s₄ s₅) (hu : s₅ ≤ u) (ht : t < T) (hS : KeepS r H q h z p s₂ t) (hL : KeepL r H q a d ρ κ h p v p' v' s₂ t)
    (I : Leg r q u t) (hq : r.Looks t q) {X : ℝ} (V : Track.Sees H a d ρ κ h p v p' v' u X) {f : Fin w.1.n} (hf : f ∈ H)
    (o : On (a f) (d f) X 1 (p t) (v t)) (hN : ∀ j ∈ H, j ≠ f → h t j ≠ h u j) : False := by
  have G := F.trk.geo
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E₄.1
  have x5 := E₅.1
  have ut := I.2.1
  have hp := F.on_off hf o
  obtain ⟨X', V'⟩ := (F.trk.look t (by omega) ht hq).2.2.2.resolve_left fun h => hp h.1
  obtain ⟨U, hU, c1, c2, hm⟩ := F.crowd E₁ E₂ E₃ (by omega) ht.le hS hL I hp V (f := f) fun j hj o' =>
    (G.ray hj hf one_pos zero_le_one o' o).2
  obtain ⟨y1, y2⟩ := V'.see.aim.circle G (Y := X) (G.pos f hf) (G.norm f hf) (by rw [o.1, one_mul]) (by rw [o.2, one_mul])
  have down : ∀ j ∈ U, z u j < h u j := fun j hj => by
    obtain ⟨m1, m2, m3, m4⟩ := hm j hj
    by_contra hx
    have rj := G.row j (hU hj)
    have ne := hN j (hU hj) m1
    obtain ⟨a1, a2, a3⟩ := m3 (not_lt.1 hx)
    have a4 := lt_of_le_of_ne a1 (Ne.symm ne)
    rcases V'.see.fit j (hU hj) with h' | h' | ⟨-, -, h'⟩
    · rcases m2 with h | h <;> rw [h] at a3 a4 <;> rw [h'] at a2 a4 <;> linarith
    · rcases m2 with h | h <;> rw [h] at a3 a4 <;> rw [h'] at a2 a4 <;> linarith
    · obtain rfl := G.at_point hf o (G.pos j (hU hj)) (G.norm j (hU hj)) (by rw [h'.1, one_mul]) (by rw [h'.2, one_mul])
      exact m1 (G.ray (hU hj) hf one_pos zero_le_one h' o).2
  exact F.no_fall E₁ E₂ E₃ E₄ E₅ hu ht.le hS hL I hp hU c1 c2 (fun j hj => (hm j hj).2.1) down
    fun j hj => ((hm j hj).2.2.2 (down j hj)).2.2

/-- **Once kept, always kept.**  If from `s₂` to `s₆` no signal and no *Look* at a held signal is turned, then none is after it. -/
theorem kept_on {s₁ s₂ s₃ s₄ s₅ s₆ : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄)
    (E₅ : r.Epoch s₄ s₅) (E₆ : r.Epoch s₅ s₆) (hS : KeepS r H q h z p s₂ s₆) (hL : KeepL r H q a d ρ κ h p v p' v' s₂ s₆) {t : ℕ}
    (h1 : s₆ ≤ t) (h2 : t ≤ T) : KeepS r H q h z p s₂ t ∧ KeepL r H q a d ρ κ h p v p' v' s₂ t := by
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E₄.1
  have x5 := E₅.1
  have x6 := E₆.1
  obtain ⟨b, b1, b2, b3⟩ := look_in E₆ q
  induction t, h1 using Nat.le_induction with
  | base => exact ⟨hS, hL⟩
  | succ t h1 ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have start : ∀ {u}, Leg r q u t → s₅ ≤ u := fun {u} I => by
      by_contra hx
      exact I.2.2 b (by omega) (by omega) b3
    constructor
    · intro u k k1 k2 I f hf hl hz hp
      rcases (Nat.lt_succ_iff.1 k2).lt_or_eq with hk | rfl
      · exact i1 u k k1 hk I f hf hl hz hp
      by_contra hx
      push Not at hx
      rcases F.trk.foll k (by omega) (by omega) f hf with ⟨hl', -⟩ | ⟨-, -, c | ⟨-, Y, O⟩ | ⟨c, -⟩⟩
      · exact hl' hl
      · exact hz c
      · exact F.no_turned_signal E₁ E₂ E₃ E₄ E₅ (start I) (by omega) i1 i2 I hp O hx
      · exact hp c
    · intro u k X k1 k2 I hl f hf V o o' hr
      rcases (Nat.lt_succ_iff.1 k2).lt_or_eq with hk | rfl
      · exact i2 u k X k1 hk I hl f hf V o o' hr
      by_contra hx
      push Not at hx
      exact F.no_turned_look E₁ E₂ E₃ E₄ E₅ (start I) (by omega) i1 i2 I hl V hf o hx

end Flow

end numbers

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l : Fin w.1.n} {s T : ℕ}

/-- **A turned signal**: the follower `g` moves on a signal at the time `k`, on the leg of the leader that starts at `u`, and every other
follower has at `k` another height than at `u`.  The leg may start on the middle column. -/
def TurnedSignal (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (u k : ℕ) (g : Fin w.1.n) : Prop :=
  g ≠ l ∧ Leg r l u k ∧ Moves r α c k g ∧ (plc r α c k l).1 ≠ 0 ∧ ∀ j, j ≠ l → j ≠ g → (plc r α c k j).2 ≠ (plc r α c u j).2

/-- **A turned *Look***: at the time `k` the leader looks while it holds the signal of `g` for a reading `X` of its last *Look* at `u`,
`g` is not on its row under `X`, and every other follower has at `k` another height than at `u`. -/
def TurnedLook (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (u k : ℕ) (g : Fin w.1.n) : Prop :=
  g ≠ l ∧ Leg r l u k ∧ r.Looks k l ∧ (∃ X, Fits r α c l u X ∧ plc r α c k l = signalFor w.1.col (plc r α c k) 0 X g ∧
    tgt r α c k l = plc r α c k l ∧ (plc r α c k g).2 ≠ rowOf w.1.col X g) ∧
    ∀ j, j ≠ l → j ≠ g → (plc r α c k j).2 ≠ (plc r α c u j).2

/-- **No turned event** from `m` to `t`: no turned signal and no turned *Look*. -/
def Clean (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (m t : ℕ) : Prop :=
  ∀ u k g, m ≤ k → k < t → ¬ TurnedSignal r α c l u k g ∧ ¬ TurnedLook r α c l u k g

variable (P : Part r α c e l s T)

include P

/-- **The events of a part of a run are those of `Flow`**, odd `n ≥ 7`, without any further hypothesis. -/
theorem flow (hsT : s ≤ T) :
    Flow r (halfOf (plc r α c s) 0) ((halfOf (plc r α c s) 0).filter (SevenSeenOdd.Front w.1.col (plc r α c s) l)) l
      (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col)
      (far (plc r α c s) 0) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2) (fun t => (plc r α c t l).1 - 0)
      (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - 0) (fun t => (tgt r α c t l).2)
      ((palette w.1.col).card + 1 / 2) (below w.1.col l) s T := by
  have D := P.solo
  have h₀ := P.team le_rfl hsT
  have S := trek (P.mono le_rfl hsT) le_rfl fun a t a1 a2 a3 => absurd a1 (by omega)
  have ne : ∀ g ∈ halfOf (plc r α c s) 0, g ≠ l := fun g hg => (foll_ne h₀ D.odd (D.lead s)).1 (mem_half.1 hg).1
  have elev : ∀ t j, lev w.1.col (plc r α c t) j = (plc r α c t j).2 + below w.1.col j := fun t j => by unfold lev below; ring
  refine ⟨track P hsT, S.off, S.disc, S.mixed, ?_, ?_, fun t h1 h2 g hg hl hz hp => ?_, fun u h1 h2 hl h0 hP X V => ?_⟩
  · have h1 : (Finset.univ.erase l).card ≤ (halfOf (plc r α c s) 0).card :=
      Finset.card_le_card fun g hg => P.mem le_rfl hsT (Finset.ne_of_mem_erase hg)
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin] at h1
    have := D.n7
    omega
  · refine two_abs h₀ _ (fun j hj => (mem_half.1 (Finset.mem_filter.1 hj).1).1) fun j hj k hk => ?_
    obtain ⟨j1, j2, j3⟩ := Finset.mem_filter.1 hj
    obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.1 hk
    exact le_antisymm (j3 k (ne k k1) k2) (k3 j (ne j j1) j2)
  · obtain ⟨-, -, hT⟩ := D.look hl
    have h := P.team h1 h2.le
    have hm : tgt r α c (t + 1) g ≠ plc r α c t g := fun hx => hz (by simp only [hx])
    have hp' : (plc r α c t l).1 = 0 := by simpa using hp
    rcases SevenSeenOdd.foll_look h D.odd D.n7 (D.lead t) hp' (ne g hg) hT with
      ⟨hx, -⟩ | ⟨Ξ, b, hb, hR, hM, ⟨hx, -⟩ | ⟨x, β, b0, b1, hx, -, hw⟩⟩
    · exact absurd hx hm
    · exact absurd hx hm
    have k1 : (1 : ℝ) ≤ rk (palette w.1.col) b := by exact_mod_cast rk_pos hb
    have k2 : (rk (palette w.1.col) b : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le (palette w.1.col) b
    have hx' : (tgt r α c (t + 1) g).2 = (plc r α c t g).2 + β * (Ξ + x - ((plc r α c t g).2 + rk (palette w.1.col) b + 1 / 2)) := by
      rw [hx]
    refine ⟨Ξ, rk (palette w.1.col) b + 1 / 2, fun j hj hjg => ?_, fun K hK hgK hc => ?_, ⟨by linarith [hM.1], by linarith [hM.2]⟩,
      by linarith, by linarith, fun j _ => ?_, fun i _ j _ => ?_, ?_, fun hlt => ?_⟩
    · have := hR.1 j (ne j hj) hjg
      rwa [elev] at this
    · obtain ⟨j, j1, j2⟩ := SevenRiseTogether.one_exact h D.odd (D.lead t) hR K
        (fun j hj => ⟨ne j (hK hj), fun hx => hgK (hx ▸ hj)⟩) hc
      exact ⟨j, j1, by rw [← elev]; exact j2⟩
    · unfold below
      rcases Nat.lt_trichotomy (rk (palette w.1.col) b) (rk (palette w.1.col) (w.1.col j)) with h | h | h
      · have : (rk (palette w.1.col) b : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast h
        exact .inr (le_abs.2 (.inr (by linarith)))
      · exact .inl (by rw [h])
      · have : (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 ≤ rk (palette w.1.col) b := by exact_mod_cast h
        exact .inr (le_abs.2 (.inl (by linarith)))
    · unfold below
      rcases Nat.lt_or_ge (rk (palette w.1.col) (w.1.col i) + rk (palette w.1.col) (w.1.col j)) (rk (palette w.1.col) b) with h | h
      · have : (rk (palette w.1.col) (w.1.col i) : ℝ) + rk (palette w.1.col) (w.1.col j) + 1 ≤ rk (palette w.1.col) b := by exact_mod_cast h
        exact .inl (by linarith)
      · have : (rk (palette w.1.col) b : ℝ) ≤ rk (palette w.1.col) (w.1.col i) + rk (palette w.1.col) (w.1.col j) := by exact_mod_cast h
        exact .inr (by linarith)
    · rw [hx']
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> constructor <;>
        nlinarith [hM.1, hM.2, mul_nonneg b0 (sub_nonneg.2 hM.2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hM.2),
          mul_nonneg b0 (sub_nonneg.2 hM.1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hM.1)]
    · beta_reduce at hlt
      rw [hx'] at hlt
      rcases hw with ⟨-, hw, -⟩ | ⟨rfl, -⟩
      · refine ⟨by unfold below; rw [hw.1], fun hc => Finset.mem_filter.2 ⟨hg, ?_⟩⟩
        have hc' : w.1.col g = w.1.col l := by
          unfold below at hc
          have h' : ((rk (palette w.1.col) (w.1.col g) : ℕ) : ℝ) = rk (palette w.1.col) (w.1.col l) := by rw [hw.1]; linarith
          exact rk_inj (mem_palette w.1.col g) (mem_palette w.1.col l) (by exact_mod_cast h')
        refine ⟨hc', fun k hk hkl => ?_⟩
        by_cases hkg : k = g
        · rw [hkg]
        have := hw.2.2 k hk hkg (hkl.trans hw.1)
        rwa [h₀.same_abs h (mem_half.1 hg).1, h₀.same_abs h ((foll_ne h₀ D.odd (D.lead s)).2 hk)] at this
      · exact absurd hlt (not_lt.2 (le_add_of_nonneg_right (mul_nonneg b0 (by linarith [hM.2]))))
  · -- nobody waits: all are on their rows, and the leader sees a final phase
    by_contra hx
    push Not at hx
    have h0' : (plc r α c u l).1 = 0 := by simpa using h0
    have hrow : ∀ j, j ≠ l → (plc r α c u j).2 = X - below w.1.col j := fun j hj => by
      have hj' := P.mem h1 h2.le hj
      rcases V.see.fit j hj' with k | k | ⟨-, -, k⟩
      · exact absurd k (hx j hj')
      · exact k
      · refine absurd ?_ (S.off j hj')
        have := k.1
        beta_reduce at this
        rw [h0', sub_zero, one_mul] at this
        exact this.symm
    have hv : (plc r α c u l).2 = X := by
      rcases V.see.aim with ⟨g, hg, σ, -, -, -, o1, -⟩ | ⟨-, k2, -⟩
      · have h3 : (plc r α c u l).1 - 0 = σ * sigA w.1.col (plc r α c s) 0 g := o1.1
        have h4 : (plc r α c u l).2 = _ := o1.2
        rw [h0', sub_zero] at h3
        have : σ = 0 := (mul_eq_zero.1 h3.symm).resolve_right (S.off g hg)
        rw [h4, this]; ring
      · beta_reduce at k2
        rw [h0', sub_zero, abs_zero] at k2
        rw [k2]; ring
    obtain ⟨i, hi, -⟩ := S.many l l
    have hF : SeesFinal r α c u l := final_ray (P.team h1 h2.le) D.odd (D.lead u) (Ξ := X) (f := i) (σ := 0) hrow (ne i hi) le_rfl
      zero_le_one (by unfold onWay; exact Prod.ext (by simp only [h0']; ring) (by simp only [hv]; ring))
    exact hP (by simp only [mid_target P h1 h2 hl h0' hF, sub_zero])

/-- `Clean` in numbers. -/
theorem kept_of {s₁ m t : ℕ} (E : r.Epoch s s₁) (hm : s₁ ≤ m) (ht : t ≤ T) (C : Clean r α c l m t) :
    KeepS r (halfOf (plc r α c s) 0) l (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2)
      (fun t => (plc r α c t l).1 - 0) m t ∧
    KeepL r (halfOf (plc r α c s) 0) l (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col)
      (far (plc r α c s) 0) (fun t g => (plc r α c t g).2) (fun t => (plc r α c t l).1 - 0) (fun t => (plc r α c t l).2)
      (fun t => (tgt r α c t l).1 - 0) (fun t => (tgt r α c t l).2) m t := by
  have D := P.solo
  have x1 := E.1
  obtain ⟨b, b1, b2, b3⟩ := look_in E l
  constructor
  · intro u k k1 k2 I f hf hl hz hp
    have hfl := (foll_ne (P.team le_rfl (by omega)) D.odd (D.lead s)).1 (mem_half.1 hf).1
    by_contra hx
    push Not at hx
    exact (C u k f k1 k2).1 ⟨hfl, I, ⟨hl, fun h => hz (by simp only [h])⟩, by simpa using hp,
      fun j j1 j2 => hx j (P.mem le_rfl (by omega) j1) j2⟩
  · intro u k X k1 k2 I hl f hf V o o' hr
    have hfl := (foll_ne (P.team le_rfl (by omega)) D.odd (D.lead s)).1 (mem_half.1 hf).1
    have hu : s ≤ u := by
      by_contra hx
      exact I.2.2 b (by omega) (by omega) b3
    have := I.2.1
    by_contra hx
    push Not at hx
    have q1 := (P.on_at (show s ≤ k by omega) (show k ≤ T by omega) hfl).1 o
    have q2 := (P.on_at (show s ≤ k by omega) (show k ≤ T by omega) hfl).1 o'
    exact (C u k f k1 k2).2 ⟨hfl, I, hl, ⟨X, fits_of P hu (by omega) V, q1, q2.trans q1.symm, hr⟩,
      fun j j1 j2 => hx j (P.mem le_rfl (by omega) j1) j2⟩

variable {s₁ s₂ s₃ s₄ s₅ s₆ u t : ℕ}

/-- **A turned signal uses up an earlier turned event**, for every odd `n ≥ 7`, whether or not its leg starts on the middle column: if the
leg starts five epochs after `s` or later, there is a turned signal or a turned *Look* before it, later than two epochs after `s`. -/
theorem uses_up (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄) (E₅ : r.Epoch s₄ s₅) (hu : s₅ ≤ u)
    (ht : t < T) {f : Fin w.1.n} (hf : TurnedSignal r α c l u t f) :
    ∃ u' k g, s₂ ≤ k ∧ k < t ∧ (TurnedSignal r α c l u' k g ∨ TurnedLook r α c l u' k g) := by
  by_contra hx
  push Not at hx
  obtain ⟨hfl, I, hm, hp, hN⟩ := hf
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E₄.1
  have x5 := E₅.1
  have ut := I.2.1
  obtain ⟨hS, hL⟩ := kept_of P E₁ x2 ht.le hx
  obtain ⟨Y, O, -⟩ := SevenOddRest.obeyed P (by omega) ht hfl hm hp
  exact (flow P (by omega)).no_turned_signal E₁ E₂ E₃ E₄ E₅ hu ht hS hL I (by simpa using hp) O fun j hj hjf =>
    hN j ((foll_ne (P.team le_rfl (by omega)) P.solo.odd (P.solo.lead s)).1 (mem_half.1 hj).1) hjf

/-- **Turned signals do not start again**, odd `n ≥ 7`.  The window has six epochs, from `s` to `s₆`.  If there is no turned event from
`s₂` to `s₆`, then no signal is turned from `s₂` on, for as long as the leader stays near the middle column. -/
theorem never_again (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄) (E₅ : r.Epoch s₄ s₅)
    (E₆ : r.Epoch s₅ s₆) (C : Clean r α c l s₂ s₆) (h1 : s₂ ≤ t) (h2 : t < T) (g : Fin w.1.n) : ¬ TurnedSignal r α c l u t g := by
  intro hg
  by_cases h6 : t < s₆
  · exact (C u t g h1 h6).1 hg
  obtain ⟨hgl, I, hm, hp, hN⟩ := hg
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E₄.1
  have x5 := E₅.1
  have x6 := E₆.1
  obtain ⟨b, b1, b2, b3⟩ := look_in E₆ l
  have hu : s₅ ≤ u := by
    by_contra hx
    exact I.2.2 b (by omega) (by omega) b3
  have F := flow P (by omega)
  obtain ⟨hS, hL⟩ := kept_of P E₁ x2 (show s₆ ≤ T by omega) C
  obtain ⟨hS, hL⟩ := F.kept_on E₁ E₂ E₃ E₄ E₅ E₆ hS hL (show s₆ ≤ t by omega) h2.le
  obtain ⟨Y, O, -⟩ := SevenOddRest.obeyed P (by omega) h2 hgl hm hp
  exact F.no_turned_signal E₁ E₂ E₃ E₄ E₅ hu h2 hS hL I (by simpa using hp) O fun j hj hjf =>
    hN j ((foll_ne (P.team le_rfl (by omega)) P.solo.odd (P.solo.lead s)).1 (mem_half.1 hj).1) hjf

/-- **After such a window every signal is right**, odd `n ≥ 7`, also on a leg from the middle column: the leader is at the signal point for
the true colour of `g` under a reading `Ξ` of its last *Look*, and `g` goes down, not below its row under `Ξ`. -/
theorem right_for_ever (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄) (E₅ : r.Epoch s₄ s₅)
    (E₆ : r.Epoch s₅ s₆) (C : Clean r α c l s₂ s₆) (h1 : s₆ ≤ t) (h2 : t < T) {g : Fin w.1.n} (hg : g ≠ l) (hm : Moves r α c t g)
    (hp : (plc r α c t l).1 ≠ 0) :
    ∃ u Ξ, Leg r l u t ∧ Fits r α c l u Ξ ∧ plc r α c t l = signalFor w.1.col (plc r α c t) 0 Ξ g ∧
      rowOf w.1.col Ξ g ≤ (tgt r α c (t + 1) g).2 ∧ (tgt r α c (t + 1) g).2 ≤ (plc r α c t g).2 := by
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E₄.1
  have x5 := E₅.1
  have x6 := E₆.1
  obtain ⟨b, b1, b2, b3⟩ := look_in E₆ l
  obtain ⟨u, u1, I⟩ := Leg.exists (t := t) ⟨b, b1, by omega, b3⟩
  have ut := I.2.1
  have F := flow P (by omega)
  obtain ⟨X, V⟩ := F.trk.sees (by omega) h2.le I (by simpa using hp)
  obtain ⟨Y, O, -⟩ := SevenOddRest.obeyed P (by omega) h2 hg hm hp
  have hx : ∃ j, j ≠ l ∧ j ≠ g ∧ (plc r α c t j).2 = (plc r α c u j).2 := by
    by_contra hx
    push Not at hx
    exact never_again P E₁ E₂ E₃ E₄ E₅ E₆ C (by omega) h2 g ⟨hg, I, hm, hp, hx⟩
  obtain ⟨j, j1, j2, j3⟩ := hx
  obtain ⟨g1, g2, g3, -⟩ := F.right (by omega) h2 I V O ⟨j, P.mem le_rfl (by omega) j1, j2, j3⟩
  exact ⟨u, X, I, fits_of P (by omega) (by omega) V, (P.on_at (by omega) h2.le hg).1 g1, by rw [SevenSeenService.row_at]; exact g2, g3⟩

/-- **What a signal on a leg from the middle column needs before it**, odd `n ≥ 7`, five epochs after `s`, if there is no turned event from
`s₂` to `t`.  When the leader leaves the middle column at `u` it rests at the height `X`, somebody waits on `X`, and all others are exactly
on `X` or on their rows.  No last signal is obeyed between `u` and `t`, unless all wait on `X`.  The signal itself is right for `X`. -/
theorem from_mid (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄) (E₅ : r.Epoch s₄ s₅) (hu : s₅ ≤ u)
    (ht : t < T) (C : Clean r α c l s₂ t) {g : Fin w.1.n} (hg : g ≠ l) (hf : FromMid r α c l u t g) :
    ∃ X, plc r α c u l = (0, X) ∧ (∃ j, j ≠ l ∧ (plc r α c u j).2 = X) ∧
      (∀ j, j ≠ l → (plc r α c u j).2 = X ∨ (plc r α c u j).2 = rowOf w.1.col X j) ∧
      ((∀ k j, u < k → k < t → j ≠ l → Moves r α c k j → (plc r α c k l).1 ≠ 0) ∨ ∀ j, j ≠ l → (plc r α c u j).2 = X) ∧
      plc r α c t l = signalFor w.1.col (plc r α c t) 0 X g ∧
      rowOf w.1.col X g ≤ (tgt r α c (t + 1) g).2 ∧ (tgt r α c (t + 1) g).2 ≤ (plc r α c t g).2 := by
  obtain ⟨I, hm, hp, h0⟩ := hf
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E₄.1
  have x5 := E₅.1
  have ut := I.2.1
  have D := P.solo
  have F := flow P (by omega)
  have ne : ∀ g ∈ halfOf (plc r α c s) 0, g ≠ l := fun g hg =>
    (foll_ne (P.team le_rfl (by omega)) D.odd (D.lead s)).1 (mem_half.1 hg).1
  have me : ∀ {g}, g ≠ l → g ∈ halfOf (plc r α c s) 0 := fun hg => P.mem le_rfl (show s ≤ T by omega) hg
  obtain ⟨hS, hL⟩ := kept_of P E₁ x2 ht.le C
  obtain ⟨X, V⟩ := F.trk.sees (by omega) ht.le I (by simpa using hp)
  obtain ⟨β, -, -, f1, -⟩ := F.trk.leg (by omega) ht.le I
  have hP : (tgt r α c (u + 1) l).1 - 0 ≠ 0 := fun hx => hp (by
    rw [hx, h0] at f1
    simpa using f1)
  obtain ⟨⟨i, i1, i2⟩, c2, c3⟩ := F.column E₁ E₂ E₃ ht.le hS hL (by omega) I le_rfl (by simp only [h0, sub_zero]) hP V
  have hv : (plc r α c u l).2 = X := by
    rcases V.see.aim with ⟨g, hg, σ, -, -, -, o1, -⟩ | ⟨-, k2, -⟩
    · have h3 : (plc r α c u l).1 - 0 = σ * sigA w.1.col (plc r α c s) 0 g := o1.1
      have h4 : (plc r α c u l).2 = _ := o1.2
      rw [h0, sub_zero] at h3
      have : σ = 0 := (mul_eq_zero.1 h3.symm).resolve_right (F.off g hg)
      rw [h4, this]; ring
    · beta_reduce at k2
      rw [h0, sub_zero, abs_zero] at k2
      rw [k2]; ring
  obtain ⟨Y, O, -⟩ := SevenOddRest.obeyed P (by omega) ht hg hm hp
  have hx : ∃ j, j ≠ l ∧ j ≠ g ∧ (plc r α c t j).2 = (plc r α c u j).2 := by
    by_contra hx
    push Not at hx
    obtain ⟨u', k, g', k1, k2, k3⟩ := uses_up P E₁ E₂ E₃ E₄ E₅ hu ht ⟨hg, I, hm, hp, hx⟩
    exact k3.elim (C u' k g' k1 k2).1 (C u' k g' k1 k2).2
  obtain ⟨j, j1, j2, j3⟩ := hx
  obtain ⟨g1, g2, g3, -⟩ := F.right (by omega) ht I V O ⟨j, me j1, j2, j3⟩
  refine ⟨X, Prod.ext h0 hv, ⟨i, ne i i1, i2⟩, fun j hj => c2 j (me hj), ?_, (P.on_at (by omega) ht.le hg).1 g1,
    by rw [SevenSeenService.row_at]; exact g2, g3⟩
  rcases c3 with c3 | ⟨c3, -⟩
  · refine .inl fun k j k1 k2 hj hmj => ?_
    by_cases hk : (plc r α c k l).1 = 0
    · obtain ⟨y1, y2⟩ := hmj
      have y3 : (tgt r α c (k + 1) j).2 ≠ (plc r α c k j).2 := fun hy => by
        obtain ⟨-, -, hT⟩ := D.look y1
        rcases SevenSeenOdd.foll_look (P.team (by omega) (by omega)) D.odd D.n7 (D.lead k) hk hj hT with
          ⟨hx, -⟩ | ⟨Ξ, b, -, -, -, ⟨hx, -⟩ | ⟨x, β, -, -, hx, -⟩⟩
        · exact y2 hx
        · exact y2 hx
        · exact y2 (Prod.ext (by rw [hx]) hy)
      simpa using c3 k k1 k2 j (me hj) y1 y3
    · exact hk
  · exact .inr fun j hj => c3 j (me hj)

/-- **The exits of `SevenRiseTogether.uses_up` are gone**: a signal that is turned in the sense of `SevenRiseTogether.Turned` uses up an
earlier turned event for every odd `n ≥ 7`.  The exit `Few` for `n = 7` and the signals on legs from the middle column are not needed. -/
theorem uses_up_seven (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄) (E₅ : r.Epoch s₄ s₅)
    (hu : s₅ ≤ u) (ht : t < T) {f : Fin w.1.n} (hf : SevenRiseTogether.Turned r α c l u t f) :
    ∃ u' k g, s₂ ≤ k ∧ k < t ∧ (TurnedSignal r α c l u' k g ∨ TurnedLook r α c l u' k g) :=
  uses_up P E₁ E₂ E₃ E₄ E₅ hu ht ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩

/-- **Every block of six epochs before a turned signal holds a turned event** in its last four epochs, odd `n ≥ 7`. -/
theorem block_holds (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄) (E₅ : r.Epoch s₄ s₅)
    (E₆ : r.Epoch s₅ s₆) (h1 : s₆ ≤ t) (h2 : t < T) {f : Fin w.1.n} (hf : TurnedSignal r α c l u t f) :
    ∃ u' k g, s₂ ≤ k ∧ k < s₆ ∧ (TurnedSignal r α c l u' k g ∨ TurnedLook r α c l u' k g) := by
  by_contra hx
  push Not at hx
  have x3 := E₃.1
  have x4 := E₄.1
  have x5 := E₅.1
  have x6 := E₆.1
  exact never_again P E₁ E₂ E₃ E₄ E₅ E₆ hx (by omega) h2 f hf

end runs

end SevenMidLegs

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
