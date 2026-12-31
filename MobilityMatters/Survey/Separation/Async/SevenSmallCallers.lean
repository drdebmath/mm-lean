module

public import MobilityMatters.Survey.Separation.Async.SevenCallerChain

/-!
# Seventh revision for `separation/async`: small teams with callers.  Under own ranks, with two colours and even `n ≥ 10`, late signals are right and held

Hub task 7325, which continues 7320 (`Async/SevenCallerChain.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious
Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on pp. 187-188, LAST SIGNAL on p. 188.
**The program is our own seventh revision, "our revised program"** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here
says that the paper is right or wrong.  The paper has no statement of this form; all statements below are ours.  No survey row is booked.

| source | Lean (`SevenSmallCallers.`) | status |
|---|---|---|
| ours: a held half with three no-callers fixes the level | `fixes` (with `called`, `rests`, `started`, `places`) | PROVED (CONDITIONAL: `Track`) |
| p. 187, the signals of a half whose level the other half fixes | `Guided` | DEFINITION (`Track` with one no-caller and the clause `fixed`) |
| ours: level, held and called back in such a half | `Guided.level`, `Guided.keeps`, `Guided.right` | PROVED (CONDITIONAL: `Guided`) |
| ours: a half is `Guided` if the other half has three no-callers | `guided_of` | PROVED (CONDITIONAL: `Field`, two colours, own ranks) |
| ours: both halves are right and held if one has three no-callers | `both_from`, `held_field` | PROVED (CONDITIONAL: the same; 21 epochs) |
| ours: the two halves have `n - 4` no-callers together at least | `count`, `three_ten`, `eight_left` | PROVED (CONDITIONAL: `Field`) |
| ours: even `n ≥ 10`, two colours: all late signals are right and held | `held_ten` | PROVED (CONDITIONAL: `Seen`, `Inside`, own ranks on the stretch; 21 epochs) |
| ours: the same teams: after a late last signal no leader leaves its base column | `stays_ten` | PROVED (CONDITIONAL: the same; 24 epochs) |
| p. 188, ours: at a late last signal nothing from a signal is pending | `pending_ten` | PROVED (CONDITIONAL: the same; 22 epochs) |
| ours: the three for `n = 8`, if some half has three no-callers | `held_eight`, `stays_eight`, `pending_eight` | PROVED (CONDITIONAL: the same and `SomeThree`) |
| ours: conclusions of `LateRight`, `SomeRight`, `LateStill`, even `n ≥ 10`, two colours | `lateRight_ten`, `someRight_ten`, `lateStill_ten` | PROVED from `LateOwn` (CONDITIONAL: `LateOwn` is OPEN) |
| ours: conclusions of `LateRight` and `LateStill` for `n = 8` | `late_eight` | PROVED from `LateOwn` (CONDITIONAL: `LateOwn` is OPEN, and `SomeThree`) |
| ours: `n = 8` with exactly two no-callers in each half | - | NOT PROVED, see below |

**The hypotheses.**  `Field` (`SevenHeldSignals.lean`): even `n ≥ 8`, two leaders near their bases and not outside, no waiting state, no homecoming,
every view of a leader a service or a final phase; `field_of` gives it from `Seen` (`SevenStartEnds.lean`) and `Inside` (`SevenSeen.lean`) on the
stretch, in an admitted run whose start has the frame `(α, c)`, with two colours or more.  That these two hold late is not proved here.  "Two
colours" is `(palette w.1.col).card ≤ 2`.  "Own ranks": every last signal of the stretch is an `OwnRank` (`SevenLateClear.lean`), the text of the
open statement `SevenStillSignals.LateOwn`.  A *caller* (`Caller`, `ThreeClean.lean`) is the closest follower of the colour of a leader; a
*no-caller* of a half (`SevenCallerChain.noCallers`) is the caller of neither leader.  `SomeThree`: some half has three no-callers.

## The answer to the questions of the task

1. *What is pending at a late last signal, and from which older signal?*  Nothing from a signal: every follower of either half rests, or is on its
   way from an older LAST signal (`pending_ten`, `pending_eight`).
2. *Is every late signal right and held?*  Under `Seen`, `Inside` and own ranks on the stretch: yes for all even `n ≥ 10` with two colours, also in
   a half with both callers, and for `n = 8` if some half has three no-callers.
3. *Consequences:* the conclusions of `LateRight`, `SomeRight` and `LateStill` for even `n ≥ 10` and two colours; of the open statements
   only `LateOwn` is used, and `Seen` and `Inside` stay premises inside the conclusions, as in the originals.

## Why

There are at most two callers, so for `n ≥ 10` some half has three no-callers (`count`).  By `SevenCallerChain` this half is right and held.  Then it
fixes the level for BOTH leaders, however many callers the other half has:

* **Fixed** (`fixes`).  Let the held half be seen under `X` and later under `Y ≠ X`, with `|X - Y| ≤ 1/3`.  A no-caller that is not at the signal
  point of its leader rests.  Going through the signals in between, every landing is `X`, a row under `X`, or `X - 1` with the rank `2`
  (`Lands`).  None of these heights fits `Y`.  So each of the three no-callers has its leader at its signal point at the first or at the last time;
  but a leader is at one signal point at a time, so there are two of them at most.
* **The other half** (`Guided`).  Every reading of a signal or of a leader also shows the held half (`reads_shows`, `look_shows`).  So the level of a
  signal is the level of the last view, and a leader at a signal point never reads another level.  That a leader called back gives no signal needs
  one no-caller of its own half only, and `n ≥ 8` gives one (`noCallers_some`).

## Computed, not proved here

A random search in exact integer arithmetic, 12.5 CPU-minutes, posted on the task before the proof.  Idle starts (place = target), two colours: `n =
8`, 343,049 signals and 213,903 last signals; `n = 10`, 238,711 and 112,359: no wrong rank, no level but that of the last view, nothing pending from a
signal at a last signal.  The start of task 7160 and its neighbours, `n = 8`: the same.  Planted starts, which a run need not reach: wrong ranks for `n
= 8` and `n = 10`, all in epoch 0, none in the epochs 1 to 5.  Control: the homecoming of task 7160 was found by the same program for `n = 6` and `n =
8`.  The search is random and not exhaustive.

## Not proved here

* `n = 8` when each half has one caller and two no-callers.  By `eight_left` this is the only case left for two colours.  Neither half then
  fixes the level alone; the search found no failure there.
* Three colours or more.
* `LateOwn`, and that `Seen` and `Inside` hold late.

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

namespace SevenSmallCallers

open SevenSpan (plc tgt)
open SevenNoSink (looks_same Moves)
open SevenSeenService
open SevenLastThenSignal (last_such)
open SevenLateSignals (last_look LeadReads RightSignal Reads half_three)
open SevenHeldSignals (Field field_of Gives HeldUntil)
open SevenHeldService (AllHeld way_on still half_or)
open SevenApartTwo (drift one_way)
open SevenLateClear (OwnRank)
open SevenOwnRank (AllRight)
open SevenRecentMover (caller_of one_caller)
open SevenCallerChain

/-! ## A held half fixes the level -/

section fixes

variable {N : ℕ} {H Q : Finset (Fin N)} {a d ρ κ : Fin N → ℝ} {Lk : ℕ → Prop} {Sg Ls : ℕ → Fin N → Prop} {h z : ℕ → Fin N → ℝ}
  {p v p' v' : ℕ → ℝ} {μ : ℕ → ℕ} {T : ℕ}

/-- The leader is at the signal point of `g`, under some level. -/
def AtPoint (a d : Fin N → ℝ) (p v : ℕ → ℝ) (g : Fin N) (t : ℕ) : Prop := ∃ Z, On (a g) (d g) Z 1 (p t) (v t)

/-- The heights at which a no-caller `g` can rest while the level `X` is read: `X`, its row, and `X - 1` for the rank `2` (the row under
`X + 3/2`). -/
def Lands (ρ : Fin N → ℝ) (X : ℝ) (g : Fin N) (y : ℝ) : Prop := y = X ∨ y = X - ρ g ∨ (y = X - 1 ∧ ρ g = 5 / 2)

/-- The leader is at the signal point of one follower at most. -/
theorem at_one (G : Geo H a d ρ κ) {g g' : Fin N} (hg : g ∈ H) (hg' : g' ∈ H) {t : ℕ} (o : AtPoint a d p v g t)
    (o' : AtPoint a d p v g' t) : g' = g := by
  obtain ⟨Z, o⟩ := o
  obtain ⟨Z', o'⟩ := o'
  have e := level_eq G hg o (circ_of G hg' o')
  subst e
  exact (same_ray G hg hg' o zero_le_one o').2

/-- **A signal to a no-caller of a held half**, from the seventh epoch on: the leader is at the signal point until the follower is on its row, and
there the follower rests. -/
theorem called (S : Track H Q a d ρ κ Lk Sg Ls h z p v p' v' μ T) {k : ℕ} (h1 : μ 6 ≤ k) (kT : k < T) {c : Fin N} (hc : c ∈ Q)
    (hx : Sg k c) {Z : ℝ} (C : Call H a d ρ κ (h k) c Z (p k) (v k) (z (k + 1) c)) :
    On (a c) (d c) Z 1 (p k) (v k) ∧ Z - ρ c ≤ z (k + 1) c ∧ ∀ j, k ≤ j → j ≤ T → On (a c) (d c) Z 1 (p j) (v j) ∨
      (h j c ≤ Z - ρ c ∧ ((∀ u, k < u → u < j → ¬ Sg u c) → h j c = Z - ρ c)) := by
  obtain ⟨i, Y, g, σ, σ', i1, i2, i3, i4, V, C', st, e⟩ := S.right_free (n := 4) (by omega) h1 kT hc hx
  have eZ := level_eq S.geo (S.sub hc) st.1 C.circ
  subst eZ
  have m0 := S.mono 0 6 (by omega)
  refine ⟨st.1, e, fun j kj jT => ?_⟩
  rcases S.keeps (show μ 5 ≤ i from i1) i2 kj jT i3 i4 V (S.sub hc) st with hs | ⟨w, w1, w2, w3, w4⟩
  · exact .inl hs.1
  have f1 := S.fall c hc w j (by omega) w2.le jT
  refine .inr ⟨by rw [← w4]; exact f1, fun ns => ?_⟩
  have := (S.after k c (by omega) hx j j (by omega) le_rfl jT fun u u1 u2 => ⟨ns u u1 u2, S.noLast hc (by omega) (by omega)⟩).1
  linarith

/-- A no-caller that is not called, and at whose signal point the leader is neither at the first nor at the last time, rests. -/
theorem rests (S : Track H Q a d ρ κ Lk Sg Ls h z p v p' v' μ T) {k i : ℕ} (h1 : μ 7 ≤ k) (ki : k ≤ i) (iT : i ≤ T) {o : Fin N}
    (ho : o ∈ Q) (ns : ∀ u, k ≤ u → u < i → ¬ Sg u o) (n1 : ¬ AtPoint a d p v o k) (n2 : ¬ AtPoint a d p v o i) : h i o = h k o := by
  have m0 := S.mono 0 6 (by omega)
  by_contra hne
  obtain ⟨k', k1, k2, k3, -, k5⟩ := S.pend (n := 6) (by omega) ho h1 ki iT hne ns
  have k1 : μ 6 ≤ k' := k1
  obtain ⟨-, -, -, Z, C⟩ := S.sig k' o (by omega) (by omega) k3
  obtain ⟨-, -, hs⟩ := called S k1 (by omega) ho k3 C
  have e1 := ((hs k k2.le (by omega)).resolve_left fun h => n1 ⟨_, h⟩).2 fun u u1 u2 => k5 u u1 (by omega)
  have e2 := ((hs i (by omega) iT).resolve_left fun h => n2 ⟨_, h⟩).2 k5
  exact hne (e2.trans e1.symm)

/-- **No signal under a much lower level** before a time at which `Y` is read, `Y` close to `X`: the called follower would go too low. -/
theorem not_low (S : Track H Q a d ρ κ Lk Sg Ls h z p v p' v' μ T) {k j : ℕ} (h1 : μ 7 ≤ k) (kj : k < j) (jT : j ≤ T) {X Y : ℝ}
    (sY : ∀ c ∈ Q, Seen1 (a c) (d c) (ρ c) Y (h j c) (p j) (v j)) (hXY : |X - Y| ≤ 1 / 3) (hne : X ≠ Y) {g : Fin N} {Z : ℝ} (hg : g ∈ Q)
    (hx : Sg k g) (C : Call H a d ρ κ (h k) g Z (p k) (v k) (z (k + 1) g)) (hZ : Z ≤ X - 1) {o : Fin N} (ho : o ∈ Q) (hog : o ≠ g)
    (L : Lands ρ X o (h k o)) : False := by
  have G := S.geo
  have m0 := S.mono 0 7 (by omega)
  have m1 := S.mono 6 7 (by omega)
  have q := abs_le.1 hXY
  obtain ⟨-, -, hs⟩ := called S (by omega) (by omega) hg hx C
  have r1 := G.row g (S.sub hg)
  have st : ∀ u, k ≤ u → u ≤ j → On (a g) (d g) Z 1 (p u) (v u) := fun u u1 u2 => (hs u u1 (by omega)).resolve_right fun hx => by
    have f := S.fall g hg u j (by omega) u2 jT
    have := hx.1
    rcases sY g hg with e | e | ⟨e, -, -⟩ <;> linarith [q.1, q.2]
  have no : ∀ u, k ≤ u → u ≤ j → ¬ AtPoint a d p v o u := fun u u1 u2 h => hog (at_one G (S.sub hg) (S.sub ho) ⟨_, st u u1 u2⟩ h)
  have ns : ∀ u, k ≤ u → u < j → ¬ Sg u o := fun u u1 u2 hu => by
    obtain ⟨-, -, -, Z', C'⟩ := S.sig u o (by omega) (by omega) hu
    exact no u u1 u2.le ⟨_, (called S (by omega) (by omega) ho hu C').1⟩
  have e := rests S h1 kj.le jT ho ns (no k le_rfl kj.le) (no j kj.le le_rfl)
  have r2 := G.row o (S.sub ho)
  have t : h k o ≤ Z := by rcases C.others o (S.sub ho) hog with e' | e' <;> linarith
  rcases sY o ho with e' | e' | ⟨-, -, e'⟩
  · linarith [q.1, q.2]
  · rcases L with l | l | ⟨l, l'⟩
    · linarith
    · exact hne (by linarith)
    · linarith [q.1, q.2]
  · exact no j kj.le le_rfl ⟨_, e'⟩

/-- A signal that is still held at the time `i`, at which `X` is read, sends its follower to one of the heights `Lands`. -/
theorem started (S : Track H Q a d ρ κ Lk Sg Ls h z p v p' v' μ T) (hρ : ∀ g ∈ H, ρ g = 3 / 2 ∨ ρ g = 5 / 2) {k i j : ℕ}
    (h1 : μ 7 ≤ k) (ki : k < i) (ij : i ≤ j) (jT : j ≤ T) {X Y : ℝ} (sX : ∀ c ∈ Q, Seen1 (a c) (d c) (ρ c) X (h i c) (p i) (v i))
    (sY : ∀ c ∈ Q, Seen1 (a c) (d c) (ρ c) Y (h j c) (p j) (v j)) (hXY : |X - Y| ≤ 1 / 3) (hne : X ≠ Y) {g : Fin N} {Z : ℝ} (hg : g ∈ Q)
    (hx : Sg k g) (C : Call H a d ρ κ (h k) g Z (p k) (v k) (z (k + 1) g)) (st : On (a g) (d g) Z 1 (p i) (v i))
    (ns : ∀ u, k < u → u < i → ¬ Sg u g) {o : Fin N} (ho : o ∈ Q) (hog : o ≠ g) : Lands ρ X g (Z - ρ g) := by
  have G := S.geo
  have m0 := S.mono 0 7 (by omega)
  have m1 := S.mono 6 7 (by omega)
  have rg := G.row g (S.sub hg)
  have ro := G.row o (S.sub ho)
  obtain ⟨-, own, hs⟩ := called S (by omega) (by omega) hg hx C
  have zl := (S.after k g (by omega) hx i i ki le_rfl (by omega) fun u u1 u2 => ⟨ns u u1 u2, S.noLast hg (by omega) (by omega)⟩).1
  by_cases hl : h i g ≤ Z - ρ g
  · rcases sX g hg with e | e | ⟨-, -, e⟩
    · exact .inl (by linarith)
    · exact .inr (.inl (by linarith))
    · have := level_eq G (S.sub hg) st (circ_of G (S.sub hg) e)
      exact .inr (.inl (by rw [this]))
  have all : ∀ u, k ≤ u → u ≤ i → On (a g) (d g) Z 1 (p u) (v u) := fun u u1 u2 => (hs u u1 (by omega)).resolve_right fun hx =>
    hl ((S.fall g hg u i (by omega) u2 (by omega)).trans hx.1)
  have no : ∀ u, k ≤ u → u ≤ i → ¬ AtPoint a d p v o u := fun u u1 u2 h => hog (at_one G (S.sub hg) (S.sub ho) ⟨_, all u u1 u2⟩ h)
  have e := rests S h1 ki.le (by omega) ho (fun u u1 u2 hu => by
    obtain ⟨-, -, -, Z', C'⟩ := S.sig u o (by omega) (by omega) hu
    exact no u u1 u2.le ⟨_, (called S (by omega) (by omega) ho hu C').1⟩) (no k le_rfl ki.le) (no i ki.le le_rfl)
  have eo : h k o = X ∨ h k o = X - ρ o := by
    rw [← e]
    rcases sX o ho with e | e | ⟨-, -, e⟩
    · exact .inl e
    · exact .inr e
    · exact absurd ⟨_, e⟩ (no i ki.le le_rfl)
  have top : h i g ≤ X := by rcases sX g hg with e | e | ⟨-, e, -⟩ <;> linarith
  rcases C.others o (S.sub ho) hog with e1 | e1 <;> rcases eo with e2 | e2
  · exact .inr (.inl (by linarith))
  · exact (not_low S h1 (by omega) jT sY hXY hne hg hx C (by linarith) ho hog (.inr (.inl e2))).elim
  · rcases hρ o (S.sub ho) with r | r <;> rcases hρ g (S.sub hg) with r' | r'
    · exact .inl (by linarith)
    · exact .inr (.inr ⟨by linarith, r'⟩)
    · linarith
    · exact .inl (by linarith)
  · exact .inr (.inl (by linarith))

/-- **Where the no-callers of a held half are** at a time `t` after `X` was read at the time `i`: the leader is at the signal point of `g`, or `g`
is at one of the heights `Lands`, or it is where it was at the time `i` and the leader was at its signal point then. -/
theorem places (S : Track H Q a d ρ κ Lk Sg Ls h z p v p' v' μ T) (hρ : ∀ g ∈ H, ρ g = 3 / 2 ∨ ρ g = 5 / 2) {i t j : ℕ}
    (h1 : μ 8 ≤ i) (it : i ≤ t) (tj : t ≤ j) (jT : j ≤ T) {X Y : ℝ} (sX : ∀ c ∈ Q, Seen1 (a c) (d c) (ρ c) X (h i c) (p i) (v i))
    (sY : ∀ c ∈ Q, Seen1 (a c) (d c) (ρ c) Y (h j c) (p j) (v j)) (hXY : |X - Y| ≤ 1 / 3) (hne : X ≠ Y)
    (all : ∀ k c Z, i ≤ k → k < t → c ∈ Q → Sg k c → Call H a d ρ κ (h k) c Z (p k) (v k) (z (k + 1) c) → Lands ρ X c (Z - ρ c))
    {g o : Fin N} (hg : g ∈ Q) (ho : o ∈ Q) (hog : o ≠ g) :
    AtPoint a d p v g t ∨ Lands ρ X g (h t g) ∨ (h t g = h i g ∧ AtPoint a d p v g i) := by
  have m0 := S.mono 0 6 (by omega)
  have m1 := S.mono 6 7 (by omega)
  have m2 := S.mono 7 8 (by omega)
  by_cases o1 : AtPoint a d p v g t
  · exact .inl o1
  refine .inr ?_
  by_cases hex : ∃ u, i ≤ u ∧ u < t ∧ Sg u g
  · obtain ⟨u, u1, u2, u3, u4⟩ := last_such (P := fun u => Sg u g) hex
    obtain ⟨-, -, -, Z, C⟩ := S.sig u g (by omega) (by omega) u3
    obtain ⟨-, -, hs⟩ := called S (by omega) (by omega) hg u3 C
    rw [((hs t u2.le (by omega)).resolve_left fun h => o1 ⟨_, h⟩).2 u4]
    exact .inl (all u g Z u1 u2 hg u3 C)
  have ns : ∀ u, i ≤ u → u < t → ¬ Sg u g := fun u u1 u2 hu => hex ⟨u, u1, u2, hu⟩
  by_cases o2 : AtPoint a d p v g i
  · by_cases e : h t g = h i g
    · exact .inr ⟨e, o2⟩
    obtain ⟨k, k1, k2, k3, -, k5⟩ := S.pend (n := 7) (by omega) hg h1 it (by omega) e ns
    have k1 : μ 7 ≤ k := k1
    obtain ⟨-, -, -, Z, C⟩ := S.sig k g (by omega) (by omega) k3
    obtain ⟨-, -, hs⟩ := called S (by omega) (by omega) hg k3 C
    have e2 := ((hs t (by omega) (by omega)).resolve_left fun h => o1 ⟨_, h⟩).2 k5
    rcases hs i k2.le (by omega) with st | ⟨-, e1⟩
    · rw [e2]
      exact .inl (started S hρ k1 k2 (by omega) jT sX sY hXY hne hg k3 C st (fun u u1 u2 => k5 u u1 (by omega)) ho hog)
    · exact absurd (e2.trans (e1 fun u u1 u2 => k5 u u1 (by omega)).symm) e
  · rw [rests S (by omega) it (by omega) hg ns o2 o1]
    rcases sX g hg with e | e | ⟨-, -, e⟩
    · exact .inl (.inl e)
    · exact .inl (.inr (.inl e))
    · exact absurd ⟨_, e⟩ o2

/-- **A held half fixes the level.**  All no-callers of a half with three of them are seen under `X` at the time `i` and under `Y` at a later time `j`,
and `|X - Y| ≤ 1/3`.  Then `X = Y`, nine epochs after the start of the `Track`.  The signals of its own leader between `i` and `j` may be many. -/
theorem fixes (S : Track H Q a d ρ κ Lk Sg Ls h z p v p' v' μ T) (hρ : ∀ g ∈ H, ρ g = 3 / 2 ∨ ρ g = 5 / 2) {i j : ℕ}
    (h1 : μ 8 ≤ i) (ij : i ≤ j) (jT : j ≤ T) {X Y : ℝ} (sX : ∀ c ∈ Q, Seen1 (a c) (d c) (ρ c) X (h i c) (p i) (v i))
    (sY : ∀ c ∈ Q, Seen1 (a c) (d c) (ρ c) Y (h j c) (p j) (v j)) (hXY : |X - Y| ≤ 1 / 3) : X = Y := by
  by_contra hne
  have G := S.geo
  have q := abs_le.1 hXY
  have m0 := S.mono 0 6 (by omega)
  have m1 := S.mono 6 7 (by omega)
  have m2 := S.mono 7 8 (by omega)
  have two : ∀ c, ∃ o ∈ Q, ∃ o' ∈ Q, o ≠ c ∧ o' ≠ c ∧ o ≠ o' := fun c => by
    obtain ⟨o, ho, o', ho', hoo⟩ := Finset.one_lt_card.1 (show 1 < (Q.erase c).card by
      have := Finset.pred_card_le_card_erase (s := Q) (a := c); have := S.three; omega)
    rw [Finset.mem_erase] at ho ho'
    exact ⟨o, ho.2, o', ho'.2, ho.1, ho'.1, hoo⟩
  have all : ∀ k c Z, i ≤ k → k < j → c ∈ Q → Sg k c → Call H a d ρ κ (h k) c Z (p k) (v k) (z (k + 1) c) → Lands ρ X c (Z - ρ c) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro c Z k1 k2 hc hx C
    obtain ⟨oc, own, -⟩ := called S (by omega) (by omega) hc hx C
    obtain ⟨o, ho, hoc, L⟩ : ∃ o ∈ Q, o ≠ c ∧ Lands ρ X o (h k o) := by
      have P : ∀ g ∈ Q, g ≠ c → Lands ρ X g (h k g) ∨ (h k g = h i g ∧ AtPoint a d p v g i) := fun g hg hgc =>
        (places S hρ h1 k1 k2.le jT sX sY hXY hne (fun k' c' Z' a1 a2 => ih k' a2 c' Z' a1 (by omega)) hg hc (Ne.symm hgc)).resolve_left
          fun h => hgc (at_one G (S.sub hc) (S.sub hg) ⟨_, oc⟩ h)
      obtain ⟨o, ho, o', ho', n1, n2, n3⟩ := two c
      rcases P o ho n1 with L | ⟨-, L⟩
      · exact ⟨o, ho, n1, L⟩
      rcases P o' ho' n2 with L' | ⟨-, L'⟩
      · exact ⟨o', ho', n2, L'⟩
      · exact absurd (at_one G (S.sub ho') (S.sub ho) L' L) n3
    by_cases hZ : Z ≤ X - 1
    · exact (not_low S (by omega) k2 jT sY hXY hne hc hx C hZ ho hoc L).elim
    have ro := G.row o (S.sub ho)
    have rc := G.row c (S.sub hc)
    have top : h k c ≤ X := (S.fall c hc i k (by omega) k1 (by omega)).trans (by
      rcases sX c hc with e | e | ⟨-, e, -⟩ <;> linarith)
    have ls := C.less
    have up : Z = X + 3 / 2 → Lands ρ X c (Z - ρ c) := fun e => by
      rcases hρ c (S.sub hc) with r | r
      · linarith
      · exact .inr (.inr ⟨by linarith, r⟩)
    rcases L with l | l | ⟨l, l'⟩ <;> rcases C.others o (S.sub ho) hoc with e | e
    · exact .inr (.inl (by linarith))
    · rcases hρ o (S.sub ho) with r | r
      · exact up (by linarith)
      · rcases hρ c (S.sub hc) with r' | r' <;> linarith
    · exact absurd (by linarith) hZ
    · exact .inr (.inl (by linarith))
    · exact absurd (by linarith) hZ
    · exact up (by linarith)
  have P : ∀ g ∈ Q, AtPoint a d p v g j ∨ AtPoint a d p v g i := fun g hg => by
    obtain ⟨o, ho, -, -, n1, -⟩ := two g
    have rg := G.row g (S.sub hg)
    rcases places S hρ h1 ij le_rfl jT sX sY hXY hne all hg ho n1 with h | L | ⟨-, h⟩
    · exact .inl h
    · rcases sY g hg with e | e | ⟨-, -, e⟩
      · rcases L with l | l | ⟨l, l'⟩
        · exact absurd (by linarith) hne
        · linarith [q.1, q.2]
        · linarith [q.1, q.2]
      · rcases L with l | l | ⟨l, l'⟩
        · linarith [q.1, q.2]
        · exact absurd (by linarith) hne
        · linarith [q.1, q.2]
      · exact .inl ⟨_, e⟩
    · exact .inr h
  obtain ⟨x, hx, y, hy, u, hu, n1, n2, n3⟩ := Finset.two_lt_card.1 (show 2 < Q.card from S.three)
  have one := fun {g g' : Fin N} (hg : g ∈ Q) (hg' : g' ∈ Q) {t : ℕ} (o : AtPoint a d p v g t) (o' : AtPoint a d p v g' t) =>
    at_one G (S.sub hg) (S.sub hg') o o'
  rcases P x hx with a1 | a1 <;> rcases P y hy with a2 | a2 <;> rcases P u hu with a3 | a3 <;>
    first | exact n1 (one hy hx a2 a1) | exact n2 (one hu hx a3 a1) | exact n3 (one hu hy a3 a2)

end fixes

/-! ## A half that is guided by the other one -/

section guided

variable {N : ℕ} {H Q : Finset (Fin N)} {a d ρ κ : Fin N → ℝ}

/-- `Sight` at the time `i`, with a level that the other half shows too. -/
structure Sure (H : Finset (Fin N)) (a d ρ : Fin N → ℝ) (Rd : ℕ → ℝ → Prop) (h : ℕ → Fin N → ℝ) (p v p' v' : ℕ → ℝ) (i : ℕ) (X : ℝ)
    (g : Fin N) (σ σ' : ℝ) : Prop extends SevenCallerChain.Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ' where
  read : Rd i X

/-- **The events of one half whose level is fixed by the other half.**  This is `SevenCallerChain.Track` with one no-caller (`some`) in place of
three, and with `Rd k X`, "the other half shows the level `X` at the time `k`": two such levels at a distance of `1/3` at most are equal (`fixed`).
The lemmas below are those of `Track`; `level` and `keeps`, which need three no-callers there, come from `fixed`. -/
structure Guided (H Q : Finset (Fin N)) (a d ρ κ : Fin N → ℝ) (Rd : ℕ → ℝ → Prop) (Lk : ℕ → Prop) (Sg Ls : ℕ → Fin N → Prop) (h z : ℕ → Fin N → ℝ)
    (p v p' v' : ℕ → ℝ) (μ : ℕ → ℕ) (T : ℕ) : Prop where
  geo : Geo H a d ρ κ
  apos : ∀ g ∈ H, a g ≠ 0
  sub : Q ⊆ H
  some : Q.Nonempty
  mono : ∀ i j, i ≤ j → μ i ≤ μ j
  step : ∀ k, μ 0 ≤ k → k < T →
    (Lk k ∧ p (k + 1) = p k ∧ v (k + 1) = v k ∧
      ((∃ X g σ σ', Sure H a d ρ Rd h p v p' v' k X g σ σ') ∨ (p k = 0 ∧ p' (k + 1) = 0))) ∨
    (¬ Lk k ∧ p' (k + 1) = p' k ∧ v' (k + 1) = v' k ∧
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p (k + 1) = p k + β * (p' k - p k) ∧ v (k + 1) = v k + β * (v' k - v k))
  prev : ∀ n < 12, ∀ j, μ (n + 1) ≤ j → j ≤ T → ∃ u, μ n ≤ u ∧ u < j ∧ Lk u ∧ ∀ k, u < k → k < j → ¬ Lk k
  sig : ∀ k f, μ 0 ≤ k → k < T → Sg k f → f ∈ H ∧ ¬ Lk k ∧ p k ≠ 0 ∧ ∃ Y, Call H a d ρ κ (h k) f Y (p k) (v k) (z (k + 1) f) ∧ Rd k Y
  last : ∀ k f, μ 0 ≤ k → k < T → Ls k f → f ∈ H ∧ f ∉ Q ∧ ¬ Lk k ∧ p k = 0 ∧ h (k + 1) f = h k f ∧
    ∃ Ξ, |h k f - (Ξ - ρ f)| ≤ 1 / 4 ∧ ∀ c ∈ Q, |h k c - (Ξ - ρ c)| ≤ 1 / 4
  fall : ∀ c ∈ Q, ∀ i j, μ 0 ≤ i → i ≤ j → j ≤ T → h j c ≤ h i c
  after : ∀ k f, μ 0 ≤ k → Sg k f → ∀ i j, k < i → i ≤ j → j ≤ T → Idle Sg Ls f (k + 1) j → z (k + 1) f ≤ h j f ∧ h j f ≤ h i f ∧ h i f ≤ h k f
  drift : ∀ k f, μ 0 ≤ k → Ls k f → ∀ i j j', k < i → i ≤ j → j ≤ j' → j' ≤ T → Idle Sg Ls f (k + 1) j' → |h j' f - h i f| ≤ 1 / 2 ∧
    ((h i f ≤ h j f ∧ h j f ≤ h j' f) ∨ (h j' f ≤ h j f ∧ h j f ≤ h i f))
  past : ∀ n < 12, ∀ g ∈ H, ∀ i, μ (n + 1) ≤ i → i ≤ T → (∀ j, i ≤ j → j ≤ T → Idle Sg Ls g i j → h j g = h i g) ∨
    ∃ k, μ n ≤ k ∧ k < i ∧ (Sg k g ∨ Ls k g) ∧ Idle Sg Ls g (k + 1) i
  fixed : ∀ i j X Y, μ 0 ≤ i → i ≤ j → j ≤ T → Rd i X → Rd j Y → |X - Y| ≤ 1 / 3 → X = Y

namespace Guided

variable {Rd : ℕ → ℝ → Prop} {Lk : ℕ → Prop} {Sg Ls : ℕ → Fin N → Prop} {h z : ℕ → Fin N → ℝ} {p v p' v' : ℕ → ℝ} {μ : ℕ → ℕ} {T : ℕ}
  (S : Guided H Q a d ρ κ Rd Lk Sg Ls h z p v p' v' μ T)

include S

/-- On a ray, without a *Look* of the leader. -/
theorem go {i j : ℕ} (h0 : μ 0 ≤ i) (ij : i ≤ j) (jT : j ≤ T) (nl : ∀ k, i ≤ k → k < j → ¬ Lk k) {g : Fin N} {X s σ' : ℝ}
    (o' : On (a g) (d g) X σ' (p' i) (v' i)) (o : On (a g) (d g) X s (p i) (v i)) :
    On (a g) (d g) X σ' (p' j) (v' j) ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ On (a g) (d g) X (s + β * (σ' - s)) (p j) (v j) := by
  induction j, ij using Nat.le_induction with
  | base => exact ⟨o', 0, le_rfl, zero_le_one, by simpa using o⟩
  | succ j ij ih =>
    obtain ⟨i1, β, b0, b1, i2⟩ := ih (by omega) fun k k1 k2 => nl k k1 (by omega)
    obtain ⟨-, x1, x2, γ, c0, c1, y1, y2⟩ := (S.step j (by omega) (by omega)).resolve_left fun hx => nl j ij (Nat.lt_succ_self j) hx.1
    refine ⟨by rw [x1, x2]; exact i1, β + γ * (1 - β), by nlinarith, by nlinarith, ?_⟩
    obtain ⟨e1, e2⟩ := i1
    obtain ⟨e3, e4⟩ := i2
    exact ⟨by rw [y1, e1, e3]; ring, by rw [y2, e2, e4]; ring⟩

/-- The leg after a *Look*. -/
theorem leg {i j : ℕ} (h0 : μ 0 ≤ i) (ij : i < j) (jT : j ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < j → ¬ Lk k) {g : Fin N} {X σ σ' : ℝ}
    (V : Sure H a d ρ Rd h p v p' v' i X g σ σ') :
    On (a g) (d g) X σ' (p' j) (v' j) ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ On (a g) (d g) X (σ + β * (σ' - σ)) (p j) (v j) := by
  obtain ⟨-, x1, x2, -⟩ := (S.step i h0 (by omega)).resolve_right fun hx => hx.1 hl
  exact S.go (by omega) (show i + 1 ≤ j from ij) jT (fun k k1 k2 => nl k (by omega) k2) V.goal (by rw [x1, x2]; exact V.start)

/-- A leader that is off the base column has a `Sight` at its last *Look*. -/
theorem sight {i j : ℕ} (h0 : μ 0 ≤ i) (ij : i < j) (jT : j ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < j → ¬ Lk k) (off : p j ≠ 0) :
    ∃ X g σ σ', Sure H a d ρ Rd h p v p' v' i X g σ σ' := by
  obtain ⟨-, x1, x2, hx⟩ := (S.step i h0 (by omega)).resolve_right fun hx => hx.1 hl
  refine hx.resolve_right fun ⟨y1, y2⟩ => off ?_
  have hs : ∀ j, i + 1 ≤ j → j ≤ T → (∀ k, i < k → k < j → ¬ Lk k) → p j = 0 ∧ p' j = 0 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ _ => ⟨by rw [x1, y1], y2⟩
    | succ j ij' ih =>
      intro jT nl
      obtain ⟨i1, i2⟩ := ih (by omega) fun k k1 k2 => nl k k1 (by omega)
      obtain ⟨-, z1, -, γ, -, -, z2, -⟩ := (S.step j (by omega) (by omega)).resolve_left fun hx => nl j ij' (Nat.lt_succ_self j) hx.1
      exact ⟨by rw [z2, i1, i2]; ring, by rw [z1, i2]⟩
  exact (hs j ij jT nl).1

theorem noLast {c : Fin N} (hc : c ∈ Q) {k : ℕ} (h0 : μ 0 ≤ k) (hT : k < T) : ¬ Ls k c := fun hx => (S.last k c h0 hT hx).2.1 hc

/-- A no-caller whose height changes without a signal has an older signal. -/
theorem pend {n : ℕ} (hn : n < 12) {c : Fin N} (hc : c ∈ Q) {i j : ℕ} (h1 : μ (n + 1) ≤ i) (ij : i ≤ j) (jT : j ≤ T) (hne : h j c ≠ h i c)
    (ns : ∀ k, i ≤ k → k < j → ¬ Sg k c) : ∃ k, μ n ≤ k ∧ k < i ∧ Sg k c ∧ z (k + 1) c ≤ h j c ∧ ∀ k', k < k' → k' < j → ¬ Sg k' c := by
  have m0 := S.mono 0 n (by omega)
  have m1 := S.mono 0 (n + 1) (by omega)
  have idle : Idle Sg Ls c i j := fun k k1 k2 => ⟨ns k k1 k2, S.noLast hc (by omega) (by omega)⟩
  rcases S.past n hn c (S.sub hc) i h1 (by omega) with hx | ⟨k, k1, k2, k3, k4⟩
  · exact absurd (hx j ij jT idle) hne
  have k3 := k3.resolve_right (S.noLast hc (by omega) (by omega))
  have all : Idle Sg Ls c (k + 1) j := fun u u1 u2 => (Nat.lt_or_ge u i).elim (fun hu => k4 u u1 hu) fun hu => idle u hu u2
  exact ⟨k, k1, k2, k3, (S.after k c (by omega) k3 j j (by omega) le_rfl jT all).1, fun k' q1 q2 => (all k' q1 q2).1⟩

/-- **Every reading has the level of the last view of the leader**: here the other half fixes the level. -/
theorem level {i t : ℕ} (h1 : μ 0 ≤ i) (it : i < t) (tT : t ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < t → ¬ Lk k) {g : Fin N} {X σ σ' : ℝ}
    (V : Sure H a d ρ Rd h p v p' v' i X g σ σ') {Y : ℝ} (c : p t ^ 2 + (Y - v t) ^ 2 = 1 / 9 ∧ v t < Y) (RY : Rd t Y) : Y = X := by
  obtain ⟨-, β, b0, b1, o⟩ := S.leg h1 it tT hl nl V
  have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 V.t0, mul_nonneg (sub_nonneg.2 b1) V.s0]
  have y1 : σ + β * (σ' - σ) ≤ 1 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 V.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 V.s1)]
  obtain ⟨c1, c2, -⟩ := level_le S.geo V.mem y0 y1 o c
  exact (S.fixed i t X Y h1 it.le tT V.read RY (abs_le.2 ⟨by linarith, by linarith⟩)).symm

/-- After a signal to a no-caller that is read under the level of the last view, the leader is at its signal point and stays there. -/
theorem stays {i k j : ℕ} (h1 : μ 0 ≤ i) (ik : i < k) (kj : k ≤ j) (jT : j ≤ T) (hl : Lk i) (nl : ∀ u, i < u → u < j → ¬ Lk u) {g : Fin N}
    {X σ σ' : ℝ} (V : Sure H a d ρ Rd h p v p' v' i X g σ σ') {c : Fin N} (hc : c ∈ Q)
    (C : Call H a d ρ κ (h k) c X (p k) (v k) (z (k + 1) c)) : Stands a d p v p' v' c X j := by
  have G := S.geo
  obtain ⟨o', β, b0, b1, o⟩ := S.leg h1 ik (by omega) hl (fun u u1 u2 => nl u u1 (by omega)) V
  have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 V.t0, mul_nonneg (sub_nonneg.2 b1) V.s0]
  have y1 : σ + β * (σ' - σ) ≤ 1 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 V.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 V.s1)]
  have e := (level_le G V.mem y0 y1 o C.circ).2.2 rfl
  rw [e] at o
  obtain ⟨rfl, e2⟩ := C.own g V.mem o
  have hs : σ' = 1 := by
    refine le_antisymm V.t1 (not_lt.1 fun hx => ?_)
    have e3 : σ' < σ := by
      by_contra h9
      have h9 := not_lt.1 h9
      nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h9)]
    have := V.back e3
    have := S.fall g hc i k h1 ik.le (by omega)
    linarith [C.less]
  subst hs
  obtain ⟨q1, γ, -, -, q2⟩ := S.go (by omega) kj jT (fun u u1 u2 => nl u (by omega) u2) o' o
  exact ⟨by simpa using q2, q1⟩

/-- What a signal to a no-caller looks like, two epochs after the start. -/
theorem right_free {n : ℕ} (hn : n < 11) {k : ℕ} (h1 : μ (n + 2) ≤ k) (kT : k < T) {c : Fin N} (hc : c ∈ Q) (hx : Sg k c) :
    ∃ i Y g σ σ', μ (n + 1) ≤ i ∧ i < k ∧ Lk i ∧ (∀ u, i < u → u < k → ¬ Lk u) ∧
      Sure H a d ρ Rd h p v p' v' i Y g σ σ' ∧ Call H a d ρ κ (h k) c Y (p k) (v k) (z (k + 1) c) ∧
      Stands a d p v p' v' c Y k ∧ Y - ρ c ≤ z (k + 1) c := by
  have m1 := S.mono 0 (n + 1) (by omega)
  have m2 := S.mono 1 (n + 1) (by omega)
  have m3 := S.mono 0 (n + 2) (by omega)
  obtain ⟨-, -, off, Y, C, RY⟩ := S.sig k c (by omega) kT hx
  obtain ⟨i, i1, i2, i3, i4⟩ := S.prev (n + 1) (by omega) k h1 kT.le
  obtain ⟨X, g, σ, σ', V⟩ := S.sight (by omega) i2 kT.le i3 i4 off
  obtain rfl := S.level (by omega) i2 kT.le i3 i4 V C.circ RY
  have st := S.stays (by omega) i2 le_rfl kT.le i3 i4 V hc C
  exact ⟨i, Y, g, σ, σ', i1, i2, i3, i4, V, C, st, (C.own c (S.sub hc) st.1).2⟩

/-- **A signal is held** until a *Look* of the leader finds the called follower on its row. -/
theorem keeps {i k j : ℕ} (h0 : μ 0 ≤ i) (ik : i < k) (kj : k ≤ j) (jT : j ≤ T) {g : Fin N} {X σ σ' : ℝ}
    (V : Sure H a d ρ Rd h p v p' v' i X g σ σ') {f : Fin N} (hf : f ∈ H) (st : Stands a d p v p' v' f X k) :
    Stands a d p v p' v' f X j ∨ ∃ w, k ≤ w ∧ w < j ∧ Lk w ∧ h w f = X - ρ f := by
  have G := S.geo
  induction j, kj using Nat.le_induction with
  | base => exact .inl st
  | succ j kj ih =>
    rcases ih (by omega) with ⟨o, o'⟩ | ⟨w, w1, w2, w3⟩
    swap
    · exact .inr ⟨w, w1, by omega, w3⟩
    rcases S.step j (by omega) (by omega) with ⟨x0, x1, x2, x3⟩ | ⟨-, x1, x2, γ, -, -, y1, y2⟩
    · obtain ⟨X₁, g, s, s', W⟩ := x3.resolve_right fun hx => S.apos f hf (by have := o.1; rw [hx.1] at this; linarith)
      obtain ⟨c1, c2, -⟩ := level_le G W.mem W.s0 W.s1 W.start (circ_of G hf o)
      obtain rfl := S.fixed i j X X₁ h0 (by omega) (by omega) V.read W.read (abs_le.2 ⟨by linarith, by linarith⟩)
      obtain ⟨e1, rfl⟩ := same_ray G hf W.mem o W.s0 W.start
      by_cases e2 : s' = 1
      · subst e2
        exact .inl ⟨by rw [x1, x2]; exact o, W.goal⟩
      · exact .inr ⟨j, kj, Nat.lt_succ_self j, x0, W.back (by rw [e1]; exact lt_of_le_of_ne W.t1 e2)⟩
    · refine .inl ⟨?_, by rw [x1, x2]; exact o'⟩
      obtain ⟨e1, e2⟩ := o
      obtain ⟨e3, e4⟩ := o'
      exact ⟨by rw [y1, e1, e3]; ring, by rw [y2, e2, e4]; ring⟩

/-- On the way to the signal point of `c` the level does not change. -/
theorem came {i j : ℕ} (h1 : μ 0 ≤ i) (ij : i < j) (jT : j ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < j → ¬ Lk k) {g : Fin N} {X σ σ' : ℝ}
    (V : Sure H a d ρ Rd h p v p' v' i X g σ σ') {Y : ℝ} {c : Fin N} (hc : c ∈ H) (o : On (a c) (d c) Y 1 (p j) (v j)) (RY : Rd j Y) :
    X = Y ∧ g = c ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ σ + β * (σ' - σ) = 1 := by
  obtain rfl := S.level h1 ij jT hl nl V (circ_of S.geo hc o) RY
  obtain ⟨-, β, b0, b1, o'⟩ := S.leg h1 ij jT hl nl V
  have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 V.t0, mul_nonneg (sub_nonneg.2 b1) V.s0]
  obtain ⟨e1, e2⟩ := same_ray S.geo hc V.mem o y0 o'
  exact ⟨rfl, e2, β, b0, b1, e1⟩

/-- What is known at every signal: it is read under the level of the last view, on the ray of the called follower; the leader stands at the signal
point, or it has been called back at the last *Look* and has not moved yet. -/
theorem taken {n : ℕ} (hn : n < 11) {t : ℕ} (h1 : μ (n + 2) ≤ t) (tT : t < T) {f : Fin N} (hx : Sg t f) :
    ∃ i X σ σ', μ (n + 1) ≤ i ∧ i < t ∧ Lk i ∧ (∀ u, i < u → u < t → ¬ Lk u) ∧
      Sure H a d ρ Rd h p v p' v' i X f σ σ' ∧ Call H a d ρ κ (h t) f X (p t) (v t) (z (t + 1) f) ∧
      X - ρ f ≤ z (t + 1) f ∧ (Stands a d p v p' v' f X t ∨ (σ = 1 ∧ h i f = X - ρ f ∧ ∀ u, i ≤ u → u < t → ¬ Ls u f)) := by
  have G := S.geo
  have m1 := S.mono 0 (n + 1) (by omega)
  have m2 := S.mono 1 (n + 1) (by omega)
  have m3 := S.mono 0 (n + 2) (by omega)
  obtain ⟨hf, -, off, X, C, RX⟩ := S.sig t f (by omega) tT hx
  obtain ⟨i, i1, i2, i3, i4⟩ := S.prev (n + 1) (by omega) t h1 tT.le
  obtain ⟨X₀, g, σ, σ', V⟩ := S.sight (by omega) i2 tT.le i3 i4 off
  obtain rfl := S.level (by omega) i2 tT.le i3 i4 V C.circ RX
  obtain ⟨o', β, b0, b1, o⟩ := S.leg (by omega) i2 tT.le i3 i4 V
  have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 V.t0, mul_nonneg (sub_nonneg.2 b1) V.s0]
  have y1 : σ + β * (σ' - σ) ≤ 1 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 V.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 V.s1)]
  have e := (level_le G V.mem y0 y1 o C.circ).2.2 rfl
  have o1 := o
  rw [e] at o1
  obtain ⟨rfl, e2⟩ := C.own g V.mem o1
  refine ⟨i, X, σ, σ', i1, i2, i3, i4, V, C, e2, ?_⟩
  by_cases hs : σ' = 1
  · subst hs
    exact .inl ⟨o1, o'⟩
  have hs : σ' < 1 := lt_of_le_of_ne V.t1 hs
  have b2 : β = 0 := by
    by_contra h9
    have : 0 < β := lt_of_le_of_ne b0 (Ne.symm h9)
    nlinarith [mul_pos this (sub_pos.2 hs), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 V.s1)]
  have s1 : σ = 1 := by rw [b2] at e; linarith
  refine .inr ⟨s1, V.back (by rw [s1]; exact hs), fun u u1 u2 hu => ?_⟩
  obtain ⟨-, -, nlu, pu, -⟩ := S.last u g (by omega) (by omega) hu
  have u1 : i < u := lt_of_le_of_ne u1 fun e => nlu (e ▸ i3)
  obtain ⟨q', γ, g0, g1, q⟩ := S.leg (by omega) u1 (by omega) i3 (fun x x1 x2 => i4 x x1 (by omega)) V
  have q0 : σ + γ * (σ' - σ) = 0 := (mul_eq_zero.1 (q.1.symm.trans pu)).resolve_right (S.apos g V.mem)
  rw [q0] at q
  obtain ⟨-, δ, d0, d1, r⟩ := S.go (by omega) u2.le tT.le (fun x x1 x2 => i4 x (by omega) x2) q' q
  have := mul_right_cancel₀ (S.apos g V.mem) (r.1.symm.trans o1.1)
  nlinarith [mul_nonneg d0 (sub_nonneg.2 V.t1)]

/-- A follower without last signals from `i` to `j` is not above its place at the first event. -/
theorem first {i j : ℕ} (h0 : μ 0 ≤ i) (ij : i ≤ j) (jT : j ≤ T) {f : Fin N} (nL : ∀ u, i ≤ u → u < j → ¬ Ls u f) :
    ∃ w, i ≤ w ∧ w ≤ j ∧ h j f ≤ h w f ∧ Idle Sg Ls f i w := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hex : ∃ u, i ≤ u ∧ u < j ∧ Sg u f
  · obtain ⟨u, u1, u2, u3, u4⟩ := last_such hex
    obtain ⟨w, w1, w2, w3, w4⟩ := ih u u2 u1 (by omega) fun x x1 x2 => nL x x1 (by omega)
    have := (S.after u f (by omega) u3 j j u2 le_rfl jT fun x x1 x2 => ⟨u4 x x1 x2, nL x (by omega) x2⟩).2.2
    exact ⟨w, w1, by omega, this.trans w3, w4⟩
  · exact ⟨j, ij, le_rfl, le_rfl, fun x x1 x2 => ⟨fun hx => hex ⟨x, x1, x2, hx⟩, nL x x1 x2⟩⟩

/-- **A follower that is higher without a last signal in between is still on its way up from an older last signal.** -/
theorem rise {n : ℕ} (hn : n < 12) {i j : ℕ} (h1 : μ (n + 1) ≤ i) (ij : i ≤ j) (jT : j ≤ T) {f : Fin N} (hf : f ∈ H)
    (nL : ∀ u, i ≤ u → u < j → ¬ Ls u f) (lt : h i f < h j f) :
    h j f ≤ h i f + 1 / 2 ∧ ∃ v₀, μ n ≤ v₀ ∧ v₀ < i ∧ Ls v₀ f ∧ ∀ x, v₀ ≤ x → x ≤ i → h v₀ f ≤ h x f ∧ h x f ≤ h i f := by
  have m0 := S.mono 0 n (by omega)
  have m1 := S.mono 0 (n + 1) (by omega)
  obtain ⟨w, w1, w2, w3, w4⟩ := S.first (by omega) ij jT nL
  rcases S.past n hn f hf i h1 (by omega) with hx | ⟨k, k1, k2, k3, k4⟩
  · rw [hx w w1 (by omega) w4] at w3
    linarith
  have all : Idle Sg Ls f (k + 1) w := fun u u1 u2 => (Nat.lt_or_ge u i).elim (fun hu => k4 u u1 hu) fun hu => w4 u hu u2
  rcases k3 with k3 | k3
  · have := (S.after k f (by omega) k3 i w k2 w1 (by omega) all).2.1
    linarith
  obtain ⟨-, -, -, -, e, -⟩ := S.last k f (by omega) (by omega) k3
  have d1 := S.drift k f (by omega) k3 (k + 1) i w (by omega) k2 w1 (by omega) all
  have d2 := (abs_le.1 (S.drift k f (by omega) k3 i i w k2 le_rfl w1 (by omega) all).1).2
  have up : h (k + 1) f ≤ h i f := by rcases d1.2 with d | d <;> linarith
  refine ⟨by linarith, k, k1, k2, k3, fun x x1 x2 => ?_⟩
  rcases x1.eq_or_lt with rfl | x1
  · exact ⟨le_rfl, by linarith⟩
  have d3 := (S.drift k f (by omega) k3 (k + 1) x w (by omega) x1 (by omega) (by omega) all).2
  have d4 := (S.drift k f (by omega) k3 x i w x1 x2 w1 (by omega) all).2
  rw [← e]
  constructor
  · rcases d3 with d | d <;> linarith
  · rcases d4 with d | d <;> linarith

/-- **Before a leader is called back**: a leader at the signal point of `f` under `X`, with `f` at most on its row since its last signal at the time
`v₀`, has gone out at a *Look* before `v₀`, at which `f` was on `X`. -/
theorem origin {v₀ : ℕ} (h1 : μ 9 ≤ v₀) {f : Fin N} (hv : Ls v₀ f) {X : ℝ} : ∀ i, v₀ < i → i < T → Lk i →
    (∀ x, v₀ ≤ x → x ≤ i → h x f ≤ X - ρ f) → (∃ σ', Sure H a d ρ Rd h p v p' v' i X f 1 σ') →
    ∃ i₁, μ 8 ≤ i₁ ∧ i₁ < v₀ ∧ Lk i₁ ∧ h i₁ f = X ∧ (∀ c ∈ Q, h i₁ c = X ∨ h i₁ c = X - ρ c) ∧ ∀ x, i₁ ≤ x → x ≤ v₀ → p x = 0 := by
  have G := S.geo
  have m0 := S.mono 0 8 (by omega)
  have m1 := S.mono 1 8 (by omega)
  have m2 := S.mono 8 9 (by omega)
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rintro vi iT hl low ⟨σ', V⟩
  have hf := V.mem
  have af := S.apos f hf
  have rf := G.row f hf
  obtain ⟨-, -, nlv, pv, -⟩ := S.last v₀ f (by omega) (by omega) hv
  obtain ⟨j, j1, j2, j3, j4⟩ := S.prev 8 (by omega) i (show μ 9 ≤ i by omega) iT.le
  obtain ⟨X₁, g, s, s', W⟩ := S.sight (by omega) j2 iT.le j3 j4 fun hp => af (by have := V.start.1; rw [hp] at this; linarith)
  obtain ⟨rfl, rfl, β, b0, b1, e⟩ := S.came (by omega) j2 iT.le j3 j4 W hf V.start V.read
  rcases lt_trichotomy j v₀ with hj | rfl | hj
  · obtain ⟨q', γ, g0, g1, q⟩ := S.leg (by omega) hj (by omega) j3 (fun x x1 x2 => j4 x x1 (by omega)) W
    have q0 : s + γ * (s' - s) = 0 := (mul_eq_zero.1 (q.1.symm.trans pv)).resolve_right af
    rw [q0] at q
    obtain ⟨-, δ, d0, d1, r⟩ := S.go (by omega) vi.le iT.le (fun x x1 x2 => j4 x (by omega) x2) q' q
    have r1 := mul_right_cancel₀ af (r.1.symm.trans V.start.1)
    have s1 : s' = 1 := le_antisymm W.t1 (by nlinarith [mul_nonneg (sub_nonneg.2 d1) W.t0])
    subst s1
    have s0 : s = 0 := le_antisymm (by nlinarith [mul_nonneg g0 (sub_nonneg.2 W.s1)]) W.s0
    subst s0
    have pj : p j = 0 := by rw [W.start.1, zero_mul]
    have no : ∀ c ∈ H, h j c = X₁ ∨ h j c = X₁ - ρ c := fun c hc => by
      rcases W.seen c hc with e | e | ⟨-, -, e⟩
      · exact .inl e
      · exact .inr e
      · exact absurd (by have := e.1; rw [pj] at this; linarith) (S.apos c hc)
    refine ⟨j, j1, hj, j3, (no _ hf).resolve_right (W.out zero_lt_one), fun c hc => no c (S.sub hc), fun x x1 x2 => ?_⟩
    rcases x1.eq_or_lt with rfl | x1
    · exact pj
    obtain ⟨y', ε, e0, e1, y⟩ := S.leg (by omega) x1 (by omega) j3 (fun u u1 u2 => j4 u u1 (by omega)) W
    obtain ⟨-, ζ, z0, z1, y2⟩ := S.go (by omega) x2 (by omega) (fun u u1 u2 => j4 u (by omega) (by omega)) y' y
    have y3 := (mul_eq_zero.1 (y2.1.symm.trans pv)).resolve_right af
    have y4 : ε = 0 := le_antisymm (by nlinarith [mul_nonneg z0 (sub_nonneg.2 e1)]) e0
    rw [y.1, y4]
    ring
  · exact absurd j3 nlv
  · have l1 := low j hj.le j2.le
    have l2 : h j g = X₁ - ρ g := by
      rcases W.seen g hf with e | e | ⟨e, -, -⟩
      · linarith
      · exact e
      · linarith
    have l3 : s' ≤ s := not_lt.1 fun hx => W.out hx l2
    have s1 : s = 1 := le_antisymm W.s1 (by nlinarith [mul_nonneg b0 (sub_nonneg.2 l3)])
    subst s1
    exact ih j j2 hj (by omega) j3 (fun x x1 x2 => low x x1 (by omega)) ⟨s', W⟩

/-- **Every signal is given by a leader that stands at the signal point**, eleven epochs after the start. -/
theorem right {t : ℕ} (h1 : μ 11 ≤ t) (tT : t < T) {f : Fin N} (hx : Sg t f) :
    ∃ i X σ σ', μ 10 ≤ i ∧ i < t ∧ Lk i ∧ (∀ u, i < u → u < t → ¬ Lk u) ∧
      Sure H a d ρ Rd h p v p' v' i X f σ σ' ∧ Call H a d ρ κ (h t) f X (p t) (v t) (z (t + 1) f) ∧
      X - ρ f ≤ z (t + 1) f ∧ Stands a d p v p' v' f X t := by
  have G := S.geo
  have m0 := S.mono 0 5 (by omega)
  have m5 := S.mono 5 6 (by omega)
  have m6 := S.mono 6 7 (by omega)
  have m7 := S.mono 7 8 (by omega)
  have m8 := S.mono 8 9 (by omega)
  have m9 := S.mono 9 10 (by omega)
  obtain ⟨i, X, σ, σ', i1, i2, i3, i4, V, C, e1, st | ⟨rfl, e2, e3⟩⟩ := S.taken (n := 9) (by omega) h1 tT hx
  · exact ⟨i, X, σ, σ', i1, i2, i3, i4, V, C, e1, st⟩
  exfalso
  have i1 : μ 10 ≤ i := i1
  have hf := V.mem
  have rf := G.row f hf
  obtain ⟨-, v₀, v1, v2, v3, v4⟩ := S.rise (n := 9) (by omega) i1 i2.le tT.le hf e3 (by linarith [C.less])
  obtain ⟨j, j1, j2, j3, j4, j5, j6⟩ := S.origin v1 v3 i v2 (by omega) i3 (fun x x1 x2 => by
    have := (v4 x x1 x2).2; linarith) ⟨σ', V⟩
  have low : h v₀ f ≤ X - ρ f := by have := (v4 v₀ le_rfl v2.le).2; linarith
  have quiet : ∀ g, ∀ x, j ≤ x → x < v₀ → ¬ Sg x g := fun g x x1 x2 hx =>
    (S.sig x g (by omega) (by omega) hx).2.2.1 (j6 x x1 x2.le)
  obtain ⟨c, hc⟩ := S.some
  have rc := G.row c (S.sub hc)
  -- the no-caller `c` stands still from `j` to `v₀`
  have cst : h v₀ c = h j c := by
    by_contra hne
    obtain ⟨k, k1, k2, k3, k4, -⟩ := S.pend (n := 7) (by omega) hc j1 j2.le (by omega) hne (quiet c)
    obtain ⟨u, Y, g, s, s', u1, u2, u3, u4, W, C', su, u5⟩ := S.right_free (n := 5) (by omega) k1 (by omega) hc k3
    have u1 : μ 6 ≤ u := u1
    rcases S.keeps (by omega) u2 k2.le (by omega) W (S.sub hc) su with hs | ⟨w, w1, w2, -, w4⟩
    · exact S.apos c (S.sub hc) (by have := hs.1.1; rw [j6 j le_rfl j2.le] at this; linarith)
    · have f1 := S.fall c hc w j (by omega) w2.le (by omega)
      have f2 := S.fall c hc j v₀ (by omega) j2.le (by omega)
      exact hne (by linarith)
  rcases j5 c hc with ec | ec
  · -- `c` is on `X`: then `f` was above its row at the last signal
    obtain ⟨-, -, -, -, -, Ξ, x1, x2⟩ := S.last v₀ f (by omega) (by omega) v3
    have x1 := abs_le.1 x1
    have x2 := abs_le.1 (x2 c hc)
    rw [cst, ec] at x2
    linarith [x1.1, x2.2]
  · -- `c` is on its row: then `f` was far below `X` at the first last signal after `j`
    obtain ⟨v₁, w1, w2, w3, w4⟩ : ∃ v₁, j ≤ v₁ ∧ v₁ ≤ v₀ ∧ Ls v₁ f ∧ ∀ x, j ≤ x → x < v₁ → ¬ Ls x f := by
      have hex : ∃ x, j ≤ x ∧ Ls x f := ⟨v₀, j2.le, v3⟩
      exact ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨j2.le, v3⟩, (Nat.find_spec hex).2,
        fun x x1 x2 hx => Nat.find_min hex x2 ⟨x1, hx⟩⟩
    have idle : Idle Sg Ls f j v₁ := fun x x1 x2 => ⟨quiet f x x1 (by omega), w4 x x1 x2⟩
    have high : X - 1 / 2 ≤ h v₁ f := by
      rcases S.past 7 (by omega) f hf j j1 (by omega) with hx | ⟨k, k1, k2, k3, k4⟩
      · rw [hx v₁ w1 (by omega) idle, j4]
        linarith
      have all : Idle Sg Ls f (k + 1) v₁ := fun u u1 u2 => (Nat.lt_or_ge u j).elim (fun hu => k4 u u1 hu) fun hu => idle u hu u2
      rcases k3 with k3 | k3
      · have af := S.after k f (by omega) k3 j v₁ k2 w1 (by omega) all
        obtain ⟨u, Y, s, s', u1, u2, u3, u4, W, C', u5, su | ⟨-, u6, u7⟩⟩ := S.taken (n := 5) (by omega) k1 (by omega) k3
        · have u1 : μ 6 ≤ u := u1
          rcases S.keeps (by omega) u2 k2.le (by omega) W hf su with hs | ⟨w, q1, q2, -, q4⟩
          · exact absurd (by have := hs.1.1; rw [j6 j le_rfl j2.le] at this; linarith) (S.apos f hf)
          · rcases q1.eq_or_lt with rfl | q1
            · linarith [C'.less]
            · have := (S.after k f (by omega) k3 w j q1 q2.le (by omega) k4).2.1
              linarith
        · have u1 : μ 6 ≤ u := u1
          have : h k f ≤ Y - ρ f + 1 / 2 := by
            by_cases hlt : h u f < h k f
            · have := (S.rise (n := 5) (by omega) u1 u2.le (by omega) hf u7 hlt).1
              linarith
            · linarith
          linarith
      · have := (abs_le.1 (S.drift k f (by omega) k3 j j v₁ k2 le_rfl w1 (by omega) all).1).1
        linarith
    have ec' : h v₁ c = X - ρ c := by
      have f1 := S.fall c hc j v₁ (by omega) w1 (by omega)
      have f2 := S.fall c hc v₁ v₀ (by omega) w2 (by omega)
      linarith
    obtain ⟨-, -, -, -, -, Ξ, x1, x2⟩ := S.last v₁ f (by omega) (by omega) w3
    have x1 := abs_le.1 x1
    have x2 := abs_le.1 (x2 c hc)
    rw [ec'] at x2
    linarith [x1.2, x2.1]

end Guided

end guided

/-! ## In a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- With two colours a row is `3/2` or `5/2` below its level. -/
theorem below_two {n m : ℕ} {col : Fin n → Fin m} (hK : (palette col).card ≤ 2) (g : Fin n) : below col g = 3 / 2 ∨ below col g = 5 / 2 := by
  have h1 := rk_pos (mem_palette col g)
  have h2 := (rk_le (palette col) (col g)).trans hK
  unfold below
  rcases (show rk (palette col) (col g) = 1 ∨ rk (palette col) (col g) = 2 by omega) with h | h <;> rw [h] <;> norm_num

/-- **The half of `b'` shows the level `X`** at the time `k`: its followers are on `X`, on their rows, or on the way while `l'` is at the signal
point. -/
def Shows (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (s k : ℕ) (X : ℝ) : Prop :=
  ∀ g ∈ halfOf (plc r α c s) b', Seen1 (sigA w.1.col (plc r α c s) b' g) (sigD w.1.col (plc r α c s) b' g) (below w.1.col g) X
    (plc r α c k g).2 ((plc r α c k l').1 - b') (plc r α c k l').2

/-- **A signal read in the half of `b` shows its level in the other half.** -/
theorem reads_shows (F : Field r α c e b b' l l' s T) {k : ℕ} (h1 : s ≤ k) (h2 : k ≤ T) {f : Fin w.1.n} (hf : f ∈ halfOf (plc r α c s) b)
    {Y : ℝ} {j : ℕ} (Rd : Reads w.1.col (plc r α c k) b Y l f j) : Shows r α c b' l' s k Y := fun g hg => by
  have D := F.duo
  have h₀ := F.team le_rfl (h1.trans h2)
  have hk := F.team h1 h2
  obtain ⟨fg, og⟩ := (same_half h₀ hk).1 hg
  have hne : g ≠ f := fun e' => by
    subst e'
    exact D.ne (own_unique (D.lead k).1 (D.lead' k).1 (hk.onCol fg) ((same_half h₀ hk).1 hf).2 og)
  rcases Rd.other g fg hne with (e1 | e1) | ⟨e1, e2, β, q, hq, oq, -, pt⟩
  · exact .inl e1
  · exact .inr (.inl e1)
  · have e3 := own_unique hq.1 (D.lead' k).1 (hk.onCol fg) oq og
    subst e3
    obtain rfl := hk.lead_one hq (D.lead' k)
    refine .inr (.inr ⟨e1, e2, on_iff.2 ?_⟩)
    rw [onWay_one, ← h₀.same_signal hk (mem_half.1 hg).1]
    exact pt

/-- **What a leader sees**, for the tables of the time `s`, with what the other half shows. -/
theorem look_shows (F : Field r α c e b b' l l' s T) {k : ℕ} (h1 : s ≤ k) (h2 : k < T) (hq : r.Looks k l) :
    (∃ X g σ σ', LeadReads w.1.col (plc r α c k) l X ∧ SevenCallerChain.Sight (halfOf (plc r α c s) b) (sigA w.1.col (plc r α c s) b)
      (sigD w.1.col (plc r α c s) b) (below w.1.col) (fun g => (plc r α c k g).2) ((plc r α c k l).1 - b) (plc r α c k l).2
      ((tgt r α c (k + 1) l).1 - b) (tgt r α c (k + 1) l).2 X g σ σ' ∧ Shows r α c b' l' s k X) ∨
    ((plc r α c k l).1 - b = 0 ∧ (tgt r α c (k + 1) l).1 - b = 0) := by
  have D := F.duo
  have h₀ := F.team le_rfl (show s ≤ T by omega)
  have hk := F.team h1 h2.le
  rcases sight_of F h1 h2 hq with ⟨X, g, σ, σ', hX, V⟩ | h
  swap
  · exact .inr h
  rcases id hX with ⟨a, hI⟩ | ⟨a, -, hI⟩
  · obtain ⟨Sv, O⟩ := serve_of hk (D.lead k) hI
    exact .inl ⟨X, g, σ, σ', hX, V, (view_of h₀ hk (D.lead' k) Sv O fun _ _ => rfl).1⟩
  by_cases hp : (plc r α c k l).1 = b
  · -- a final phase seen from the base column
    right
    obtain ⟨g1, g2⟩ := mem_half.1 V.mem
    have na := SevenHeldSignals.sigA_ne (col := w.1.col) h₀ (D.lead s).1 g1 g2
    have s0 : σ = 0 := (mul_eq_zero.1 (by rw [← V.start.1, hp, sub_self])).resolve_right na
    by_cases hs : σ' = 0
    · exact ⟨sub_eq_zero.2 hp, by rw [V.goal.1, hs, zero_mul]⟩
    exfalso
    have out := V.out (by rw [s0]; exact lt_of_le_of_ne V.t0 (Ne.symm hs))
    have fg := ((same_half h₀ hk).1 V.mem).1
    have top : (plc r α c k g).2 = X := by
      rcases V.seen g V.mem with e1 | e1 | ⟨-, -, e1⟩
      · exact e1
      · exact absurd e1 out
      · exact absurd (by have := e1.1; rw [hp, sub_self, one_mul] at this; exact this.symm) na
    have := SevenSeenInside.final_near hI (SevenHeldService.inner_of F h1 h2.le fg) fun e' => hk.not_foll (D.lead k) (e' ▸ fg)
    unfold SevenSeenInside.lev at this
    rw [top] at this
    have h3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    linarith [(abs_le.1 this).2]
  · obtain ⟨g0, -⟩ := SevenSeenOver.off_ray hI (fun f hf e' => hk.not_foll (D.lead k) (e' ▸ hf)) (D.lead k) hp
    refine .inl ⟨X, g, σ, σ', hX, V, fun x hx => .inr (.inl ?_)⟩
    have := g0 x ((same_half h₀ hk).1 hx).1
    unfold gap at this
    rw [row_at] at this
    linarith

/-- Every half has a no-caller, even `n ≥ 8`. -/
theorem noCallers_some (F : Field r α c e b b' l l' s T) (sT : s ≤ T) : (noCallers r α c b b' l l' s).Nonempty := by
  have D := F.duo
  have h₀ := F.team le_rfl sT
  have three := half_three h₀ D.even F.n8 (D.lead s).1
  by_contra hx
  rw [Finset.not_nonempty_iff_eq_empty] at hx
  have all : ∀ g ∈ halfOf (plc r α c s) b, Caller w.1.col (plc r α c s) b l g ∨ Caller w.1.col (plc r α c s) b' l' g := fun g hg => by
    by_contra h
    push Not at h
    have : g ∈ noCallers r α c b b' l l' s := Finset.mem_filter.2 ⟨hg, h⟩
    rw [hx] at this
    exact Finset.notMem_empty g this
  obtain ⟨x, hx, y, hy, u, hu, n1, n2, n3⟩ := Finset.two_lt_card.1 (show 2 < (halfOf (plc r α c s) b).card by omega)
  have o := fun {f f'} => one_caller (f := f) (f' := f') h₀ D.even (D.lead s).1 (p := l)
  have o' := fun {f f'} => one_caller (f := f) (f' := f') h₀ D.even (D.lead' s).1 (p := l')
  rcases all x hx with c0 | c0 <;> rcases all y hy with c1 | c1 <;> rcases all u hu with c2 | c2 <;>
    first | exact n1 (o c0 c1) | exact n1 (o' c0 c1) | exact n2 (o c0 c2) | exact n2 (o' c0 c2) | exact n3 (o c1 c2) | exact n3 (o' c1 c2)

/-- **A half is `Guided` when the other half has three no-callers**: two colours, own ranks on the stretch. -/
theorem guided_of (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    (hQ : 3 ≤ (noCallers r α c b' b l' l s).card) {m : ℕ} (E : r.Epoch s m) {μ ν : ℕ → ℕ} (m0 : m ≤ μ 0)
    (mono : ∀ i j, i ≤ j → μ i ≤ μ j) (Es : ∀ n < 20, r.Epoch (μ n) (μ (n + 1))) (h20 : μ 20 ≤ T) (hν : ∀ n, ν n = μ (n + 8)) :
    Guided (halfOf (plc r α c s) b) (noCallers r α c b b' l l' s) (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b)
      (below w.1.col) (far (plc r α c s) b)
      (fun k X => ∀ g ∈ noCallers r α c b' b l' l s, Seen1 (sigA w.1.col (plc r α c s) b' g) (sigD w.1.col (plc r α c s) b' g)
        (below w.1.col g) X (plc r α c k g).2 ((plc r α c k l').1 - b') (plc r α c k l').2)
      (fun k => r.Looks k l) (SevenCallerChain.Called r α c b s) (Rested r α c b s) (fun k g => (plc r α c k g).2)
      (fun k g => (tgt r α c k g).2) (fun k => (plc r α c k l).1 - b) (fun k => (plc r α c k l).2) (fun k => (tgt r α c k l).1 - b)
      (fun k => (tgt r α c k l).2) ν T := by
  have D := F.duo
  have sm := E.1
  have mT : ν 0 ≤ T := (hν 0).le.trans ((mono 8 20 (by omega)).trans h20)
  have m8 : μ 0 ≤ ν 0 := (mono 0 8 (by omega)).trans (hν 0).ge
  have nmono : ∀ i j, i ≤ j → ν i ≤ ν j := fun i j ij => by rw [hν, hν]; exact mono _ _ (by omega)
  have Es' : ∀ n < 12, r.Epoch (ν n) (ν (n + 1)) := fun n hn => by
    rw [hν, hν, show n + 1 + 8 = n + 8 + 1 by omega]; exact Es (n + 8) (by omega)
  have sT : s ≤ T := by omega
  have h₀ := F.team le_rfl sT
  have sub : noCallers r α c b b' l l' s ⊆ halfOf (plc r α c s) b := Finset.filter_subset _ _
  have ownr : ∀ k f, s ≤ k → k < T → Rested r α c b s k f → OwnRank r α c k f := fun k f k1 k2 hx =>
    hO k f k1 k2 hx.2
  have noQ : ∀ k f, s ≤ k → k < T → Rested r α c b s k f → f ∉ noCallers r α c b b' l l' s := fun k f k1 k2 hx hf => by
    have h9 := (Finset.mem_filter.1 hf).2
    rcases caller_of F k1 k2.le le_rfl sT hx.2 (ownr k f k1 k2 hx) with h | h
    · exact h9.1 h
    · exact h9.2 h
  refine ⟨geo_of h₀ D.even (by have := F.n8; omega) (D.lead s).1,
    fun g hg => SevenHeldSignals.sigA_ne h₀ (D.lead s).1 (mem_half.1 hg).1 (mem_half.1 hg).2,
    sub, noCallers_some F sT, nmono, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- step
    intro k k1 k2
    by_cases hl : r.Looks k l
    · have e1 := (D.look hl).2.1
      refine .inl ⟨hl, by simp only [e1], by simp only [e1], ?_⟩
      exact (look_shows F (by omega) k2 hl).imp_left fun ⟨X, g, σ, σ', _, V, W⟩ =>
        ⟨X, g, σ, σ', V, fun x hx => W x (Finset.mem_filter.1 hx).1⟩
    · obtain ⟨β, b0, b1, x1, x2⟩ := (D.one k l).resolve_right fun hx => hl hx.1
      exact .inr ⟨hl, by simp only [x2], by simp only [x2], β, b0, b1, by simp only [x1]; unfold partWay; ring, by simp only [x1]; rfl⟩
  · -- prev
    intro n hn j j1 j2
    obtain ⟨u, u1, u2, u3⟩ := Sys.look_in (Es' n hn) l
    exact last_look ⟨u, u1, by omega, u3⟩
  · -- sig
    intro k f k1 k2 hx
    obtain ⟨a1, a2, Y, j, Rd, C⟩ := called_reads F hK (by omega) k2 hx
    exact ⟨hx.1, a1, a2, Y, C, fun x hx' => reads_shows F (by omega) k2.le hx.1 Rd x (Finset.mem_filter.1 hx').1⟩
  · -- last
    intro k f k1 k2 hx
    have hk := F.team (show s ≤ k by omega) k2.le
    obtain ⟨Ξ, K⟩ := ownr k f (by omega) k2 hx
    refine ⟨hx.1, noQ k f (by omega) k2 hx, fun hl => hk.not_foll (D.lead k) (looks_same hx.2.2.1.1 hl ▸ hx.2.1),
      sub_eq_zero.2 (hx.2.2.2 b l (D.lead k)), by simp only [(D.look hx.2.2.1.1).2.1], Ξ, K.own, fun g hg => ?_⟩
    exact K.near g ((same_half h₀ hk).1 (sub hg)).1 fun e' => noQ k f (by omega) k2 hx (e' ▸ hg)
  · -- fall
    intro g hg i j i1 ij jT
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih =>
      refine le_trans ?_ (ih (by omega))
      have hj := F.team (show s ≤ j by omega) (show j ≤ T by omega)
      have fg := ((same_half h₀ hj).1 (sub hg)).1
      have dn : (tgt r α c j g).2 ≤ (plc r α c j g).2 := not_lt.1 fun hr => by
        obtain ⟨v, v1, v2, v3, -⟩ := SevenApartTwo.rise_last F E (by omega) (show j ≤ T by omega) fg hr
        exact noQ v g v1 (by omega) ⟨sub hg, v3⟩ hg
      rcases D.one j g with ⟨β, b0, -, x1, -⟩ | ⟨-, -, x1, -⟩
      · simp only [x1]
        unfold partWay
        simp only
        nlinarith [mul_nonneg b0 (sub_nonneg.2 dn)]
      · simp only [x1]; exact le_rfl
  · -- after
    intro k f k1 hx i j i1 ij jT hi
    have nm := idle_moves F hx.1 (show s ≤ k + 1 by omega) jT hi
    have e1 : (plc r α c (k + 1) f).2 = (plc r α c k f).2 := by rw [(D.look hx.2.1.1).2.1]
    obtain ⟨-, -, Y, _, -, C⟩ := called_reads F hK (by omega) (by omega) hx
    have le := C.less
    obtain ⟨⟨β, b0, b1, d⟩, -⟩ := drift D (show k + 1 ≤ j by omega) nm
    rw [e1] at d
    have o := one_way D (show k + 1 ≤ i from i1) ij nm
    rw [e1] at o
    have q1 := mul_nonneg b0 (sub_nonneg.2 le.le)
    have q2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 le.le)
    refine ⟨by nlinarith, ?_, ?_⟩ <;> rcases o with o | o <;> nlinarith
  · -- drift
    intro k f k1 hx i j j' i1 ij jj jT hi
    have nm := idle_moves F hx.1 (show s ≤ k + 1 by omega) jT hi
    obtain ⟨Ξ, q, K⟩ := SevenApartTwo.takes_at F (show s ≤ k by omega) (by omega) hx.2
    have q1 := abs_le.1 (SevenApartTwo.band F hx.2.2.1.1 K (show k < j' by omega) fun x x1 x2 => nm x x1 x2)
    have q2 := abs_le.1 (SevenApartTwo.band F hx.2.2.1.1 K i1 fun x x1 x2 => nm x x1 (by omega))
    exact ⟨abs_le.2 ⟨by linarith [q1.1, q2.2], by linarith [q1.2, q2.1]⟩, one_way D ij jj fun x x1 x2 => nm x (by omega) x2⟩
  · -- past
    intro n hn g hg i i1 i2
    obtain ⟨u₀, u1, u2, u3⟩ := Sys.look_in (Es' n hn) g
    obtain ⟨u, v1, v2, v3, v4⟩ := last_look (k := i) ⟨u₀, u1, by omega, u3⟩
    have a0 := nmono 0 n (by omega)
    by_cases hM : Moves r α c u g
    · right
      have fg := ((same_half h₀ (F.team (show s ≤ u by omega) (by omega))).1 hg).1
      refine ⟨u, v1, v2, moves_or fg hg hM, fun x x1 x2 => ⟨fun h => v4 x x1 x2 h.2.1.1, fun h => v4 x x1 x2 h.2.2.1.1⟩⟩
    · left
      intro j ij jT hi
      have nm := idle_moves F hg (show s ≤ i by omega) jT hi
      have e1 := (D.look v3).2.1
      have rest : tgt r α c (u + 1) g = plc r α c (u + 1) g := by
        rw [e1]
        by_contra h
        exact hM ⟨v3, h⟩
      have y1 := (still D (show u + 1 ≤ i from v2) rest fun x x1 x2 h => v4 x x1 x2 h.1).1
      have y2 := (still D (show u + 1 ≤ j by omega) rest fun x x1 x2 h =>
        (Nat.lt_or_ge x i).elim (fun hx => v4 x x1 hx h.1) fun hx => nm x hx x2 h).1
      simp only [y1, y2]
  · -- fixed
    have S' := track_of F.symm hK (fun u g a1 a2 _ => hO u g a1 a2) hQ E m0 mono (fun n hn => Es n (by omega))
      ((mono 12 20 (by omega)).trans h20)
    exact fun i j X Y i1 ij jT sX sY hXY => fixes S' (fun g _ => below_two hK g) ((hν 0).ge.trans i1) ij jT sX sY hXY

/-- **Every signal of a half is right and held when the OTHER half has three no-callers**, from the twentieth epoch on: two colours, own ranks. -/
theorem right_guided (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    (hQ : 3 ≤ (noCallers r α c b' b l' l s).card) {m : ℕ} (E : r.Epoch s m) {μ : ℕ → ℕ} (m0 : m ≤ μ 0)
    (mono : ∀ i j, i ≤ j → μ i ≤ μ j) (Es : ∀ n < 20, r.Epoch (μ n) (μ (n + 1))) (h20 : μ 20 ≤ T) {t : ℕ} (h1 : μ 19 ≤ t) (h2 : t < T)
    {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hM : Moves r α c t f)
    (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) : RightSignal r α c b l t f ∧
      ∃ Ξ, Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T := by
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ → ℕ, ∀ n, ν n = μ (n + 8) := ⟨_, fun _ => rfl⟩
  have S := guided_of F hK hO hQ E m0 mono Es h20 hν
  have m8 : μ 0 ≤ ν 0 := (mono 0 8 (by omega)).trans (hν 0).ge
  have h1 : ν 11 ≤ t := (hν 11).le.trans h1
  have D := F.duo
  have sm := E.1
  have a0 := S.mono 0 10 (by omega)
  have a1 := S.mono 1 10 (by omega)
  have a2 := S.mono 0 11 (by omega)
  have h₀ := F.team le_rfl (show s ≤ T by omega)
  have ht := F.team (show s ≤ t by omega) h2.le
  have hx : SevenCallerChain.Called r α c b s t f := ⟨(same_half h₀ ht).2 ⟨hf, ho⟩, hM, hoff⟩
  obtain ⟨-, -, Y, j, Rd, C'⟩ := called_reads F hK (by omega) h2 hx
  have RY := reads_shows F (show s ≤ t by omega) h2.le hx.1 Rd
  obtain ⟨i, X, σ, σ', i1, i2, i3, i4, V, C, e1, st⟩ := S.right h1 h2 hx
  have st' := st
  obtain rfl := S.level (by omega) i2 h2.le i3 i4 V C'.circ fun x hx => RY x (Finset.mem_filter.1 hx).1
  obtain ⟨o1, o2⟩ := st
  have na := S.apos f hx.1
  obtain ⟨Z, g, x, x', hZ, W, RZ⟩ := (look_shows F (show s ≤ i by omega) (by omega) i3).resolve_right fun ⟨y1, y2⟩ => by
    have z1 := (mul_eq_zero.1 (V.start.1.symm.trans y1)).resolve_right na
    have z2 := (mul_eq_zero.1 (V.goal.1.symm.trans y2)).resolve_right na
    obtain ⟨-, β, -, -, o⟩ := S.leg (by omega) i2 h2.le i3 i4 V
    refine na ?_
    have := o1.1.symm.trans o.1
    rw [z1, z2] at this
    linarith
  obtain rfl := S.level (by omega) i2 h2.le i3 i4 ⟨W, fun x hx => RZ x (Finset.mem_filter.1 hx).1⟩ C'.circ
    fun x hx => RY x (Finset.mem_filter.1 hx).1
  have f1 := (mem_half.1 hx.1).1
  rw [on_iff, onWay_one, ← h₀.same_signal ht f1] at o1 o2
  have hk : j = rk (palette w.1.col) (w.1.col f) :=
    (ht.way_decode (Ξ := Y) (D.lead t).1 hf ho hf ho zero_le_one le_rfl Rd.k1 Rd.k2 (by rw [onWay_one, ← o1]; exact Rd.point)).2.2
  subst hk
  have stay : ∀ t', t ≤ t' → (∀ k, t ≤ k → k < t' → ¬ r.Looks k l) → plc r α c t' l = signalFor w.1.col (plc r α c t) b Y f :=
    fun t' t1 hn' => by
      obtain ⟨-, γ, -, -, h⟩ := way_on D (i := l) t1 hn'
      rw [h, o1, o2]
      exact SevenSeenInside.way_rest _ _
  refine ⟨⟨Y, i, i2, i3, i4, hZ, Rd, e1, stay⟩, Y, ⟨hM.1, hf, Rd, e1, C.less.le, stay⟩, fun t' t1 t2 => ?_⟩
  refine (S.keeps (by omega) i2 t1 t2 V hx.1 st').imp (fun h => ?_) fun ⟨u, u1, u2, u3, u4⟩ => ⟨u, u1, u2, u3, u4⟩
  have := h.1
  rw [on_iff, onWay_one, ← h₀.same_signal ht f1] at this
  exact this

/-- **Both halves are right and held as soon as one of them has three no-callers**, twenty-one epochs after `s`. -/
theorem both_from (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    (hQ : 3 ≤ (noCallers r α c b b' l l' s).card ∨ 3 ≤ (noCallers r α c b' b l' l s).card) {m t : ℕ} (E : r.EpochsBetween 21 s m)
    (h1 : m ≤ t) (h2 : t < T) {f : Fin w.1.n}
    (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hM : Moves r α c t f)
    (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) : RightSignal r α c b l t f ∧
      ∃ Ξ, Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T := by
  rcases hQ with hQ | hQ
  · obtain ⟨m₁, E₁, E₂⟩ := epochs_add 13 (b := 8) E
    have := epochs_le E₂
    exact right_from F hK (fun u g a1 a2 _ => hO u g a1 a2) hQ E₁ (by omega) h2 hf ho hM hoff
  · obtain ⟨m₀, E₀, E⟩ := E
    obtain ⟨μ, u1, u2, u3, u4⟩ := epoch_times E
    have u5 := u3 19 20 (by omega)
    exact right_guided F hK hO hQ E₀ u1.ge u3 u4 (show μ 20 ≤ T from u2.trans (h1.trans h2.le)) (u5.trans (u2.trans h1)) h2 hf ho hM hoff

/-- **The count**: every robot is a leader, a caller, or a no-caller of one half.  So the two halves have `n - 4` no-callers at least. -/
theorem count (F : Field r α c e b b' l l' s T) (sT : s ≤ T) :
    w.1.n ≤ (noCallers r α c b b' l l' s).card + (noCallers r α c b' b l' l s).card + 4 := by
  have D := F.duo
  have h₀ := F.team le_rfl sT
  have c1 : (Finset.univ.filter fun g => Caller w.1.col (plc r α c s) b l g).card ≤ 1 :=
    Finset.card_le_one.2 fun x hx y hy => one_caller h₀ D.even (D.lead s).1 (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
  have c2 : (Finset.univ.filter fun g => Caller w.1.col (plc r α c s) b' l' g).card ≤ 1 :=
    Finset.card_le_one.2 fun x hx y hy => one_caller h₀ D.even (D.lead' s).1 (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
  have all : (Finset.univ : Finset (Fin w.1.n)) ⊆ (noCallers r α c b b' l l' s ∪ noCallers r α c b' b l' l s) ∪
      (((Finset.univ.filter fun g => Caller w.1.col (plc r α c s) b l g) ∪ Finset.univ.filter fun g => Caller w.1.col (plc r α c s) b' l' g) ∪
        {l, l'}) := fun g _ => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, noCallers]
    rcases SevenSpan.lead_or (plc r α c s) g with h | ⟨β, h⟩
    swap
    · rcases D.third h with ⟨-, h⟩ | ⟨-, h⟩ <;> tauto
    · have := half_or (t := s) F (plc r α c s g).1
      have hf : Foll w.1.n (plc r α c s g).1 := fun b hb hn => h b hb (wide_of_near hn)
      simp only [mem_half]
      tauto
  have a1 := (Finset.card_le_card all).trans (Finset.card_union_le _ _)
  have a2 := Finset.card_union_le (noCallers r α c b b' l l' s) (noCallers r α c b' b l' l s)
  have a3 := Finset.card_union_le ((Finset.univ.filter fun g => Caller w.1.col (plc r α c s) b l g) ∪
    Finset.univ.filter fun g => Caller w.1.col (plc r α c s) b' l' g) {l, l'}
  have a4 := Finset.card_union_le (Finset.univ.filter fun g => Caller w.1.col (plc r α c s) b l g)
    (Finset.univ.filter fun g => Caller w.1.col (plc r α c s) b' l' g)
  have a5 := Finset.card_le_two (a := l) (b := l')
  rw [Finset.card_univ, Fintype.card_fin] at a1
  omega

/-- With ten robots or more some half has three no-callers. -/
theorem three_ten (F : Field r α c e b b' l l' s T) (sT : s ≤ T) (hn : 10 ≤ w.1.n) :
    3 ≤ (noCallers r α c b b' l l' s).card ∨ 3 ≤ (noCallers r α c b' b l' l s).card := by
  have := count F sT
  omega

/-- **What is left for eight robots**: if no half has three no-callers, then each half has exactly two. -/
theorem eight_left (F : Field r α c e b b' l l' s T) (sT : s ≤ T)
    (h : ¬ (3 ≤ (noCallers r α c b b' l l' s).card ∨ 3 ≤ (noCallers r α c b' b l' l s).card)) :
    w.1.n = 8 ∧ (noCallers r α c b b' l l' s).card = 2 ∧ (noCallers r α c b' b l' l s).card = 2 := by
  have := count F sT
  have := F.n8
  have ev := F.duo.even
  rw [Nat.not_odd_iff_even] at ev
  obtain ⟨k, hk⟩ := ev
  omega

/-- **All late signals are right and held** when some half has three no-callers. -/
theorem held_field (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    (hQ : 3 ≤ (noCallers r α c b b' l l' s).card ∨ 3 ≤ (noCallers r α c b' b l' l s).card) {m : ℕ} (E : r.EpochsBetween 21 s m) :
    AllHeld r α c m T ∧ AllRight r α c m T := by
  have key : ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) → ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧
        RightSignal r α c b l t f ∧ ∃ Ξ, Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T := fun t f h1 h3 hf hM hoff => by
    rcases half_or (t := t) F (plc r α c t f).1 with h | h
    · exact ⟨b, l, F.duo.lead t, h, both_from F hK hO hQ E h1 h3 hf h hM hoff⟩
    · exact ⟨b', l', F.duo.lead' t, h, both_from F.symm hK hO hQ.symm E h1 h3 hf h hM hoff⟩
  refine ⟨fun t f h1 h3 hf hM hoff => ?_, fun t f h1 h3 hf hM hoff => ?_⟩
  · obtain ⟨b, l, a1, a2, -, Ξ, a3, a4⟩ := key t f h1 h3 hf hM hoff
    exact ⟨b, l, Ξ, a1, a2, a3, a4⟩
  · obtain ⟨b, l, a1, a2, a3, -⟩ := key t f h1 h3 hf hM hoff
    exact ⟨b, l, a1, a2, a3⟩

/-- **After a late last signal no leader leaves its base column** when some half has three no-callers. -/
theorem stays_field (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    (hQ : 3 ≤ (noCallers r α c b b' l l' s).card ∨ 3 ≤ (noCallers r α c b' b l' l s).card) {m : ℕ} (E : r.EpochsBetween 24 s m)
    {t t' : ℕ} {g : Fin w.1.n} (h1 : m ≤ t) (h3 : t ≤ t') (h4 : t' ≤ T) (hL : LastSignal r α c t g) :
    ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β := by
  obtain ⟨m₀, E₀, E'⟩ := epochs_add 21 (b := 3) E
  have a0 := epochs_le E₀
  rcases h3.eq_or_lt with rfl | h3
  · exact hL.2.2
  have H := (held_field F hK hO hQ E₀).1
  obtain ⟨m₁, E₁, E', -⟩ := Sys.split_epoch E'
  obtain ⟨m₂, E₂, E', -⟩ := Sys.split_epoch E'
  obtain ⟨m₃, E₃, E', -⟩ := Sys.split_epoch E'
  have a2 := epochs_le E'
  have S : SevenStillSignals.Still r α c e b b' l l' m₀ T := ⟨F.mono a0 le_rfl, H, fun u i c1 c2 hu => hO u i (by omega) c2 hu⟩
  exact fun β p hp => S.stays E₁ E₂ E₃ (by omega) (by omega) hL t' h3.le h4 β p hp

/-- **What is pending at a late last signal**, in either half: a follower rests, or it is on its way from an older LAST signal.  Nothing comes
from a signal. -/
theorem pending_field (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    (hQ : 3 ≤ (noCallers r α c b b' l l' s).card ∨ 3 ≤ (noCallers r α c b' b l' l s).card) {m : ℕ} (E : r.EpochsBetween 22 s m)
    {t : ℕ} {i : Fin w.1.n} (h1 : m ≤ t) (h2 : t ≤ T) (hL : LastSignal r α c t i) {g : Fin w.1.n}
    (hg : Foll w.1.n (plc r α c t g).1) : tgt r α c t g = plc r α c t g ∨
      ∃ u, s ≤ u ∧ u < t ∧ LastSignal r α c u g ∧ ∀ j, u < j → j < t → ¬ r.Looks j g := by
  obtain ⟨m₀, E₀, E'⟩ := epochs_add 21 (b := 1) E
  have a0 := epochs_le E₀
  obtain ⟨m₁, E₁, E', -⟩ := Sys.split_epoch E'
  have a2 := epochs_le E'
  have H := (held_field F hK hO hQ E₀).1
  exact (SevenHeldService.event_clear (F.mono a0 le_rfl) H E₁ (by omega) h2 (.inr ⟨i, hL⟩) hg).imp_right
    fun ⟨u, u1, u2⟩ => ⟨u, by omega, u2⟩

end runs

/-! ## In every run -/

/-- **Some half has three no-callers** at the time `s`, for whatever names of the two leaders. -/
def SomeThree {δ : ℝ} {w : SepWorld} (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s : ℕ) : Prop :=
  ∀ b b' l l', Leads (plc r α c s) b l → Leads (plc r α c s) b' l' → b ≠ b' →
    3 ≤ (noCallers r α c b b' l l' s).card ∨ 3 ≤ (noCallers r α c b' b l' l s).card

/-- The no-callers of a half are the same at all times of the stretch. -/
theorem same_noCallers {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
    {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ} (F : Field r α c e b b' l l' s T) {u : ℕ} (h1 : s ≤ u) (h2 : u ≤ T) :
    noCallers r α c b b' l l' u = noCallers r α c b b' l l' s := by
  have h₀ := F.team le_rfl (h1.trans h2)
  have hu := F.team h1 h2
  have k : ∀ {β : ℝ} {p g : Fin w.1.n}, Caller w.1.col (plc r α c u) β p g ↔ Caller w.1.col (plc r α c s) β p g := fun {β p g} =>
    ⟨fun h => hu.same_caller h₀ h, fun h => h₀.same_caller hu h⟩
  ext g
  unfold noCallers
  simp only [Finset.mem_filter, k]
  exact and_congr_left' (mem_half.trans (same_half h₀ hu).symm)

/-- **Under own ranks every late signal is right and held**, for even `n ≥ 10` and two colours: the conclusions of
`SevenLateSignals.LateRight` and `SevenHeldSignals.LateHeld` with `C = 21`. -/
theorem held_ten {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 10 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hK : (palette w.1.col).card ≤ 2) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s m T : ℕ} (E : r.EpochsBetween 21 s m) (mT : m ≤ T)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) :
    AllHeld r α c m T ∧ AllRight r α c m T := by
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr (by omega) ho h2 hF hyp.1 hyp.2
  have sT : s ≤ T := (epochs_le E).trans mT
  exact held_field F hK hO (three_ten F sT hn) E

/-- **After a late last signal no leader leaves its base column**, for even `n ≥ 10` and two colours. -/
theorem stays_ten {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 10 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hK : (palette w.1.col).card ≤ 2) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s m T : ℕ} (E : r.EpochsBetween 24 s m) (mT : m ≤ T)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    {t t' : ℕ} {g : Fin w.1.n} (h1 : m ≤ t) (h5 : t ≤ t') (h4 : t' ≤ T) (hL : LastSignal r α c t g) :
    ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β := by
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr (by omega) ho h2 hF hyp.1 hyp.2
  have sT : s ≤ T := (epochs_le E).trans mT
  exact stays_field F hK hO (three_ten F sT hn) E h1 h5 h4 hL

/-- **At a late last signal nothing from a signal is pending**, for even `n ≥ 10` and two colours. -/
theorem pending_ten {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 10 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hK : (palette w.1.col).card ≤ 2) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s m T : ℕ} (E : r.EpochsBetween 22 s m) (mT : m ≤ T)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    {t : ℕ} {i g : Fin w.1.n} (h1 : m ≤ t) (h4 : t ≤ T) (hL : LastSignal r α c t i) (hg : Foll w.1.n (plc r α c t g).1) :
    tgt r α c t g = plc r α c t g ∨ ∃ u, s ≤ u ∧ u < t ∧ LastSignal r α c u g ∧ ∀ j, u < j → j < t → ¬ r.Looks j g := by
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr (by omega) ho h2 hF hyp.1 hyp.2
  have sT : s ≤ T := (epochs_le E).trans mT
  exact pending_field F hK hO (three_ten F sT hn) E h1 h4 hL hg

/-- **Under own ranks every late signal is right and held**, for even `n ≥ 8` and two colours, if some half has three no-callers: the conclusions of
`SevenLateSignals.LateRight` and `SevenHeldSignals.LateHeld` with `C = 21`. -/
theorem held_eight {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hK : (palette w.1.col).card ≤ 2) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s m T : ℕ} (E : r.EpochsBetween 21 s m) (mT : m ≤ T)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    (h3 : SomeThree r α c s) :
    AllHeld r α c m T ∧ AllRight r α c m T := by
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr (by omega) ho h2 hF hyp.1 hyp.2
  have sT : s ≤ T := (epochs_le E).trans mT
  exact held_field F hK hO (h3 b b' l l' (F.duo.lead s) (F.duo.lead' s) F.duo.ne) E

/-- **After a late last signal no leader leaves its base column**, for even `n ≥ 8` and two colours, if some half has three no-callers. -/
theorem stays_eight {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hK : (palette w.1.col).card ≤ 2) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s m T : ℕ} (E : r.EpochsBetween 24 s m) (mT : m ≤ T)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    (h3 : SomeThree r α c s)
    {t t' : ℕ} {g : Fin w.1.n} (h1 : m ≤ t) (h5 : t ≤ t') (h4 : t' ≤ T) (hL : LastSignal r α c t g) :
    ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β := by
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr (by omega) ho h2 hF hyp.1 hyp.2
  have sT : s ≤ T := (epochs_le E).trans mT
  exact stays_field F hK hO (h3 b b' l l' (F.duo.lead s) (F.duo.lead' s) F.duo.ne) E h1 h5 h4 hL

/-- **At a late last signal nothing from a signal is pending**, for even `n ≥ 8` and two colours, if some half has three no-callers. -/
theorem pending_eight {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hK : (palette w.1.col).card ≤ 2) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s m T : ℕ} (E : r.EpochsBetween 22 s m) (mT : m ≤ T)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    (h3 : SomeThree r α c s)
    {t : ℕ} {i g : Fin w.1.n} (h1 : m ≤ t) (h4 : t ≤ T) (hL : LastSignal r α c t i) (hg : Foll w.1.n (plc r α c t g).1) :
    tgt r α c t g = plc r α c t g ∨ ∃ u, s ≤ u ∧ u < t ∧ LastSignal r α c u g ∧ ∀ j, u < j → j < t → ¬ r.Looks j g := by
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr (by omega) ho h2 hF hyp.1 hyp.2
  have sT : s ≤ T := (epochs_le E).trans mT
  exact pending_field F hK hO (h3 b b' l l' (F.duo.lead s) (F.duo.lead' s) F.duo.ne) E h1 h4 hL hg

/-- **The conclusion of `LateRight` for even `n ≥ 10` and two colours, from `LateOwn` alone** (open).  The conclusion of
`SevenTwoLifts.LateRecent` for these teams is a special case. -/
theorem lateRight_ten (hO : SevenStillSignals.LateOwn) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 10 ≤ w.1.n → ¬ Odd w.1.n →
    (palette w.1.col).card ≤ 2 → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
    EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
      ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ RightSignal r α c b l t f := by
  obtain ⟨C, h⟩ := hO
  refine ⟨C + 21, fun δ hδ w hn ho hK hc r hr α c hF s m T hE hmT hyp t f a1 a2 hf hM hoff => ?_⟩
  obtain ⟨s', E₁, E₂⟩ := epochs_add C hE
  have c1 := epochs_le E₁
  have c2 := epochs_le E₂
  exact (held_ten hδ hn ho hc hK hr hF E₂ hmT ⟨fun l t b1 b2 => hyp.1 l t (by omega) b2, fun t b1 b2 => hyp.2 t (by omega) b2⟩
    (fun u g b1 b2 hL => h δ hδ w (by omega) ho hc r hr α c hF s s' T E₁ (by omega) hyp u g b1 b2 hL)).2 t f a1 a2 hf hM hoff

/-- **The conclusion of `SevenSameHalf.SomeRight` for even `n ≥ 10` and two colours, from `LateOwn`** (open): after any number `C'` of epochs
there are seven epochs in a row in which every signal is right. -/
theorem someRight_ten (hO : SevenStillSignals.LateOwn) : ∀ C' : ℕ, ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 10 ≤ w.1.n → ¬ Odd w.1.n →
    (palette w.1.col).card ≤ 2 → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
    EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∃ s₀ s₁ s₂, r.EpochsBetween C' s s₀ ∧ s₀ ≤ s₁ ∧ r.EpochsBetween 7 s₁ s₂ ∧ s₂ ≤ m ∧ AllRight r α c s₁ s₂ := by
  obtain ⟨C, h⟩ := lateRight_ten hO
  intro C'
  refine ⟨C' + (C + 7), fun δ hδ w hn ho hK hc r hr α c hF s m T hE hmT hyp => ?_⟩
  obtain ⟨s₀, E₁, E₂⟩ := epochs_add C' hE
  obtain ⟨s₁, E₂, E₃⟩ := epochs_add C E₂
  have c1 := epochs_le E₁
  have c2 := epochs_le E₂
  have c3 := epochs_le E₃
  exact ⟨s₀, s₁, m, E₁, c2, E₃, le_rfl, fun t f a1 a2 hf hM hoff => h δ hδ w hn ho hK hc r hr α c hF s₀ s₁ T E₂ (by omega)
    ⟨fun l t b1 b2 => hyp.1 l t (by omega) b2, fun t b1 b2 => hyp.2 t (by omega) b2⟩ t f a1 (by omega) hf hM hoff⟩

/-- **The conclusion of `SevenHeldService.LateStill` for even `n ≥ 10` and two colours, from `LateOwn` alone** (open): no signal comes after a
late last signal. -/
theorem lateStill_ten (hO : SevenStillSignals.LateOwn) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 10 ≤ w.1.n → ¬ Odd w.1.n →
    (palette w.1.col).card ≤ 2 → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
    EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ t t' g f, m ≤ t → t ≤ t' → t' < T → LastSignal r α c t g → Foll w.1.n (plc r α c t' f).1 → Moves r α c t' f →
      ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β := by
  obtain ⟨C, h⟩ := hO
  refine ⟨C + 24, fun δ hδ w hn ho hK hc r hr α c hF s m T hE hmT hyp t t' g f a1 a2 a3 hL _ _ => ?_⟩
  obtain ⟨s', E₁, E₂⟩ := epochs_add C hE
  have c1 := epochs_le E₁
  have c2 := epochs_le E₂
  exact stays_ten hδ hn ho hc hK hr hF E₂ hmT ⟨fun l t b1 b2 => hyp.1 l t (by omega) b2, fun t b1 b2 => hyp.2 t (by omega) b2⟩
    (fun u g b1 b2 hL => h δ hδ w (by omega) ho hc r hr α c hF s s' T E₁ (by omega) hyp u g b1 b2 hL) a1 a2 a3.le hL

/-- **Eight robots, two colours, some half with three no-callers: the conclusions of `LateRight` and `LateStill` from `LateOwn` alone** (open).
Late signals are right, and no signal comes after a late last signal. -/
theorem late_eight (hO : SevenStillSignals.LateOwn) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (palette w.1.col).card ≤ 2 → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
    EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) → SomeThree r α c s →
    AllRight r α c m T ∧ ∀ t t' g, m ≤ t → t ≤ t' → t' ≤ T → LastSignal r α c t g →
      ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β := by
  obtain ⟨C, h⟩ := hO
  refine ⟨C + (21 + 3), fun δ hδ w hn ho hK hc r hr α c hF s m T hE hmT hyp h3 => ?_⟩
  obtain ⟨s', E₁, E₂⟩ := epochs_add C hE
  obtain ⟨m', E₃, E₄⟩ := epochs_add 21 E₂
  have c1 := epochs_le E₁
  have c2 := epochs_le E₂
  have c3 := epochs_le E₄
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho hc hF hyp.1 hyp.2
  have own : ∀ u g, s' ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g := fun u g b1 b2 hL =>
    h δ hδ w hn ho hc r hr α c hF s s' T E₁ (by omega) hyp u g b1 b2 hL
  have F' := F.mono c1 (le_refl T)
  have hQ := h3 b b' l l' (F.duo.lead s) (F.duo.lead' s) F.duo.ne
  rw [← same_noCallers F c1 (by omega), ← same_noCallers F.symm c1 (by omega)] at hQ
  exact ⟨fun t f a1 a2 => (held_field F' hK own hQ E₃).2 t f (by omega) a2,
    fun t t' g a1 a2 a3 hL => stays_field F' hK own hQ E₂ a1 a2 a3 hL⟩

end SevenSmallCallers

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
