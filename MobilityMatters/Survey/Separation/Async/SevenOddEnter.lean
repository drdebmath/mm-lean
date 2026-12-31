module

public import MobilityMatters.Survey.Separation.Async.SevenOddPattern
public import MobilityMatters.Survey.Separation.Async.SevenRowRest

@[expose] public section
/-!
# Odd teams whose start is not in a frame: how a run enters the frame (our revised program, seventh revision)

Hub task 7425, after task 7413 (`SevenOddPattern.lean`: every odd team that starts **in** a frame separates).  This is about **OUR** seventh revision
(`RevisedSeven.lean`) of the program for [Flocchini2025Separation], Theorem 2 (pp. 186-189: the algorithm with its signals and the final phase,
pp. 187-188), never about the printed program.  No survey row is booked here.  "Two colours" in the statements means at least two
(`∃ i j, col i ≠ col j`).

## Result: a reduction to one open statement, and one class of starts without it

**1. The entry** (`Entry`, `entry_in_time`, `entry_shape`).  A run whose start is not a frame is in a frame for the first time after
`O(epochs)` epochs, `n ≥ 5`.  For odd `n` its state is then:

* all robots and all targets have one height;
* every follower rests exactly on its column, with no pending move;
* the leader, the robot of the middle column, is at most `1/2` grid unit from this column, and can have a pending move of rule C, whose target is
  between its place and the middle column (both ends included).

These conditions are necessary.  That every one of these states is reached is not proved.  The hard class (the old move crosses the distance `2/5` and rule W
gives a follower a target) is not empty: `SevenQuietInstance.reach_dropped`, seven robots.

**2. `RowOver` corrected for odd `n`** (`RowSoon`): after the entry, in time the start is over **or all robots rest**, near the row.  This is enough, since a
run in which all robots rest in a frame goes on like an admitted run that starts there (`later`, `later_admitted`), and those are done by
`SevenOddPattern.separates` (`goal_of_rest`).

**3. What is proved of it.**  `soon_or_held`: from every entry, after at most `93 · epochs` epochs the start is over or all robots rest, **or** a state `Held`
occurs.  `Held` says: the old move of the leader crossed `2/5`, rule W gave a follower a target, and this follower (or another one) still has a pending
target when the leader rests on the middle column or has its first good *Look*.  So `goal_or_held` holds for every run of every odd team from every start.

**4. Separation.**  From every start of every odd team, if `HeldEnds` (`separates_of_held`).  Without a hypothesis: from every level start whose
middle robot is less than `2/5` of the mean gap from the middle of the row (`Central`, `separates_central`), the other robots anywhere on the row.
Such a start need not be a frame (`not_frame_of_off`).

## Status

| Statement | Lean name | Status | Hypotheses |
|---|---|---|---|
| a run from rest is an admitted run of the new start | `later_admitted`, `later_epochs` | PROVED | admitted run, all robots rest at `s` |
| from rest in a frame to the goal, in time | `goal_of_rest` | PROVED | odd `n ≥ 5`, two colours, `Framed`, `Rests`, `NearRow`, spacing bound |
| from rest in a frame the start is over, in time | `over_of_rest` | PROVED | the same |
| the entry comes in time | `entry_in_time` | PROVED | `n ≥ 5`, two colours, start not a frame |
| the states at the entry | `entry_shape` | PROVED (necessary conditions) | odd `n ≥ 5`, `Framed`, `RowPhase` (both hold at an `Entry`) |
| over, or all at rest, or `Held` | `soon_or_held` | PROVED | odd `n ≥ 5`, two colours, `Framed`, `RowPhase`, spacing bound |
| the goal, or an entry and then `Held` | `goal_or_held` | PROVED | odd `n ≥ 5`, two colours, any start |
| from `Held`, in time over or all at rest | `HeldEnds` | STATED ONLY, **OPEN**; the search supports it | |
| `RowOver` corrected for odd `n` | `RowSoon` by `rowSoon_of_held` | PROVED (CONDITIONAL: `HeldEnds`) | |
| it is weaker than `RowOver` for odd `n` | `rowSoon_of_rowOver` | PROVED | |
| the start is over in time, no bound on the distance | `over_of_rowSoon` | PROVED (CONDITIONAL: `RowSoon`) | |
| separation from every start of odd `n` | `separates_of_held` | PROVED (CONDITIONAL: `HeldEnds`) | |
| separation from `Central` starts | `separates_central` | PROVED | odd `n ≥ 5`, two colours, `Central` |
| `RowOver` itself, odd `n` | | OPEN (`SevenRowRest.rowOver_odd_of`); refuted for even `n` (`SevenRowInside.not_rowOver`) | |
| Theorem 2 of the paper | | NOT STATED here | |

`SepWorld` holds the model's own condition that every colour occurs at least twice.

## The search, before the proof (evidence, not a proof)

C++, exact arithmetic, the rules of our program written out by hand (the program of task 7413), random asynchronous schedulers; about 5 CPU-minutes.  Starts:
the entry states above, the leader at `±2/5` with an old target at the middle, at the abscissae of its rays, at `1/5` or at a multiple of
`1/20`; the moves of rule W were held back and stopped on the way.  `(n, colours)` and number of starts: `(5, 2)` 1829716, `(7, 2)` 816041, `(7, 3)` 400983,
`(9, 2)` 303169.  **No failure**: a state that is over or at rest came after at most 2 completed epochs, the end of the start after at most 4.  Before it, good
views, last signals, signals during another pending call, and homecomings all occurred, so none of them can be excluded in a proof.  Limits: random, not
exhaustive; the leader only at distance `2/5` at the start; the test for the end was "idle and sound"; the least move `δ` was not enforced on the stops, which
allows more runs, not fewer; stops chosen to make homecomings were rare.

## What is still missing for odd `n`

Exactly `HeldEnds`.  It asks less than `SevenRowRest.CalledEnds`: only states with a pending follower, and all robots at rest is also an allowed end.  For even `n`:
other tasks.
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

namespace SevenOddEnter

/-! ## A run that goes on from a moment of rest

First for any event system: a robot in a cycle that ends where it is may as well wait. -/

section mask

variable {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S} {paths : Paths sys} {B : Fin n → Prop} {st : EState sys S}
  {adv : sys.Adv} {i : Fin n}

/-- The robot of an event. -/
def who {Q : Type*} : Ev n Q → Option (Fin n)
  | .idle => none
  | .look i => some i
  | .compute i => some i
  | .progress i _ => some i
  | .arrive i => some i

/-- The state in which the robots of `B` wait. -/
def mask (B : Fin n → Prop) (st : EState sys S) : EState sys S := ⟨st.conf, fun i => if B i then .idle else st.phase i⟩

/-- The phase `ph` of robot `i` belongs to a cycle that ends where the robot is, and that changes nothing else. -/
def Idles (alg : Algorithm sys S) (paths : Paths sys) (st : EState sys S) (i : Fin n) : Phase sys → Prop
  | .idle => False
  | .looked a cf => (((st.conf i).1.1, paths.write (sys.look a cf i) (st.conf i).1.2 (alg.compute (st.conf i).2 (sys.look a cf i)).2.1),
      (alg.compute (st.conf i).2 (sys.look a cf i)).1) = st.conf i ∧
      sys.move a cf i (alg.compute (st.conf i).2 (sys.look a cf i)).2.2 = (st.conf i).1.1
  | .moving y => y = (st.conf i).1.1

/-- The robots of `B` that are still in their cycle after the event `ev`. -/
def rest (B : Fin n → Prop) (st : EState sys S) (ev : Ev n sys.Pos) (i : Fin n) : Prop :=
  B i ∧ ¬ (ev = .arrive i ∧ ∃ y, st.phase i = .moving y)

theorem mask_phase (hi : ¬ B i) : (mask B st).phase i = st.phase i := ite_eq_right hi

/-- An event of a robot that is not in `B`. -/
theorem mask_other (hB : ∀ i, B i → Idles alg paths st i (st.phase i)) (hi : ¬ B i) {ev : Ev n sys.Pos} {c : sys.Pos × sys.Light × S} {p : Phase sys}
    (h : st.run alg paths adv ev = ⟨Function.update st.conf i ((c.1, c.2.1), c.2.2), Function.update st.phase i p⟩)
    (h' : (mask B st).run alg paths adv ev = ⟨Function.update st.conf i ((c.1, c.2.1), c.2.2), Function.update (mask B st).phase i p⟩)
    (hw : who ev = some i) :
    (mask B st).run alg paths adv ev = mask (rest B st ev) (st.run alg paths adv ev) ∧
      ∀ j, rest B st ev j → Idles alg paths (st.run alg paths adv ev) j ((st.run alg paths adv ev).phase j) := by
  have hk : ∀ j, j ≠ i → (rest B st ev j ↔ B j) := fun j hj => ⟨fun h => h.1, fun hb => ⟨hb, fun ⟨h1, _⟩ => by
    subst h1; exact hj (Option.some.inj hw)⟩⟩
  rw [h, h']
  refine ⟨EState.ext' rfl ?_, fun j hj => ?_⟩
  · funext j
    by_cases hj : j = i
    · subst hj
      show Function.update (mask B st).phase j p j = if rest B st ev j then .idle else Function.update st.phase j p j
      rw [ite_eq_right (fun h => hi h.1), Function.update_self, Function.update_self]
    · show Function.update (mask B st).phase i p j = if rest B st ev j then .idle else Function.update st.phase i p j
      rw [Function.update_of_ne hj, Function.update_of_ne hj]
      show (if B j then .idle else st.phase j) = _
      simp only [hk j hj]
  · have hne : j ≠ i := fun e => hi (e ▸ hj.1)
    have hb := hB j hj.1
    show Idles alg paths _ j (Function.update st.phase i p j)
    rw [Function.update_of_ne hne]
    have e : (⟨Function.update st.conf i ((c.1, c.2.1), c.2.2), Function.update st.phase i p⟩ : EState sys S).conf j = st.conf j :=
      Function.update_of_ne hne _ _
    cases hp : st.phase j with
    | idle => rw [hp] at hb; exact hb
    | looked a cf => rw [hp] at hb; unfold Idles at hb ⊢; rw [e]; exact hb
    | moving y => rw [hp] at hb; unfold Idles at hb ⊢; rw [e]; exact hb

/-- An event that changes nothing. -/
theorem mask_same (hB : ∀ i, B i → Idles alg paths st i (st.phase i)) {ev ev' : Ev n sys.Pos} (h : st.run alg paths adv ev = st)
    (h' : (mask B st).run alg paths adv ev' = mask B st) (hk : ∀ i, B i → ¬ (ev = .arrive i ∧ ∃ y, st.phase i = .moving y)) :
    (mask B st).run alg paths adv ev' = mask (rest B st ev) (st.run alg paths adv ev) ∧
      ∀ j, rest B st ev j → Idles alg paths (st.run alg paths adv ev) j ((st.run alg paths adv ev).phase j) := by
  rw [h, h']
  refine ⟨EState.ext' rfl (funext fun j => ?_), fun j hj => hB j hj.1⟩
  have : rest B st ev j ↔ B j := ⟨fun h => h.1, fun hb => ⟨hb, hk j hb⟩⟩
  show (if B j then _ else _) = if rest B st ev j then _ else _
  simp only [this]

theorem upd_self {β : Fin n → Type*} (f : ∀ i, β i) {v : β i} (h : v = f i) : Function.update f i v = f := by
  rw [h, Function.update_eq_self]

/-- **One event**: if the robots of `B` are in cycles that end where they are, their events can be left out. -/
theorem mask_run (hP : ∀ y q, paths.on y y q → q = y) (hB : ∀ i, B i → Idles alg paths st i (st.phase i)) (ev : Ev n sys.Pos) :
    (mask B st).run alg paths adv (if ∃ i, who ev = some i ∧ B i then .idle else ev) = mask (rest B st ev) (st.run alg paths adv ev) ∧
      ∀ j, rest B st ev j → Idles alg paths (st.run alg paths adv ev) j ((st.run alg paths adv ev).phase j) := by
  have here : ∀ i, who ev = some i → B i → (if ∃ i, who ev = some i ∧ B i then Ev.idle else ev) = .idle := fun i h h' => ite_eq_left ⟨i, h, h'⟩
  have there : ∀ i, who ev = some i → ¬ B i → (if ∃ i, who ev = some i ∧ B i then Ev.idle else ev) = ev := fun i h h' =>
    ite_eq_right (by rintro ⟨j, h1, h3⟩; exact h' (Option.some.inj (h.symm.trans h1) ▸ h3))
  cases ev with
  | idle => rw [ite_eq_right (by rintro ⟨i, h, -⟩; cases h)]; exact mask_same hB rfl rfl (by simp)
  | look i =>
    by_cases hi : B i
    · rw [here i rfl hi]
      refine mask_same hB ?_ rfl (by simp)
      have := hB i hi
      cases h : st.phase i with
      | idle => rw [h] at this; exact this.elim
      | looked a cf => simp only [EState.run, h]
      | moving y => simp only [EState.run, h]
    · rw [there i rfl hi]
      have hm := mask_phase (st := st) hi
      cases h : st.phase i with
      | idle =>
        refine mask_other hB hi (c := ((st.conf i).1.1, (st.conf i).1.2, (st.conf i).2)) (p := .looked adv st.seen) ?_ ?_ rfl
        · simp only [EState.run, h]; exact EState.ext' (upd_self st.conf rfl).symm rfl
        · rw [h] at hm; simp only [EState.run, hm]; exact EState.ext' (upd_self st.conf rfl).symm rfl
      | looked a cf => rw [h] at hm; exact mask_same hB (by simp only [EState.run, h]) (by simp only [EState.run, hm]) (by simp)
      | moving y => rw [h] at hm; exact mask_same hB (by simp only [EState.run, h]) (by simp only [EState.run, hm]) (by simp)
  | compute i =>
    by_cases hi : B i
    · rw [here i rfl hi]
      have hb := hB i hi
      cases h : st.phase i with
      | idle => rw [h] at hb; exact hb.elim
      | moving y => exact mask_same hB (by simp only [EState.run, h]) rfl (by simp)
      | looked a cf =>
        rw [h] at hb
        obtain ⟨h1, h3⟩ := hb
        have e : st.run alg paths adv (.compute i) = ⟨st.conf, Function.update st.phase i (.moving (st.conf i).1.1)⟩ := by
          simp only [EState.run, h]
          rw [h3]
          exact EState.ext' (upd_self st.conf h1) rfl
        have k : ∀ j, rest B st (.compute i) j ↔ B j := fun j => ⟨fun h => h.1, fun h => ⟨h, by simp⟩⟩
        rw [e]
        refine ⟨EState.ext' rfl (funext fun j => ?_), fun j hj => ?_⟩
        · show (if B j then _ else _) = if rest B st _ j then _ else Function.update st.phase i _ j
          by_cases hj : j = i
          · subst hj; rw [ite_eq_left hi, ite_eq_left ((k j).2 hi)]
          · rw [Function.update_of_ne hj]; simp only [k]
        · show Idles alg paths _ j (Function.update st.phase i _ j)
          by_cases hj' : j = i
          · subst hj'; rw [Function.update_self]; rfl
          · rw [Function.update_of_ne hj']
            have := hB j hj.1
            cases hp : st.phase j with
            | idle => rw [hp] at this; exact this
            | looked a cf => rw [hp] at this; exact this
            | moving y => rw [hp] at this; exact this
    · rw [there i rfl hi]
      have hm := mask_phase (st := st) hi
      cases h : st.phase i with
      | looked a cf =>
        rw [h] at hm
        refine mask_other hB hi (c := ((st.conf i).1.1, paths.write (sys.look a cf i) (st.conf i).1.2 (alg.compute (st.conf i).2 (sys.look a cf i)).2.1,
          (alg.compute (st.conf i).2 (sys.look a cf i)).1)) (p := .moving (sys.move a cf i (alg.compute (st.conf i).2 (sys.look a cf i)).2.2)) ?_ ?_ rfl
        · simp only [EState.run, h]
        · simp only [EState.run, hm]; rfl
      | idle => rw [h] at hm; exact mask_same hB (by simp only [EState.run, h]) (by simp only [EState.run, hm]) (by simp)
      | moving y => rw [h] at hm; exact mask_same hB (by simp only [EState.run, h]) (by simp only [EState.run, hm]) (by simp)
  | progress i q =>
    by_cases hi : B i
    · rw [here i rfl hi]
      refine mask_same hB ?_ rfl (by simp)
      have hb := hB i hi
      cases h : st.phase i with
      | idle => rw [h] at hb; exact hb.elim
      | looked a cf => simp only [EState.run, h]
      | moving y =>
        rw [h] at hb
        have hb : y = (st.conf i).1.1 := hb
        simp only [EState.run, h]
        split_ifs with hq
        · rw [hb] at hq
          exact EState.ext' (upd_self st.conf (by rw [hP _ _ hq])) rfl
        · rfl
    · rw [there i rfl hi]
      have hm := mask_phase (st := st) hi
      cases h : st.phase i with
      | idle => rw [h] at hm; exact mask_same hB (by simp only [EState.run, h]) (by simp only [EState.run, hm]) (by simp)
      | looked a cf => rw [h] at hm; exact mask_same hB (by simp only [EState.run, h]) (by simp only [EState.run, hm]) (by simp)
      | moving y =>
        by_cases hq : paths.on (st.conf i).1.1 y q
        · refine mask_other hB hi (c := (q, (st.conf i).1.2, (st.conf i).2)) (p := .moving y) ?_ ?_ rfl
          · simp only [EState.run, h, hq, ite_true]
            exact EState.ext' rfl (upd_self st.phase h.symm).symm
          · rw [h] at hm
            have hq' : paths.on ((mask B st).conf i).1.1 y q := hq
            simp only [EState.run, hm, hq', ite_true]
            exact EState.ext' rfl (upd_self (mask B st).phase hm.symm).symm
        · rw [h] at hm
          have hq' : ¬ paths.on ((mask B st).conf i).1.1 y q := hq
          exact mask_same hB (by simp only [EState.run, h, hq, ite_false]) (by simp only [EState.run, hm, hq', ite_false]) (by simp)
  | arrive i =>
    by_cases hi : B i
    · rw [here i rfl hi]
      have hb := hB i hi
      cases h : st.phase i with
      | idle => rw [h] at hb; exact hb.elim
      | looked a cf =>
        refine mask_same hB (by simp only [EState.run, h]) rfl ?_
        rintro j - ⟨h1, y, h3⟩
        cases h1; rw [h] at h3; cases h3
      | moving y =>
        rw [h] at hb
        have hb : y = (st.conf i).1.1 := hb
        have e : st.run alg paths adv (.arrive i) = ⟨st.conf, Function.update st.phase i .idle⟩ := by
          simp only [EState.run, h]
          exact EState.ext' (upd_self st.conf (by rw [hb])) rfl
        have k : ∀ j, j ≠ i → (rest B st (.arrive i) j ↔ B j) := fun j hj => ⟨fun h => h.1, fun h => ⟨h, fun h' => hj (by cases h'.1; rfl)⟩⟩
        have ki : ¬ rest B st (.arrive i) i := fun h' => h'.2 ⟨rfl, y, h⟩
        rw [e]
        refine ⟨EState.ext' rfl (funext fun j => ?_), fun j hj => ?_⟩
        · show (if B j then _ else _) = if rest B st _ j then _ else Function.update st.phase i _ j
          by_cases hj : j = i
          · subst hj; rw [ite_eq_left hi, ite_eq_right ki, Function.update_self]
          · rw [Function.update_of_ne hj]; simp only [k j hj]
        · have hj' : j ≠ i := fun e => ki (e ▸ hj)
          show Idles alg paths _ j (Function.update st.phase i _ j)
          rw [Function.update_of_ne hj']
          have := hB j hj.1
          cases hp : st.phase j with
          | idle => rw [hp] at this; exact this
          | looked a cf => rw [hp] at this; exact this
          | moving y => rw [hp] at this; exact this
    · rw [there i rfl hi]
      have hm := mask_phase (st := st) hi
      have no : ∀ {p}, st.phase i = p → (∀ y, p ≠ .moving y) → ∀ j, B j → ¬ (Ev.arrive (Q := sys.Pos) i = .arrive j ∧ ∃ y, st.phase j = .moving y) := by
        rintro p h h' j hj ⟨h1, -⟩
        cases h1; exact hi hj
      cases h : st.phase i with
      | idle => rw [h] at hm; exact mask_same hB (by simp only [EState.run, h]) (by simp only [EState.run, hm]) (no h (by simp))
      | looked a cf => rw [h] at hm; exact mask_same hB (by simp only [EState.run, h]) (by simp only [EState.run, hm]) (no h (by simp))
      | moving y =>
        refine mask_other hB hi (c := (y, (st.conf i).1.2, (st.conf i).2)) (p := .idle) ?_ ?_ rfl
        · simp only [EState.run, h]
        · rw [h] at hm; simp only [EState.run, hm]; rfl

end mask

section restart

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {s k T : ℕ} {i : Fin w.1.n}

/-- **All robots rest** at time `s`: every target is the place of its robot. -/
def Rests (r : SepERun (axesAt δ) program w.1 w.junk) (s : ℕ) : Prop := aimAt r s = r.posAt s

/-- The world with the robots and colours of `w` that starts at the places `p`. -/
abbrev worldAt (w : SepWorld) (p : Fin w.1.n → P) (hp : Function.Injective p) : SepWorld := ⟨⟨w.1.n, w.1.m, w.1.col, p⟩, w.2.1, hp, w.2.2.2⟩

/-- The robots that at time `s + k` are still in their cycle of the time `s`. -/
def Busy (r : SepERun (axesAt δ) program w.1 w.junk) (s : ℕ) : ℕ → Fin w.1.n → Prop
  | 0 => fun i => (r.state s).phase i ≠ .idle
  | k + 1 => rest (Busy r s k) (r.state (s + k)) (r.ev (s + k))

/-- **The run from time `s` on**, without the events that end the cycles of time `s`. -/
def later (r : SepERun (axesAt δ) program w.1 w.junk) (s : ℕ) (hp : Function.Injective (r.posAt s)) :
    SepERun (axesAt δ) program (worldAt w (r.posAt s) hp).1 (worldAt w (r.posAt s) hp).junk where
  c₀ := (r.state s).conf
  ev k := if ∃ i, who (r.ev (s + k)) = some i ∧ Busy r s k i then .idle else r.ev (s + k)
  adv k := r.adv (s + k)

variable (hr : EAdmitted (axesAt δ) w.1 r) (hs : Rests r s) (hp : Function.Injective (r.posAt s))

include hr hs

/-- **The states of the two runs.** -/
theorem later_state (k : ℕ) : (later r s hp).state k = mask (Busy r s k) (r.state (s + k)) ∧
    ∀ i, Busy r s k i → Idles (progAlg (axesAt δ) program w.1.n w.1.m w.junk) (colouredPaths (axesAt δ) w.1.n w.1.m) (r.state (s + k)) i
      ((r.state (s + k)).phase i) := by
  induction k with
  | zero =>
    refine ⟨EState.ext' rfl (funext fun i => ?_), fun i hi => ?_⟩
    · show Phase.idle = if Busy r s 0 i then .idle else (r.state s).phase i
      by_cases h : Busy r s 0 i
      · exact (ite_eq_left h).symm
      · exact (not_not.1 h).symm.trans (ite_eq_right h).symm
    · have hi : (r.state s).phase i ≠ .idle := hi
      have ha : Two.aimBy program (r.state s) i = ((r.state s).conf i).1.1 := congrFun hs i
      obtain ⟨c1, c2⟩ := coloured_at hr s i
      show Idles _ _ (r.state s) i ((r.state s).phase i)
      unfold Two.aimBy at ha
      cases h : (r.state s).phase i with
      | idle => exact absurd h hi
      | looked a cf =>
        rw [h] at ha
        refine ⟨?_, ha⟩
        show ((((r.state s).conf i).1.1, ((r.state s).conf i).2), ((r.state s).conf i).2) = (r.state s).conf i
        exact Prod.ext (Prod.ext rfl (c2.trans c1.symm)) rfl
      | moving y => rw [h] at ha; exact ha
  | succ k ih =>
    have h := mask_run (alg := progAlg (axesAt δ) program w.1.n w.1.m w.junk) (paths := colouredPaths (axesAt δ) w.1.n w.1.m) (adv := r.adv (s + k))
      (fun (y q : P) (h : q ∈ segment ℝ y y) => by rw [segment_same] at h; exact h) ih.2 (r.ev (s + k))
    refine ⟨?_, h.2⟩
    show ((later r s hp).state k).run _ _ _ _ = _
    rw [ih.1]
    exact h.1

theorem later_pos (k : ℕ) : (later r s hp).posAt k = r.posAt (s + k) := by
  funext i
  show (((later r s hp).state k).conf i).1.1 = _
  rw [(later_state hr hs hp k).1]; rfl

theorem later_aim (k : ℕ) : aimAt (later r s hp) k = aimAt r (s + k) := by
  funext i
  obtain ⟨h, hb⟩ := later_state hr hs hp k
  show Two.aimBy program ((later r s hp).state k) i = Two.aimBy program (r.state (s + k)) i
  rw [h]
  by_cases hi : Busy r s k i
  · have := hb i hi
    have e : Two.aimBy program (mask (Busy r s k) (r.state (s + k))) i = ((r.state (s + k)).conf i).1.1 := by
      unfold Two.aimBy
      rw [show (mask (Busy r s k) (r.state (s + k))).phase i = .idle from ite_eq_left hi]
      rfl
    rw [e]
    unfold Two.aimBy
    cases hq : (r.state (s + k)).phase i with
    | idle => rfl
    | looked a cf => rw [hq] at this; exact this.2.symm
    | moving y => rw [hq] at this; exact this.symm
  · unfold Two.aimBy
    rw [mask_phase hi]
    rfl

omit hr hs in
theorem busy_mono {k k' : ℕ} (h : k ≤ k') (hi : Busy r s k' i) : Busy r s k i := by
  induction k', h using Nat.le_induction with
  | base => exact hi
  | succ k' _ ih => exact ih hi.1

theorem free_of_looks (hp : Function.Injective (r.posAt s)) (h : r.Looks (s + k) i) : ¬ Busy r s k i := fun hb => by
  have := (later_state hr hs hp k).2 i hb
  rw [h.2] at this; exact this

omit hr hs in
theorem later_ev (h : ¬ Busy r s k i) (hw : who (r.ev (s + k)) = some i) : (later r s hp).ev k = r.ev (s + k) :=
  ite_eq_right (by rintro ⟨j, h1, h3⟩; exact h (Option.some.inj (hw.symm.trans h1) ▸ h3))

theorem later_looks (h : r.Looks (s + k) i) : (later r s hp).Looks k i := by
  have hb := free_of_looks hr hs hp h
  refine ⟨(later_ev hp hb (by rw [h.1]; rfl)).trans h.1, ?_⟩
  rw [(later_state hr hs hp k).1]
  exact (mask_phase hb).trans h.2

theorem later_completes (hb : ¬ Busy r s k i) (h : r.Completes (s + k) i) : (later r s hp).Completes k i := by
  refine ⟨(later_ev hp hb (by rw [h.1]; rfl)).trans h.1, ?_⟩
  obtain ⟨y, hy⟩ := h.2
  refine ⟨y, ?_⟩
  rw [(later_state hr hs hp k).1]
  exact (mask_phase hb).trans hy

theorem later_epochs : ∀ {a k T : ℕ}, r.EpochsBetween a (s + k) (s + T) → (later r s hp).EpochsBetween a k T
  | 0, k, T, h => by have h : s + k ≤ s + T := h; exact (by omega : k ≤ T)
  | a + 1, k, T, ⟨u, ⟨h1, h3⟩, h⟩ => by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ u by omega)
    refine ⟨u, ⟨by omega, fun i => ?_⟩, later_epochs h⟩
    obtain ⟨x, y, x1, xy, y1, hx, hy⟩ := h3 i
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ x by omega)
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ y by omega)
    exact ⟨x, y, by omega, by omega, by omega, later_looks hr hs hp hx,
      later_completes hr hs hp (fun hb => free_of_looks hr hs hp hx (busy_mono (by omega) hb)) hy⟩

/-- **The run from a moment of rest on is an admitted run** of the world that starts at the places of this moment. -/
theorem later_admitted : EAdmitted (axesAt δ) (worldAt w (r.posAt s) hp).1 (later r s hp) := by
  refine ⟨funext fun i => ?_, fun i T => ?_, ?_⟩
  · obtain ⟨c1, c2⟩ := coloured_at hr s i
    exact Prod.ext (Prod.ext rfl c1) c2
  · obtain ⟨t, ht, h⟩ := hr.2.1 i (s + T)
    obtain ⟨t', ht', h'⟩ := hr.2.1 i (t + 1)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t' by omega)
    refine ⟨t', by omega, later_completes hr hs hp (fun hb => ?_) h'⟩
    exact (busy_mono (k := t + 1) (by omega) hb).2 h
  · have := hr.2.2
    exact fun k => this (s + k)

end restart

/-! ## From a moment of rest, or from the end of the start, to the goal -/

section goal

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c Y : ℝ} {s u T : ℕ}

/-- All places and targets at time `u` are within `3 κ + 3` grid units of the height `Y`, `κ` the number of colours. -/
def NearRow (r : SepERun (axesAt δ) program w.1 w.junk) (α Y : ℝ) (u : ℕ) : Prop :=
  ∀ i, |r.posAt u i 1 - Y| ≤ (3 * (palette w.1.col).card + 3) * α ∧ |aimAt r u i 1 - Y| ≤ (3 * (palette w.1.col).card + 3) * α

/-- **Between `s` and `T` the start is over, or all robots rest**, near the height `Y`. -/
def Soon (r : SepERun (axesAt δ) program w.1 w.junk) (α c Y : ℝ) (s T : ℕ) : Prop :=
  ∃ u, s ≤ u ∧ u ≤ T ∧ (Over r α c u ∨ Rests r u) ∧ NearRow r α Y u

theorem ceil_mix {a b x z : ℝ} (hz : 0 < z) {p q : ℕ} (h : x ≤ p * a + q * b) : ⌈x / z⌉₊ ≤ p * ⌈a / z⌉₊ + q * ⌈b / z⌉₊ := by
  refine Nat.ceil_le.2 ?_
  push_cast
  have h1 := Nat.le_ceil (a / z)
  have h3 := Nat.le_ceil (b / z)
  calc x / z ≤ (p * a + q * b) / z := div_le_div_of_nonneg_right h hz.le
    _ = p * (a / z) + q * (b / z) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))

/-- **The new start is not much larger than the old one.** -/
theorem size_later (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (hF : Framed α c (r.posAt s) (aimAt r s)) (hY : NearRow r α Y s)
    (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) (hp : Function.Injective (r.posAt s)) :
    epochs δ (worldAt w (r.posAt s) hp).1 ≤ 14 * epochs δ w.1 := by
  have hα := hF.1
  have hnr : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have hb := spacing_budget (κ := (palette w.1.col).card) hα hn (two_colours_le w) hsp
  have : Nonempty (Fin w.1.n) := ⟨⟨0, w.2.1⟩⟩
  obtain ⟨-, e, he⟩ := hF
  have hx : ∀ i, |(r.posAt s i 0 - c) / α| ≤ half w.1.n := fun i => by
    have h := (he i).1
    rw [fold_odd ho] at h
    have h1 : ((e i : ℕ) : ℝ) ≤ w.1.n - 1 := by
      have : ((e i : ℕ) : ℝ) + 1 ≤ w.1.n := by exact_mod_cast (e i).isLt
      linarith
    have h0 : (0 : ℝ) ≤ (e i : ℕ) := Nat.cast_nonneg _
    have h3 := h.abs
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · rw [(base_odd ho).1 h, sub_zero] at h3
      linarith
    · rw [h, abs_le]; constructor <;> linarith
  have hx' : ∀ i, c - α * half w.1.n ≤ r.posAt s i 0 ∧ r.posAt s i 0 ≤ c + α * half w.1.n := fun i => by
    have h := hx i
    rw [abs_div, abs_of_pos hα, div_le_iff₀ hα, abs_le] at h
    constructor <;> linarith
  have h1 : height (worldAt w (r.posAt s) hp).1 ≤ (12 : ℕ) * height w.1 + (6 : ℕ) * width w.1 := by
    have a : (⨆ i, r.posAt s i 1) ≤ Y + (3 * (palette w.1.col).card + 3) * α := ciSup_le fun i => by
      linarith [(abs_le.1 (hY i).1).2]
    have b : Y - (3 * (palette w.1.col).card + 3) * α ≤ ⨅ i, r.posAt s i 1 := le_ciInf fun i => by
      linarith [(abs_le.1 (hY i).1).1]
    show (⨆ i, r.posAt s i 1) - (⨅ i, r.posAt s i 1) ≤ _
    push_cast
    linarith
  have h3 : width (worldAt w (r.posAt s) hp).1 ≤ (2 : ℕ) * height w.1 + (1 : ℕ) * width w.1 := by
    have a : (⨆ i, r.posAt s i 0) ≤ c + α * half w.1.n := ciSup_le fun i => (hx' i).2
    have b : c - α * half w.1.n ≤ ⨅ i, r.posAt s i 0 := le_ciInf fun i => (hx' i).1
    show (⨆ i, r.posAt s i 0) - (⨅ i, r.posAt s i 0) ≤ _
    push_cast
    linarith
  have c1 := ceil_mix hδ h1
  have c2 := ceil_mix hδ h3
  show w.1.n * (_ + _) ≤ 14 * (w.1.n * (_ + _))
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

/-- **From a moment of rest to the goal**, for odd `n`: a run in which at some time all robots rest in a frame goes on like a run
that starts there. -/
theorem goal_of_rest : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c Y s, Framed α c (r.posAt s) (aimAt r s) →
    Rests r s → NearRow r α Y s → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
    ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → asyncGoal.holdsFrom w.1.col r.posAt T := by
  obtain ⟨C, h⟩ := SevenOddPattern.separates
  refine ⟨C * 14, fun δ hδ w hn ho h2 r hr α c Y s hF hs hY hsp T hT => ?_⟩
  have hp := collisionFree δ hδ w r hr s
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (epochs_le hT)
  have h' := (h δ hδ (worldAt w (r.posAt s) hp) hn ho h2 ⟨α, c, hF.isFrame⟩).2 (later r s hp) (later_admitted hr hs hp) k
    (later_epochs hr hs hp (k := 0) (epochs_fewer hT (by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (size_later hδ hn ho hF hY hsp hp))))
  obtain ⟨a, ha, h1, h3⟩ := h'
  refine ⟨a, ha, fun t ht => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
    have := h1 t (by omega)
    rwa [later_pos hr hs hp, later_pos hr hs hp] at this
  · rwa [later_pos hr hs hp] at h3

/-- **From a moment of rest the start is over in time**, for odd `n`. -/
theorem over_of_rest : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c Y s, Framed α c (r.posAt s) (aimAt r s) →
    Rests r s → NearRow r α Y s → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
    ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → ∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u := by
  obtain ⟨C, h⟩ := SevenOddPattern.over_from_frame
  refine ⟨C * 14, fun δ hδ w hn ho h2 r hr α c Y s hF hs hY hsp T hT => ?_⟩
  have hp := collisionFree δ hδ w r hr s
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (epochs_le hT)
  have hsz : SevenStartEnds.size δ (worldAt w (r.posAt s) hp).1 ≤ epochs δ (worldAt w (r.posAt s) hp).1 := by
    unfold SevenStartEnds.size epochs
    exact Nat.le_mul_of_pos_left _ w.2.1
  obtain ⟨u, hu, hO⟩ := h δ hδ (worldAt w (r.posAt s) hp) hn ho h2 (later r s hp) (later_admitted hr hs hp) α c hF.isFrame k
    (later_epochs hr hs hp (k := 0) (epochs_fewer hT (by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hsz.trans (size_later hδ hn ho hF hY hsp hp)))))
  refine ⟨s + u, by omega, by omega, ?_⟩
  unfold Over at hO ⊢
  rw [later_pos hr hs hp, later_aim hr hs hp] at hO
  exact hO

/-- **From the end of the start to the goal**, near a height `Y`. -/
theorem goal_of_over : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c Y s, Framed α c (r.posAt s) (aimAt r s) →
    Over r α c s → NearRow r α Y s → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
    ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → asyncGoal.holdsFrom w.1.col r.posAt T := by
  obtain ⟨C₁, hc⟩ := SevenEvenClimb.overClean
  obtain ⟨C₂, hg⟩ := cleanServes
  refine ⟨27 * C₁ + C₂, fun δ hδ w hn h2 r hr α c Y s hF hO hY hsp T hT => ?_⟩
  rw [add_mul] at hT
  obtain ⟨T₁, e₁, e₂⟩ := epochs_add _ hT
  have hb := spacing_budget (κ := (palette w.1.col).card) hF.1 hn (two_colours_le w) hsp
  have hH := height_nonneg w
  have hκα := mul_nonneg (Nat.cast_nonneg (palette w.1.col).card : (0 : ℝ) ≤ _) hF.1.le
  obtain ⟨v, -, hv, h⟩ := clean_of_over hc hδ hn h2 hr hF hO
    (A := Y - (3 * (palette w.1.col).card + 3) * α) (B := Y + (3 * (palette w.1.col).card + 3) * α)
    (fun i => by have := abs_le.1 (hY i).2; constructor <;> linarith [this.1, this.2])
    (fun i => by have := abs_le.1 (hY i).1; constructor <;> linarith [this.1, this.2]) (by nlinarith [hF.1]) e₁
  exact hg δ hδ w hn h2 r hr α c v h hsp T (epochs_earlier hv e₂)

/-- **Both together**: if soon the start is over or all robots rest, the team separates in time. -/
theorem goal_of_soon : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c Y s T₀, Framed α c (r.posAt s) (aimAt r s) →
    Soon r α c Y s T₀ → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
    ∀ T, r.EpochsBetween (C * epochs δ w.1) T₀ T → asyncGoal.holdsFrom w.1.col r.posAt T := by
  obtain ⟨C₁, h1⟩ := goal_of_rest
  obtain ⟨C₂, h3⟩ := goal_of_over
  refine ⟨C₁ + C₂, fun δ hδ w hn ho h2 r hr α c Y s T₀ hF ⟨u, su, uT, h, hY⟩ hsp T hT => ?_⟩
  have hFu := p2_frame δ hδ w r hr hn h2 α c s hF u su
  rcases h with h | h
  · exact h3 δ hδ w hn h2 r hr α c Y u hFu h hY hsp T
      (epochs_earlier uT (epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))
  · exact h1 δ hδ w hn ho h2 r hr α c Y u hFu h hY hsp T
      (epochs_earlier uT (epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))

end goal

/-! ## The entry into the frame -/

section entry

open Settle (Cells lead_iff same_lead inner_iff same_inner inner_at inner_or lead_one lead_ex)
open SevenOver (Looking unit_event WaitX)
open SevenRow (Close offs_mid)
open SevenRowRest (Dropped Called OldWait Beside OverNear cells_run old_aim row_units beside_move beside_look)

/-- **The states in which a run is when it first is in a frame**, odd `n ≥ 5`: a level row with every follower at rest on its column;
only the leader can have a pending target, on the row, between its place and the middle column. -/
theorem entry_shape {n : ℕ} {p g : Fin n → P} {α c : ℝ} (ho : Odd n) (hn : 5 ≤ n) (hF : Framed α c p g) (hR : RowPhase p g) {l : Fin n}
    (hl : Leads (shape n α c p) 0 l) : (∀ i j, p i 1 = p j 1) ∧ (∀ j, j ≠ l → g j = p j ∧ Inner n (shape n α c p j).1) ∧ g l 1 = p l 1 ∧
      ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ g l 0 - c = σ * (p l 0 - c) ∧ |p l 0 - c| ≤ α / 2 := by
  have hside := old_aim ho hn hF hR hl
  obtain ⟨hα, e, he⟩ := id hF
  obtain ⟨L, R, k, h⟩ := hR
  have hc : Cells (shape n α c p) e := fun j => (he j).1
  have hc' : Cells (shape n α c g) e := fun j => (he j).2
  have cancel : ∀ {u v : ℝ}, fold n ((u - c) / α) = fold n ((v - c) / α) → u = v := fun {u v} h => by
    rw [fold_odd ho, fold_odd ho, div_left_inj' hα.ne'] at h; linarith
  refine ⟨h.row, fun j hj => ?_, h.flat l, ?_⟩
  · have hin : Inner n (shape n α c p j).1 := by
      rcases inner_or hn hc j with h | ⟨b, h⟩
      · exact h
      · obtain rfl := (base_odd ho).1 h.1
        exact absurd (lead_one hn hc h hl) hj
    have hin' := same_inner hn hc hc' hin
    refine ⟨?_, hin⟩
    have h0 : g j 0 = p j 0 := cancel ((inner_at hn hc' hin').trans (inner_at hn hc hin).symm)
    ext i
    fin_cases i
    · exact h0
    · exact h.flat j
  · obtain ⟨s1, s3⟩ := hside
    have e1 : (shape n α c p l).1 = (p l 0 - c) / α := fold_odd ho _
    have e3 : (shape n α c g l).1 = (g l 0 - c) / α := fold_odd ho _
    rw [e1, e3] at s1 s3
    have hw := hl.2
    unfold Wide at hw
    rw [ite_eq_left rfl, e1, abs_div, abs_of_pos hα, div_le_iff₀ hα] at hw
    rw [abs_div, abs_div, abs_of_pos hα, div_le_div_iff_of_pos_right hα] at s3
    rw [div_mul_div_comm] at s1
    have s1 : 0 ≤ (p l 0 - c) * (g l 0 - c) := by
      by_contra hcon
      exact absurd s1 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hcon) (mul_pos hα hα)))
    by_cases h0 : p l 0 - c = 0
    · rw [h0, abs_zero] at s3
      exact ⟨0, le_rfl, zero_le_one, by rw [abs_nonpos_iff.1 s3, zero_mul], by linarith⟩
    · refine ⟨(g l 0 - c) / (p l 0 - c), ?_, ?_, by field_simp, by linarith⟩
      · rw [div_eq_mul_inv, ← div_eq_mul_inv, div_nonneg_iff]
        rcases lt_or_gt_of_ne h0 with h | h
        · exact .inr ⟨by nlinarith, h.le⟩
        · exact .inl ⟨by nlinarith, h.le⟩
      · refine (le_abs_self _).trans ?_
        rw [abs_div]
        exact div_le_one_of_le₀ s3 (abs_nonneg _)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {s t₀ t₁ T : ℕ} {l : Fin w.1.n}

theorem rests_of_units (ho : Odd w.1.n) (hα : 0 < α) (h : aimsAt r α c s = placesAt r α c s) : Rests r s := by
  funext i
  have h := congrFun h i
  have h1 : fold w.1.n ((aimAt r s i 0 - c) / α) = fold w.1.n ((r.posAt s i 0 - c) / α) := congrArg Prod.fst h
  have h3 : (aimAt r s i 1 - 0) / α = (r.posAt s i 1 - 0) / α := congrArg Prod.snd h
  rw [fold_odd ho, fold_odd ho, div_left_inj' hα.ne'] at h1
  rw [div_left_inj' hα.ne'] at h3
  ext j
  fin_cases j
  · show aimAt r s i 0 = r.posAt s i 0; linarith
  · show aimAt r s i 1 = r.posAt s i 1; linarith

theorem aim_of_units (ho : Odd w.1.n) (hα : 0 < α) {t t' : ℕ} {i : Fin w.1.n} (h : aimsAt r α c t i = aimsAt r α c t' i) :
    aimAt r t i = aimAt r t' i := by
  have h1 : fold w.1.n ((aimAt r t i 0 - c) / α) = fold w.1.n ((aimAt r t' i 0 - c) / α) := congrArg Prod.fst h
  have h3 : (aimAt r t i 1 - 0) / α = (aimAt r t' i 1 - 0) / α := congrArg Prod.snd h
  rw [fold_odd ho, fold_odd ho, div_left_inj' hα.ne'] at h1
  rw [div_left_inj' hα.ne'] at h3
  ext j
  fin_cases j
  · show aimAt r t i 0 = aimAt r t' i 0; linarith
  · show aimAt r t i 1 = aimAt r t' i 1; linarith

theorem near_of_close (hα : 0 < α) (h : Close (palette w.1.col).card (placesAt r α c s) (aimsAt r α c s) ρ) : NearRow r α (ρ * α) s := by
  intro i
  obtain ⟨h1, h3⟩ := h i
  have e1 : (placesAt r α c s i).2 = r.posAt s i 1 / α := by show (r.posAt s i 1 - 0) / α = _; rw [sub_zero]
  have e3 : (aimsAt r α c s i).2 = aimAt r s i 1 / α := by show (aimAt r s i 1 - 0) / α = _; rw [sub_zero]
  have key : ∀ {y : ℝ} {C : ℝ}, |y / α - ρ| ≤ C → |y - ρ * α| ≤ C * α := fun {y C} h => by
    have e : y / α - ρ = (y - ρ * α) / α := by field_simp
    rwa [e, abs_div, abs_of_pos hα, div_le_iff₀ hα] at h
  rw [e1] at h1; rw [e3] at h3
  exact ⟨key h1, key h3⟩

/-- **As long as the leader has no good *Look***, its break beside the middle column goes on; or the break is settled before. -/
theorem beside_until (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (h : Beside (palette w.1.col).card (placesAt r α c s) (aimsAt r α c s) ρ)
    (hno : ∀ t, s ≤ t → t < T → ∀ l, Leads (placesAt r α c t) 0 l → ¬ SevenRowRest.Good r α c t l) (hT : s ≤ T) :
    Beside (palette w.1.col).card (placesAt r α c T) (aimsAt r α c T) ρ ∨ ∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u ∧
      Beside (palette w.1.col).card (placesAt r α c u) (aimsAt r α c u) ρ := by
  have hq : 0 < δ / α := div_pos hδ hFr.1
  by_contra hcon
  push Not at hcon
  obtain ⟨hc0, hcon⟩ := hcon
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  refine hc0 ?_
  suffices key : ∀ t, s ≤ t → t ≤ T → Beside (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ from key T hT le_rfl
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h
  | succ t ht ih =>
    intro htT
    have h := ih (by omega)
    have noW : ¬ ∃ h, WaitX (placesAt r α c t) h := fun hW => hcon t ht (by omega) (.inr (.inl (h.settled ho hW))) h
    rcases (unit_event hδ hr hn h2 (fr t ht)).2.1 with ⟨h1, h3⟩ | ⟨j, β, b0, b1, hj, hne, h3⟩ | ⟨j, h1, h3, hne, Q, σ, z, hQ, hs, hTo⟩
    · rw [h1, h3]; exact h
    · rw [h3]; exact beside_move hn (hc t ht) (hc (t + 1) (by omega)) h b0 b1 hj hne
    · by_cases hnew : Leads (placesAt r α c t) 0 j ∧ aimsAt r α c (t + 1) j = aimsAt r α c t j
      · have : aimsAt r α c (t + 1) = aimsAt r α c t := funext fun g => by
          by_cases hg : g = j
          · rw [hg]; exact hnew.2
          · exact hne g hg
        rw [h1, this]; exact h
      · rw [h1]
        exact (beside_look hq.le ho hn (hc t ht) h noW hQ hs hTo hne fun hi hS => hno t ht (by omega) j hi
          ⟨.inr fun h' => hnew ⟨hi, by unfold aimsAt shape; rw [h']⟩, hS⟩).1

/-- **What is left**: at time `t₁` a follower still has a pending target, and the leader is called: it rested on the middle column when its
old move ended, or it gets its first good *Look*.  Before, the old move crossed `2/5` and rule W gave a follower a target. -/
structure Held (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ : ℝ) (s t₁ : ℕ) (l : Fin w.1.n) : Prop where
  lead : Leads (placesAt r α c s) 0 l
  cross : ∃ t, OldWait r α c s l t
  drop : ∃ t₀, s ≤ t₀ ∧ t₀ ≤ t₁ ∧ Dropped r α c ρ t₀ ∧ ((placesAt r α c t₀ l).1 = 0 ∧ t₁ = t₀ ∨
    (placesAt r α c t₀ l).1 ≠ 0 ∧ SevenRowRest.Good r α c t₁ l ∧ ∀ t, t₀ ≤ t → t < t₁ → ¬ SevenRowRest.Good r α c t l)
  pend : ∃ f, f ≠ l ∧ aimsAt r α c t₁ f ≠ placesAt r α c t₁ f

/-- **From a level row, odd `n`**: within `93 · epochs` epochs the start is over or all robots rest, near the row; or a state `Held` occurs. -/
theorem soon_or_held (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hr : EAdmitted (axesAt δ) w.1 r)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hR : RowPhase (r.posAt s) (aimAt r s))
    (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) (hρ : ∀ i, r.posAt s i 1 / α = ρ) (hT : r.EpochsBetween (93 * epochs δ w.1) s T) :
    Soon r α c (ρ * α) s T ∨ ∃ t₁ l, s ≤ t₁ ∧ t₁ ≤ T ∧ Held r α c ρ s t₁ l := by
  have hα := hFr.1
  have hE := (SevenRowRest.budget hδ hα hn hsp).1
  have hY : ∀ i, r.posAt s i 1 = ρ * α := fun i => by rw [← hρ i]; field_simp
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  rcases SevenRowRest.row_cases hδ hn ho h2 hr hFr hR hsp le_rfl (epochs_fewer hT (by omega)) with
    ⟨u, su, uT, hO, hu⟩ | ⟨ρ', t₀, hρ', s0, hT0, hD, hC, l, t, hl, hW⟩
  · exact .inl ⟨u, su, uT, .inl hO, fun i => by rw [← hY i]; exact hu i⟩
  obtain rfl : ρ' = ρ := (hρ' ⟨0, w.2.1⟩).symm.trans (hρ ⟨0, w.2.1⟩)
  have tT := epochs_le hT0
  have ld : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) hl
  have one : ∀ t ≥ s, ∀ {l'}, Leads (placesAt r α c t) 0 l' → l' = l := fun t ht {l'} h => lead_one hn (hc t ht) h (ld t ht)
  -- a state in which the leader rests: all robots rest, or a follower is pending
  have split : ∀ t₁, t₀ ≤ t₁ → t₁ ≤ T → aimsAt r α c t₁ l = placesAt r α c t₁ l →
      Close (palette w.1.col).card (placesAt r α c t₁) (aimsAt r α c t₁) ρ' →
      Soon r α c (ρ' * α) s T ∨ ∃ f, f ≠ l ∧ aimsAt r α c t₁ f ≠ placesAt r α c t₁ f := fun t₁ h1 h3 hy hCl => by
    by_cases h : ∃ f, f ≠ l ∧ aimsAt r α c t₁ f ≠ placesAt r α c t₁ f
    · exact .inr h
    · push Not at h
      refine .inl ⟨t₁, by omega, h3, .inr (rests_of_units (c := c) ho hα (funext fun j => ?_)), near_of_close hα hCl⟩
      by_cases hj : j = l
      · rw [hj]; exact hy
      · exact h j hj
  obtain ⟨hdr, hle⟩ := id hD
  obtain ⟨hyl, h25⟩ := hle l (ld t₀ s0)
  by_cases h0 : (placesAt r α c t₀ l).1 = 0
  · refine (split t₀ le_rfl tT hyl fun i => ?_).imp id fun hp => ⟨t₀, l, s0, tT, hl, ⟨t, hW⟩, ⟨t₀, s0, le_rfl, hD, .inl ⟨h0, rfl⟩⟩, hp⟩
    rcases inner_or hn (hc t₀ s0) i with hf | ⟨b, hf⟩
    · obtain ⟨a, a1, a2⟩ := hdr.foll i hf
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    · obtain rfl := (base_odd ho).1 hf.1
      obtain ⟨a, a1⟩ := hdr.lead i hf
      rw [a, a1, sub_self, abs_zero]
      constructor <;> linarith
  · obtain ⟨l', hl', hC⟩ := hC
    obtain rfl := one t₀ s0 hl'
    obtain ⟨t', a, a', hG⟩ := hC.resolve_left h0
    have hex : ∃ t, t₀ ≤ t ∧ SevenRowRest.Good r α c t l' := ⟨t', a, hG⟩
    obtain ⟨m1, mG⟩ := Nat.find_spec hex
    have mT : Nat.find hex ≤ t' := Nat.find_min' hex ⟨a, hG⟩
    have mno : ∀ t, t₀ ≤ t → t < Nat.find hex → ¬ SevenRowRest.Good r α c t l' := fun t h1 h3 h => Nat.find_min hex h3 ⟨h1, h⟩
    generalize Nat.find hex = t₁ at *
    have hB := hdr.beside (κ := (palette w.1.col).card) fun l₁ h1 => by rw [one t₀ s0 h1]; exact ⟨hyl, h0, h25.ne⟩
    rcases beside_until hδ hr ho hn h2 (fr t₀ s0) hB (fun t h1 h3 l₁ h4 => by rw [one t (by omega) h4]; exact mno t h1 h3) m1 with hB | ⟨u, u1, u3, hO, hB⟩
    · have rest : aimsAt r α c t₁ l' = placesAt r α c t₁ l' := by
        rcases mG.1 with h | h
        · exact ((unit_event hδ hr hn h2 (fr t₁ (by omega))).2.2 l' h).2.1
        · rcases (unit_event hδ hr hn h2 (fr t₁ (by omega))).2.1 with ⟨-, h3⟩ | ⟨j, β, -, -, -, -, h3⟩ | ⟨j, -, h3, hne, -⟩
          · exact absurd (aim_of_units ho hα (congrFun h3 l')) h
          · exact absurd (aim_of_units ho hα (congrFun h3 l')) h
          · by_cases hj : l' = j
            · rw [hj]; exact h3
            · exact absurd (aim_of_units ho hα (hne l' hj)) h
      exact (split t₁ m1 (by omega) rest (hB.close ho hn (hc t₁ (by omega)))).imp id fun hp =>
        ⟨t₁, l', by omega, by omega, hl, ⟨t, hW⟩, ⟨t₀, s0, m1, hD, .inr ⟨h0, mG, mno⟩⟩, hp⟩
    · exact .inl ⟨u, by omega, by omega, .inl hO, near_of_close hα (hB.close ho hn (hc u (by omega)))⟩

end entry

/-! ## From any start to the goal -/

section whole

open SevenRowRest (OverNear RowOverFor)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Y : ℝ} {s t₁ T : ℕ} {l : Fin w.1.n}

/-- The time `s` at which a run first is in a frame that is not its start: a level row, its spacing bounded by the size of the start. -/
structure Entry (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s : ℕ) : Prop where
  first : ∀ u < s, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt u))
  framed : Framed α c (r.posAt s) (aimAt r s)
  row : RowPhase (r.posAt s) (aimAt r s)
  size : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1

/-- **Every run whose start is not a frame has an entry in time**, for every `n ≥ 5` and two colours. -/
theorem entry_in_time : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    (¬ ∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start)) →
    ∀ T, r.EpochsBetween (C * epochs δ w.1) 0 T → ∃ s ≤ T, ∃ α c, Entry r α c s := by
  obtain ⟨C, h5⟩ := p5_frame
  refine ⟨1 + C, fun δ hδ w hn h2 r hr hs T hE => ?_⟩
  rw [add_mul] at hE
  obtain ⟨T₀, d₁, d₂⟩ := epochs_add _ hE
  have hd : ∀ t ≥ T₀, Function.Injective (fun i => r.posAt t i 0) := by
    obtain ⟨t0, ht0, hinj⟩ := exists_distinct_columns hδ hr h2 (epochs_fewer d₁ (by rw [one_mul]; exact n_le_epochs hδ w))
    exact fun t ht => distinct_after p2_order hδ hr hinj (by omega)
  obtain ⟨α', c', hF'⟩ := h5 δ hδ w hn h2 r hr T₀ hd T d₂
  obtain ⟨t₀, ht₀, ⟨α, c, hF₀⟩, hmin⟩ := first_frame (r := r) ⟨α', c', hF' T le_rfl⟩
  have h0 : t₀ ≠ 0 := fun h0 => hs ⟨α, c, by rw [← start_at hr, ← h0]; exact hF₀⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact ⟨d + 1, ht₀, α, c, hmin, p2_enter δ hδ w r hr hn h2 α c _ hF₀,
    enterRow δ hδ w r hr hn h2 α c d (fun u hu => hmin u (by omega)) hF₀, spacing δ hδ w r hr hn h2 α c _ hmin hF₀⟩

/-- The height of a level row, in both units. -/
theorem row_height (hα : 0 < α) (hR : RowPhase (r.posAt s) (aimAt r s)) :
    ∃ ρ : ℝ, (∀ i, r.posAt s i 1 / α = ρ) ∧ ρ * α = r.posAt s ⟨0, w.2.1⟩ 1 := by
  obtain ⟨ρ, h, -⟩ := SevenRowRest.row_units (α := α) (c := 0) hR
  exact ⟨ρ, h, by rw [← h ⟨0, w.2.1⟩]; field_simp⟩

theorem holds_later {U : ℕ} (hTU : T ≤ U) (h : asyncGoal.holdsFrom w.1.col r.posAt T) : asyncGoal.holdsFrom w.1.col r.posAt U := by
  obtain ⟨a, ha, h1, h3⟩ := h
  exact ⟨a, ha, fun t ht => by rw [h1 t (hTU.trans ht), h1 U hTU], by rwa [h1 U hTU]⟩

/-- **Every run of an odd team, from every start, no hypothesis**: in time the goal holds, or the run has an entry and then
a state `Held`. -/
theorem goal_or_held : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ T, r.EpochsBetween (C * epochs δ w.1) 0 T →
    asyncGoal.holdsFrom w.1.col r.posAt T ∨ ∃ s t₁ α c ρ l, s ≤ t₁ ∧ t₁ ≤ T ∧ Entry r α c s ∧ (∀ i, r.posAt s i 1 / α = ρ) ∧
      Held r α c ρ s t₁ l := by
  obtain ⟨C₀, h0⟩ := SevenOddPattern.separates
  obtain ⟨C₁, h1⟩ := entry_in_time
  obtain ⟨C₂, h3⟩ := goal_of_soon
  refine ⟨C₀ + (C₁ + (93 + C₂)), fun δ hδ w hn ho h2 r hr T hT => ?_⟩
  by_cases hs : ∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start)
  · exact .inl ((h0 δ hδ w hn ho h2 hs).2 r hr T (epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))
  have hT := epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.le_add_left (C₁ + (93 + C₂)) C₀))
  rw [add_mul, add_mul] at hT
  obtain ⟨T₁, e₁, hT⟩ := epochs_add _ hT
  obtain ⟨T₂, e₂, e₃⟩ := epochs_add _ hT
  obtain ⟨s, sT, α, c, hE⟩ := h1 δ hδ w hn h2 r hr hs T₁ e₁
  obtain ⟨ρ, hρ, -⟩ := row_height hE.framed.1 hE.row
  rcases soon_or_held hδ hn ho h2 hr hE.framed hE.row hE.size hρ (epochs_earlier sT e₂) with h | ⟨t₁, l, a, b, h⟩
  · exact .inl (h3 δ hδ w hn ho h2 r hr α c _ s T₂ hE.framed h hE.size T e₃)
  · exact .inr ⟨s, t₁, α, c, ρ, l, a, b.trans (epochs_le e₃), hE, hρ, h⟩

/-- **The statement that is still missing for odd `n`** (STATED ONLY): from a state `Held` after an entry, in time the start is over or
all robots rest, near the row. -/
def HeldEnds : Prop := ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s →
  (∀ i, r.posAt s i 1 / α = ρ) → s ≤ t₁ → Held r α c ρ s t₁ l → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
  Soon r α c (ρ * α) t₁ T

/-- **`RowOver` corrected, for odd `n`**: after the entry, in time the start is over **or all robots rest**, near the row. -/
def RowSoon : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s, Entry r α c s →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → Soon r α c (r.posAt s ⟨0, w.2.1⟩ 1) s T

/-- `RowSoon` is weaker than `RowOver` for odd `n`. -/
theorem rowSoon_of_rowOver (h : RowOverFor Odd) : RowSoon := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, fun δ hδ w hn ho h2 r hr α c s hE T hT => ?_⟩
  obtain ⟨u, a, b, hO, hu⟩ := h δ hδ w hn ho h2 r hr α c s hE.framed hE.row hE.size T hT
  obtain ⟨L, R, k, hR⟩ := hE.row
  exact ⟨u, a, b, .inl hO, fun i => by rw [← hR.row i]; exact hu i⟩

theorem rowSoon_of_held (h : HeldEnds) : RowSoon := by
  obtain ⟨K, h⟩ := h
  refine ⟨93 + K, fun δ hδ w hn ho h2 r hr α c s hE T hT => ?_⟩
  rw [add_mul] at hT
  obtain ⟨T₁, e₁, e₂⟩ := epochs_add _ hT
  obtain ⟨ρ, hρ, hY⟩ := row_height hE.framed.1 hE.row
  rw [← hY]
  rcases soon_or_held hδ hn ho h2 hr hE.framed hE.row hE.size hρ e₁ with ⟨u, a, b, h'⟩ | ⟨t₁, l, a, b, h'⟩
  · exact ⟨u, a, b.trans (epochs_le e₂), h'⟩
  · obtain ⟨u, a', b', h''⟩ := h δ hδ w hn ho h2 r hr α c ρ s t₁ l hE hρ a h' T (epochs_earlier b e₂)
    exact ⟨u, a.trans a', b', h''⟩

/-- **From `RowSoon` the start is over in time**, without a bound on the distance to the row. -/
theorem over_of_rowSoon (h : RowSoon) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c s, Entry r α c s → ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → ∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u := by
  obtain ⟨C₁, h⟩ := h
  obtain ⟨C₂, h'⟩ := over_of_rest
  refine ⟨C₁ + C₂, fun δ hδ w hn ho h2 r hr α c s hE T hT => ?_⟩
  rw [add_mul] at hT
  obtain ⟨T₁, e₁, e₂⟩ := epochs_add _ hT
  obtain ⟨u, a, b, hu, hY⟩ := h δ hδ w hn ho h2 r hr α c s hE T₁ e₁
  rcases hu with hu | hu
  · exact ⟨u, a, b.trans (epochs_le e₂), hu⟩
  · obtain ⟨v, a', b', hv⟩ := h' δ hδ w hn ho h2 r hr α c _ u (p2_frame δ hδ w r hr hn h2 α c s hE.framed u a) hu hY hE.size T
      (epochs_earlier b e₂)
    exact ⟨v, a.trans a', b', hv⟩

/-- **Separation of every odd team from every start, from `RowSoon` alone**; small teams and one colour are in the library. -/
theorem separates_of_rowSoon (h : RowSoon) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, Odd w.1.n →
    (modelAt δ).Solves program w ∧ ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1) := by
  obtain ⟨C₀, h0⟩ := SevenOddPattern.separates
  obtain ⟨C₁, h1⟩ := entry_in_time
  obtain ⟨C₂, h⟩ := h
  obtain ⟨C₃, h3⟩ := goal_of_soon
  refine ⟨(6 + C₀) + (C₁ + (C₂ + C₃)), fun δ hδ w ho => ?_⟩
  have key : ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (((6 + C₀) + (C₁ + (C₂ + C₃))) * epochs δ w.1) := by
    intro r hr T hT
    by_cases hS : Small w.1
    · exact time_small hδ hS r hr T (epochs_fewer hT (Nat.mul_le_mul_right _ (by omega)))
    obtain ⟨hn, h2⟩ := big hS
    by_cases hs : ∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start)
    · exact (h0 δ hδ w hn ho h2 hs).2 r hr T (epochs_fewer hT (Nat.mul_le_mul_right _ (by omega)))
    have hT := epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.le_add_left (C₁ + (C₂ + C₃)) (6 + C₀)))
    rw [add_mul, add_mul] at hT
    obtain ⟨T₁, e₁, hT⟩ := epochs_add _ hT
    obtain ⟨T₂, e₂, e₃⟩ := epochs_add _ hT
    obtain ⟨s, sT, α, c, hE⟩ := h1 δ hδ w hn h2 r hr hs T₁ e₁
    exact h3 δ hδ w hn ho h2 r hr α c _ s T₂ hE.framed (h δ hδ w hn ho h2 r hr α c s hE T₂ (epochs_earlier sT e₂)) hE.size T e₃
  exact ⟨solves_of_time key, key⟩

theorem separates_of_held (h : HeldEnds) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, Odd w.1.n →
    (modelAt δ).Solves program w ∧ ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1) :=
  separates_of_rowSoon (rowSoon_of_held h)

/-! ## A class of starts outside a frame, without a hypothesis -/

/-- **Level starts with a middle robot near the middle**: all robots have one height, and the robot with as many robots on its left as on
its right is less than `2/5` of the mean gap from the middle of the row.  The other robots can be anywhere on the row. -/
def Central (w : SepWorld) : Prop := ∃ L R k m, Two.OnRow w.1.start w.1.start L R k ∧ 2 * ((k m : ℕ) : ℝ) = w.1.n - 1 ∧
  |w.1.start m 0 - (L + R) / 2| < 2 / 5 * ((R - L) / (w.1.n - 1))

theorem place_mid {n : ℕ} (hn : 5 ≤ n) {L R : ℝ} {k : ℕ} (h : 2 * (k : ℝ) = n - 1) : Two.place n L R k = (L + R) / 2 := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (k : ℝ) / ((n : ℝ) - 1) = 1 / 2 := by rw [div_eq_iff (by linarith)]; linarith
  unfold Two.place
  rw [e]; ring

open Settle (Cells inner_at inner_or lead_iff) in
/-- **A level row is not a frame** if a robot other than the middle one is off its equidistant place: so `Central` has many starts outside a frame,
e.g. at rest at the abscissae `0, 3/2, 2, 3, 4`. -/
theorem not_frame_of_off {n : ℕ} {p g : Fin n → P} {L R : ℝ} {k : Fin n ≃ Fin n} (hn : 5 ≤ n) (ho : Odd n) (h : Two.OnRow p g L R k) {i : Fin n}
    (hi : 2 * ((k i : ℕ) : ℝ) ≠ n - 1) (hoff : p i 0 ≠ Two.place n L R (k i)) (α c : ℝ) : ¬ IsFrame n α c (Finset.univ.image p) := by
  intro hF
  have hα := hF.1
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  obtain ⟨e, he⟩ := frame_cells hn hF
  have hc : Cells (shape n α c p) e := fun j => he j
  have h1 := SevenRowLast.place_column hn hα he h i
  have h3 := row_places hn hα he h i
  have hx : (shape n α c p i).1 = (p i 0 - c) / α := fold_odd ho _
  rw [h1, fold_odd ho] at h3
  rcases inner_or hn hc i with hin | ⟨b, hb⟩
  · have h4 := inner_at hn hc hin
    have h5 : ((e i : ℕ) : ℝ) = (k i : ℕ) := by
      rcases h3 with ⟨h3, -⟩ | ⟨-, h3⟩
      · exact absurd h3 ((Settle.inner_iff hn hc).1 hin)
      · linarith
    rw [hx, h5, ← h1, div_left_inj' hα.ne'] at h4
    exact hoff (by linarith)
  · obtain ⟨b0, b1⟩ := (lead_iff hn hc).1 hb
    have h6 := Settle.row_middle hn hα ho he h (i := i) (by rw [← b1]; exact hb.1)
    rw [h1] at h6
    exact hi (by linarith)

/-- Before the first frame, on a level row: the row stays, and a robot and its target do not get farther from its equidistant place. -/
theorem row_until (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {L R D : ℝ}
    {k : Fin w.1.n ≃ Fin w.1.n} {m : Fin w.1.n} (h : Two.OnRow w.1.start w.1.start L R k)
    (hD : |w.1.start m 0 - Two.place w.1.n L R (k m)| ≤ D)
    (hf : ∀ u < s, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt u))) :
    Two.OnRow (r.posAt s) (aimAt r s) L R k ∧ |r.posAt s m 0 - Two.place w.1.n L R (k m)| ≤ D := by
  have hr' := threeRun_admitted hr
  have same : ∀ t ≤ s, (threeRun r).posAt t = r.posAt t ∧ Three.aimAt (threeRun r) t = aimAt r t := fun t ht =>
    threeRun_same hr fun _ u hu => hf u (by omega)
  have hf' : ∀ t < s, ¬ Three.SomeFrame (threeRun r) t := fun t ht ⟨α, c, h⟩ => hf t ht α c (by
    rw [(same t ht.le).1] at h; exact h)
  have mix : ∀ {a b x β : ℝ}, 0 ≤ β → β ≤ 1 → |a - x| ≤ D → |b - x| ≤ D → |a + β * (b - a) - x| ≤ D := by
    intro a b x β b0 b1 ha hb
    rw [abs_le] at *
    constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 ha.1), mul_nonneg b0 (sub_nonneg.2 hb.1), mul_nonneg b0 (sub_nonneg.2 ha.2),
      mul_nonneg b0 (sub_nonneg.2 hb.2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 ha.1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 ha.2)]
  have key : ∀ t ≤ s, Two.OnRow ((threeRun r).posAt t) (Three.aimAt (threeRun r) t) L R k ∧
      |(threeRun r).posAt t m 0 - Two.place w.1.n L R (k m)| ≤ D ∧ |Three.aimAt (threeRun r) t m 0 - Two.place w.1.n L R (k m)| ≤ D := by
    intro t
    induction t with
    | zero =>
      intro _
      have e : aimAt r 0 = w.1.start := by
        funext i
        show Two.aimBy program (r.state 0) i = _
        rw [← start_at hr]; rfl
      rw [(same 0 (Nat.zero_le _)).1, (same 0 (Nat.zero_le _)).2, e, start_at hr]
      exact ⟨h, hD, hD⟩
    | succ t ih =>
      intro ht
      obtain ⟨h, a, b⟩ := ih (by omega)
      have hi : Function.Injective ((threeRun r).posAt t) := fun a b e => h.inj (congrArg (fun q : P => q 0) e)
      refine ⟨?_, ?_⟩
      · rcases (Three.run_event hr' hi) with
          ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, hD⟩
        · rw [hp, hg]; exact h
        · rw [hp, hg]; exact h.move hq
        · rw [hp, hg]
          exact h.look hn hv h0 h1 (Three.line_at hn h2 (hf' t (by omega)) h hv hD).1 hz
      · rcases Three.event_of hr' hi m with ⟨β, b0, b1, hp, hg⟩ | ⟨σ, D', β, O, hi, hp, hv, b0, b1, hg, -, hD'⟩
        · rw [hg, hp 0]; exact ⟨mix b0 b1 a b, b⟩
        · rw [hp, hg 0]
          refine ⟨a, mix b0 b1 a ?_⟩
          rcases (Three.line_at hn h2 (hf' t (by omega)) h hv hD').2.2 with e | ⟨e, -⟩ <;> rw [e]
          · rw [sub_self, abs_zero]; exact (abs_nonneg _).trans a
          · exact a
  obtain ⟨h1, h3, -⟩ := key s le_rfl
  rw [(same s le_rfl).1] at h1 h3
  rw [(same s le_rfl).2] at h1
  exact ⟨h1, h3⟩

open Settle (Cells lead_iff) in
/-- **At the entry of a run from a `Central` start** the leader is less than `2/5` from the middle column. -/
theorem central_entry (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hC : Central w) (hE : Entry r α c s) (hl : Leads (placesAt r α c s) 0 l) : |(placesAt r α c s l).1| < 2 / 5 := by
  obtain ⟨L, R, k, m, h, hm, hD⟩ := hC
  have hnr : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have hM := place_mid (L := L) (R := R) hn hm
  obtain ⟨hR, hD'⟩ := row_until hr hn h2 h (m := m) (by rw [hM]) hE.first
  obtain ⟨hα, e, he⟩ := id hE.framed
  have hc : Cells (placesAt r α c s) e := fun j => (he j).1
  have hcol := SevenRowLast.place_column hn hα (fun i => (he i).1) hR
  -- the leader has the middle index
  have hlm : m = l := by
    have h0 := Settle.row_middle hn hα ho (fun i => (he i).1) hR (i := l) (by
      rw [← ((lead_iff hn hc).1 hl).2]; exact (base_odd ho).2 rfl)
    have h1 := hcol l
    have h3 : ((k l : ℕ) : ℝ) = (k m : ℕ) := by linarith
    exact (k.injective (Fin.ext (by exact_mod_cast h3))).symm
  subst hlm
  have hmid : (L + R) / 2 = c := by
    have h1 := hcol m
    rw [hM, div_eq_iff hα.ne'] at h1
    have : ((k m : ℕ) : ℝ) - half w.1.n = 0 := by rw [hh]; linarith
    rw [this] at h1; linarith
  have hgap : (R - L) / (w.1.n - 1) = α := by
    have h1 := hcol (k.symm ⟨0, by omega⟩)
    rw [Equiv.apply_symm_apply, div_eq_iff hα.ne'] at h1
    have e0 : Two.place w.1.n L R 0 = L := by unfold Two.place; simp
    simp only [e0, Nat.cast_zero] at h1
    rw [div_eq_iff (by linarith)]
    rw [hh] at h1
    linarith
  rw [hM] at hD'
  have h1 := hD'.trans_lt hD
  rw [hgap, hmid] at h1
  have e1 : (placesAt r α c s m).1 = (r.posAt s m 0 - c) / α := fold_odd ho _
  rw [e1, abs_div, abs_of_pos hα, div_lt_iff₀ hα]
  exact h1

/-- **Separation of the odd teams with a `Central` start**, no hypothesis: `n ≥ 5`, two colours; the start need not be a frame. -/
theorem separates_central : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    Central w → (modelAt δ).Solves program w ∧ ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1) := by
  obtain ⟨C₀, h0⟩ := SevenOddPattern.separates
  obtain ⟨C₁, h1⟩ := entry_in_time
  obtain ⟨C₂, h⟩ := SevenRowRest.rowOver_odd_end
  obtain ⟨C₃, h3⟩ := goal_of_soon
  refine ⟨C₀ + (C₁ + (C₂ + C₃)), fun δ hδ w hn ho h2 hC => ?_⟩
  have key : ETimeBound (axesAt δ) asyncGoal program w.1 w.junk ((C₀ + (C₁ + (C₂ + C₃))) * epochs δ w.1) := by
    intro r hr T hT
    by_cases hs : ∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start)
    · exact (h0 δ hδ w hn ho h2 hs).2 r hr T (epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    have hT := epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.le_add_left (C₁ + (C₂ + C₃)) C₀))
    rw [add_mul, add_mul] at hT
    obtain ⟨T₁, e₁, hT⟩ := epochs_add _ hT
    obtain ⟨T₂, e₂, e₃⟩ := epochs_add _ hT
    obtain ⟨s, sT, α, c, hE⟩ := h1 δ hδ w hn h2 r hr hs T₁ e₁
    obtain ⟨u, a, b, hO, hu⟩ := h δ hδ w hn ho h2 r hr α c s hE.framed hE.row
      (fun l hl => .inr (.inl (central_entry hr hn ho h2 hC hE hl))) hE.size T₂ (epochs_earlier sT e₂)
    obtain ⟨L, R, k, hR⟩ := id hE.row
    exact h3 δ hδ w hn ho h2 r hr α c (r.posAt s ⟨0, w.2.1⟩ 1) s T₂ hE.framed
      ⟨u, a, b, .inl hO, fun i => by rw [← hR.row i]; exact hu i⟩ hE.size T e₃
  exact ⟨solves_of_time key, key⟩

end whole

end SevenOddEnter

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
