module

public import MobilityMatters.Survey.Separation.Async.SevenOverFirm
public import MobilityMatters.Survey.Separation.Async.SevenManyLooks

@[expose] public section

/-!
# Seventh revision for `separation/async`: `RowLast`, the followers' last height after a level row

Hub task 7181.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenOverFirm.RowLast` is proved for odd `n`, with no hypothesis on the run.  For even `n` it is proved from one open
statement, `LateClimb`, the form of `NoClimb` that starts inside a run**, which is
proved in `Async/SevenEvenClimb.lean`, task 7189.

| source | Lean | status |
|---|---|---|
| ours, on p. 187: `RowLast` with `Odd n` added | `SevenRowLast.rowLast_odd` | PROVED, no hypothesis on the run |
| ours: `RowLast`, all `n` | `RowLast` by `SevenRowLast.rowLast_of` | PROVED (CONDITIONAL: `SevenRowLast.LateClimb`) |
| ours, open part, even `n`: `NoClimb` from a time inside a run at which `Ready` holds | `SevenRowLast.LateClimb` | PROVED: `lateClimb` (`Async/SevenEvenClimb.lean`, task 7189) |
| ours: the first phase, odd and even `n`: no state is settled, until all leaders are `Fine` and no follower has a higher target | `SevenRowLast.phases` | PROVED, no hypothesis on the run |
| ours, on p. 187 (rule C): an old target of a leader is between its place and its base | `SevenRowLast.row_way` | PROVED |
| ours: `SevenTrueBreaks.fine_run` from a time inside a run | `SevenRowLast.fine_from`; `fine_late` for odd `n` | PROVED; `fine_from` takes three facts about the history as hypotheses, `fine_late` takes none |
| ours: the same for even `n` | `SevenRowLast.fine_even` | PROVED (CONDITIONAL: `LateClimb`) |
| ours: `LastHeight`, and the first half of `OverFirm`, with `Odd n` added, every start | `SevenRowLast.lastHeight_odd`, `firm_odd` | PROVED, no hypothesis on the run |
| ours, S7 with `Odd n` added, `C = 3` | `SevenRowLast.overClean_odd` | PROVED, no hypothesis on the run |
| ours, all `n` | `OverFirm`, `OverClean` by `SevenRowLast.overFirm_of_even`, `overClean_of_even` | PROVED (CONDITIONAL: `SevenManyLooks.ManyLooksEven`, `LateClimb`) |
| `PhiDrops`, `FewReturns` (both false), `StartLength`, `StartEnds`, `FirstTargets`, `RowOver` | | not used here |

Heights are in grid units, `h` is the height of the first level row, `κ` the number of colours.

## Why

On the first level row the followers are at their targets, and a leader has at most an old level target between its place
and its base (`row_way`).  For even `n` the leaders are the two middle robots, so both can have one.

* **First stage** (`First`): some leader is at `2/5` or farther out, and its old move passes `2/5` or ends there.  No gate is
  open, so a follower moves only by rule W, and `h - 1/10 ≤ target ≤ place ≤ h` (`Flat`).  The other leader (`New`) goes
  straight down, or goes sideways deep below the followers, or stands at `2/5` on the row; there a transient homecoming can
  call it home.
* **Second stage** (`Second`, only even `n`): the old move has passed `2/5`, that leader is still on the row, and the other one
  stands at `2/5` on the row.  No follower moves, and the leader that has passed can only go straight down.  As soon as it
  does, the other one is `Fine`, since a leader is lower.
* No state of the two stages is settled.  Afterwards (`Ready`) every leader is in a state of task 7169 that needs no history, and
  no follower has a higher target.
* **From `Ready` on** the induction of task 7169 runs until the first complete break after that time, which is not transient;
  then the state stays calm.  For odd `n` the history of the leader is replaced by `Lowly` of task 7179 (`Held`).

`NoClimb` itself cannot be used for even `n`: it asks for a run that starts on a frame with all robots at rest, and at the
time of `Ready` followers can have pending targets of rule W and leaders pending old targets.

## What is left (a flat list)

1. `LateClimb`, even `n`.  It is `ManyLooksEven` of task 7179 with another beginning, at which the followers are within `1/10`
   of one height and none has a higher target.  A proof of `ManyLooksEven` by an invariant that holds at `Ready` would give
   it too.  A refutation of `LateClimb` would not by itself refute `RowLast`.

## Search: evidence, not a proof

Own C++ program with the literal rule (that of task 7171, started only on level rows with old moves of the leaders through,
to or from `2/5`), about 27 CPU-minutes, sampled.  **Doubles with tolerance `10⁻⁷`, not exact arithmetic**; the coincidences
at exactly `2/5` and at equal heights are settled by the proof of `phases`, not by the search.

* `n = 6` with two and three colours, `n = 8` with two: `7.1·10⁸` steps, `2.7·10⁷` settled states, all firm.  A leader on its way
  out from its base column stayed at least `0.75` above some follower; `LateClimb` needs more than `0.1`.
* **Controls**: the program meets complete breaks that are transient (`4.1·10⁶`) and transient homecomings as in task 7160
  (about `8000`).  With `1/10` instead of `3/4` in the clause "out to `1/2`" it found **no** fault from these rows, so its
  silence says little.  `SevenPhi.bad_run` was not used as a start here, since its start is a frame.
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

namespace SevenRowLast

open Settle (Cells)
open SevenSpan (Calm plc tgt)
open SevenTrueBreaks (Low Fine Move Turn Goes NoClimb offs_le inner_not_lead)
open SevenOverFirm (Kept LastAt RowLast LastHeight)

/-! ## The states of the first phase -/

section states

variable {n m κ : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β h : ℝ} {i l : Fin n} {z : ℝ × ℝ}

/-- All followers are at most `1/10` below the row `h`, with their targets, and no target is above its place. -/
def Flat (h : ℝ) (x y : Fin n → ℝ × ℝ) : Prop :=
  ∀ g, Inner n (x g).1 → h - 1 / 10 ≤ (y g).2 ∧ (y g).2 ≤ (x g).2 ∧ (x g).2 ≤ h

/-- All followers are at their targets, and a leader at `2/5` has a level target. -/
def Quiet (x y : Fin n → ℝ × ℝ) : Prop :=
  (∀ g, Inner n (x g).1 → y g = x g) ∧ ∀ b l, Leads x b l → offs b (x l).1 = 2 / 5 → (y l).2 = (x l).2

/-- **A leader with an old target of rule C** on the row `h`, at `2/5` or farther out: its way passes `2/5`, or ends there. -/
structure Old (h : ℝ) (x y : Fin n → ℝ × ℝ) (b : ℝ) (l : Fin n) : Prop where
  out : 2 / 5 ≤ offs b (x l).1
  lev : (x l).2 = h
  lev' : (y l).2 = h
  way : offs b (y l).1 < 2 / 5 ∨ (2 / 5 < offs b (x l).1 ∧ offs b (y l).1 = 2 / 5 ∧ Quiet x y)

/-- **The other leader** while an old move is under way. -/
inductive New (κ : ℕ) (h : ℝ) (x y : Fin n → ℝ × ℝ) (b : ℝ) (l : Fin n) : Prop
  /-- It stands at `2/5` on the row, at rest or called home. -/
  | hold (a : offs b (x l).1 = 2 / 5) (a1 : (x l).2 = h) (a2 : y l = x l ∨ (offs b (y l).1 < 2 / 5 ∧ (y l).2 < h))
  /-- Its way is inside `2/5`. -/
  | near (a : offs b (x l).1 < 2 / 5) (a1 : offs b (y l).1 < 2 / 5) (a2 : (x l).2 ≤ h) (a3 : (y l).2 ≤ (x l).2)
  /-- Its way is outside `2/5`. -/
  | far (a : 2 / 5 < offs b (x l).1) (a1 : 2 / 5 < offs b (y l).1) (a2 : (x l).2 ≤ h) (a3 : (y l).2 ≤ (x l).2)
  /-- It goes sideways to `2/5`, deep below the followers. -/
  | deep (a : offs b (x l).1 ≠ 2 / 5) (a1 : offs b (y l).1 = 2 / 5) (a2 : (y l).2 = (x l).2) (a3 : (x l).2 < h)
      (a4 : SevenTrueBreaks.Deep κ (x l).2 x y)
  /-- It rests at `2/5`, below the followers. -/
  | rest (a : offs b (x l).1 = 2 / 5) (a1 : y l = x l) (a2 : (x l).2 < h) (a3 : SevenTrueBreaks.Over ((x l).2 - 1 / 10) x y)

/-- **First stage**: some leader still has its old target through or to `2/5`. -/
structure First (κ : ℕ) (h : ℝ) (x y : Fin n → ℝ × ℝ) : Prop where
  flat : Flat h x y
  old : ∃ b l, Leads x b l ∧ Old h x y b l
  all : ∀ b l, Leads x b l → Old h x y b l ∨ New κ h x y b l

/-- **Second stage**: the old move has passed `2/5`, that leader (`l'`) is still on the row, and the other one stands at `2/5`
on the row. -/
structure Second (h : ℝ) (x y : Fin n → ℝ × ℝ) (b b' : ℝ) (l l' : Fin n) : Prop where
  flat : Flat h x y
  lead : Leads x b l
  lead' : Leads x b' l'
  at_ : offs b (x l).1 = 2 / 5
  lev : (x l).2 = h
  go : y l = x l ∨ (offs b (y l).1 < 2 / 5 ∧ (y l).2 < h)
  near : offs b' (x l').1 < 2 / 5
  near' : offs b' (y l').1 < 2 / 5
  lev' : (x l').2 = h
  low : (y l').2 ≤ h

/-- **The end of the first phase**: every leader is in a state of #7169, whatever its history, and no follower has a higher
target. -/
structure Ready (κ : ℕ) (h : ℝ) (x y : Fin n → ℝ × ℝ) : Prop where
  flat : Flat h x y
  fine : ∀ b l, Leads x b l → ∀ S : Prop, Fine κ S x y b l

/-- The way of a leader of the middle base does not cross the middle, by the invariant of #7171. -/
theorem kept_side (K : Kept x y) (hl : Leads x b l) : SevenTrueBreaks.Side b (x l).1 (y l).1 := fun h0 => by
  subst h0; exact K.side l hl

theorem New.le (N : New κ h x y b l) : (y l).2 ≤ (x l).2 ∧ (x l).2 ≤ h := by
  cases N with
  | hold a a1 a2 =>
    refine ⟨?_, a1.le⟩
    rcases a2 with a2 | a2
    · rw [a2]
    · rw [a1]; exact a2.2.le
  | near a a1 a2 a3 => exact ⟨a3, a2⟩
  | far a a1 a2 a3 => exact ⟨a3, a2⟩
  | deep a a1 a2 a3 a4 => exact ⟨a2.le, a3.le⟩
  | rest a a1 a2 a3 => exact ⟨by rw [a1], a2.le⟩

/-- Off the point `2/5` of the row such a leader is `Fine`. -/
theorem New.fine (N : New κ h x y b l) (hs : SevenTrueBreaks.Side b (x l).1 (y l).1)
    (hno : ¬ (offs b (x l).1 = 2 / 5 ∧ (x l).2 = h)) (S : Prop) : Fine κ S x y b l := by
  cases N with
  | hold a a1 a2 => exact absurd ⟨a, a1⟩ hno
  | near a a1 a2 a3 => exact .near a a1
  | far a a1 a2 a3 => exact .far a hs a1
  | deep a a1 a2 a3 a4 => exact .deep a hs a1 a2 a4
  | rest a a1 a2 a3 => exact .wait a (by rw [a1]) (by rw [a1]) (.inr (by rw [a1]; exact a3)) (.inl a1)

theorem New.congr (N : New κ h x y b l) (hl : y' l = y l) (hf : ∀ g, Inner n (x g).1 → y' g = y g) : New κ h x y' b l := by
  cases N with
  | hold a a1 a2 => exact .hold a a1 (by rw [hl]; exact a2)
  | near a a1 a2 a3 => exact .near a (by rw [hl]; exact a1) a2 (by rw [hl]; exact a3)
  | far a a1 a2 a3 => exact .far a (by rw [hl]; exact a1) a2 (by rw [hl]; exact a3)
  | deep a a1 a2 a3 a4 =>
    exact .deep a (by rw [hl]; exact a1) (by rw [hl]; exact a2) a3 fun g hg => by rw [hf g hg]; exact a4 g hg
  | rest a a1 a2 a3 => exact .rest a (by rw [hl]; exact a1) a2 fun g hg => by rw [hf g hg]; exact a3 g hg

/-- If nobody has an old move and one leader has passed `2/5`, the second stage begins, or the first phase is over. -/
theorem exit_near (hF : Flat h x y) (K : Kept x y) (hN : ∀ b l, Leads x b l → New κ h x y b l) (hl : Leads x b l)
    (h1 : offs b (x l).1 < 2 / 5) (h2 : offs b (y l).1 < 2 / 5) (h3 : (x l).2 = h) :
    (∃ b b' l l', Second h x y b b' l l') ∨ Ready κ h x y := by
  by_cases hh : ∃ b' l', Leads x b' l' ∧ offs b' (x l').1 = 2 / 5 ∧ (x l').2 = h
  · obtain ⟨b', l', hl', a, a'⟩ := hh
    refine .inl ⟨b', b, l', l, hF, hl', hl, a, a', ?_, h1, h2, h3, h3 ▸ (hN b l hl).le.1⟩
    cases hN b' l' hl' with
    | hold _ _ a2 => exact a2
    | near c => linarith
    | far c => linarith
    | deep c => exact absurd a c
    | rest _ _ c => linarith
  · exact .inr ⟨hF, fun b' l' hl' S => (hN b' l' hl').fine (kept_side K hl') (fun hc => hh ⟨b', l', hl', hc⟩) S⟩

/-- If nobody has an old move and all is quiet, the first phase is over. -/
theorem exit_quiet (hF : Flat h x y) (K : Kept x y) (hN : ∀ b l, Leads x b l → New κ h x y b l) (hQ : Quiet x y) :
    Ready κ h x y := by
  refine ⟨hF, fun b l hl S => ?_⟩
  by_cases hh : offs b (x l).1 = 2 / 5 ∧ (x l).2 = h
  · have e : y l = x l := by
      cases hN b l hl with
      | hold a a1 a2 =>
        rcases a2 with a2 | a2
        · exact a2
        · have := hQ.2 b l hl a; linarith [a2.2]
      | near c => linarith
      | far c => linarith
      | deep c => exact absurd hh.1 c
      | rest _ _ c => linarith
    exact .wait hh.1 (by rw [e]) (by rw [e]) (.inl ⟨hQ.1, fun b' l' hl' => (hN b' l' hl').le.1⟩) (.inl e)
  · exact (hN b l hl).fine (kept_side K hl) hh S

/-! ### A move -/

theorem Flat.move (hF : Flat h x y) (M : Move x y x' e i β) : Flat h x' y := fun g hg => by
  obtain ⟨a, a1, a2⟩ := hF g (M.inner hg)
  exact ⟨a, M.ge a1 le_rfl, M.le a2 (a1.trans a2)⟩

theorem level_move (M : Move x y x' e i β) (hy : (y l).2 = (x l).2) : (x' l).2 = (x l).2 :=
  le_antisymm (M.le le_rfl hy.le) (M.ge le_rfl hy.ge)

theorem offs_move (M : Move x y x' e i β) (hs : SevenTrueBreaks.Side b (x i).1 (y i).1) :
    offs b (x' i).1 = offs b (x i).1 + β * (offs b (y i).1 - offs b (x i).1) := by
  have e1 : (x' i).1 = (x i).1 + β * ((y i).1 - (x i).1) := by rw [M.own]; rfl
  rw [e1]; exact SevenOver.offs_mix hs M.b0 M.b1

theorem done_move (M : Move x y x' e i β) (hb : β = 1) : y i = x' i := by
  rw [M.own, hb]; unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem still_move (M : Move x y x' e i β) (hb : β = 0) : x' i = x i := by
  rw [M.own, hb]; unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem New.move (N : New κ h x y b l) (M : Move x y x' e i β) (hs : SevenTrueBreaks.Side b (x l).1 (y l).1) :
    New κ h x' y b l := by
  have h0 := M.b0
  have h1 := M.b1
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  by_cases hli : l = i
  swap
  · have ex := M.rest l hli
    cases N with
    | hold a a1 a2 => exact .hold (by rw [ex]; exact a) (by rw [ex]; exact a1) (by rw [ex]; exact a2)
    | near a a1 a2 a3 => exact .near (by rw [ex]; exact a) a1 (by rw [ex]; exact a2) (by rw [ex]; exact a3)
    | far a a1 a2 a3 => exact .far (by rw [ex]; exact a) a1 (by rw [ex]; exact a2) (by rw [ex]; exact a3)
    | deep a a1 a2 a3 a4 =>
      exact .deep (by rw [ex]; exact a) a1 (by rw [ex]; exact a2) (by rw [ex]; exact a3) (by rw [ex]; exact M.deep a4)
    | rest a a1 a2 a3 =>
      exact .rest (by rw [ex]; exact a) (by rw [ex]; exact a1) (by rw [ex]; exact a2) (by rw [ex]; exact M.overs a3)
  subst hli
  have ho := offs_move M hs
  have hle := N.le
  have up : (x' l).2 ≤ h := M.le hle.2 (hle.1.trans hle.2)
  have dn : (y l).2 ≤ (x' l).2 := M.ge hle.1 le_rfl
  cases N with
  | hold a a1 a2 =>
    rcases a2 with a2 | ⟨a2, a3⟩
    · have ex := M.eq a2
      exact .hold (by rw [ex]; exact a) (by rw [ex]; exact a1) (.inl (by rw [ex]; exact a2))
    · rcases h0.eq_or_lt with h | h
      · have ex := still_move M h.symm
        exact .hold (by rw [ex]; exact a) (by rw [ex]; exact a1) (.inr ⟨a2, a3⟩)
      · exact .near (by rw [ho, a]; nlinarith) a2 up dn
  | near a a1 a2 a3 => exact .near (by rw [ho]; exact Settle.mix_lt h0 h1 a a1) a1 up dn
  | far a a1 a2 a3 => exact .far (by rw [ho]; exact Settle.lt_mix h0 h1 a a1) a1 up dn
  | deep a a1 a2 a3 a4 =>
    have fl := level_move M a2
    by_cases hq : offs b (x' l).1 = 2 / 5
    · have hb : β = 1 := by
        rw [hq, a1] at ho
        have : (1 - β) * (2 / 5 - offs b (x l).1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · exact absurd (by linarith) a
      refine .rest hq (done_move M hb) (by rw [fl]; exact a3) fun g hg => ?_
      have := M.deep a4 g hg
      rw [fl]
      constructor <;> linarith [this.1, this.2]
    · exact .deep hq a1 (a2.trans fl.symm) (by rw [fl]; exact a3) (by rw [fl]; exact M.deep a4)
  | rest a a1 a2 a3 =>
    have ex := M.eq a1
    exact .rest (by rw [ex]; exact a) (by rw [ex]; exact a1) (by rw [ex]; exact a2) (by rw [ex]; exact M.overs a3)

theorem Quiet.move (hQ : Quiet x y) (K : Kept x y) (M : Move x y x' e i β)
    (hA : ∀ b l, Leads x b l → Old h x y b l ∨ New κ h x y b l) : Quiet x' y := by
  refine ⟨fun g hg => ?_, fun b l hl ho => ?_⟩
  · have := hQ.1 g (M.inner hg)
    rw [M.eq this]; exact this
  · have hl' := M.lead hl
    have key : (y l).2 = (x l).2 → (y l).2 = (x' l).2 := fun h => h.trans (level_move M h).symm
    by_cases hq : offs b (x l).1 = 2 / 5
    · exact key (hQ.2 b l hl' hq)
    by_cases hli : l = i
    swap
    · rw [M.rest l hli] at ho; exact absurd ho hq
    subst hli
    have h0 := M.b0
    have h1 := M.b1
    rw [offs_move M (kept_side K hl')] at ho
    rcases hA b l hl' with O | N
    · exact key (O.lev'.trans O.lev.symm)
    · cases N with
      | hold a => exact absurd a hq
      | near a a1 => exact absurd ho (Settle.mix_lt h0 h1 a a1).ne
      | far a a1 => exact absurd ho (Settle.lt_mix h0 h1 a a1).ne'
      | deep _ _ a2 => exact key a2
      | rest a => exact absurd a hq

/-- A move of the first stage: it goes on, or the second stage begins, or the phase is over. -/
theorem First.move (H : First κ h x y) (K : Kept x y) (M : Move x y x' e i β) :
    First κ h x' y ∨ (∃ b b' l l', Second h x' y b b' l l') ∨ Ready κ h x' y := by
  have h0 := M.b0
  have h1 := M.b1
  have hF := H.flat.move M
  have K' := K.move M
  -- what becomes of an old move
  have old : ∀ b l, Leads x b l → Old h x y b l → Old h x' y b l ∨
      (offs b (x' l).1 < 2 / 5 ∧ offs b (y l).1 < 2 / 5 ∧ (x' l).2 = h ∧ (y l).2 = h) ∨
      (y l = x' l ∧ offs b (x' l).1 = 2 / 5 ∧ (x' l).2 = h ∧ Quiet x' y) := by
    intro b l hl O
    have fl : (x' l).2 = h := (level_move M (O.lev'.trans O.lev.symm)).trans O.lev
    by_cases hli : l = i
    swap
    · have ex := M.rest l hli
      exact .inl ⟨by rw [ex]; exact O.out, fl, O.lev', by
        rw [ex]; exact O.way.imp id fun ⟨a, a1, a2⟩ => ⟨a, a1, a2.move K M H.all⟩⟩
    subst hli
    have ho := offs_move M (kept_side K hl)
    rcases O.way with a | ⟨a, a1, a2⟩
    · by_cases hq : 2 / 5 ≤ offs b (x' l).1
      · exact .inl ⟨hq, fl, O.lev', .inl a⟩
      · exact .inr (.inl ⟨not_le.1 hq, a, fl, O.lev'⟩)
    · have hQ := a2.move K M H.all
      rw [a1] at ho
      rcases (show 2 / 5 ≤ offs b (x' l).1 by rw [ho]; nlinarith).lt_or_eq with hq | hq
      · exact .inl ⟨hq.le, fl, O.lev', .inr ⟨hq, a1, hQ⟩⟩
      · have hb : β = 1 := by
          rw [← hq] at ho
          have : (1 - β) * (offs b (x l).1 - 2 / 5) = 0 := by linarith
          rcases mul_eq_zero.1 this with h' | h' <;> linarith
        exact .inr (.inr ⟨done_move M hb, hq.symm, fl, hQ⟩)
  have all : ∀ b l, Leads x' b l → Old h x' y b l ∨ New κ h x' y b l := by
    intro b l hl
    have hl' := M.lead hl
    rcases H.all b l hl' with O | N
    · rcases old b l hl' O with O | ⟨a, a1, a2, a3⟩ | ⟨a, a1, a2, -⟩
      · exact .inl O
      · exact .inr (.near a a1 a2.le (by rw [a2, a3]))
      · exact .inr (.hold a1 a2 (.inl a))
    · exact .inr (N.move M (kept_side K hl'))
  by_cases hO : ∃ b l, Leads x' b l ∧ Old h x' y b l
  · exact .inl ⟨hF, hO, all⟩
  have hN : ∀ b l, Leads x' b l → New κ h x' y b l := fun b l hl => (all b l hl).resolve_left fun O => hO ⟨b, l, hl, O⟩
  obtain ⟨b, l, hl, O⟩ := H.old
  rcases old b l hl O with O | ⟨a, a1, a2, -⟩ | ⟨-, -, -, hQ⟩
  · exact absurd ⟨b, l, M.lead' hl, O⟩ hO
  · exact .inr (exit_near hF K' hN (M.lead' hl) a a1 a2)
  · exact .inr (.inr (exit_quiet hF K' hN hQ))

/-- A move of the second stage. -/
theorem Second.move {b' : ℝ} {l' : Fin n} (H : Second h x y b b' l l') (K : Kept x y) (M : Move x y x' e i β)
    (ht : ∀ c j, Leads x c j → (c = b ∧ j = l) ∨ (c = b' ∧ j = l')) :
    Second h x' y b b' l l' ∨ Ready κ h x' y := by
  have hF := H.flat.move M
  have K' := K.move M
  have NA : New κ h x' y b l := New.move (.hold H.at_ H.lev H.go) M (kept_side K H.lead)
  have NB : New κ h x' y b' l' :=
    New.move (.near H.near H.near' H.lev'.le (by rw [H.lev']; exact H.low)) M (kept_side K H.lead')
  have nb : offs b' (x' l').1 < 2 / 5 := by
    by_cases hli : l' = i
    · subst hli
      rw [offs_move M (kept_side K H.lead')]
      exact Settle.mix_lt M.b0 M.b1 H.near H.near'
    · rw [M.rest l' hli]; exact H.near
  have fB : ∀ S, Fine κ S x' y b' l' := NB.fine (kept_side K' (M.lead' H.lead')) fun hc => nb.ne hc.1
  have done : (∀ S, Fine κ S x' y b l) → Ready κ h x' y := fun fA => ⟨hF, fun c j hj S => by
    rcases ht c j (M.lead hj) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fA S
    · exact fB S⟩
  by_cases hA : offs b (x' l).1 = 2 / 5 ∧ (x' l).2 = h
  swap
  · exact .inr (done (NA.fine (kept_side K' (M.lead' H.lead)) hA))
  have go : y l = x' l ∨ (offs b (y l).1 < 2 / 5 ∧ (y l).2 < h) := by
    cases NA with
    | hold _ _ a2 => exact a2
    | near c => linarith [hA.1]
    | far c => linarith [hA.1]
    | deep c => exact absurd hA.1 c
    | rest _ _ c => linarith [hA.2]
  by_cases hB : (x' l').2 = h
  · exact .inl ⟨hF, M.lead' H.lead, M.lead' H.lead', hA.1, hA.2, go, nb, H.near', hB, H.low⟩
  -- the leader that has passed is lower now
  have hlt : (x' l').2 < h := lt_of_le_of_ne NB.le.2 hB
  have hy : (y l').2 < h := lt_of_le_of_ne H.low fun hc => hB (le_antisymm NB.le.2 (M.ge H.lev'.ge hc.ge))
  have low : SevenTrueBreaks.Below (x' l).2 x' y := ⟨b', l', M.lead' H.lead', by rw [hA.2]; exact hlt, by rw [hA.2]; exact hy⟩
  have sd := kept_side K' (M.lead' H.lead)
  refine .inr (done fun S => ?_)
  rcases go with go | go
  · exact .above hA.1 sd (by rw [go]; exact hA.1.ge) (by rw [go]) low
  · exact .home hA.1 sd go.1 low

/-! ### A *Look* -/

/-- **One *Look* of a leader, every rule, with what it sees**: a homecoming, no move, a sound view, or the break. -/
theorem look_all (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x b i) (hL : SevenTrueBreaks.Sees col x i z) :
    (∃ H, (∀ b' l, Leads x b' l → (0 ≤ offs b' (x l).1 ∧ offs b' (x l).1 ≤ 2 / 5) ∧ (x l).2 = H + offs b' (x l).1 / 4) ∧
      ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ z.1 = b + s * ((x i).1 - b) ∧ z.2 = H + s * offs b (x i).1 / 4) ∨ z = x i ∨
    (∀ b' l, Leads x b' l → Near (x l).1 b') ∨
    ∃ w, (∃ g, Inner n (x g).1 ∧ (x g).2 = w) ∧ ∃ t β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) t β ∧
      (b = 0 → 0 ≤ (x i).1 * t.1) ∧ Goes (palette col).card x b i w t := by
  by_cases hW : ∃ h, WaitAt n (Finset.univ.image x) h
  swap
  · rcases SevenTrueBreaks.lead_look hn hc hl hL hW with ⟨H, -, h2, h3⟩ | h | ⟨w, h1, -, h2⟩
    · exact .inl ⟨H, h2, h3⟩
    · exact .inr (.inr (.inl h.1))
    · exact .inr (.inr (.inr ⟨w, h1, h2⟩))
  obtain ⟨h, hW⟩ := hW
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hu : ¬ Inner n (x i).1 := fun hu => inner_not_lead hu hl
  rcases hs with ⟨-, H, hH, ⟨hu', -⟩ | ⟨-, b', hb', hw', rfl⟩⟩ | ⟨-, ⟨-, h', -, ⟨hu', -⟩ | ⟨-, rfl⟩⟩ | ⟨hno, -⟩⟩
  · exact absurd hu' hu
  · obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
    obtain ⟨-, h2, -⟩ := (SevenSpan.home_iff hA).1 hH
    have := (h2 b' i hl).2
    refine .inl ⟨H + (x i).2, fun b l hl => ⟨(h2 b l hl).1, by linarith [(h2 b l hl).2]⟩, 1 - β, by linarith, by linarith,
      by unfold partWay; simp only; ring, ?_⟩
    unfold partWay; simp only
    linear_combination (1 - β) * this
  · exact absurd hu' hu
  · exact .inr (.inl (SevenSpan.way_self (x i) β))
  · refine absurd ⟨h - (x i).2, (SevenSpan.wait_iff hA).2 ?_⟩ hno
    obtain ⟨h1, h2⟩ := (SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hW
    exact ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h2 j hj]⟩

/-- **One *Look* of a follower at a complete break** on `h`: its target is between its place and `h - 1/10`. -/
theorem look_wait (hl : Leads x b l) (hi : Inner n (x i).1) (hL : SevenTrueBreaks.Sees col x i z)
    (hW : WaitAt n (Finset.univ.image x) h) : h - 1 / 10 ≤ z.2 ∧ z.2 ≤ (x i).2 := by
  obtain ⟨h1, h2⟩ := (SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hW
  have hx := h2 i hi
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨-, h', hW', ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨hno, -⟩⟩
  · rw [ht, show (((x i).1, (0 : ℝ)).1, ((x i).1, (0 : ℝ)).2 + (x i).2) = ((x i).1, 0 + (x i).2) from rfl, SevenSpan.way_self]
    constructor <;> linarith
  · exact absurd hi hu
  · have e1 := ((SevenSpan.wait_iff hA).1 hW').1 b l hl
    have e2 := h1 b l hl
    have e3 : (partWay (x i) (t.1, t.2 + (x i).2) β).2 = (x i).2 + β * (h' - 1 / 10) := by
      rw [ht]; unfold partWay; simp only; ring
    have e4 : h' - 1 / 10 = h - 1 / 10 - (x i).2 := by linarith [e1.2, e2.2]
    rw [e3, e4]
    constructor <;> nlinarith
  · exact absurd hi hu
  · refine absurd ⟨h - (x i).2, (SevenSpan.wait_iff hA).2 ?_⟩ hno
    exact ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h2 j hj]⟩

/-- **A follower does not move while a leader is at `2/5` or farther out**, except by rule W. -/
theorem foll_still (hl : Leads x b l) (ho : 2 / 5 ≤ offs b (x l).1) (hi : Inner n (x i).1) (hL : SevenTrueBreaks.Sees col x i z)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) : z = x i := by
  rcases SevenTrueBreaks.foll_look hi hL hW with h | ⟨h1, -⟩
  · exact h
  · have := (offs_le b _).trans_lt (h1 b l hl).1
    linarith

/-- **A *Look* of the other leader** while a leader `l` with an old move is at `2/5` or farther out. -/
theorem new_look (hn : 5 ≤ n) (hc : Cells x e) (hF : Flat h x y) (hi : Leads x b i) {b₀ : ℝ} (hl : Leads x b₀ l) (hne : i ≠ l)
    (ho : 2 / 5 ≤ offs b₀ (x l).1) (hh : (x l).2 = h) (hy : ∀ g, Inner n (x g).1 → y' g = y g) (hid : y i = x i)
    (N : New (palette col).card h x y b i) (hL : SevenTrueBreaks.Sees col x i (y' i)) :
    New (palette col).card h x y' b i ∧ (offs b (x i).1 = 2 / 5 → 2 / 5 < offs b₀ (x l).1 → y' i = x i) := by
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have hle := N.le.2
  have stays : y' i = x i → New (palette col).card h x y' b i := fun e => N.congr (e.trans hid.symm) hy
  rcases look_all hn hc hi hL with ⟨H, h2, s, s0, s1, h3, h4⟩ | e | hs | ⟨w, ⟨g, hg, hgw⟩, t, β, b0, b1, hz, hs, hG⟩
  · obtain ⟨⟨-, p⟩, q⟩ := h2 b₀ l hl
    obtain ⟨⟨a0, a1⟩, a2⟩ := h2 b i hi
    have p' : offs b₀ (x l).1 = 2 / 5 := le_antisymm p ho
    refine ⟨?_, fun _ hlt => by linarith⟩
    have e1 : offs b (y' i).1 = s * offs b (x i).1 := by rw [h3, SevenSpan.offs_scale s0]
    rw [p', hh] at q
    rcases a1.lt_or_eq with a1 | a1
    · exact .near a1 (by rw [e1]; nlinarith) hle (by rw [h4, a2]; nlinarith)
    · have e2 : (x i).2 = h := by rw [a2, a1, q]
      refine .hold a1 e2 ?_
      rcases s1.lt_or_eq with s1 | s1
      · exact .inr ⟨by rw [e1, a1]; linarith, by rw [h4, a1, q]; linarith⟩
      · exact .inl (Prod.ext (by rw [h3, s1]; ring) (by rw [h4, a2, s1]; ring))
  · exact ⟨stays e, fun _ _ => e⟩
  · have := (offs_le b₀ _).trans_lt (hs b₀ l hl)
    linarith
  have hw : h - 1 / 10 ≤ w := by rw [← hgw]; exact (hF g hg).1.trans (hF g hg).2.1
  have hw' : w ≤ h := by rw [← hgw]; exact (hF g hg).2.2
  have e2 : (y' i).2 = (x i).2 + β * (t.2 - (x i).2) := by rw [hz]; rfl
  have eo : offs b (y' i).1 = offs b (x i).1 + β * (offs b t.1 - offs b (x i).1) := by
    have : (y' i).1 = (x i).1 + β * (t.1 - (x i).1) := by rw [hz]; rfl
    rw [this]; exact SevenOver.offs_mix hs b0 b1
  rcases hG with ⟨h5, ⟨b', j, hb', hj, hoj, k1, -⟩ | rfl | ⟨k1, -⟩⟩ | ⟨h5, ⟨k1, k2, k3⟩ | ⟨-, k1, -⟩ | ⟨k1, k2⟩⟩
  · -- there is no lower leader at `2/5`
    have hb₀ : b₀ ≠ b := fun h' => by subst h'; exact hne (SevenSpan.lead_one hn hc hi hl)
    obtain rfl := base_third hi.1 hj.1 hl.1 hb' hb₀
    obtain rfl := SevenSpan.lead_one hn hc hj hl
    linarith
  · have e : y' i = x i := by rw [hz]; exact mix_self _ _
    exact ⟨stays e, fun _ _ => e⟩
  · linarith
  · refine ⟨?_, fun h' => absurd h' h5⟩
    have fl : (y' i).2 = (x i).2 := by rw [e2, k3]; ring
    rw [k2] at eo
    by_cases hq : offs b (y' i).1 = 2 / 5
    · refine .deep h5 hq fl (by linarith) fun f hf => ?_
      rw [hy f hf]
      obtain ⟨u1, u2, -⟩ := hF f hf
      constructor <;> linarith
    · have hb : β < 1 := lt_of_le_of_ne b1 fun hb => hq (by rw [eo, hb]; ring)
      rcases lt_or_gt_of_ne h5 with h5 | h5
      · exact .near h5 (by rw [eo]; nlinarith) hle fl.le
      · exact .far h5 (by rw [eo]; nlinarith) hle fl.le
  · linarith
  · refine ⟨?_, fun h' => absurd h' h5⟩
    have ex : offs b (y' i).1 = offs b (x i).1 := by rw [eo, k1]; ring
    have dn : (y' i).2 ≤ (x i).2 := by rw [e2]; nlinarith
    rcases lt_or_gt_of_ne h5 with h5 | h5
    · exact .near h5 (by rw [ex]; exact h5) hle dn
    · exact .far h5 (by rw [ex]; exact h5) hle dn

/-- **A *Look* in the first stage**: the stage goes on. -/
theorem First.look (H : First (palette col).card h x y) (hn : 5 ≤ n) (hc : Cells x e) (hi : y i = x i)
    (hne : ∀ j, j ≠ i → y' j = y j) (hL : SevenTrueBreaks.Sees col x i (y' i)) : First (palette col).card h x y' := by
  obtain ⟨b₀, l₀, hl₀, O⟩ := H.old
  have hl₀i : l₀ ≠ i := fun h' => by
    subst h'
    have := O.out
    rcases O.way with a | ⟨a, a1, -⟩
    · rw [hi] at a; linarith
    · rw [hi] at a1; linarith
  rcases SevenSpan.lead_or x i with hI | ⟨b, hI⟩
  · have hli : ∀ {b l}, Leads x b l → l ≠ i := fun hl h' => inner_not_lead (h' ▸ hI) hl
    by_cases hW : ∃ h', WaitAt n (Finset.univ.image x) h'
    swap
    · have : y' = y := funext fun j => by
        by_cases hj : j = i
        · subst hj; rw [foll_still hl₀ O.out hI hL hW, hi]
        · exact hne j hj
      rw [this]; exact H
    · obtain ⟨h', hW⟩ := hW
      have hw := ((SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hW).1
      obtain rfl : h' = h := by linarith [(hw b₀ l₀ hl₀).2, O.lev]
      obtain ⟨z1, z2⟩ := look_wait hl₀ hI hL hW
      have old' : ∀ b l, Leads x b l → Old h' x y b l → Old h' x y' b l := fun b l hl O => by
        refine ⟨O.out, O.lev, by rw [hne l (hli hl)]; exact O.lev', .inl ?_⟩
        rw [hne l (hli hl)]
        rcases O.way with a | ⟨a, -⟩
        · exact a
        · linarith [(hw b l hl).1]
      refine ⟨fun g hg => ?_, ⟨b₀, l₀, hl₀, old' _ _ hl₀ O⟩, fun b l hl => ?_⟩
      · by_cases hj : g = i
        · subst hj; exact ⟨z1, z2, (H.flat g hg).2.2⟩
        · rw [hne g hj]; exact H.flat g hg
      · rcases H.all b l hl with O | N
        · exact .inl (old' b l hl O)
        · right
          obtain ⟨p, p'⟩ := hw b l hl
          cases N with
          | hold a a1 a2 => exact .hold a a1 (by rw [hne l (hli hl)]; exact a2)
          | near a => linarith
          | far a => linarith
          | deep a => exact absurd p a
          | rest _ _ a => linarith
  · have hfo : ∀ g, Inner n (x g).1 → y' g = y g := fun g hg => hne g fun h' => inner_not_lead (h' ▸ hg) hI
    have N : New (palette col).card h x y b i := (H.all b i hI).resolve_left fun O' => by
      have := O'.out
      rcases O'.way with a | ⟨a, a1, -⟩
      · rw [hi] at a; linarith
      · rw [hi] at a1; linarith
    obtain ⟨N', hst⟩ := new_look hn hc H.flat hI hl₀ hl₀i.symm O.out O.lev hfo hi N hL
    have old' : ∀ b' l, Leads x b' l → Old h x y b' l → Old h x y' b' l := fun b' l hl O' => by
      by_cases hli : l = i
      · subst hli
        exfalso
        have := O'.out
        rcases O'.way with a | ⟨a, a1, -⟩
        · rw [hi] at a; linarith
        · rw [hi] at a1; linarith
      refine ⟨O'.out, O'.lev, by rw [hne l hli]; exact O'.lev', ?_⟩
      rw [hne l hli]
      refine O'.way.imp id fun ⟨a, a1, hQ⟩ => ⟨a, a1, fun g hg => by rw [hfo g hg]; exact hQ.1 g hg, fun c j hj hoj => ?_⟩
      by_cases hji : j = i
      · subst hji
        have hb' : b' ≠ b := fun h' => by subst h'; exact hli (SevenSpan.lead_one hn hc hl hI)
        have hb₀ : b₀ ≠ b := fun h' => by subst h'; exact hl₀i (SevenSpan.lead_one hn hc hl₀ hI)
        obtain rfl := base_third hI.1 hl.1 hl₀.1 hb' hb₀
        obtain rfl := SevenSpan.lead_one hn hc hl hl₀
        obtain rfl := wide_unique hn hj.1 hI.1 hj.2 hI.2
        rw [hst hoj a]
      · rw [hne j hji]; exact hQ.2 c j hj hoj
    refine ⟨fun g hg => by rw [hfo g hg]; exact H.flat g hg, ⟨b₀, l₀, hl₀, old' _ _ hl₀ O⟩, fun b' l hl => ?_⟩
    by_cases hli : l = i
    · subst hli
      obtain rfl := wide_unique hn hl.1 hI.1 hl.2 hI.2
      exact .inr N'
    · exact (H.all b' l hl).imp (old' b' l hl) fun N => N.congr (hne l hli) hfo

/-- **A *Look* in the second stage**: the stage goes on. -/
theorem Second.look {b' : ℝ} {l' : Fin n} (H : Second h x y b b' l l') (hn : 5 ≤ n) (hc : Cells x e) (hi : y i = x i)
    (hne : ∀ j, j ≠ i → y' j = y j) (hL : SevenTrueBreaks.Sees col x i (y' i))
    (ht : ∀ c j, Leads x c j → (c = b ∧ j = l) ∨ (c = b' ∧ j = l')) : Second h x y' b b' l l' := by
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have hll : l ≠ l' := fun h' => by
    subst h'
    obtain rfl := wide_unique hn H.lead.1 H.lead'.1 H.lead.2 H.lead'.2
    linarith [H.at_, H.near]
  have stay : y' i = x i → Second h x y' b b' l l' := fun e => by
    have : y' = y := funext fun j => by
      by_cases hj : j = i
      · subst hj; rw [e, hi]
      · exact hne j hj
    rw [this]; exact H
  have noW : ¬ ∃ h', WaitAt n (Finset.univ.image x) h' := fun ⟨h', hW⟩ => by
    have := (((SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hW).1 b' l' H.lead').1
    linarith [H.near]
  -- no homecoming, no sound view
  have noH : ∀ H', ¬ ∀ c j, Leads x c j → (0 ≤ offs c (x j).1 ∧ offs c (x j).1 ≤ 2 / 5) ∧ (x j).2 = H' + offs c (x j).1 / 4 :=
    fun H' h2 => by
      have p := (h2 b l H.lead).2
      have q := (h2 b' l' H.lead').2
      rw [H.lev, H.at_] at p
      rw [H.lev'] at q
      linarith [H.near]
  have noS : ¬ ∀ c j, Leads x c j → Near (x j).1 c := fun hs => by
    have := (offs_le b _).trans_lt (hs b l H.lead)
    linarith [H.at_]
  have wl : ∀ {w}, (∃ g, Inner n (x g).1 ∧ (x g).2 = w) → h - 1 / 10 ≤ w ∧ w ≤ h := fun ⟨g, hg, hw⟩ => by
    obtain ⟨a, a1, a2⟩ := H.flat g hg
    rw [← hw]; exact ⟨a.trans a1, a2⟩
  rcases SevenSpan.lead_or x i with hI | ⟨c, hI⟩
  · exact stay (foll_still H.lead H.at_.ge hI hL noW)
  rcases ht c i hI with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases look_all hn hc hI hL with ⟨H', h2, -⟩ | e | hs | ⟨w, hg, t, β, b0, b1, hz, -, hG⟩
    · exact absurd h2 (noH H')
    · exact stay e
    · exact absurd hs noS
    obtain ⟨w1, w2⟩ := wl hg
    rcases hG with ⟨-, ⟨b₁, j, hb₁, hj, hoj, -⟩ | rfl | ⟨k1, -⟩⟩ | ⟨h5, -⟩
    · rcases ht b₁ j hj with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hb₁
      · linarith [H.near]
    · exact stay (by rw [hz]; exact mix_self _ _)
    · linarith [H.lev]
    · exact absurd H.at_ h5
  · rcases look_all hn hc hI hL with ⟨H', h2, -⟩ | e | hs | ⟨w, hg, t, β, b0, b1, hz, -, hG⟩
    · exact absurd h2 (noH H')
    · exact stay e
    · exact absurd hs noS
    obtain ⟨w1, w2⟩ := wl hg
    rcases hG with ⟨h5, -⟩ | ⟨-, ⟨k1, -⟩ | ⟨-, k1, -⟩ | ⟨k1, k2⟩⟩
    · linarith [H.near]
    · linarith [H.lev']
    · linarith [H.lev']
    · have e1 : (y' i).1 = (x i).1 := by rw [hz]; unfold partWay; simp only [k1]; ring
      have e2 : (y' i).2 ≤ h := by
        have : (y' i).2 = (x i).2 + β * (t.2 - (x i).2) := by rw [hz]; rfl
        rw [this]; exact Settle.mix_le b0 b1 H.lev'.le (k2.trans H.lev'.le)
      refine ⟨fun g hg => ?_, H.lead, H.lead', H.at_, H.lev, by rw [hne l hll]; exact H.go, H.near, by rw [e1]; exact H.near,
        H.lev', e2⟩
      rw [hne g fun h' => inner_not_lead (h' ▸ hg) hI]; exact H.flat g hg

/-! ### The first level row, and settled states -/

/-- **On the first level row** the first stage begins, or the first phase is over at once. -/
theorem first_or (hf : ∀ j, (x j).2 = h) (hg : ∀ j, (y j).2 = h) (hQ : ∀ g, Inner n (x g).1 → y g = x g) (K : Kept x y)
    (hs : ∀ b l, Leads x b l → ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (y l).1 = b + s * ((x l).1 - b)) :
    First κ h x y ∨ Ready κ h x y := by
  have hq : Quiet x y := ⟨hQ, fun _ l _ _ => (hg l).trans (hf l).symm⟩
  have hF : Flat h x y := fun g _ => by rw [hf g, hg g]; exact ⟨by linarith, le_rfl, le_rfl⟩
  have all : ∀ b l, Leads x b l → Old h x y b l ∨ New κ h x y b l := by
    intro b l hl
    obtain ⟨s, s0, s1, e⟩ := hs b l hl
    have eo : offs b (y l).1 = s * offs b (x l).1 := by rw [e, SevenSpan.offs_scale s0]
    have le : (y l).2 ≤ (x l).2 := by rw [hf l, hg l]
    rcases lt_or_ge (offs b (x l).1) (2 / 5) with h1 | h1
    · refine .inr (.near h1 ?_ (hf l).le le)
      rw [eo]
      rcases le_total 0 (offs b (x l).1) with h2 | h2 <;> nlinarith
    · rcases lt_trichotomy (offs b (y l).1) (2 / 5) with h2 | h2 | h2
      · exact .inl ⟨h1, hf l, hg l, .inl h2⟩
      · rcases h1.lt_or_eq with h1 | h1
        · exact .inl ⟨h1.le, hf l, hg l, .inr ⟨h1, h2, hq⟩⟩
        · have : s = 1 := by rw [eo, ← h1] at h2; linarith
          exact .inr (.hold h1.symm (hf l) (.inl (Prod.ext (by rw [e, this]; ring) ((hg l).trans (hf l).symm))))
      · exact .inr (.far (by rw [eo] at h2; nlinarith) h2 (hf l).le le)
  by_cases hO : ∃ b l, Leads x b l ∧ Old h x y b l
  · exact .inl ⟨hF, hO, all⟩
  · exact .inr (exit_quiet hF K (fun b l hl => (all b l hl).resolve_left fun O => hO ⟨b, l, hl, O⟩) hq)

/-- **No state of the first stage is settled.** -/
theorem First.not_settled (H : First κ h x y) : ¬ Settled x y := fun hS => by
  obtain ⟨b, l, hl, O⟩ := H.old
  obtain ⟨⟨a, a'⟩, -⟩ := hS b l hl
  rcases O.way with h | ⟨h, -⟩ <;> linarith

/-- **No state of the second stage is settled.** -/
theorem Second.not_settled {b' : ℝ} {l' : Fin n} (H : Second h x y b b' l l') : ¬ Settled x y := fun hS => by
  linarith [(hS b' l' H.lead').1.1, H.near]

end states

/-! ## The first level row of a run -/

section row

variable {n : ℕ} {p g : Fin n → P} {α c : ℝ}

/-- **On a row that is a frame the equidistant places are the columns**: `row_places` of `Async/ThreeEarly.lean`, with the
column of each robot. -/
theorem place_column (hn : 5 ≤ n) (hα : 0 < α) {e : Fin n ≃ Fin n}
    (he : ∀ i, FCol n (e i) (fold n ((p i 0 - c) / α))) {L R : ℝ} {k : Fin n ≃ Fin n}
    (h : Two.OnRow p g L R k) (i : Fin n) : (Two.place n L R (k i) - c) / α = ((k i : ℕ) : ℝ) - half n := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  choose j hjn hj using fun i => cell_centre hn (e i).isLt (he i)
  have mono : ∀ a b, k a < k b → j a < j b := by
    intro a b hab
    have hp := (h.ord a b hab).1
    have hne : (e a : ℕ) ≠ e b := fun h' => by
      rw [e.injective (Fin.ext h')] at hab; exact lt_irrefl _ hab
    have := cell_lt hn (e a).isLt (e b).isLt hne (he a) (hj a) (he b) (hj b)
      (div_lt_div_of_pos_right (by linarith) hα)
    have : (j a : ℝ) < j b := by linarith
    exact_mod_cast this
  let f : Fin n → Fin n := fun m => ⟨j (k.symm m), hjn _⟩
  have hm : StrictMono f := fun a b hab => by
    rw [Fin.lt_def]
    exact mono _ _ (by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have hid : f = id := by
    refine (hm.range_inj_of_wellFoundedLT strictMono_id).1 ?_
    rw [Set.range_id, Set.range_eq_univ]
    exact Finite.surjective_of_injective hm.injective
  have hjk : ∀ a, j a = k a := fun a => by
    have := congrArg Fin.val (congrFun hid (k a))
    simpa [f] using this
  have ends : ∀ a, 1 < |((k a : ℕ) : ℝ) - half n| → p a 0 = c + α * (((k a : ℕ) : ℝ) - half n) := by
    intro a ha
    have h1 := hj a
    rw [hjk a] at h1
    have := cell_exact hn (e a).isLt (he a) h1 ha
    rw [div_eq_iff hα.ne'] at this
    linarith
  have h0 : ((k (k.symm ⟨0, by omega⟩) : Fin n) : ℕ) = 0 := by rw [Equiv.apply_symm_apply]
  have h1 : ((k (k.symm ⟨n - 1, by omega⟩) : Fin n) : ℕ) = n - 1 := by rw [Equiv.apply_symm_apply]
  have c1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have eL := ends _ (by rw [h0, hh, lt_abs]; right; push_cast; linarith)
  have eR := ends _ (by rw [h1, c1, hh, lt_abs]; left; linarith)
  rw [h.left _ h0, h0] at eL
  rw [h.right _ h1, h1, c1] at eR
  rw [div_eq_iff hα.ne', eL, eR, hh]
  unfold Two.place
  have : (n : ℝ) - 1 ≠ 0 := by linarith
  push_cast
  field_simp
  ring

/-- **An old target of a leader is between its place and its base**, for odd and even `n`. -/
theorem row_way (hn : 5 ≤ n) (hF : Framed α c p g) (hR : RowPhase p g) {b : ℝ} {l : Fin n} (hl : Leads (shape n α c p) b l) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (shape n α c g l).1 = b + s * ((shape n α c p l).1 - b) := by
  obtain ⟨hα, e, he⟩ := hF
  obtain ⟨L, R, k, h⟩ := hR
  have hc : Cells (shape n α c p) e := fun j => (he j).1
  have hpl := row_places hn hα (fun i => (he i).1) h l
  obtain ⟨hb, hbe⟩ := (Settle.lead_iff hn hc).1 hl
  have hcen : fold n ((Two.place n L R (k l) - c) / α) = b := by
    have hw : Wide (fold n ((Two.place n L R (k l) - c) / α)) b := by
      rcases hpl with ⟨-, hw⟩ | ⟨hw, -⟩
      · rw [hbe]; exact hw
      · exact absurd (hbe ▸ hb) hw
    rw [place_column hn hα (fun i => (he i).1) h l] at hw ⊢
    exact lead_centre hn hb hw
  have f1 := Six.Service.fold_sub hn (e l).isLt hpl (he l).1
  have f2 := Six.Service.fold_sub hn (e l).isLt hpl (he l).2
  rw [hcen, ← sub_div, sub_sub_sub_cancel_right] at f1 f2
  change (shape n α c p l).1 - b = _ at f1
  change (shape n α c g l).1 - b = _ at f2
  have hw := h.way l
  obtain ⟨m, hm⟩ : ∃ m, m = Two.place n L R (k l) := ⟨_, rfl⟩
  rw [← hm] at f1 f2 hw
  have key : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ g l 0 - m = s * (p l 0 - m) := by
    rcases hw with ⟨a, a'⟩ | ⟨a, a'⟩
    · rcases (a.trans a').lt_or_eq with h' | h'
      · refine ⟨(m - g l 0) / (m - p l 0), div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith), ?_⟩
        have : m - p l 0 ≠ 0 := by linarith
        field_simp
        ring
      · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · rcases (a.trans a').lt_or_eq with h' | h'
      · refine ⟨(g l 0 - m) / (p l 0 - m), div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith), ?_⟩
        have : p l 0 - m ≠ 0 := by linarith
        field_simp
      · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  obtain ⟨s, s0, s1, hs⟩ := key
  exact ⟨s, s0, s1, by rw [f1, ← mul_div_assoc, ← hs, ← f2]; ring⟩

/-- **The state at the first level row**: the first stage, or the end of the first phase. -/
theorem row_first {κ : ℕ} (hn : 5 ≤ n) (hF : Framed α c p g) (hR : RowPhase p g) :
    ∃ h, First κ h (shape n α c p) (shape n α c g) ∨ Ready κ h (shape n α c p) (shape n α c g) := by
  obtain ⟨L, R, k, H⟩ := id hR
  obtain ⟨hα, e, he⟩ := id hF
  have flat : ∀ l, (shape n α c g l).2 = (shape n α c p l).2 := fun l => by
    show (g l 1 - 0) / α = (p l 1 - 0) / α
    rw [H.flat l]
  have hr : ∀ j, (shape n α c p j).2 = (shape n α c p ⟨0, by omega⟩).2 := fun j => by
    show (p j 1 - 0) / α = (p _ 1 - 0) / α
    rw [H.row j ⟨0, by omega⟩]
  refine ⟨(shape n α c p ⟨0, by omega⟩).2, first_or hr (fun j => (flat j).trans (hr j)) (fun f hf => Prod.ext ?_ (flat f))
    (SevenOverFirm.kept_of_row hn hF hR) fun b l hl => row_way hn hF hR hl⟩
  rw [Settle.inner_at hn (x := shape n α c p) (e := e) (fun j => (he j).1) hf]
  have := Settle.same_inner hn (x := shape n α c p) (x' := shape n α c g) (e := e) (fun j => (he j).1) (fun j => (he j).2) hf
  exact Settle.inner_at hn (x := shape n α c g) (e := e) (fun j => (he j).2) this

end row

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c h : ℝ}

/-- **The first phase, no hypothesis on the run**: after the first level row the run is in the first or in the second stage, or
at some time since then every leader was `Fine` and no follower had a higher target. -/
theorem phases (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s : ℕ}
    (F0 : Framed α c (r.posAt s) (aimAt r s)) (hR : RowPhase (r.posAt s) (aimAt r s)) : ∃ h, ∀ t ≥ s,
      (First (palette w.1.col).card h (plc r α c t) (tgt r α c t) ∨
        ∃ b b' l l', Second h (plc r α c t) (tgt r α c t) b b' l l') ∨
      ∃ T, s ≤ T ∧ T ≤ t ∧ Ready (palette w.1.col).card h (plc r α c T) (tgt r α c T) := by
  obtain ⟨h, h0⟩ := row_first (κ := (palette w.1.col).card) hn F0 hR
  refine ⟨h, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact h0.imp .inl fun h => ⟨s, le_rfl, le_rfl, h⟩
  | succ t ht ih =>
    have hFr := p2_frame δ hδ w r hr hn h2 α c s F0 t ht
    have K := SevenOverFirm.kept_run hδ hr hn h2 hFr
    obtain ⟨-, e, he⟩ := id hFr
    have hc : Cells (plc r α c t) e := fun j => (he j).1
    have hc' := SevenSpan.cells_succ hr hn hFr he
    have ready : Ready (palette w.1.col).card h (plc r α c (t + 1)) (tgt r α c (t + 1)) →
        ∃ T, s ≤ T ∧ T ≤ t + 1 ∧ Ready (palette w.1.col).card h (plc r α c T) (tgt r α c T) :=
      fun h => ⟨t + 1, by omega, le_rfl, h⟩
    -- there are at most two leaders
    have third : ∀ {b b' l l'}, Second h (plc r α c t) (tgt r α c t) b b' l l' →
        ∀ a j, Leads (plc r α c t) a j → (a = b ∧ j = l) ∨ (a = b' ∧ j = l') := by
      intro b b' l l' H a j hj
      have hbb : b' ≠ b := fun h' => by
        subst h'
        obtain rfl := SevenSpan.lead_one hn hc H.lead H.lead'
        linarith [H.at_, H.near]
      by_cases ha : a = b
      · subst ha; exact .inl ⟨rfl, SevenSpan.lead_one hn hc hj H.lead⟩
      · obtain rfl := base_third H.lead.1 hj.1 H.lead'.1 ha hbb
        exact .inr ⟨rfl, SevenSpan.lead_one hn hc hj H.lead'⟩
    rcases ih with ih | ⟨T, h3, h4, h5⟩
    swap
    · exact .inr ⟨T, h3, by omega, h5⟩
    rcases SevenTrueBreaks.run_sees hr hn h2 hFr with ⟨hx, hy⟩ | ⟨i, β, b0, b1, hx, hj, hy⟩ | ⟨i, hi, hx, hy, hL⟩
    · rw [hx, hy]; exact .inl ih
    · have M : Move (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) e i β := ⟨hn, hc, hc', b0, b1, hx, hj⟩
      rcases ih with H | ⟨b, b', l, l', H⟩
      · rcases H.move K M with H | H | H
        · exact .inl (.inl (by rw [hy]; exact H))
        · exact .inl (.inr (by rw [hy]; exact H))
        · exact .inr (ready (by rw [hy]; exact H))
      · rcases H.move (κ := (palette w.1.col).card) K M (third H) with H | H
        · exact .inl (.inr ⟨b, b', l, l', by rw [hy]; exact H⟩)
        · exact .inr (ready (by rw [hy]; exact H))
    · rcases ih with H | ⟨b, b', l, l', H⟩
      · exact .inl (.inl (by rw [hx]; exact H.look hn hc hi hy hL))
      · exact .inl (.inr ⟨b, b', l, l', by rw [hx]; exact H.look hn hc hi hy hL (third H)⟩)

/-- Between the times `T` and `t` no state is clean and no break is complete. -/
def Before (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (T t : ℕ) : Prop :=
  ∀ s, T ≤ s → s ≤ t → ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s

/-- **`SevenTrueBreaks.fine_run` from a time `T` inside a run**, for any history `S` of the leaders on their way out that is
kept, begins at a *Look* with a follower more than `3/4` below, and gives `Low` while all leaders are on their columns. -/
theorem fine_from (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hFr : ∀ t ≥ T, Framed α c (r.posAt t) (aimAt r t)) (hT : Ready (palette w.1.col).card h (plc r α c T) (tgt r α c T))
    {S : ℕ → ℝ → Fin w.1.n → Prop}
    (keep : ∀ t ≥ T, Before r α c T t → ∀ b l, Leads (plc r α c t) b l → S t b l → tgt r α c (t + 1) l = tgt r α c t l →
      (plc r α c (t + 1) l).2 = (plc r α c t l).2 → offs b (plc r α c (t + 1) l).1 < 2 / 5 → S (t + 1) b l)
    (start : ∀ t ≥ T, Before r α c T t → ∀ b l, Leads (plc r α c t) b l → tgt r α c t l = plc r α c t l →
      offs b (plc r α c t l).1 < 2 / 5 → (∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 < (plc r α c t l).2 - 3 / 4) →
      plc r α c (t + 1) = plc r α c t → S (t + 1) b l)
    (low : ∀ t ≥ T, Before r α c T t → (∀ b l, Leads (plc r α c t) b l → (plc r α c t l).1 = b) → ∀ b l,
      Leads (plc r α c t) b l → S t b l → 2 / 5 ≤ offs b (tgt r α c t l).1 → (tgt r α c t l).2 = (plc r α c t l).2 →
        Low (plc r α c t l).2 (plc r α c t) (tgt r α c t)) : ∀ t ≥ T,
      (∀ s, T ≤ s → s ≤ t → ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) →
      (∀ s, T ≤ s → s < t → ¬ SevenSpan.Complete r α c s) →
      (∀ b l, Leads (plc r α c t) b l → Fine (palette w.1.col).card (S t b l) (plc r α c t) (tgt r α c t) b l) ∧
        SevenTrueBreaks.Range (palette w.1.col).card (plc r α c t) (tgt r α c t) := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro _ _
    refine ⟨fun b l hl => hT.fine b l hl _, fun g hg => ?_⟩
    obtain ⟨a, a1, a2⟩ := hT.flat g hg
    constructor <;> linarith
  | succ t ht ih =>
    intro hC hW
    obtain ⟨hI, hR⟩ := ih (fun s h1 h3 => hC s h1 (by omega)) fun s h1 h3 => hW s h1 (by omega)
    have good : Before r α c T t := fun s h1 h3 => ⟨hC s h1 (by omega), hW s h1 (by omega)⟩
    obtain ⟨-, e, he⟩ := id (hFr t ht)
    have hc : Cells (plc r α c t) e := fun j => (he j).1
    rcases SevenTrueBreaks.run_sees hr hn h2 (hFr t ht) with ⟨hx, hy⟩ | ⟨i, β, b0, b1, hx, hj, hy⟩ | ⟨i, hi, hx, hy, hL⟩
    · have M : Move (plc r α c t) (tgt r α c t) (plc r α c t) e (e.symm ⟨0, by omega⟩) 0 :=
        ⟨hn, hc, hc, le_rfl, zero_le_one, by unfold partWay; simp only [zero_mul, add_zero], fun _ _ => rfl⟩
      have k := keep t ht good
      rw [hx, hy] at k ⊢
      exact ⟨fun b l hl => M.fine (hI b l hl) fun hS h ho => k b l hl hS rfl h ho, hR⟩
    · have M : Move (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) e i β :=
        ⟨hn, hc, SevenSpan.cells_succ hr hn (hFr t ht) he, b0, b1, hx, hj⟩
      refine ⟨fun b l hl => ?_, by rw [hy]; exact M.range hR⟩
      have hl' := M.lead hl
      have := M.fine (S' := S (t + 1) b l) (hI b l hl') fun hS h ho => keep t ht good b l hl' hS (by rw [hy]) h ho
      rwa [← hy] at this
    · have T' : Turn w.1.col (plc r α c t) (tgt r α c t) (tgt r α c (t + 1)) e i :=
        ⟨hn, hc, hi, hy, hL, hW t ht (by omega)⟩
      have good' : Before r α c T (t + 1) := fun s h1 h3 => ⟨hC s h1 h3, by
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h3) with h | rfl
        · exact hW s h1 h
        · have := hW t ht (by omega)
          unfold SevenSpan.Complete at this ⊢
          rwa [hx]⟩
      have k := keep t ht good
      have k' := low (t + 1) (by omega) good'
      have k2 := start t ht good
      rw [hx] at k k' k2 ⊢
      -- an old history needs the premise that the leader is nearer than `2/5`
      have kp : ∀ b l, Leads (plc r α c t) b l → offs b (plc r α c t l).1 < 2 / 5 → S t b l →
          tgt r α c (t + 1) l = tgt r α c t l → S (t + 1) b l := fun b l hl ho hS h => k b l hl hS h rfl ho
      refine ⟨fun b l hl => ?_, T'.range hR⟩
      -- the history counts only for a leader on its way out
      have hI' : ∀ b l, Leads (plc r α c t) b l →
          Fine (palette w.1.col).card (S t b l ∧ offs b (plc r α c t l).1 < 2 / 5) (plc r α c t) (tgt r α c t) b l := by
        intro b l hl
        cases hI b l hl with
        | wait a a1 a2 a3 a4 => exact .wait a a1 a2 a3 a4
        | down a a1 a2 a3 => exact .down a a1 a2 a3
        | out a s a1 a2 a3 => exact .out a s a1 a2 a3
        | home a s a1 a3 => exact .home a s a1 a3
        | above a s a1 a2 a3 => exact .above a s a1 a2 a3
        | near a a1 => exact .near a a1
        | far a s a1 => exact .far a s a1
        | way a s a1 a2 a3 a4 => exact .way a s a1 a2 ⟨a3, a⟩ a4
        | deep a s a1 a2 a3 => exact .deep a s a1 a2 a3
      rcases SevenSpan.lead_or (plc r α c t) i with hi' | ⟨b₁, hi'⟩
      · exact T'.fine_foll hi' hl (hI' b l hl) (fun hS h => kp b l hl hS.2 hS.1 h) fun hb hS h1 h2' => k' hb b l hl hS h1 h2'
      · by_cases hli : l = i
        · subst hli
          exact T'.fine_own hl (fun b l hl => ⟨_, hI b l hl⟩) hR fun ho hlow => k2 b l hl hi ho hlow rfl
        · exact T'.fine_other hi' hl hli (hI' b l hl) fun hS h => kp b l hl hS.2 hS.1 h

/-- **The followers' last height from a time `T` on**, if every leader is `Fine` until the first complete break after `T`. -/
theorem last_from (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hFr : ∀ t ≥ T, Framed α c (r.posAt t) (aimAt r t))
    (hF : ∀ t ≥ T, (∀ s, T ≤ s → s ≤ t → ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) →
      (∀ s, T ≤ s → s < t → ¬ SevenSpan.Complete r α c s) → ∀ b l, Leads (plc r α c t) b l →
        ∃ S, Fine (palette w.1.col).card S (plc r α c t) (tgt r α c t) b l) {t : ℕ} (ht : T ≤ t) : LastAt r α c t := by
  intro hS μ h0 hμ f hi h
  have hC := SevenOverFirm.settled_not_clean hδ hr hn h2 (hFr t ht) hS
  by_cases hW : ∃ s, T ≤ s ∧ s < t ∧ SevenSpan.Complete r α c s
  · obtain ⟨h1, h3, h4⟩ := Nat.find_spec hW
    obtain ⟨-, e, he⟩ := id (hFr _ h1)
    obtain ⟨v, hv⟩ := h4
    have hV := SevenTrueBreaks.fine_rest hn (e := e) (fun j => (he j).1)
      (hF _ h1 (fun s _ hs => hC s (by omega)) fun s hs hs' hs2 => Nat.find_min hW hs' ⟨hs, by omega, hs2⟩) hv
    have calm : ∀ u ≥ Nat.find hW, u ≤ t → Calm (v - 1 / 10) (plc r α c u) (tgt r α c u) := fun u hu => by
      induction u, hu using Nat.le_induction with
      | base => exact fun _ => .inl hV
      | succ u hu ih =>
        intro hut
        exact (SevenSpan.calm_succ hr hn h2 (hFr u (by omega)) (ih (by omega)) (hC u (by omega))).1
    exact SevenOverFirm.calm_last (calm t h3.le le_rfl) h0 hμ hi h
  · push Not at hW
    exact SevenOverFirm.fine_last (hF t ht (fun s _ hs => hC s hs) hW) hS h0 hμ hi h

/-! ### Odd `n`: no hypothesis -/

/-- **The history of the leader for odd `n`**: if it is on the middle column with a target at `2/5` or beyond, the followers are
`Lowly` (task 7179) under its height. -/
def Held (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (t : ℕ) (b : ℝ) (l : Fin w.1.n) :
    Prop := (plc r α c t l).1 = b → 2 / 5 ≤ offs b (tgt r α c t l).1 →
  SevenManyLooks.Lowly (SevenManyLooks.Out e) (SevenManyLooks.Apart e) (fun j => rk (palette w.1.col) (w.1.col j))
    (palette w.1.col).card (plc r α c t l).2 (fun j => (plc r α c t j).2) (fun j => (tgt r α c t j).2)

/-- **`fine_from` for odd `n`, without a hypothesis**: `SevenManyLooks.fine_odd` from a time inside a run. -/
theorem fine_late (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ} (hFr : ∀ t ≥ T, Framed α c (r.posAt t) (aimAt r t))
    (hT : Ready (palette w.1.col).card h (plc r α c T) (tgt r α c T)) : ∀ t ≥ T,
      (∀ s, T ≤ s → s ≤ t → ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) →
      (∀ s, T ≤ s → s < t → ¬ SevenSpan.Complete r α c s) → ∀ b l, Leads (plc r α c t) b l →
        ∃ S, Fine (palette w.1.col).card S (plc r α c t) (tgt r α c t) b l := by
  obtain ⟨hα, e, he⟩ := id (hFr T le_rfl)
  have hst : ∀ t ≥ T, SevenNoClimb.Stay r α c e t := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => exact ⟨hα, he⟩
    | succ t ht ih => exact SevenNoClimb.stay_succ hr hn ih (hFr (t + 1) (by omega))
  have hc : ∀ t ≥ T, Cells (plc r α c t) e := fun t ht j => ((hst t ht).2 j).1
  have C := SevenManyLooks.crew hn ho w.2.2.2 h2 e
  have hO := fun t ht => SevenManyLooks.out_iff hn ho (hc t ht)
  have pre : ∀ t ≥ T, (∀ s, T ≤ s → s < t → ¬ SevenSpan.Complete r α c s) →
      (∀ j, SevenManyLooks.Out e j → (tgt r α c t j).2 ≤ (plc r α c t j).2 + 1 / 4) ∧
      SevenManyLooks.Rising (SevenManyLooks.Out e) (SevenManyLooks.Apart e) (fun j => rk (palette w.1.col) (w.1.col j))
        (palette w.1.col).card (fun j => (plc r α c t j).2) (fun j => (tgt r α c t j).2) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have le : ∀ j, SevenManyLooks.Out e j → (tgt r α c T j).2 ≤ (plc r α c T j).2 := fun j hj =>
        (hT.flat j ((hO T le_rfl j).1 hj)).2.1
      exact ⟨fun j hj => by linarith [le j hj], fun g hg h => absurd h (not_lt.2 (le g hg))⟩
    | succ t ht ih =>
      intro hW
      obtain ⟨i1, i2⟩ := ih fun s h1 h3 => hW s h1 (by omega)
      have E := SevenManyLooks.run_ev (q := False) hr hn ho h2 (hFr t ht) (hst t ht) (hW t ht (by omega)) False.elim
      exact ⟨SevenManyLooks.short_step E i1, SevenManyLooks.rising_step C E i1 i2⟩
  -- with the leader on the middle column all leaders are on their columns
  have quiet : ∀ t ≥ T, ∀ {b l}, Leads (plc r α c t) b l → (plc r α c t l).1 = b →
      ∀ b' l', Leads (plc r α c t) b' l' → (plc r α c t l').1 = b' := fun t ht b l hl hb b' l' hl' => by
    obtain rfl := (base_odd ho).1 hl.1
    obtain rfl := (base_odd ho).1 hl'.1
    obtain rfl := SevenSpan.lead_one hn (hc t ht) hl' hl
    exact hb
  intro t ht h1 h3 b l hl
  refine ⟨_, (fine_from hr hn h2 hFr hT (S := Held r α c e) ?_ ?_ ?_ t ht h1 h3).1 b l hl⟩
  · -- it is kept
    intro t ht hB b l hl hS hy hx _ z o
    rw [hy] at o
    have z' : (plc r α c t l).1 = b := by
      rcases SevenTrueBreaks.run_sees hr hn h2 (hFr t ht) with ⟨hx', -⟩ | ⟨i, β, b0, b1, hx', hj, -⟩ | ⟨i, -, hx', -, -⟩
      · rw [hx'] at z; exact z
      · by_cases hli : l = i
        swap
        · rw [hj l hli] at z; exact z
        subst hli
        obtain rfl := (base_odd ho).1 hl.1
        have sd := SevenOverFirm.side_run hδ hr hn h2 (hFr t ht) hl
        have e1 : (plc r α c (t + 1) l).1 = (plc r α c t l).1 + β * ((tgt r α c t l).1 - (plc r α c t l).1) := by rw [hx']; rfl
        rw [z] at e1
        obtain ⟨u, hu⟩ : ∃ u, u = (plc r α c t l).1 := ⟨_, rfl⟩
        obtain ⟨v, hv⟩ : ∃ v, v = (tgt r α c t l).1 := ⟨_, rfl⟩
        rw [← hu, ← hv] at e1 sd
        rw [← hv] at o
        rw [← hu]
        have v0 : v ≠ 0 := fun h' => by rw [h', SevenOver.offs_self] at o; norm_num at o
        have vv : 0 < v * v := mul_self_pos.2 v0
        have e2 : β * (v * v) = -((1 - β) * (u * v)) := by linear_combination (-v) * e1
        have e3 : β * (v * v) ≤ 0 := by rw [e2]; linarith [mul_nonneg (sub_nonneg.2 b1) sd]
        have e4 : β = 0 := le_antisymm (by by_contra hh; linarith [mul_pos (not_le.1 hh) vv]) b0
        rw [e4] at e1; linarith
      · rw [hx'] at z; exact z
    have hW := (hB t ht le_rfl).2
    have E := SevenManyLooks.run_ev (q := True) hr hn ho h2 (hFr t ht) (hst t ht) hW fun _ => quiet t ht hl z'
    rw [hx]
    exact SevenManyLooks.lowly_step C E (pre t ht fun s h1 h3 => (hB s h1 h3.le).2).1 (hS z' o)
  · -- it begins at a *Look*
    intro t ht hB b l hl _ _ ⟨g, hg, hlt⟩ hx z _
    have hW := (hB t ht le_rfl).2
    have z' : (plc r α c t l).1 = b := by rw [hx] at z; exact z
    have E := SevenManyLooks.run_ev (q := True) hr hn ho h2 (hFr t ht) (hst t ht) hW fun _ => quiet t ht hl z'
    obtain ⟨p1, p2⟩ := pre t ht fun s h1 h3 => (hB s h1 h3.le).2
    have := SevenManyLooks.lowly_step C E p1 (SevenManyLooks.lowly_of C p1 p2 ((hO t ht g).2 hg) hlt)
    rw [show (plc r α c (t + 1) l).2 = (plc r α c t l).2 by rw [hx]]
    exact this
  · intro t ht _ hb b l hl hS o _
    obtain ⟨g, hg, j, -, -, P⟩ := hS (hb b l hl) o
    obtain ⟨p1, p2⟩ := P.low
    exact ⟨g, (hO t ht g).1 hg, by linarith, by linarith⟩

/-! ### Even `n`: the shifted form of `NoClimb` -/

/-- `SevenTrueBreaks.Since` with a *Look* not before the time `T`. -/
def SinceFrom (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (T : ℕ) (b : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ s < t, T ≤ s ∧ tgt r α c s l = plc r α c s l ∧ offs b (plc r α c s l).1 < 2 / 5 ∧
    (∃ g, Inner w.1.n (plc r α c s g).1 ∧ (plc r α c s g).2 < (plc r α c s l).2 - 3 / 4) ∧
    ∀ u, s < u → u ≤ t → tgt r α c u l = tgt r α c t l ∧ (plc r α c u l).2 = (plc r α c s l).2 ∧
      offs b (plc r α c u l).1 < 2 / 5

end runs

/-- **The last part**, PROVED (`SevenEvenClimb.lateClimb`): `NoClimb` for even `n` from a time `T` inside a run whose start is
no frame, at which `Ready`
holds: every leader is `Fine`, and the followers are at most `1/10` below one height with no higher target. -/
def LateClimb : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → ¬ Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  (∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image w.1.start)) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c T h, Framed α c (r.posAt T) (aimAt r T) → Ready (palette w.1.col).card h (plc r α c T) (tgt r α c T) →
  ∀ t ≥ T, Before r α c T t → (∀ b l, Leads (plc r α c t) b l → (plc r α c t l).1 = b) →
    ∀ b l, Leads (plc r α c t) b l → 2 / 5 ≤ offs b (tgt r α c t l).1 →
      (tgt r α c t l).2 = (plc r α c t l).2 → SinceFrom r α c T b l t →
        Low (plc r α c t l).2 (plc r α c t) (tgt r α c t)

section results

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c h : ℝ}

/-- `fine_from` for even `n`, from `LateClimb`. -/
theorem fine_even (hL : LateClimb) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hs : ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image w.1.start)) {T : ℕ}
    (hFr : ∀ t ≥ T, Framed α c (r.posAt t) (aimAt r t))
    (hT : Ready (palette w.1.col).card h (plc r α c T) (tgt r α c T)) : ∀ t ≥ T,
      (∀ s, T ≤ s → s ≤ t → ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) →
      (∀ s, T ≤ s → s < t → ¬ SevenSpan.Complete r α c s) → ∀ b l, Leads (plc r α c t) b l →
        ∃ S, Fine (palette w.1.col).card S (plc r α c t) (tgt r α c t) b l := by
  intro t ht h1 h3 b l hl
  refine ⟨_, (fine_from hr hn h2 hFr hT (S := fun t b l => SinceFrom r α c T b l t) ?_ ?_ ?_ t ht h1 h3).1 b l hl⟩
  · intro t ht _ b l _ ⟨s, hs, a0, a1, a2, a3, a4⟩ hy hx o
    refine ⟨s, by omega, a0, a1, a2, a3, fun u hu hut => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hut) with h | rfl
    · obtain ⟨k1, k2, k3⟩ := a4 u hu (by omega)
      exact ⟨k1.trans hy.symm, k2, k3⟩
    · exact ⟨rfl, hx.trans (a4 t hs le_rfl).2.1, o⟩
  · intro t ht _ b l _ hi o hlow hx
    refine ⟨t, Nat.lt_succ_self t, ht, hi, o, hlow, fun u hu hut => ?_⟩
    obtain rfl : u = t + 1 := by omega
    exact ⟨rfl, by rw [hx], by rw [hx]; exact o⟩
  · intro t ht hB hb b l hl hS o hy
    exact hL δ hδ w hn ho h2 hs r hr α c T h (hFr T le_rfl) hT t ht hB hb b l hl o hy hS

/-- **From the first level row to the claim**, if every leader stays `Fine` after the first phase. -/
theorem last_of_late (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hs : ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image w.1.start)) {t : ℕ} (hF : Framed α c (r.posAt t) (aimAt r t))
    (late : ∀ T h, (∀ t ≥ T, Framed α c (r.posAt t) (aimAt r t)) →
      Ready (palette w.1.col).card h (plc r α c T) (tgt r α c T) → ∀ t ≥ T,
      (∀ s, T ≤ s → s ≤ t → ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) →
      (∀ s, T ≤ s → s < t → ¬ SevenSpan.Complete r α c s) → ∀ b l, Leads (plc r α c t) b l →
        ∃ S, Fine (palette w.1.col).card S (plc r α c t) (tgt r α c t) b l) : LastAt r α c t := by
  obtain ⟨s, hst, ⟨α₀, c₀, h1⟩, h0⟩ := first_frame ⟨α, c, hF.isFrame⟩
  have F0 := p2_enter δ hδ w r hr hn h2 α₀ c₀ s h1
  obtain ⟨rfl, rfl⟩ := frame_same hn hF.isFrame (p2_frame δ hδ w r hr hn h2 α₀ c₀ s F0 t hst).isFrame
  have hR : RowPhase (r.posAt s) (aimAt r s) := by
    cases s with
    | zero => rw [start_at hr] at h1; exact absurd h1 (hs _ _)
    | succ s => exact enterRow δ hδ w r hr hn h2 _ _ s (fun u hu => h0 u (by omega)) h1
  obtain ⟨h, H⟩ := phases hδ hr hn h2 F0 hR
  rcases H t hst with (H | ⟨b, b', l, l', H⟩) | ⟨T, hsT, hTt, H⟩
  · exact fun hS => absurd hS H.not_settled
  · exact fun hS => absurd hS H.not_settled
  · have hFr : ∀ t ≥ T, Framed _ _ (r.posAt t) (aimAt r t) := fun t ht =>
      p2_frame δ hδ w r hr hn h2 _ _ s F0 t (by omega)
    exact last_from hδ hr hn h2 hFr (late T h hFr H) hTt

/-- **`RowLast` for odd `n`, with no hypothesis on the run.** -/
theorem rowLast_odd (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hs : ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ}
    (hF : Framed α c (r.posAt t) (aimAt r t)) : LastAt r α c t :=
  last_of_late hδ hr hn h2 hs hF fun _ _ hFr hT => fine_late hδ hr hn ho h2 hFr hT

/-- **`RowLast` from `LateClimb`**, the shifted form of `NoClimb` for even `n`. -/
theorem rowLast_of (hL : LateClimb) : RowLast := by
  intro δ hδ w hn h2 hs r hr α c t hF
  by_cases ho : Odd w.1.n
  · exact rowLast_odd hδ hn ho h2 hs hr hF
  · exact last_of_late hδ hr hn h2 hs hF fun _ _ hFr hT => fine_even hL hδ hr hn ho h2 hs hFr hT

/-- **The followers' last height for odd `n`, every start, no hypothesis on the run** (`SevenOverFirm.LastHeight` with `Odd n`
added). -/
theorem lastHeight_odd (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} (hF : Framed α c (r.posAt t) (aimAt r t)) : LastAt r α c t := by
  by_cases hs : ∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start)
  · obtain ⟨α₀, c₀, h1⟩ := hs
    have F0 := p2_enter δ hδ w r hr hn h2 α₀ c₀ 0 (by rw [start_at hr]; exact h1)
    have hFr := p2_frame δ hδ w r hr hn h2 α₀ c₀ 0 F0
    obtain ⟨rfl, rfl⟩ := frame_same hn hF.isFrame (hFr t (Nat.zero_le t)).isFrame
    exact last_from hδ hr hn h2 hFr (fun t _ _ hW b l hl =>
      ⟨_, (SevenManyLooks.fine_odd hδ hn ho h2 hr h1 t fun s hs => hW s (Nat.zero_le s) hs).1 b l hl⟩) (Nat.zero_le t)
  · push Not at hs
    exact rowLast_odd hδ hn ho h2 hs hr hF

/-- **Every settled break is firm, for odd `n`**: the first half of `SevenOver.OverFirm`, no hypothesis on the run. -/
theorem firm_odd (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} (hF : Framed α c (r.posAt t) (aimAt r t))
    (hS : Settled (plc r α c t) (tgt r α c t)) : ∃ μ, SevenOver.Firm (plc r α c t) (tgt r α c t) μ :=
  SevenOverFirm.firm_of_last hδ hn h2 hr hF (lastHeight_odd hδ hn ho h2 hr hF) hS

/-- **S7 for odd `n`, with `C = 3`, no hypothesis on the run**: from the end of the start to a clean state (`OverClean` with
`Odd n` added). -/
theorem overClean_odd (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hr : EAdmitted (axesAt δ) w.1 r) {s : ℕ} (hF : Framed α c (r.posAt s) (aimAt r s)) (hO : Over r α c s) {E : ℕ}
    (hE : ∀ i j, (|aimAt r s i 1 - aimAt r s j 1| + |r.posAt s i 1 - r.posAt s j 1| + α) / δ ≤ E) {T : ℕ}
    (hT : r.EpochsBetween (3 * (E + 1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ Clean α c (r.posAt u) (aimAt r u) w.1.col := by
  rcases hO with h | h | h
  · exact ⟨s, le_rfl, epochs_le hT, h⟩
  · obtain ⟨μ, hμ⟩ := firm_odd hδ hn ho h2 hr hF h
    exact SevenOver.firm_clean hδ hr hn h2 hF hμ hE (epochs_fewer hT (by omega))
  · obtain ⟨H, hC⟩ := SevenOver.coming_of_homing h fun l hl => SevenOverFirm.side_run hδ hr hn h2 hF hl
    have sp := SevenOver.spread_units (c := c) hδ hF.1 hE
    exact SevenOver.coming_ends hδ hr hn h2 (N := E) hF hC
      (by have := (sp ⟨0, by omega⟩ ⟨0, by omega⟩).1; linarith) (epochs_fewer hT (by omega))

/-- **`OverClean` from the two open statements about even `n`.** -/
theorem overClean_of_even (hM : SevenManyLooks.ManyLooksEven) (hL : LateClimb) : OverClean :=
  SevenOverFirm.overClean_of_parts (SevenManyLooks.noClimb_iff_even.2 hM) (rowLast_of hL)

/-- **`OverFirm` from the two open statements about even `n`.** -/
theorem overFirm_of_even (hM : SevenManyLooks.ManyLooksEven) (hL : LateClimb) : SevenOver.OverFirm :=
  SevenOverFirm.overFirm_of (SevenManyLooks.noClimb_iff_even.2 hM) (rowLast_of hL)

end results

end SevenRowLast

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
