module

public import MobilityMatters.Assemble.Matter.ObjectView
public import MobilityMatters.Assemble.Matter.Amoebot.Base

@[expose] public section

/-!
# Opt-in adapter from `MatterInstance` to the object-aware engine (task #144 split)

The generated models read a `MatterInstance`; this adapter starts an `ObjectView` run on
it (object `w.object`, uniform idle memory), exposes the run's schedule to
`MatterEpochs`, and counts executed moves (`M.onMoves`: a stay or a disabled movement
counts zero, a handover two). No existing reading changes.

| Item | Lean name | Status |
|---|---|---|
| start, schedule, move count | `startOf`, `actorSchedule`, `totalMoves` | DEFINED |
| a physically valid start off the object is `Valid` | `startOf_valid` | PROVED |
| at most two moves per activation | `step_movedCount_le_two`, `totalMoves_le` | PROVED |
| helper: a commit changing only `S` moves at most `|S|` | `movedCount_le_card` | PROVED |

`step_movedCount_le_two` keeps its validity hypothesis from the contract; the bound in
fact holds for every commit (expand/contract change one body, a handover two).
-/

namespace MobilityMatters.Assemble.Matter.ObjectView.Model

open MobilityMatters.Matter
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter
open MobilityMatters.Assemble.Matter.ObjectView

/-- The engine start of an instance: its bodies and uniform idle memory. -/
def startOf {Q : Type*} (w : MatterInstance) (idle : Q) : Config (Fin w.n) Q :=
  ⟨w.init, fun _ => idle⟩

/-- The one-actor-per-step schedule of a sequential run. -/
def actorSchedule {n : ℕ} (actor : ℕ → Fin n) : RoundSchedule (Fin n) := fun t => {actor t}

/-- Executed moves in the first `T` activations. -/
noncomputable def totalMoves {ι Q : Type*} [Fintype ι] (r : ℕ → Config ι Q) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, movedCount (r t).body (r (t + 1)).body

/-- A commit that changes no body outside `S` executes at most `|S|` moves. -/
theorem movedCount_le_card {ι : Type*} [Fintype ι] {b b' : ι → Amp} (S : Finset ι)
    (h : ∀ j, j ∉ S → b' j = b j) : movedCount b b' ≤ S.card := by
  classical
  unfold movedCount
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj
  by_contra hn
  exact hj.2 (h j hn)

/-- The start of a physically valid instance whose occupied nodes avoid the object is `Valid`
for `w.object`: the bodies are physically valid and no body occupies an object node. -/
theorem startOf_valid {Q : Type*} (w : MatterInstance) (idle : Q) (hw : w.PhysicallyValid)
    (hO : Disjoint w.occupied w.object) : Valid w.object (startOf w idle).body := by
  refine ⟨hw.1, hw.2, ?_⟩
  intro i x hx
  exact Set.disjoint_left.mp hO (show x ∈ occupiedNodes w.init from ⟨i, hx⟩)

/-- One activation of the object-aware engine executes at most two moves. Expand and contract
change only the activated body and a handover changes two (the activated body and its partner);
a stay or a disabled movement changes none. The validity hypothesis is kept from the contract
but the proof does not use it. -/
theorem step_movedCount_le_two {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q]
    {O : Set Node} {frame : ι → LocalOrientation} {P : Program Q} {c : Config ι Q}
    (hv : Valid O c.body) (i : ι) :
    movedCount c.body (step O frame P c i).body ≤ 2 := by
  classical
  show movedCount c.body
    (moveBody O frame c.body i (P.compute (c.mem i) (view O frame c i)).2.2) ≤ 2
  generalize (P.compute (c.mem i) (view O frame c i)).2.2 = m
  have hsingle : ∀ b' : ι → Amp, (∀ j, j ≠ i → b' j = c.body j) →
      movedCount c.body b' ≤ 2 := by
    intro b' h
    refine (movedCount_le_card {i} (fun j hj => h j ?_)).trans (by simp)
    simpa using hj
  have hpair : ∀ (b' : ι → Amp) (p q : ι), (∀ j, j ≠ p → j ≠ q → b' j = c.body j) →
      movedCount c.body b' ≤ 2 := by
    intro b' p q h
    refine (movedCount_le_card {p, q} (fun j hj => ?_)).trans Finset.card_le_two
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact h j hj.1 hj.2
  cases m with
  | stay => simp only [moveBody, movedCount_self]; omega
  | expand d =>
      apply hsingle
      intro j hj
      simp only [moveBody]
      split_ifs
      · exact Function.update_of_ne hj _ _
      · rfl
  | contract k =>
      apply hsingle
      intro j hj
      simp only [moveBody]
      split_ifs
      · exact Function.update_of_ne hj _ _
      · rfl
  | pull s =>
      simp only [moveBody]
      split_ifs with h
      · exact hpair _ i (Classical.choose h)
          (fun j h1 h2 => Handover.transfer_other _ _ _ _ _ h1 h2)
      · simp only [movedCount_self]; omega
  | push d =>
      simp only [moveBody]
      split_ifs with h
      · exact hpair _ (Classical.choose h) i
          (fun j h1 h2 => Handover.transfer_other _ _ _ _ _ h1 h2)
      · simp only [movedCount_self]; omega

/-- Over the first `T` activations of a run started in a `Valid` configuration, at most `2 * T`
moves are executed. Proved by induction on `T`, adding `step_movedCount_le_two` for the
activation of `actor T` and using `run_valid` to keep each configuration `Valid`. -/
theorem totalMoves_le {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q] {O : Set Node}
    {frame : ι → LocalOrientation} {P : Program Q} {c0 : Config ι Q} {actor : ℕ → ι}
    (h0 : Valid O c0.body) (T : ℕ) : totalMoves (run O frame P c0 actor) T ≤ 2 * T := by
  induction T with
  | zero => simp [totalMoves]
  | succ t ih =>
      rw [totalMoves, Finset.sum_range_succ, ← totalMoves]
      have hs := step_movedCount_le_two (P := P) (frame := frame) (run_valid (frame := frame) (P := P) (actor := actor) h0 t) (actor t)
      have hr : run O frame P c0 actor (t + 1) = step O frame P (run O frame P c0 actor t) (actor t) := rfl
      rw [hr]
      omega

end MobilityMatters.Assemble.Matter.ObjectView.Model
