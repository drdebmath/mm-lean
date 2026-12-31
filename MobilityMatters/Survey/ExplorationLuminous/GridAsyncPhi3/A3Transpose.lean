module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.Base

@[expose] public section

/-!
# Transposing a perpetual-exploration certificate on the egocentric grid

Subtask of hub task 1836 (exploration-luminous / grid_async_perpetual_phi3). The egocentric grid
engine lets the adversary choose any of the eight frames of the square per robot and per round, so
a rule that explores the `b × a` grid from a start also explores the `a × b` grid from the
transposed start: a run on `a × b` is a run on `b × a` seen through frames composed with the
transposition `(x, y) ↦ (y, x)`. The rule is the same; no symmetry of the rule is needed.

| Source | Lean name | Status |
|---|---|---|
| model fact (hub task 1854 brief; egoSystem, GridEgo/Base): a run on `a × b` is a run on `b × a` through the frames `a3TFrame f` (`f ∘ transposition`) | `a3_view`, `a3_move`, `a3_step` | PROVED |
| transposition of a perpetual-exploration certificate (3 robots, 1 colour, visibility 3, fair SSYNC) | `a3Transpose` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`. No paper result is claimed here; this is an
engine symmetry used by task 1836.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo

/-- The transposition of the plane, `(x, y) ↦ (y, x)`. -/
def a3T (v : ℤ × ℤ) : ℤ × ℤ := (v.2, v.1)

/-- The frame `f` composed with the transposition. -/
def a3TFrame (f : GFrame) : GFrame :=
  if f.mirror then ⟨f.turns + 3, false⟩ else ⟨f.turns + 1, true⟩

/-- For every frame `f` and displacement `v`, the local name of `v` in the frame `a3TFrame f` is the
local name in `f` of the transposed displacement `a3T v`. -/
theorem a3TFrame_fwd (f : GFrame) (v : ℤ × ℤ) : (a3TFrame f).fwd v = f.fwd (a3T v) := by
  obtain ⟨n, m⟩ := f
  obtain ⟨x, y⟩ := v
  fin_cases n <;> cases m <;>
    simp [a3TFrame, GFrame.fwd, a3T, qRot, qMirror, Function.iterate_succ_apply']

/-- The axial coordinates of the transposed node `w.swap` are the transposed axial coordinates of `w`. -/
theorem a3T_gAx {a b : ℕ} (w : Fin a × Fin b) : gAx w.swap = a3T (gAx w) := rfl

/-- The transposition of the plane commutes with subtraction. -/
theorem a3T_sub (u v : ℤ × ℤ) : a3T (u - v) = a3T u - a3T v := rfl

/-- The transposition of the plane preserves the Manhattan norm. -/
theorem mNorm_a3T (v : ℤ × ℤ) : mNorm (a3T v) = mNorm v := by
  simp only [mNorm, a3T]; omega

/-- For nodes `w`, `u` of the `a × b` grid, the displacement from `u.swap` to `w.swap` has in the frame
`a3TFrame f` the same local name as the displacement from `u` to `w` has in the frame `f`. -/
theorem a3T_key {a b : ℕ} (f : GFrame) (w u : Fin a × Fin b) :
    (a3TFrame f).fwd (gAx w.swap - gAx u.swap) = f.fwd (gAx w - gAx u) := by
  rw [a3TFrame_fwd, a3T_gAx, a3T_gAx, ← a3T_sub]
  rfl

/-- Transposing two nodes `w`, `u` of the `a × b` grid preserves the Manhattan norm of the displacement
between them. -/
theorem a3T_norm {a b : ℕ} (w u : Fin a × Fin b) :
    mNorm (gAx w.swap - gAx u.swap) = mNorm (gAx w - gAx u) := by
  rw [a3T_gAx, a3T_gAx, ← a3T_sub, mNorm_a3T]

/-- The positions and lights, transposed. -/
def a3SwapP {a b : ℕ} (c : Fin 3 → (Fin a × Fin b) × Fin 1) : Fin 3 → (Fin b × Fin a) × Fin 1 :=
  fun j => ((c j).1.swap, (c j).2)

/-- For three robots with one colour and visibility three, and any frames `adv` and positions and
lights `c` on the `a × b` grid, robot `i` has the same egocentric view on the `b × a` grid from the
transposed positions `a3SwapP c` through the frames `a3TFrame (adv j)` as from `c` through `adv`. -/
theorem a3_view (a b : ℕ) (adv : Fin 3 → GFrame) (c : Fin 3 → (Fin a × Fin b) × Fin 1)
    (i : Fin 3) :
    egoView b a 3 (fun j => a3TFrame (adv j)) (a3SwapP c) i = egoView a b 3 adv c i := by
  unfold egoView
  congr 1
  · ext δ
    simp only [Set.mem_ofPred_eq, a3SwapP]
    constructor
    · rintro ⟨w, h1, h2⟩
      refine ⟨w.swap, ?_, ?_⟩
      · rw [← a3T_norm, Prod.swap_swap]; exact h1
      · rw [← a3T_key, Prod.swap_swap]; exact h2
    · rintro ⟨w, h1, h2⟩
      exact ⟨w.swap, by rw [a3T_norm]; exact h1, by rw [a3T_key]; exact h2⟩
  · funext δ
    simp only [a3SwapP, a3T_norm, a3T_key]

/-- For three robots with one colour and visibility three, and any frames `adv`, positions and lights
`c`, robot `i` and action `act` (stay, or step to a local name): the node reached on the `b × a` grid
from `a3SwapP c` through the frames `a3TFrame (adv j)` is the transpose of the node reached on the
`a × b` grid from `c` through `adv`. This includes a step whose local name stands for no neighbouring
node, where the robot stays in both grids. -/
theorem a3_move (a b : ℕ) (adv : Fin 3 → GFrame) (c : Fin 3 → (Fin a × Fin b) × Fin 1)
    (i : Fin 3) (act : RobotAct (ℤ × ℤ)) :
    ((egoSystem b a 3 (Fin 1) 3).move (fun j => a3TFrame (adv j)) (a3SwapP c) i act :
      Fin b × Fin a) =
      (((egoSystem a b 3 (Fin 1) 3).move adv c i act : Fin a × Fin b)).swap := by
  cases act with
  | stay => rfl
  | step δ =>
    dsimp only [egoSystem]
    have hiff : (∃ w : Fin b × Fin a, mNorm (gAx w - gAx (c i).1.swap) = 1 ∧
          (a3TFrame (adv i)).fwd (gAx w - gAx (c i).1.swap) = δ) ↔
        (∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1) = 1 ∧
          (adv i).fwd (gAx w - gAx (c i).1) = δ) := by
      constructor
      · rintro ⟨w, h1, h2⟩
        refine ⟨w.swap, ?_, ?_⟩
        · rw [← a3T_norm, Prod.swap_swap]; exact h1
        · rw [← a3T_key, Prod.swap_swap]; exact h2
      · rintro ⟨w, h1, h2⟩
        exact ⟨w.swap, by rw [a3T_norm]; exact h1, by rw [a3T_key]; exact h2⟩
    by_cases h : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1) = 1 ∧
          (adv i).fwd (gAx w - gAx (c i).1) = δ
    · have h' := hiff.mpr h
      rw [dite_eq_left h]
      split
      · rename_i h2
        have s1 := Classical.choose_spec h
        have s2 : mNorm (gAx (Classical.choose h2) - gAx (c i).1.swap) = 1 ∧
            (a3TFrame (adv i)).fwd (gAx (Classical.choose h2) - gAx (c i).1.swap) = δ :=
          Classical.choose_spec h2
        have s2' := a3T_key (adv i) (Classical.choose h2).swap (c i).1
        rw [Prod.swap_swap] at s2'
        have hx := s2'.symm.trans (s2.2.trans s1.2.symm)
        have := gAx_injective a b (sub_left_injective ((adv i).fwd_injective hx))
        rw [← this, Prod.swap_swap]
      · rename_i h2
        exact absurd h' (by simpa [a3SwapP] using h2)
    · rw [dite_eq_right h]
      split
      next h2 => exact absurd (hiff.mp (by simpa [a3SwapP] using h2)) h
      next => rfl

/-- A configuration (positions, lights, states), transposed. -/
def a3SwapC {a b : ℕ} (c : Fin 3 → ((Fin a × Fin b) × Fin 1) × Fin 1) :
    Fin 3 → ((Fin b × Fin a) × Fin 1) × Fin 1 :=
  fun j => (((c j).1.1.swap, (c j).1.2), (c j).2)

/-- One round commutes with the transposition (frames composed with it). -/
theorem a3_step (a b : ℕ) (rule : HopView (ℤ × ℤ) (Fin 1) → Fin 1 × RobotAct (ℤ × ℤ))
    (s : Set (Fin 3)) (adv : Fin 3 → GFrame)
    (c : Fin 3 → ((Fin a × Fin b) × Fin 1) × Fin 1) :
    step (egoSystem b a 3 (Fin 1) 3)
        ({ init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, rule v) } :
          Algorithm (egoSystem b a 3 (Fin 1) 3) (Fin 1))
        s (fun j => a3TFrame (adv j)) (a3SwapC c) =
      a3SwapC (step (egoSystem a b 3 (Fin 1) 3)
        ({ init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, rule v) } :
          Algorithm (egoSystem a b 3 (Fin 1) 3) (Fin 1))
        s adv c) := by
  funext i
  have hv : (egoSystem b a 3 (Fin 1) 3).look (fun j => a3TFrame (adv j))
      (fun j => (a3SwapC c j).1) i = (egoSystem a b 3 (Fin 1) 3).look adv (fun j => (c j).1) i :=
    a3_view a b adv (fun j => (c j).1) i
  have hm : ∀ act, (egoSystem b a 3 (Fin 1) 3).move (fun j => a3TFrame (adv j))
      (fun j => (a3SwapC c j).1) i act =
      ((egoSystem a b 3 (Fin 1) 3).move adv (fun j => (c j).1) i act : Fin a × Fin b).swap :=
    fun act => a3_move a b adv (fun j => (c j).1) i act
  by_cases hi : i ∈ s
  · simp only [step, hi, ↓reduceIte, hv, hm]
    simp only [a3SwapC, step, hi, ↓reduceIte]
    rfl
  · simp only [step, hi, ↓reduceIte]
    simp only [a3SwapC, step, hi, ↓reduceIte]
    rfl

/-- **Transposition of an exploration certificate** (three robots, one colour, visibility three). -/
theorem a3Transpose (a b : ℕ) (rule : HopView (ℤ × ℤ) (Fin 1) → Fin 1 × RobotAct (ℤ × ℤ))
    (start : Fin 3 → Fin b × Fin a)
    (h : ∀ e : Execution (egoSystem b a 3 (Fin 1) 3)
          { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, (0 : Fin 1)), 0)) →
        e.sched.Fair → ∀ v T, ∃ t ≥ T, ∃ i, (e.conf t i).1.1 = v) :
    ∀ e : Execution (egoSystem a b 3 (Fin 1) 3)
          { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => (((start i).swap, (0 : Fin 1)), 0)) →
        e.sched.Fair → ∀ v T, ∃ t ≥ T, ∃ i, (e.conf t i).1.1 = v := by
  intro e h0 hf v T
  let e' : Execution (egoSystem b a 3 (Fin 1) 3)
      { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, rule v) } :=
    { conf := fun t => a3SwapC (e.conf t)
      sched := e.sched
      adv := fun t j => a3TFrame (e.adv t j)
      step_eq := fun t => by
        show a3SwapC (e.conf (t + 1)) = _
        rw [e.step_eq t]
        exact (a3_step a b rule (e.sched t) (e.adv t) (e.conf t)).symm }
  have h0' : e'.conf 0 = (fun i => ((start i, (0 : Fin 1)), 0)) := by
    show a3SwapC (e.conf 0) = _
    rw [h0]
    funext i
    simp [a3SwapC]
  obtain ⟨t, ht, i, hi⟩ := h e' h0' hf v.swap T
  refine ⟨t, ht, i, ?_⟩
  have : ((e.conf t i).1.1 : Fin a × Fin b).swap = v.swap := hi
  exact Prod.swap_injective this

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3
