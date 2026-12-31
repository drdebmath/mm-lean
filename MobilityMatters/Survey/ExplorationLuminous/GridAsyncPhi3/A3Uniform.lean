module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.Base
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3.A3Train
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3.A3Three
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3.A3Transpose

@[expose] public section

/-!
# A3 as one rule for every grid with both sides at least three (hub task #1513, GR3)

| Source | Lean name | Status |
| --- | --- | --- |
| Bramas2026AsyncGrid §4.3, Theorem 6 (A3: 3 oblivious robots, 1 colour, `φ = 3`, no chirality) | `a3Uniform` | PROVED (fair atomic rounds, GR-async; own rule in the paper's spirit, as `a3FreeWide`) |
| the `3 × 3` grid is recognised from every node (`φ = 3`) | `A3U.small_three`, `A3U.not_small` | PROVED (helpers) |
| one rule = the per-grid rule on every view of the grid | `A3U.transfer` | PROVED (helper) |

Since hub task #1513 a program may not choose its rule by the grid sides (GR3). The per-grid
certificate `a3FreeWide` (hub task #1836) uses the tour `A3H.tourRule` on the `3 × 3` grid and the
train `A3T.snake` (transposed when needed) on the others. This file gives one rule that explores
every grid with both sides at least three (the model's instance condition), from a designated start
that may depend on the grid, under every fair atomic scheduler and every choice of frames
(reflections included). `Rows/GridAsyncPerpetualPhi3.lean` (hub task 7715) proves from it the rows `obligation_Bramas2026AsyncGrid_grid_async_perpetual_phi3_0`
and `obligation_optimal_colours_grid_async_perpetual_phi3`.

**The merged rule.** `A3U.merged v` runs the tour when the view is *small* (every two visible
offsets differ by at most two in each coordinate, `A3U.Small`) and the train otherwise. A frame
permutes and negates the coordinates (`A3U.na_fwd`), so smallness does not depend on the frame.
On the `3 × 3` grid every view is small (`A3U.small_three`); on a grid with a side of at least four
every robot sees two nodes three apart along that side, on its own row or column
(`A3U.not_small`). So on every admitted grid the merged rule computes, on every view the grid
can show, what the per-grid rule computes, and the runs are those of `a3Three` / `a3Train` /
`a3Transpose` (`A3U.transfer`, by step congruence). The scheduler is the hub model's fair atomic
rounds (engine finding GR-async), not the paper's ASYNC; towers never occur in the tours.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo

/-- Two displacements with the same coordinate sizes, possibly swapped. -/
def A3U.NA (u v : ℤ × ℤ) : Prop :=
  (u.1.natAbs = v.1.natAbs ∧ u.2.natAbs = v.2.natAbs) ∨
    (u.1.natAbs = v.2.natAbs ∧ u.2.natAbs = v.1.natAbs)

/-- `A3U.NA` is transitive: if `u` and `w` have the same coordinate sizes (up to swapping the two
coordinates) and so do `w` and `v`, then so do `u` and `v`. It lets `A3U.na_fwd` chain the
quarter turns and the mirror of a frame. -/
theorem A3U.na_trans {u w v : ℤ × ℤ} (h1 : A3U.NA u w) (h2 : A3U.NA w v) : A3U.NA u v := by
  unfold A3U.NA at *
  omega

/-- Turning a displacement `n` times by the quarter turn `qRot` (`(x, y) ↦ (-y, x)`) keeps its
coordinate sizes up to a swap, that is `A3U.NA (qRot^[n] v) v`. This is the rotation half of
`A3U.na_fwd`. -/
theorem A3U.na_iter (n : ℕ) (v : ℤ × ℤ) : A3U.NA (qRot^[n] v) v := by
  induction n with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize qRot^[n] v = w at ih ⊢
    obtain ⟨x, y⟩ := w
    simp only [A3U.NA, qRot, Int.natAbs_neg] at ih ⊢
    omega

/-- A frame permutes and negates the coordinates. -/
theorem A3U.na_fwd (f : GFrame) (v : ℤ × ℤ) : A3U.NA (f.fwd v) v := by
  have hm : A3U.NA (if f.mirror then qMirror v else v) v := by
    split
    · exact Or.inl ⟨rfl, Int.natAbs_neg _⟩
    · exact Or.inl ⟨rfl, rfl⟩
  exact A3U.na_trans (A3U.na_iter _ _) hm

/-- A **small view**: every two visible offsets differ by at most two in each coordinate (the
view of a node of the `3 × 3` grid). -/
def A3U.Small (v : HopView (ℤ × ℤ) (Fin 1)) : Prop :=
  ∀ δ ∈ v.visible, ∀ δ' ∈ v.visible, (δ - δ').1.natAbs ≤ 2 ∧ (δ - δ').2.natAbs ≤ 2

open Classical in
/-- **The merged rule**: the tour on small views, the train otherwise. -/
noncomputable def A3U.merged (v : HopView (ℤ × ℤ) (Fin 1)) : Fin 1 × RobotAct (ℤ × ℤ) :=
  if A3U.Small v then A3H.tourRule v else A3T.snake v

/-- On a small view the merged rule is the tour rule `A3H.tourRule`. It is used for the `3 × 3`
grid, where every view is small (`A3U.small_three`). -/
theorem A3U.rule_small {v : HopView (ℤ × ℤ) (Fin 1)} (h : A3U.Small v) :
    A3U.merged v = A3H.tourRule v := by
  simp only [A3U.merged, h, ↓reduceIte]

/-- On a view that is not small the merged rule is the train rule `A3T.snake`. It is used for
grids with a side of at least four, where no view is small (`A3U.not_small`). -/
theorem A3U.rule_big {v : HopView (ℤ × ℤ) (Fin 1)} (h : ¬ A3U.Small v) :
    A3U.merged v = A3T.snake v := by
  simp only [A3U.merged, h, ↓reduceIte]

/-- Every view of the `3 × 3` grid is small. -/
theorem A3U.small_three (adv : Fin 3 → GFrame) (c : Fin 3 → (Fin 3 × Fin 3) × Fin 1)
    (i : Fin 3) : A3U.Small (egoView 3 3 3 adv c i) := by
  rintro δ ⟨w, -, rfl⟩ δ' ⟨w', -, rfl⟩
  rw [← GFrame.fwd_sub, sub_sub_sub_cancel_right]
  have hn := A3U.na_fwd (adv i) (gAx w - gAx w')
  generalize (adv i).fwd (gAx w - gAx w') = u at hn ⊢
  have h1 := w.1.isLt
  have h2 := w.2.isLt
  have h3 := w'.1.isLt
  have h4 := w'.2.isLt
  simp only [A3U.NA, gAx, Prod.fst_sub, Prod.snd_sub] at hn
  omega

/-- Two visible nodes three apart in a coordinate make the view not small. -/
theorem A3U.far_pair {a b : ℕ} (adv : Fin 3 → GFrame) (c : Fin 3 → (Fin a × Fin b) × Fin 1)
    (i : Fin 3) (w1 w2 : Fin a × Fin b) (h1 : mNorm (gAx w1 - gAx (c i).1) ≤ 3)
    (h2 : mNorm (gAx w2 - gAx (c i).1) ≤ 3)
    (hfar : 3 ≤ (gAx w1 - gAx w2).1.natAbs ∨ 3 ≤ (gAx w1 - gAx w2).2.natAbs) :
    ¬ A3U.Small (egoView a b 3 adv c i) := by
  intro hS
  have h := hS ((adv i).fwd (gAx w1 - gAx (c i).1)) ⟨w1, h1, rfl⟩
    ((adv i).fwd (gAx w2 - gAx (c i).1)) ⟨w2, h2, rfl⟩
  rw [← GFrame.fwd_sub, sub_sub_sub_cancel_right] at h
  have hn := A3U.na_fwd (adv i) (gAx w1 - gAx w2)
  generalize (adv i).fwd (gAx w1 - gAx w2) = u at h hn
  generalize gAx w1 - gAx w2 = d at hn hfar
  unfold A3U.NA at hn
  omega

/-- On a grid with a side of at least four no view is small. -/
theorem A3U.not_small {a b : ℕ} (hab : 4 ≤ a ∨ 4 ≤ b) (adv : Fin 3 → GFrame)
    (c : Fin 3 → (Fin a × Fin b) × Fin 1) (i : Fin 3) :
    ¬ A3U.Small (egoView a b 3 adv c i) := by
  have hx := (c i).1.1.isLt
  have hy := (c i).1.2.isLt
  rcases hab with ha | hb
  · by_cases hr : (c i).1.1.val + 4 ≤ a
    · exact A3U.far_pair adv c i (⟨(c i).1.1.val, hx⟩, (c i).1.2)
        (⟨(c i).1.1.val + 3, by omega⟩, (c i).1.2)
        (by simp [mNorm, gAx]) (by simp [mNorm, gAx]) (by simp [gAx])
    · exact A3U.far_pair adv c i (⟨a - 4, by omega⟩, (c i).1.2) (⟨a - 1, by omega⟩, (c i).1.2)
        (by simp [mNorm, gAx]; omega) (by simp [mNorm, gAx]; omega)
        (by simp [gAx]; omega)
  · by_cases hr : (c i).1.2.val + 4 ≤ b
    · exact A3U.far_pair adv c i ((c i).1.1, ⟨(c i).1.2.val, hy⟩)
        ((c i).1.1, ⟨(c i).1.2.val + 3, by omega⟩)
        (by simp [mNorm, gAx]) (by simp [mNorm, gAx]) (by simp [gAx])
    · exact A3U.far_pair adv c i ((c i).1.1, ⟨b - 4, by omega⟩) ((c i).1.1, ⟨b - 1, by omega⟩)
        (by simp [mNorm, gAx]; omega) (by simp [mNorm, gAx]; omega)
        (by simp [gAx]; omega)

/-- Exploration by a rule from a start on the `a × b` grid (the stub's statement). -/
abbrev A3U.Expl (a b : ℕ) (rule : HopView (ℤ × ℤ) (Fin 1) → Fin 1 × RobotAct (ℤ × ℤ))
    (start : Fin 3 → Fin a × Fin b) : Prop :=
  ∀ e : Execution (egoSystem a b 3 (Fin 1) 3)
      { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, rule v) },
    e.conf 0 = (fun i => ((start i, (0 : Fin 1)), 0)) →
    e.sched.Fair → ∀ v T, ∃ t ≥ T, ∃ i, (e.conf t i).1.1 = v

/-- Two algorithms whose computations agree on the current views make the same round (copy of
`GridAsyncPhi2.A1U.step_congr_compute`, hub task #3119). -/
theorem A3U.step_congr {ι S : Type*} {sys : System ι} (alg alg' : Algorithm sys S)
    (A : Set ι) (adv : sys.Adv) (c : Configuration sys S)
    (h : ∀ i, alg.compute (c i).2 (sys.look adv (fun j => (c j).1) i) =
      alg'.compute (c i).2 (sys.look adv (fun j => (c j).1) i)) :
    step sys alg A adv c = step sys alg' A adv c := by
  funext i
  simp only [step, h i]

/-- A rule that agrees with an exploring rule on every view of the grid explores it too. -/
theorem A3U.transfer {a b : ℕ} (r r' : HopView (ℤ × ℤ) (Fin 1) → Fin 1 × RobotAct (ℤ × ℤ))
    (start : Fin 3 → Fin a × Fin b)
    (hag : ∀ (adv : Fin 3 → GFrame) (c : Fin 3 → (Fin a × Fin b) × Fin 1) (i : Fin 3),
      r (egoView a b 3 adv c i) = r' (egoView a b 3 adv c i))
    (h : A3U.Expl a b r' start) : A3U.Expl a b r start := by
  intro e h0 hf v T
  refine h ⟨e.conf, e.sched, e.adv, fun t => ?_⟩ h0 hf v T
  rw [e.step_eq t]
  apply A3U.step_congr
  intro i
  exact congrArg (Prod.mk (0 : Fin 1)) (hag (e.adv t) (fun j => (e.conf t j).1) i)

/-- The tour explores the `3 × 3` grid (the proof of `a3Three`, with its witness named). -/
theorem A3U.tour_explores :
    A3U.Expl 3 3 A3H.tourRule ![((0 : Fin 3), (0 : Fin 3)), (0, 1), (1, 1)] := by
  intro e h0 hfair v T
  have hR0 : A3H.Real (0, 0) (e.conf 0) := by
    intro i; rw [h0]; exact A3H.d_start i
  obtain ⟨m, hm, i, hi⟩ := A3H.d_cover (A3H.nxt^[T] (0, 0)).1 (A3H.nxt^[T] (0, 0)).2 v.1 v.2
  obtain ⟨t, ht, hR⟩ := A3H.run e (0, 0) hR0 hfair (m + T)
  refine ⟨t, by omega, i, ?_⟩
  apply gAx_injective
  rw [hR i, Function.iterate_add_apply]
  exact hi

/-- The train explores every grid with rows of length at least four (the proof of `a3Train`,
with its witness named). -/
theorem A3U.snake_explores (a b : ℕ) (ha : 4 ≤ a) (hb : 3 ≤ b) :
    A3U.Expl a b A3T.snake (A3T.startPos a b ha hb) := by
  intro e h0 hfair v T
  have hR0 : A3T.Real a b (A3T.s0 a) (e.conf 0) := by
    refine ⟨A3T.inv_s0 a b ha hb, fun i => ?_⟩
    rw [h0]
    exact ⟨A3T.gAx_nodeAt _ (A3T.posS_inG (A3T.inv_s0 a b ha hb) i),
      Subsingleton.elim (α := Fin 1) _ _⟩
  have hv := A3T.inG_gAx v
  obtain ⟨n, hn, i, hi⟩ := A3T.coverage a b ha hb (gAx v).1 (gAx v).2 ⟨hv.1, hv.2.1⟩
    ⟨hv.2.2.1, hv.2.2.2⟩ T
  obtain ⟨t, ht, hRt⟩ := A3T.run 0 e (A3T.s0 a) hR0 hfair n
  refine ⟨t, by omega, i, gAx_injective _ _ ?_⟩
  rw [(hRt.2 i).1, hi]

/-- **One rule of three oblivious one-colour robots explores every grid with both sides at least
three**, from a designated start. -/
theorem a3Uniform :
    ∃ rule : HopView (ℤ × ℤ) (Fin 1) → Fin 1 × RobotAct (ℤ × ℤ),
      ∀ a b : ℕ, 3 ≤ a → 3 ≤ b → ∃ start : Fin 3 → Fin a × Fin b,
        ∀ e : Execution (egoSystem a b 3 (Fin 1) 3)
            { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, rule v) },
          e.conf 0 = (fun i => ((start i, (0 : Fin 1)), 0)) →
          e.sched.Fair → ∀ v T, ∃ t ≥ T, ∃ i, (e.conf t i).1.1 = v := by
  refine ⟨A3U.merged, fun a b ha hb => ?_⟩
  by_cases h4 : 4 ≤ a ∨ 4 ≤ b
  · have hag : ∀ (adv : Fin 3 → GFrame) (c : Fin 3 → (Fin a × Fin b) × Fin 1) (i : Fin 3),
        A3U.merged (egoView a b 3 adv c i) = A3T.snake (egoView a b 3 adv c i) :=
      fun adv c i => A3U.rule_big (A3U.not_small h4 adv c i)
    by_cases ha4 : 4 ≤ a
    · exact ⟨A3T.startPos a b ha4 hb,
        A3U.transfer _ _ _ hag (A3U.snake_explores a b ha4 hb)⟩
    · have hb4 : 4 ≤ b := by omega
      exact ⟨fun i => (A3T.startPos b a hb4 ha i).swap,
        A3U.transfer _ _ _ hag (a3Transpose a b A3T.snake _ (A3U.snake_explores b a hb4 ha))⟩
  · obtain rfl : a = 3 := by omega
    obtain rfl : b = 3 := by omega
    exact ⟨_, A3U.transfer _ _ _ (fun adv c i => A3U.rule_small (A3U.small_three adv c i))
      A3U.tour_explores⟩

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3
