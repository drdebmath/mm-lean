module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUnsolvable
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers09
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TcHdestMap

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension 3

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1211
(`path3_bad_endOut`, `HypercubeUPath3EndOut.lean`), split by the dimension.

Proof: the certificate `HypercubeUnsolvable.path3_not_solved` shows that no rule gathers the
start `wP3` of `Q₃` (three single robots on `100`, `000`, `010`).  The cube automorphism
`φ = hframe y σ` (`z ↦ y ⊕ σ z`, with `σ 0 = a`, `σ 1 = b`) sends every execution from `wP3`
to an execution from `φ ∘ wP3.start` (one robot each on `flipR y a`, `y`, `flipR y b`): same
round-robin schedule, frames `σ * π`, the same views (`Helpers09.hview_map`) and the images of the
moves (`q3t_hdest_map`); since `φ` is injective, a gathering image gathers the original
(`q3t_gathers_back`).  So a rule solving the image start would solve `wP3`.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension 3 | `path3_bad_q3` | PROVED |

Import closure: the stub's plus `HypercubeUnsolvable` and `Shared/Helpers09.lean` (both import only
`Models.HypercubeRr`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutQ3

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- The move of the image is the image of the move. -/
theorem q3t_hdest_map {d : ℕ} (y p : Fin d → Bool) (σ π : Equiv.Perm (Fin d))
    (a : Option (Fin d)) : hdest (hframe y σ p) (σ * π) a = hframe y σ (hdest p π a) :=
  Shared.TcHdestMap.hdest_map y p σ π a

/-- A gathering image gathers the original. -/
theorem q3t_gathers_back {d k : ℕ} (hk : 1 ≤ k) (y : Fin d → Bool) (σ : Equiv.Perm (Fin d))
    (pos : ℕ → Fin k → (Fin d → Bool)) (h : Gathers (fun t j => hframe y σ (pos t j))) :
    Gathers pos := by
  obtain ⟨T, x, hx⟩ := h
  exact ⟨T, pos T ⟨0, hk⟩, fun t ht j =>
    Helpers09.hframe_inj y σ ((hx t ht j).trans (hx T le_rfl ⟨0, hk⟩).symm)⟩

/-- The image instance: the start moved by `z ↦ y ⊕ σ z`. -/
def q3tW (w : HInstance) (y : Fin w.d → Bool) (σ : Equiv.Perm (Fin w.d)) : HInstance where
  d := w.d
  one_le_d := w.one_le_d
  k := w.k
  one_le := w.one_le
  start := fun j => hframe y σ (w.start j)

/-- The image execution: positions moved by `φ`, the same schedule, frames `σ * π`. -/
def q3tExec {axes : GatherAxes} {w : HInstance} {u : HRule} (y : Fin w.d → Bool)
    (σ : Equiv.Perm (Fin w.d)) (e : HExecution axes w u) : HExecution axes (q3tW w y σ) u where
  pos t j := hframe y σ (e.pos t j)
  active := e.active
  frame t j := σ * e.frame t j
  start := by
    funext j
    show hframe y σ (e.pos 0 j) = hframe y σ (w.start j)
    rw [e.start]
  step_active t j hj := by
    show hframe y σ (e.pos (t + 1) j) = hdest (hframe y σ (e.pos t j)) (σ * e.frame t j)
      (u.move w.d (hview axes.multiplicity (fun j => hframe y σ (e.pos t j))
        (hframe y σ (e.pos t j)) (σ * e.frame t j)))
    rw [Helpers09.hview_map, q3t_hdest_map, e.step_active t j hj]
  step_idle t j hj := by
    show hframe y σ (e.pos (t + 1) j) = hframe y σ (e.pos t j)
    rw [e.step_idle t j hj]
  sched := e.sched

/-- A rule solving the image instance solves the original one. -/
theorem q3t_solves_of (u : HRule) (w : HInstance) (y : Fin w.d → Bool)
    (σ : Equiv.Perm (Fin w.d)) (h : hSolves Models.axes_hypercube_rr u (q3tW w y σ)) :
    hSolves Models.axes_hypercube_rr u w :=
  ⟨trivial, fun e => q3t_gathers_back w.one_le y σ e.pos (h.2 (q3tExec y σ e))⟩

/-- A permutation of `Fin 3` sending `0, 1` to two given distinct coordinates. -/
theorem q3t_perm_exists (a b : Fin 3) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = a ∧ σ 1 = b := by
  refine ⟨Equiv.swap 0 a * Equiv.swap 1 (Equiv.swap 0 a b), ?_, ?_⟩
  · revert a b
    decide
  · revert a b
    decide

/-- **The robot `0` of `wP3` starts on `100`**, the unit word `unitW 0`: `wP3.start 0 = dec (s0 0)`
with `s0 0 = 1 = 2 ^ 0`, rewritten by `HypercubeUnsolvable.unitW_dec 0`.  In `path3_bad_q3` it gives
the image `hframe y σ (unitW 0) = flipR y (σ 0) = flipR y a` (`Helpers09.hframe_unitW`, `σ 0 = a`). -/
theorem q3t_start0 :
    HypercubeUnsolvable.wP3.start (0 : Fin 3) = (unitW (0 : Fin 3) : Fin 3 → Bool) := by
  exact (HypercubeUnsolvable.unitW_dec 0).symm

/-- **The robot `1` of `wP3` starts on `000`**, the origin: `wP3.start 1 = dec (s0 1) = dec 0`, checked
coordinatewise by `decide +kernel` on the three coordinates.  In `path3_bad_q3` it gives the image
`hframe y σ 0 = y` (`hframe_zero`), the centre of the image `P₃`. -/
theorem q3t_start1 :
    HypercubeUnsolvable.wP3.start (1 : Fin 3) = (fun _ => false : Fin 3 → Bool) := by
  funext i
  revert i
  decide +kernel

/-- **The robot `2` of `wP3` starts on `010`**, the unit word `unitW 1`: `wP3.start 2 = dec (s0 2)`
with `s0 2 = 2 = 2 ^ 1`, rewritten by `HypercubeUnsolvable.unitW_dec 1`.  In `path3_bad_q3` it gives
the image `hframe y σ (unitW 1) = flipR y (σ 1) = flipR y b` (`Helpers09.hframe_unitW`, `σ 1 = b`). -/
theorem q3t_start2 :
    HypercubeUnsolvable.wP3.start (2 : Fin 3) = (unitW (1 : Fin 3) : Fin 3 → Bool) := by
  exact (HypercubeUnsolvable.unitW_dec 1).symm

/-- **On `Q₃` every rule leaves some placement of a `P₃` ungathered** ([Cicerone2025Gathering]
Corollary 1 p.8, dimension 3).  Hypotheses: `hd : 1 ≤ d` builds the instance, `hd3 : d = 3` fixes
the dimension, and `a ≠ b` makes `flipR y a, y, flipR y b` a three-node path centred at `y`.  The
placement is three single robots `c j = φ (wP3.start j)` with `φ = hframe y σ`, `σ 0 = a`, `σ 1 = b`
(`q3t_perm_exists`); a rule solving it would solve `wP3` (`q3t_solves_of`), against
`HypercubeUnsolvable.path3_not_solved`. -/
theorem path3_bad_q3 (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd3 : d = 3) (y : Fin d → Bool)
    (a b : Fin d) (hab : a ≠ b) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  subst hd3
  obtain ⟨σ, hσ0, hσ1⟩ := q3t_perm_exists a b hab
  have h0 : hframe y σ (HypercubeUnsolvable.wP3.start (0 : Fin 3)) = flipR y a := by
    rw [q3t_start0, Helpers09.hframe_unitW, hσ0]; rfl
  have h1 : hframe y σ (HypercubeUnsolvable.wP3.start (1 : Fin 3)) = y := by
    rw [q3t_start1]
    exact hframe_zero y σ
  have h2 : hframe y σ (HypercubeUnsolvable.wP3.start (2 : Fin 3)) = flipR y b := by
    rw [q3t_start2, Helpers09.hframe_unitW, hσ1]; rfl
  refine ⟨3, by norm_num, fun j => hframe y σ (HypercubeUnsolvable.wP3.start j), ?_,
    ⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩, fun h => HypercubeUnsolvable.path3_not_solved u
      (q3t_solves_of u HypercubeUnsolvable.wP3 y σ h)⟩
  intro j
  fin_cases j
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutQ3
