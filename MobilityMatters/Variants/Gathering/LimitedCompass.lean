module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Gathering, limited visibility with a compass (`gathering/limited-compass`)

Source: Flocchini, Prencipe, Santoro, Widmayer, *Gathering of asynchronous robots with limited
visibility*, TCS 337 (2005) 147-168 (`Flocchini2005Limited`).

Model (own, small).  Robots are points of the Euclidean plane, anonymous, oblivious, with a common
compass (agreement on both axes and their orientations, so a view is a set of *relative vectors*
in the shared frame), visibility radius `V > 0`, no multiplicity detection (a view is a *set*).
An algorithm maps a view to a displacement.  Only the fully synchronous scheduler is modelled
(each round every robot sees, then moves by the computed displacement); this is the execution
the paper uses in Lemma 4.7, and it is a legal execution of the paper's ASYNC model, but the
ASYNC model itself and non-rigid moves are not modelled here.

| Paper statement | Lean name | Status |
|---|---|---|
| Lemma 4.7 (p. 158-159): if the initial distance graph is disconnected, gathering is unsolvable (two robots at distance > V) | `no_algorithm_gathers_from_disconnected` | PROVED (CONDITIONAL: the FSYNC execution used by the paper is the only one modelled; this suffices for the impossibility, but ASYNC is not defined here) |
| Non-vacuity: some algorithm gathers two robots whose distance graph is connected (go to the midpoint) | `midpoint_gathers_connected_pair` | PROVED (two-robot universe only) |
| Theorem 4.2: gathering from every connected distance graph, ASYNC, non-rigid moves with minimum distance delta | -- | STATED ONLY (not formalised) |
| Connectivity of the distance graph is preserved (Lemmas 4.8 ff.) | -- | STATED ONLY |

## Survey linkage (artifact audit, hub task 334, 22 Nov 2026)

Classification: **(c) a result in its own model**. Catalogue records
`gathering/limited-compass/lower_bound/Flocchini2005Limited` (declaration
`Claims.gathering.obligation_lb_Flocchini2005Limited_limited_compass_0`) and
`gathering/limited-compass/result/Flocchini2005Limited` (`obligation_Flocchini2005Limited_limited_compass_0`).
The lower-bound row is discharged natively over the disconnected-start model by
`obligation_lb_Flocchini2005Limited_limited_compass_0_disconnected` in `Survey/Gathering/Proofs.lean`,
which uses none of this module's declarations (and no longer imports it, hub task 683); the result row has no proof. What
differs: this module's own FSYNC compass model (views as sets of relative vectors) versus the
generated plane engine.
-/

namespace MobilityMatters.Variants.Gathering.LimitedCompass

open scoped RealInnerProductSpace

/-- The plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- An oblivious deterministic algorithm with a compass: a view (the set of relative vectors of
the other robots within distance `V`, without multiplicity) gives a displacement. -/
abbrev Algo := Set Pt → Pt

/-- The view of robot `i`. -/
def view {n : ℕ} (V : ℝ) (pos : Fin n → Pt) (i : Fin n) : Set Pt :=
  {v | ∃ j, j ≠ i ∧ v = pos j - pos i ∧ ‖pos j - pos i‖ ≤ V}

/-- One fully synchronous round: every robot moves by the displacement of its view. -/
def step {n : ℕ} (A : Algo) (V : ℝ) (pos : Fin n → Pt) : Fin n → Pt :=
  fun i => pos i + A (view V pos i)

/-- The fully synchronous execution. -/
def run {n : ℕ} (A : Algo) (V : ℝ) (pos0 : Fin n → Pt) : ℕ → Fin n → Pt
  | 0 => pos0
  | t + 1 => step A V (run A V pos0 t)

/-- All robots at one point. -/
def Gathered {n : ℕ} (pos : Fin n → Pt) : Prop := ∀ i j, pos i = pos j

/-- The algorithm gathers from `pos0`: eventually all robots are at one point, forever. -/
def GathersFrom {n : ℕ} (A : Algo) (V : ℝ) (pos0 : Fin n → Pt) : Prop :=
  ∃ T, ∀ t, T ≤ t → Gathered (run A V pos0 t)

/-- Two robots at distance more than `V` have empty views. -/
lemma view_empty (V : ℝ) (pos : Fin 2 → Pt) (h : V < ‖pos 1 - pos 0‖) :
    view V pos 0 = ∅ ∧ view V pos 1 = ∅ := by
  constructor <;> ext v <;> simp only [view, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  · rintro ⟨j, hj, rfl, hle⟩
    have : j = 1 := by fin_cases j <;> simp_all
    subst this; linarith
  · rintro ⟨j, hj, rfl, hle⟩
    have : j = 0 := by fin_cases j <;> simp_all
    subst this
    rw [norm_sub_rev] at hle; linarith

/-- The difference of two robots with empty views is invariant. -/
lemma run_diff (A : Algo) (V : ℝ) (pos0 : Fin 2 → Pt) (h : V < ‖pos0 1 - pos0 0‖) (t : ℕ) :
    run A V pos0 t 1 - run A V pos0 t 0 = pos0 1 - pos0 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hv := view_empty V (run A V pos0 t) (by rw [ih]; exact h)
    simp only [run, step, hv.1, hv.2]
    rw [← ih]; abel

/-- **Lemma 4.7** (`Flocchini2005Limited`, p. 158-159).  For every algorithm and every `V > 0`
there are two robots at distance more than `V` that never gather (fully synchronous execution,
which is a legal execution of the paper's model). -/
theorem no_algorithm_gathers_from_disconnected (A : Algo) (V : ℝ) (hV : 0 < V) :
    ∃ pos0 : Fin 2 → Pt, V < ‖pos0 1 - pos0 0‖ ∧ ¬ GathersFrom A V pos0 := by
  refine ⟨![0, EuclideanSpace.single 0 (V + 1)], ?_, ?_⟩
  · simp [EuclideanSpace.norm_single]
    rw [abs_of_pos (by linarith)]; linarith
  · rintro ⟨T, hT⟩
    have hpos : V < ‖(![0, EuclideanSpace.single 0 (V + 1)] : Fin 2 → Pt) 1
        - (![0, EuclideanSpace.single 0 (V + 1)] : Fin 2 → Pt) 0‖ := by
      simp [EuclideanSpace.norm_single]
      rw [abs_of_pos (by linarith)]; linarith
    have hd := run_diff A V _ hpos T
    have hg := hT T le_rfl 1 0
    rw [hg, sub_self] at hd
    have := hpos
    rw [← hd] at this
    simp at this; linarith

open Classical in
/-- The midpoint algorithm: move to the midpoint of the (only) visible robot. -/
noncomputable def midpoint : Algo :=
  fun S => if h : S.Nonempty then (1 / 2 : ℝ) • h.some else 0

lemma view_pair {V : ℝ} (pos : Fin 2 → Pt) (h : ‖pos 1 - pos 0‖ ≤ V) :
    view V pos 0 = {pos 1 - pos 0} ∧ view V pos 1 = {pos 0 - pos 1} := by
  constructor <;> ext v <;> simp only [view, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  · constructor
    · rintro ⟨j, hj, rfl, -⟩
      have : j = 1 := by fin_cases j <;> simp_all
      subst this; rfl
    · rintro rfl; exact ⟨1, by simp, rfl, h⟩
  · constructor
    · rintro ⟨j, hj, rfl, -⟩
      have : j = 0 := by fin_cases j <;> simp_all
      subst this; rfl
    · rintro rfl
      exact ⟨0, by simp, rfl, by rw [norm_sub_rev]; exact h⟩

lemma midpoint_single (v : Pt) : midpoint {v} = (1 / 2 : ℝ) • v := by
  have h : ({v} : Set Pt).Nonempty := ⟨v, rfl⟩
  have e : h.some = v := h.some_mem
  simp only [midpoint, h, ↓reduceDIte, e]

lemma step_midpoint (V : ℝ) (pos : Fin 2 → Pt) (h : ‖pos 1 - pos 0‖ ≤ V) :
    step midpoint V pos 0 = step midpoint V pos 1 := by
  obtain ⟨h0, h1⟩ := view_pair pos h
  simp only [step, h0, h1, midpoint_single]
  have : pos 0 + (1 / 2 : ℝ) • (pos 1 - pos 0) = pos 1 + (1 / 2 : ℝ) • (pos 0 - pos 1) := by
    module
  exact this

/-- Non-vacuity: with two robots whose distance graph is connected (distance at most `V`),
the midpoint algorithm gathers (after one round, and stays). -/
theorem midpoint_gathers_connected_pair (V : ℝ) (hV : 0 < V) (pos0 : Fin 2 → Pt)
    (h : ‖pos0 1 - pos0 0‖ ≤ V) : GathersFrom midpoint V pos0 := by
  refine ⟨1, ?_⟩
  have key : ∀ t, 1 ≤ t → run midpoint V pos0 t 0 = run midpoint V pos0 t 1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact step_midpoint V pos0 h
    | succ t ht ih =>
      apply step_midpoint
      rw [← ih]; simpa using hV.le
  intro t ht i j
  have k := key t ht
  fin_cases i <;> fin_cases j
  · rfl
  · exact k
  · exact k.symm
  · rfl

end MobilityMatters.Variants.Gathering.LimitedCompass
