module

public import MobilityMatters.Survey.Dispersion.GridMemoryCore

@[expose] public section

/-!
A universal solver in the deliberate common-world/common-clock relaxation.
The rule has no own-index argument: it recovers the initial index solely from
its counted, unchanged label state and the world's label equivalence. Geometry,
initial placement and that equivalence are common information. No restriction
on ports, starts or label permutations is imposed here.
-/
namespace MobilityMatters.Survey.Dispersion.GridMemory

/-- Exactly `k` states, with the supplied initial label stored verbatim. The
configuration, current position and entry register are not needed by this rule. -/
def solver : Algorithm where
  states _ k := k
  init _ _ label := label
  act w t _ _ q _ :=
    let j := w.labels.symm q
    (q, GridTime.route (w.start j) (w.toGridInst.target j) (t + 1), none)

@[simp] theorem solver_states (s k : ℕ) : solver.states s k = k := rfl

@[simp] theorem solver_init (s k : ℕ) (label : Fin k) :
    solver.init s k label = label := rfl

/-- The only private information retained is the initial label. -/
@[simp] theorem solver_run_state (w : World) (t : ℕ) (i : Fin w.k) :
    (run solver w t).st i = w.labels i := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change (run solver w t).st i = w.labels i
      exact ih

/-- Inverting the stored label recovers the initial index, not an uncharged
own-index input to the rule. -/
@[simp] theorem solver_run_pos (w : World) (t : ℕ) (i : Fin w.k) :
    (run solver w t).pos i =
      GridTime.route (w.start i) (w.toGridInst.target i) t := by
  cases t with
  | zero =>
      change w.start i = GridTime.route (w.start i) (w.toGridInst.target i) 0
      exact (GridTime.route_zero _ _).symm
  | succ t =>
      change
        GridTime.route (w.start (w.labels.symm ((run solver w t).st i)))
          (w.toGridInst.target (w.labels.symm ((run solver w t).st i))) (t + 1) =
        GridTime.route (w.start i) (w.toGridInst.target i) (t + 1)
      rw [solver_run_state, Equiv.symm_apply_apply]

@[simp] theorem solver_run_entry (w : World) (t : ℕ) (i : Fin w.k) :
    (run solver w t).entry i = none := by
  cases t <;> rfl

/-- The complete execution invariant, including the unused entry register. -/
theorem solver_run_spec (w : World) (t : ℕ) (i : Fin w.k) :
    (run solver w t).st i = w.labels i ∧
    (run solver w t).pos i =
      GridTime.route (w.start i) (w.toGridInst.target i) t ∧
    (run solver w t).entry i = none :=
  ⟨solver_run_state w t i, solver_run_pos w t i, solver_run_entry w t i⟩

/-- Every prescribed move is a stay or one grid edge, for arbitrary ports. -/
theorem solver_legal (w : World) : Legal solver w := by
  intro t i
  rw [solver_run_pos, solver_run_pos]
  exact GridTime.route_step (w.start i) (w.toGridInst.target i) t

/-- Every robot is permanently at its own distinct target by round `2 * s`. -/
theorem solver_eq_target (w : World) (t : ℕ) (ht : 2 * w.s ≤ t) :
    (run solver w t).pos = w.toGridInst.target := by
  funext i
  rw [solver_run_pos]
  exact GridTime.route_done (w.start i) (w.toGridInst.target i) ht

/-- From round `2 * s` on, the robots of `solver` occupy pairwise distinct nodes: positions
equal the targets (`solver_eq_target`), which are injective. This is the dispersion
witness used by `solver_solves`. -/
theorem solver_dispersed (w : World) (t : ℕ) (ht : 2 * w.s ≤ t) :
    Function.Injective (run solver w t).pos := by
  rw [solver_eq_target w t ht]
  exact w.toGridInst.target_injective

/-- The dispersed tail is stationary, not just a successful snapshot. -/
theorem solver_stops (w : World) (t : ℕ) (ht : 2 * w.s ≤ t) :
    (run solver w (t + 1)).pos = (run solver w t).pos := by
  rw [solver_eq_target w (t + 1) (by omega), solver_eq_target w t ht]

/-- All three configuration fields are constant throughout the final tail. -/
theorem solver_permanent_tail (w : World) (t u : ℕ)
    (ht : 2 * w.s ≤ t) (hu : 2 * w.s ≤ u) :
    run solver w t = run solver w u := by
  apply MobilityMatters.Papers.DispersionModel.Cfg.ext
  · rw [solver_eq_target w t ht, solver_eq_target w u hu]
  · funext i
    rw [solver_run_state, solver_run_state]
  · funext i
    rw [solver_run_entry, solver_run_entry]

/-- One algorithm solves every world, with arbitrary starts and label permutation. -/
theorem solver_solves (w : World) : Solves solver w :=
  ⟨solver_legal w, ⟨2 * w.s, solver_dispersed w (2 * w.s) le_rfl⟩⟩

/-- Some algorithm solves every world of this relaxation: `solver` is the witness, via
`solver_solves`. No other file uses this statement. -/
theorem solver_universal : ∃ A : Algorithm, ∀ w : World, Solves A w :=
  ⟨solver, solver_solves⟩

/-- Counted memory is exactly the ceiling binary logarithm of the team size.
Neither the common world nor the common clock is charged in this relaxation. -/
@[simp] theorem solver_bits (w : World) : bits solver w = Nat.clog 2 w.k := by
  change MobilityMatters.Common.bits (S := Fin w.k) = Nat.clog 2 w.k
  exact MobilityMatters.Common.bits_fin w.k

/- The smaller-state idle candidate is defined once in GridMemoryLower. -/

end MobilityMatters.Survey.Dispersion.GridMemory
