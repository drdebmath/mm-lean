module

public import MobilityMatters.Assemble.Matter
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-! Uniform amoebot programs. The legacy particle count is normalised to one;
`run` replaces it with the instance team. No count enters `compute`.

Generator integration (not performed here): add `TEAM_ROLE = input` for leader
 election, shape formation (including hybrid), coating, scattering, separation,
 compression, alignment, convex hull, bridging, and energy distribution of
 amoebots, and centralised transformations. Generate `assembleT` and its
 `assembleT_teamAt` check. Emit `ClaimT`, `QuestionT`, `QuestionOnT`,
 `NeedsAgents`, `AgentComplexityIsT`, `NeedsOmegaT`/`NeedsOmegaTimeT`, and
 `ThetaBoundT`/`ThetaBoundTimeT` as appropriate; colours use `coloursAt`.
 Big-O constants and each lower-bound constant must be independent of the team.
 Centralised transformations count modules in `teamAt`, while retaining one
 controller in legacy `agents`. The model's plan semantics itself is unchanged.
 Never promote an exact-two witness to an unrestricted claim. -/

namespace MobilityMatters.Assemble.Matter

open MobilityMatters.Formalization

/-- A program with fixed state and orientation alphabets, independent of the team.
The legacy count is a canonical placeholder; the bound remains the connectivity
endpoint used by the existing semantics, not a bound chosen from the team. -/
abbrev UniformMatterProgram (axes : MatterAxes) : Type :=
  Σ k q : ℕ, {p : MatterProgram k q // p.Admissible axes ∧ p.particles = 1}

/-- Changing only the legacy count does not affect admissibility at a positive team. -/
theorem admissible_set_particles {k q : ℕ} {axes : MatterAxes}
    (p : MatterProgram k q) (hp : p.Admissible axes) (n : ℕ) (hn : 0 < n) :
    ({p with particles := n} : MatterProgram k q).Admissible axes := by
  cases hm : axes.memory <;> simp only [MatterProgram.Admissible, hm] at hp ⊢
  · exact ⟨hn, hp.2⟩
  · exact hn

/-- Forget the per-team count without changing the program or its endpoint. -/
def uniformOfAlgorithm {axes : MatterAxes} (a : MatterAlgorithm axes) :
    UniformMatterProgram axes :=
  ⟨a.1, a.2.1, {a.2.2.1 with particles := 1},
    admissible_set_particles a.2.2.1 a.2.2.2 1 (by decide), rfl⟩

/-- Instantiate the same rule at any count. At zero, the placeholder `1` makes
an admissible legacy algorithm; consequently the zero-particle instance is not admitted. -/
def UniformMatterProgram.run {axes : MatterAxes} (u : UniformMatterProgram axes)
    (n : ℕ) : MatterAlgorithm axes :=
  ⟨u.1, u.2.1, {u.2.2.1 with particles := max 1 n},
    admissible_set_particles u.2.2.1 u.2.2.2.1 (max 1 n) (by omega)⟩

@[simp] theorem run_particles {axes : MatterAxes} (u : UniformMatterProgram axes) (n : ℕ) :
    (u.run n).2.2.1.particles = max 1 n := rfl

@[simp] theorem run_compute {axes : MatterAxes} (u : UniformMatterProgram axes) (n : ℕ) :
    (u.run n).2.2.1.compute = u.2.2.1.compute := rfl

/-- Instantiation reverses forgetting at the original, necessarily positive team. -/
theorem uniformOfAlgorithm_run {axes : MatterAxes} (a : MatterAlgorithm axes) :
    (uniformOfAlgorithm a).run a.2.2.1.particles = a := by
  obtain ⟨k, q, p, hp⟩ := a
  have hn : 0 < p.particles := by
    cases hm : axes.memory <;> simp only [MatterProgram.Admissible, hm] at hp
    · exact hp.1
    · exact hp
  simp only [uniformOfAlgorithm, UniformMatterProgram.run, Nat.max_eq_right (by omega : 1 ≤ p.particles)]

/-- Normalisation after instantiation recovers the same uniform program. -/
theorem uniformOfAlgorithm_run_back {axes : MatterAxes} (u : UniformMatterProgram axes)
    (n : ℕ) : uniformOfAlgorithm (u.run n) = u := by
  obtain ⟨k, q, p, hp, hcount⟩ := u
  simp only [uniformOfAlgorithm, UniformMatterProgram.run]
  cases p
  simp_all
  exact hcount.symm

/-- The amoebot model with one rule for every positive team. -/
noncomputable def amoebaModelT (axes : MatterAxes) (goal : MatterGoal) : Model :=
  (amoebaModel axes goal).teamFromInstance (UniformMatterProgram axes)
    (Knowledge.nothing _) (fun u _ n => u.run n)

@[simp] theorem amoebaModelT_teamAt (axes : MatterAxes) (goal : MatterGoal)
    (u : (amoebaModelT axes goal).Algo) (w : MatterInstance) :
    (amoebaModelT axes goal).teamAt u w = w.n := rfl

/-- Admission is independent of the program and requires a nonempty team. -/
theorem amoebaModelT_admits (axes : MatterAxes) (goal : MatterGoal)
    (u : UniformMatterProgram axes) (w : MatterInstance) :
    (amoebaModelT axes goal).admits u w ↔
      0 < w.n ∧ Shape.holds axes.shape w.occupied ∧ w.PhysicallyValid := by
  change (w.n = max 1 w.n ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨h, hs, hp⟩
    have : 1 ≤ w.n := by omega
    exact ⟨by omega, hs, hp⟩
  · rintro ⟨hn, hs, hp⟩
    exact ⟨Nat.max_eq_right (by omega) |>.symm, hs, hp⟩

/-- The old algorithm and its uniform form agree on every instance it admits. -/
theorem run_uniformOfAlgorithm_of_admits {axes : MatterAxes} {goal : MatterGoal}
    (a : (amoebaModel axes goal).Algo) (w : MatterInstance)
    (h : (amoebaModel axes goal).admits a w) :
    (uniformOfAlgorithm a).run w.n = a := by
  change w.n = a.2.2.1.particles ∧ _ at h
  rw [h.1]
  exact uniformOfAlgorithm_run (a : MatterAlgorithm axes)

/-- On the old algorithm's own team all execution semantics and measures agree. -/
theorem uniform_transfer {axes : MatterAxes} {goal : MatterGoal}
    (a : MatterAlgorithm axes) (w : MatterInstance)
    (hn : w.n = a.2.2.1.particles) :
    ((amoebaModelT axes goal).admits (uniformOfAlgorithm a) w ↔
      (amoebaModel axes goal).admits a w) ∧
    ((amoebaModelT axes goal).Solves (uniformOfAlgorithm a) w ↔
      (amoebaModel axes goal).Solves a w) ∧
    (amoebaModelT axes goal).time (uniformOfAlgorithm a) w =
      (amoebaModel axes goal).time a w ∧
    ((amoebaModelT axes goal).timeBounded (uniformOfAlgorithm a) w ↔
      (amoebaModel axes goal).timeBounded a w) ∧
    (amoebaModelT axes goal).bits (uniformOfAlgorithm a) w =
      (amoebaModel axes goal).bits a w ∧
    (amoebaModelT axes goal).coloursAt (uniformOfAlgorithm a) w =
      (amoebaModel axes goal).colours a := by
  have heq : (uniformOfAlgorithm a).run w.n = a := by
    rw [hn]
    exact uniformOfAlgorithm_run a
  change ((amoebaModel axes goal).admits ((uniformOfAlgorithm a).run w.n) w ↔ _) ∧
    ((amoebaModel axes goal).Solves ((uniformOfAlgorithm a).run w.n) w ↔ _) ∧
    (amoebaModel axes goal).time ((uniformOfAlgorithm a).run w.n) w = _ ∧
    ((amoebaModel axes goal).timeBounded ((uniformOfAlgorithm a).run w.n) w ↔ _) ∧
    (amoebaModel axes goal).bits ((uniformOfAlgorithm a).run w.n) w = _ ∧
    (amoebaModel axes goal).colours ((uniformOfAlgorithm a).run w.n) = _
  simp only [heq, iff_self, and_self]

/-- Conversely, on team `n`, the uniform program is exactly its legacy
instantiation; the instance determines which instantiation is run. -/
theorem uniform_run_transfer (axes : MatterAxes) (goal : MatterGoal)
    (u : UniformMatterProgram axes) (w : MatterInstance) :
    ((amoebaModelT axes goal).admits u w ↔ (amoebaModel axes goal).admits (u.run w.n) w) ∧
    ((amoebaModelT axes goal).Solves u w ↔ (amoebaModel axes goal).Solves (u.run w.n) w) ∧
    (amoebaModelT axes goal).time u w = (amoebaModel axes goal).time (u.run w.n) w ∧
    ((amoebaModelT axes goal).timeBounded u w ↔
      (amoebaModel axes goal).timeBounded (u.run w.n) w) := by
  exact ⟨Iff.rfl, Iff.rfl, rfl, Iff.rfl⟩

/-- A controller chooses a plan from the complete input instance.  This is a
mathematical controller, with no computability or running-time guarantee for
constructing the plan; the measured time counts only transformation moves. -/
noncomputable def centralisedModelT (axes : MatterAxes) (goal : MatterGoal) : Model :=
  { assumptions := axesToAssumptions axes goal
    World := Survey.CentralisedTransformations.Instance
    Algo := Survey.CentralisedTransformations.Instance → CentralPlan
    goal := fun alg w => CentralGoal axes (alg w) w
    Solves := fun alg w => CentralGoal axes (alg w) w
    team := fun w => w.start.ncard
    size := fun w => w.start.ncard
    edges := fun _ => 0
    degree := fun _ => 4
    agents := fun _ => 1
    colours := fun _ => 0
    bits := fun _ _ => 0
    time := fun alg w => centralTime axes (alg w) w
    timeBounded := fun alg w => ∃ m, CentralTimeBound axes (alg w) w m
    teamAt := fun _ w => w.start.ncard }

/-- Necessary input restrictions; these do not assert that the engine captures
all source-specific preconditions.  The 3D hybrid variant has no 3D engine and
is deliberately excluded rather than interpreted as a planar instance. -/
def familyInput (axes : MatterAxes) (family : MatterFamily) (w : MatterInstance) : Prop :=
  match family with
  | .shapeFormation => w.target.Finite ∧ w.target.ncard = w.n ∧
      MobilityMatters.Matter.ConnectedShape w.target
  | .hybridShapeFormation => axes.space = .twoD
  | .compression | .separation => 1 < w.α
  | .alignment => 0 ≤ w.δ ∧ w.δ ≤ 1
  | .scattering => Survey.ScatteringAmoebots.ContractedInit w.init
  | _ => True

/-- The team-from-instance amoebot model with the extra input restriction `familyInput` for the goal family: it is `amoebaModelT axes goal` with admission strengthened to the old admission together with `familyInput axes goal.family w`. All other fields (solving, time, bits, colours, team) are unchanged. -/
noncomputable def restrictedAmoebaModelT (axes : MatterAxes) (goal : MatterGoal) : Model :=
  { amoebaModelT axes goal with
    admits := fun u w => (amoebaModelT axes goal).admits u w ∧ familyInput axes goal.family w }

/-- The team-from-instance assembler for all Matter families. -/
noncomputable def assembleT (axes : MatterAxes) (goal : MatterGoal) : Model :=
  match goal.family with
  | .centralisedTransformations => centralisedModelT axes goal
  | .leaderElection => amoebaModelT axes goal
  | _ => restrictedAmoebaModelT axes goal

@[simp] theorem assembleT_assumptions (axes : MatterAxes) (goal : MatterGoal) :
    (assembleT axes goal).assumptions = axesToAssumptions axes goal := by
  rcases goal with ⟨f, m⟩
  cases f <;> rfl

/-- In the assembled model `assembleT axes goal`, the team of any algorithm on any instance is the instance team `team w`, independent of the algorithm. Proved by case analysis on the goal family; each case holds by `rfl`. -/
theorem assembleT_teamAt (axes : MatterAxes) (goal : MatterGoal)
    (u : (assembleT axes goal).Algo) (w : (assembleT axes goal).World) :
    (assembleT axes goal).teamAt u w = (assembleT axes goal).team w := by
  rcases goal with ⟨f, m⟩
  cases f <;> rfl

end MobilityMatters.Assemble.Matter
