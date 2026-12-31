module

public import MobilityMatters.Assemble.Matter.Assumptions.Goal
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Strong
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.SimplyConnected
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
public import MobilityMatters.Survey.ShapeFormationAmoebots.Goal

@[expose] public section

/-!
# Programmable matter: the goal of the variant `deterministic` of `shape-formation-amoebots`

Hub task 1391 (brief of 25 Nov 2026, from the acceptance of audit task 316: contract-316.md D2 as
amended, indep-316.md findings 9-10 and (G)6).  [DiLuna2020Shape] asks the particles to "form a
shape equivalent to SF", two shapes being equivalent when they differ by "a translation, a
rotation, an isotropic scaling by a positive factor, and an optional reflection" (pp. 8-10,
l. 331-409).  The family goal (`Goal/ShapeFormationAmoebots.lean`) asks instead for a translate of
an arbitrary connected target of `n` nodes.  This file gives the variant its own goal,
`ExecGoalEquiv` (`Survey/ShapeFormationAmoebots/Goal.lean`, task 316), as task 316 did for
`silbot-line` (`SilbotLine.lean`).

| source | Lean | status |
|---|---|---|
| a shape equivalent to SF, up to a lattice isometry and a scaling (pp. 8-10) | `task`: `ExecGoalEquiv e w.target`, a lattice congruent copy of `scaledComplex s w.target`, `s ≥ 1`, kept | DEFINED |
| SF is the minimal base shape (Lemma 1, pp. 9-10) | `input`: `BaseShape w.target` (finite, connected, an edge, `MinimalTarget`) | DEFINED |
| the final particles may be expanded ("the particles do not have to be contracted to form a shape", p. 13) | no contraction conjunct in `task` | DEFINED |
| contracted start (p. 8) | `input`: every particle's tail is `none` (engine finding E3) | DEFINED |
| termination (p. 13) | D9 caveat: read on the occupied set ("stays equal from `T` on"), not as "no particle contracts or expands afterwards" | DEFINED (weaker reading, caveat) |
| the edge target of Thm 2 (p. 13) is a base shape | `minimalTarget_edge`, `baseShape_edge` | PROVED |
| sanity: some program meets the goal on some admitted instance | `goal_met` (the stationary program on the contracted edge start) | PROVED |
| sanity: not every program does | `not_every_program` (the stationary program on one particle) | PROVED |

`taskAt` is the task with its witness fixed at the round `T` (`ExecGoalEquivAt`), so the task
holds exactly when `taskAt` holds at some round (`task_iff_exists_taskAt`).

The sanity facts are stated over `Amoebot.assembleT ax g P` for the parts `P` of the variant (the
assumption values of `model_deterministic`: no orientation, strong scheduler, adversarial
activation, constant memory, simply connected start, connected, moving, and this goal), so they
hold for `model_deterministic` with `P := parts_deterministic` (`rfl`).
NOT FORMALISED (as in `Goal.lean`): the constant base size `m` and `n ≥ Θ(m³)` (Thm 9), the
symmetry condition of Thm 1, and the faces of SF (`scaledComplex` reads `F` as its induced
closed complex).
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.Deterministic

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.ShapeFormationAmoebots (scaledComplex LatticeCongruent latLinear latRot
  latRefl MinimalTarget BaseShape HasEdge ExecGoalEquiv ExecGoalEquivAt latLinear_injective
  hasEdge_edge not_latticeCongruent_singleNode latticeCongruent_refl dirVec_coord_ne_zero
  occupiedSet singleNode)

/-- The goal of the variant `deterministic`: the particles form a shape equivalent to the base
shape of the instance, up to a lattice isometry and an integer scaling, and keep it
([DiLuna2020Shape], pp. 8-10; expanded particles allowed at the end, p. 13); the input is a
base shape target and a contracted start (p. 8). -/
def meaning : Goal.Meaning where
  task _ w e := ExecGoalEquiv e w.target
  taskAt _ w e T := ExecGoalEquivAt e w.target T
  input w := BaseShape w.target ∧ ∀ i, (w.init i).tail = none

/-- The task holds exactly when the task at some round holds (the same witness). -/
theorem task_iff_exists_taskAt {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) :
    meaning.task p w e ↔ ∃ T, meaning.taskAt p w e T := Iff.rfl

/-! ## The edge target of [DiLuna2020Shape] Thm 2 is a base shape -/

/-- The **edge** `{(0, 0), (1, 0)}`: the target of row 3 (`LineWorkLower.blockEdgeInstance`). -/
def edgeShape : Set Node := {(0, 0), (1, 0)}

theorem mem_edgeShape {x : Node} : x ∈ edgeShape ↔ x = (0, 0) ∨ x = (1, 0) := by
  simp [edgeShape]

/-- The edge holds no triangle of the lattice. -/
theorem edgeShape_no_triangle (u : Node) (d : ZMod 6) (hu : u ∈ edgeShape)
    (h1 : u + dirVec d ∈ edgeShape) (h2 : u + dirVec (d + 1) ∈ edgeShape) : False := by
  rw [mem_edgeShape] at hu h1 h2
  rcases hu with rfl | rfl
  · revert h1 h2; revert d; decide
  · revert h1 h2; revert d; decide

/-- The closed complex of the edge, at scale one, is the edge. -/
theorem scaledComplex_one_edgeShape : scaledComplex 1 edgeShape = edgeShape := by
  ext p
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, d, hd, j, hj, rfl⟩ | ⟨u, hu, d, hd, hd', -⟩)
    · rwa [one_nsmul]
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · simpa using hu
      · simpa using hd
    · exact (edgeShape_no_triangle u d hu hd hd').elim
  · intro hp
    exact Or.inl ⟨p, hp, (one_nsmul p).symm⟩

theorem latRot_nsmul (s : ℕ) (p : Node) : latRot (s • p) = s • latRot p := by
  ext <;> simp only [latRot, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk] <;>
    simp only [nsmul_eq_mul] <;> ring

theorem latRefl_nsmul (s : ℕ) (p : Node) : latRefl (s • p) = s • latRefl p :=
  Prod.ext rfl rfl

theorem latRot_iterate_nsmul (n s : ℕ) (p : Node) : latRot^[n] (s • p) = s • latRot^[n] p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, latRot_nsmul, ih]

/-- A lattice isometry commutes with the integer scalings. -/
theorem latLinear_nsmul (r : Fin 6) (b : Bool) (s : ℕ) (p : Node) :
    latLinear r b (s • p) = s • latLinear r b p := by
  cases b
  · simp only [latLinear, Bool.false_eq_true, ite_false]
    exact latRot_iterate_nsmul _ _ _
  · simp only [latLinear, ite_true]
    rw [latRefl_nsmul, latRot_iterate_nsmul]

/-- Distinct multiples of a lattice direction are distinct. -/
theorem nsmul_dirVec_inj {i j : ℕ} (d : ZMod 6) (h : i • dirVec d = j • dirVec d) : i = j := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.smul_fst, Prod.smul_snd] at h1 h2
  simp only [nsmul_eq_mul] at h1 h2
  rcases dirVec_coord_ne_zero d with h3 | h3
  · exact_mod_cast mul_right_cancel₀ h3 h1
  · exact_mod_cast mul_right_cancel₀ h3 h2

/-- **The edge is minimal** (task 316 left it unproved): no shape scaled by `s ≥ 2` is lattice
congruent to the edge.  A scale `s ≥ 2` of a shape with an edge has at least three nodes; a scale
of a shape without an edge has its nodes `s` apart, and a lattice isometry keeps that. -/
theorem minimalTarget_edge : MinimalTarget edgeShape := by
  intro F' s hs ⟨r, b, v, h⟩
  rw [scaledComplex_one_edgeShape] at h
  have hf : Function.Injective (fun p => latLinear r b p + v) :=
    fun x y hxy => latLinear_injective r b (add_right_cancel hxy)
  have hsub : ∀ x ∈ scaledComplex s F',
      latLinear r b x + v = (0, 0) ∨ latLinear r b x + v = (1, 0) := by
    intro x hx
    have : latLinear r b x + v ∈ edgeShape := by
      rw [h]; exact Set.mem_image_of_mem (fun p => latLinear r b p + v) hx
    exact mem_edgeShape.mp this
  by_cases hE : HasEdge F'
  · obtain ⟨u, hu, d, hd⟩ := hE
    have hx : ∀ j ≤ s, s • u + j • dirVec d ∈ scaledComplex s F' :=
      fun j hj => Or.inr (Or.inl ⟨u, hu, d, hd, j, hj, rfl⟩)
    have key : ∀ i j : ℕ, latLinear r b (s • u + i • dirVec d) + v =
        latLinear r b (s • u + j • dirVec d) + v → i = j :=
      fun i j hij => nsmul_dirVec_inj d (add_left_cancel (hf hij))
    rcases hsub _ (hx 0 (by omega)) with h0 | h0 <;>
      rcases hsub _ (hx 1 (by omega)) with h1 | h1 <;>
      rcases hsub _ (hx 2 hs) with h2 | h2
    all_goals first
      | exact absurd (key 0 1 (h0.trans h1.symm)) (by omega)
      | exact absurd (key 0 2 (h0.trans h2.symm)) (by omega)
      | exact absurd (key 1 2 (h1.trans h2.symm)) (by omega)
  · have hpt : ∀ x ∈ scaledComplex s F', ∃ u ∈ F', x = s • u := by
      rintro x (⟨u, hu, rfl⟩ | ⟨u, hu, d, hd, -⟩ | ⟨u, hu, d, hd, -⟩)
      · exact ⟨u, hu, rfl⟩
      · exact absurd ⟨u, hu, d, hd⟩ hE
      · exact absurd ⟨u, hu, d, hd⟩ hE
    have h0 : ((0, 0) : Node) ∈ (fun p => latLinear r b p + v) '' scaledComplex s F' := by
      rw [← h]; exact mem_edgeShape.mpr (Or.inl rfl)
    have h1 : ((1, 0) : Node) ∈ (fun p => latLinear r b p + v) '' scaledComplex s F' := by
      rw [← h]; exact mem_edgeShape.mpr (Or.inr rfl)
    obtain ⟨x, hx, hfx⟩ := h0
    obtain ⟨y, hy, hfy⟩ := h1
    obtain ⟨u, -, rfl⟩ := hpt x hx
    obtain ⟨u', -, rfl⟩ := hpt y hy
    simp only [latLinear_nsmul] at hfx hfy
    have e1 := congrArg Prod.fst hfx
    have e2 := congrArg Prod.fst hfy
    simp only [Prod.fst_add, Prod.smul_fst] at e1 e2
    simp only [nsmul_eq_mul] at e1 e2
    have hs' : (2 : ℤ) ≤ s := by exact_mod_cast hs
    generalize (latLinear r b u).1 = a at e1
    generalize (latLinear r b u').1 = a' at e2
    have e3 : (s : ℤ) * (a' - a) = 1 := by
      have : (1 : ℤ) = (1 : ℤ) - 0 := by norm_num
      rw [mul_sub]; linarith
    rcases le_or_gt (a' - a) 0 with h4 | h4 <;> nlinarith

/-- The line of `n` nodes is the edge for `n = 2`. -/
theorem lineNodes_two : lineNodes 2 = edgeShape := by
  ext x
  rw [mem_edgeShape]
  constructor
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · left; simp
    · right; simp
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp⟩

/-- **The edge is a base shape**: finite, connected, with an edge, and minimal. -/
theorem baseShape_edge : BaseShape edgeShape := by
  refine ⟨(Set.finite_singleton _).insert _, ?_, hasEdge_edge, minimalTarget_edge⟩
  rw [← lineNodes_two]; exact lineNodes_connected 2 (by norm_num)

/-! ## Sanity over the model of the variant -/

/-- The line of one node is one node. -/
theorem lineNodes_one : lineNodes 1 = singleNode := by
  ext x
  show (∃ i : ℕ, i < 1 ∧ x = ((i : ℤ), 0)) ↔ x = (0, 0)
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain rfl : i = 0 := by omega
    simp
  · rintro rfl
    exact ⟨0, by norm_num, by simp⟩

/-- Off row `0`, a node reaches every node east of it outside a shape on row `0`. -/
theorem reach_east_row {S : Set Node} (hS : ∀ p ∈ S, p.2 = 0) {a b : ℤ} (hb : b ≠ 0) (k : ℕ)
    (h₁ : (a, b) ∉ S) (h₂ : (a + k, b) ∉ S) :
    (MobilityMatters.Matter.lattice.induce Sᶜ).Reachable ⟨(a, b), h₁⟩ ⟨(a + k, b), h₂⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (a + k, b) ∉ S := fun h => hb (hS _ h)
    refine (ih hk).trans (SimpleGraph.Adj.reachable ?_)
    show MobilityMatters.Matter.lattice.Adj (a + k, b) (a + ((k + 1 : ℕ) : ℤ), b)
    exact ⟨0, by simp [dirVec]; ring⟩

/-- A shape on row `0` encloses no hole. -/
theorem not_isHoleNode_row {S : Set Node} (hS : ∀ p ∈ S, p.2 = 0) (x : Node) :
    ¬ IsHoleNode S x := by
  rintro ⟨hx, hfin⟩
  obtain ⟨a, b⟩ := x
  obtain ⟨b', hb', h', hreach⟩ : ∃ b' : ℤ, ∃ _ : b' ≠ 0, ∃ h' : (a, b') ∉ S,
      (MobilityMatters.Matter.lattice.induce Sᶜ).Reachable ⟨(a, b), hx⟩ ⟨(a, b'), h'⟩ := by
    by_cases hb : b = 0
    · subst hb
      refine ⟨1, one_ne_zero, fun h => one_ne_zero (hS _ h), SimpleGraph.Adj.reachable ?_⟩
      show MobilityMatters.Matter.lattice.Adj (a, 0) (a, 1)
      exact ⟨1, by simp [dirVec]⟩
    · exact ⟨b, hb, hx, SimpleGraph.Reachable.refl _⟩
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((a + k, b') : Node)) _ _ hfin
  · intro i j hij
    simpa using hij
  · intro k
    have hk : (a + k, b') ∉ S := fun h => hb' (hS _ h)
    exact ⟨hx, hk, hreach.trans (reach_east_row hS hb' k h' hk)⟩

/-- The line of `n ≥ 1` nodes is simply connected. -/
theorem lineNodes_simplyConnected (n : ℕ) (hn : 1 ≤ n) : SimplyConnectedShape (lineNodes n) :=
  ⟨lineNodes_connected n hn, not_isHoleNode_row (by rintro p ⟨i, -, rfl⟩; rfl)⟩

/-- The **stationary** program: one state, every particle stays put (constant memory). -/
def stayProg : MatterProgram 1 1 where
  init := 0
  compute _ s _ := (.stay, s, fun _ => none)
  leader _ := False
  battery _ := 0
  harvest _ := 0
  spin _ := 0
  particles := 1
  bound := 0

/-- Under a program whose action is always `stay`, no particle ever moves. -/
theorem stay_positions {k q : ℕ} {p : MatterProgram k q}
    (hp : ∀ v s m, (p.compute v s m).1 = .stay) (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n))
    (h0 : e.conf 0 = initialConfiguration (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)
      (fun i => w.init i)) :
    ∀ t i, (e.conf t i).1.1 = w.init i := by
  intro t
  induction t with
  | zero => intro i; rw [h0]; rfl
  | succ t ih =>
      intro i
      rw [e.step_eq t]
      by_cases hi : i ∈ e.sched t
      · rw [step_active_position _ _ _ _ _ hi]
        show moveFrom _ _ _ (p.compute _ _ _).1 = _
        rw [hp]
        exact ih i
      · rw [step_inactive _ _ _ _ _ hi]; exact ih i

/-- The round-robin schedule: particle `t mod n` alone in round `t`. -/
def rrSched (n : ℕ) (hn : 0 < n) : RoundSchedule (Fin n) :=
  fun t => {⟨t % n, Nat.mod_lt t hn⟩}

theorem rrSched_sequential (n : ℕ) (hn : 0 < n) : IsSequential (rrSched n hn) := by
  refine ⟨fun t => ⟨_, rfl⟩, ?_⟩
  intro a t
  refine ⟨n * t + a.val, ?_, ?_⟩
  · have : t ≤ n * t := Nat.le_mul_of_pos_left t hn
    omega
  · simp only [rrSched, Set.mem_singleton_iff]
    ext
    simp [Nat.mod_eq_of_lt a.isLt]

/-- The parts of the variant `deterministic` with this goal (the value files of
`parts_deterministic` after the generator step of hub task 1391). -/
abbrev variantParts : Amoebot.Parts where
  orientation := Assumptions.Model.Orientation.None.meaning
  scheduler := Assumptions.Model.Scheduler.Strong.meaning
  activation := Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assumptions.Model.Memory.Constant.meaning
  shape := Assumptions.Model.Shape.SimplyConnected.meaning
  connectivity := Assumptions.Model.Connectivity.Connected.meaning
  movement := Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := meaning

/-- The contracted start of `L` particles on a line, with the edge as its target. -/
def lineEdgeInstance (L : ℕ) : MatterInstance := { lineInstance L with target := edgeShape }

/-- The stationary program as an algorithm of the variant's model. -/
def stayAlgo (ax : MatterAxes) (g : MatterGoal) : (Amoebot.assembleT ax g variantParts).Algo :=
  ⟨1, 1, stayProg, ⟨Nat.one_pos, trivial⟩, rfl⟩

/-- The line start of `L ≥ 1` particles with the edge target is admitted. -/
theorem admits_lineEdge (ax : MatterAxes) (g : MatterGoal) (L : ℕ) (hL : 1 ≤ L) :
    (Amoebot.assembleT ax g variantParts).admits (stayAlgo ax g) (lineEdgeInstance L) := by
  refine (Amoebot.assembleT_admits _ _ _ _ _).2 ⟨⟨hL, ?_, lineInstance_physicallyValid L⟩,
    baseShape_edge, fun _ => rfl⟩
  show SimplyConnectedShape (lineInstance L).occupied
  rw [lineInstance_occupied]
  exact lineNodes_simplyConnected L hL

/-- Under the stationary program the occupied nodes stay the line. -/
theorem stay_occupied (L : ℕ)
    (e : Execution (amoebaSystem (Fin (lineEdgeInstance L).n))
      (({stayProg with particles := max 1 L} : MatterProgram 1 1).toAlgorithm
        (lineEdgeInstance L).n))
    (h0 : e.conf 0 = initialConfiguration (amoebaSystem (Fin (lineEdgeInstance L).n))
      (({stayProg with particles := max 1 L} : MatterProgram 1 1).toAlgorithm
        (lineEdgeInstance L).n) (fun i => (lineEdgeInstance L).init i)) (t : ℕ) :
    occupiedSet e t = lineNodes L :=
  (congrArg occupiedNodes (funext (stay_positions (fun _ _ _ => rfl) _ e h0 t))).trans
    (lineInstance_occupied L)

/-- **Sanity 1: the goal can be met.**  On the contracted edge start (two particles, target the
edge) the stationary program meets the goal under every admitted run of the variant's model
(with no move), and an admitted run exists. -/
theorem goal_met (ax : MatterAxes) (g : MatterGoal) :
    ∃ (u : (Amoebot.assembleT ax g variantParts).Algo)
      (w : (Amoebot.assembleT ax g variantParts).World),
      (Amoebot.assembleT ax g variantParts).admits u w ∧
        (Amoebot.assembleT ax g variantParts).Solves u w := by
  refine ⟨stayAlgo ax g, lineEdgeInstance 2, admits_lineEdge ax g 2 (by norm_num), ?_, ?_⟩
  · refine ⟨execOf _ (rrSched 2 (by norm_num)) (fun _ _ => ⟨0, false⟩)
      (initialConfiguration _ _ (fun i => (lineEdgeInstance 2).init i)), rfl, ?_, rfl,
      fun _ => trivial⟩
    exact rrSched_sequential 2 (by norm_num)
  · intro e he
    have hS := stay_occupied 2 e he.1
    have h2 : occupiedSet e 0 = scaledComplex 1 edgeShape :=
      (hS 0).trans (lineNodes_two.trans scaledComplex_one_edgeShape.symm)
    refine ⟨fun t => (congrArg ConnectedShape (hS t)).mpr (lineNodes_connected 2 (by norm_num)),
      trivial, 0, ⟨1, le_rfl, ?_⟩, fun t _ => (hS t).trans (hS 0).symm⟩
    exact (congrArg (fun A => LatticeCongruent A (scaledComplex 1 edgeShape)) h2).mpr
      (latticeCongruent_refl _)

/-- **Sanity 2: not every program meets the goal.**  On the contracted start of one particle
with the edge target (admitted), the stationary program never forms the edge. -/
theorem not_every_program (ax : MatterAxes) (g : MatterGoal) :
    ∃ (u : (Amoebot.assembleT ax g variantParts).Algo)
      (w : (Amoebot.assembleT ax g variantParts).World),
      (Amoebot.assembleT ax g variantParts).admits u w ∧
        ¬ (Amoebot.assembleT ax g variantParts).Solves u w := by
  refine ⟨stayAlgo ax g, lineEdgeInstance 1, admits_lineEdge ax g 1 le_rfl, ?_⟩
  intro hsol
  obtain ⟨e, he⟩ := hsol.1
  obtain ⟨-, -, T, ⟨s, hs, hc⟩, -⟩ := hsol.2 e he
  have hS := stay_occupied 1 e he.1 T
  have h2 : occupiedSet e T = singleNode := hS.trans lineNodes_one
  exact not_latticeCongruent_singleNode hasEdge_edge hs
    ((congrArg (fun A => LatticeCongruent A (scaledComplex s edgeShape)) h2).mp hc)

end MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.Deterministic
