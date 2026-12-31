module

public import MobilityMatters.Survey.PatternFormation.LimitedHahn.Forms
public import MobilityMatters.Formalization.Bound.PatternFormation.Limited
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# Pattern formation with limited visibility: the outstanding rows (hub task 933)

[Hahn2024Large] Thm 1.1 (arXiv 2404.02771v2 p.2, restated p.17), sufficiency half: "A connected
pattern P can be formed by |P| oblivious OBLOT robots with limited viewing range in the Fsync
model from a near-gathering I if and only if sym(I) | sym(P)".  The model `model_limited`
(regenerated at Lean 90d43de6c) is FSYNC, rigid, chirality, viewing range `1`, unit `known`,
oblivious, transparent point robots, frames re-chosen every round (Hahn p.2: "and even vary
over time").

The proof is split (hub task 933): this file is the **engine bridge** and the rows; the geometry
of the paper is `LimitedHahn.hahn_forms` (subtask 3994), stated on abstract FSYNC rounds.

* `step_eq`: in a fault-free FSYNC run of the program `hahnProgram rule`, the positions after
  round `t` are `fsyncStep rule F (frames of round t) (positions at t)`: every robot is active,
  its view is its own local position and the set of local positions within distance `1`, and
  it reaches the global point of its destination (by definition, after `step_active_position`).
* `claim_of_forms`: a rule that forms every pattern of `HahnClass` gives the bound row; the
  frames of an admitted run have determinant `1` (chirality) and scale `1` (unit `known`).
* The class is inhabited by `w₀`: two robots at distance `1` (team `any` asks for at least two
  robots), the pattern being their own positions.

| Source | Lean | Status |
|---|---|---|
| engine FSYNC round = abstract round | `step_eq` | PROVED |
| bridge: `Forms rule` → bound row | `claim_of_forms` | PROVED |
| [Hahn2024Large] Thm 1.1 (sufficiency), row `obligation_Hahn2024Large_limited_0` | `proof_Hahn2024Large_limited_0` | PROVED (through `hahn_forms`, subtask 3994; that rule forms a down-scaled copy of the pattern, which the row goal `SimilarTo` allows; it is not the no-down-scaling drawing algorithm of the paper) |
| colours tight at 0, row `obligation_optimal_colours_limited` | `proof_optimal_colours_limited` | PROVED (same statement; lower half vacuous at 0 colours) |
| class inhabited (both rows) | `proof_Hahn2024Large_limited_0_inhabited`, `proof_optimal_colours_limited_inhabited` | PROVED |
| [Hahn2024Large] Thm 2.2 (necessity) | — | NOT STATED (not a row of this task) |
-/

namespace MobilityMatters.Survey.PatternFormation.LimitedRemaining

open MobilityMatters.Plane MobilityMatters.Common MobilityMatters.Schedule
  MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models MobilityMatters.Survey.PatternFormation.LimitedHahn

/-- The local view of a robot of the variant (team index forgotten, no lights). -/
abbrev LView : Type :=
  planeView axes_limited.multiplicity.level axes_limited.memory.access 1 0

/-- **The program** (oblivious, no colours): the rule applied to the pattern, the own local
position and the observed set. -/
noncomputable def hahnProgram (rule : Multiset P → P → Finset P → P) :
    PlaneUniformProgram axes_limited where
  c := 1
  init := idleState axes_limited.memory
  initLight := idleLight axes_limited.memory
  compute := fun F v => (idleState axes_limited.memory, idleLight axes_limited.memory,
    rule F (show LView from v).own (show Finset P from (show LView from v).seen))

/-- **The engine's FSYNC round is the abstract round**: in a fault-free FSYNC run of the program,
the positions after round `t` are `fsyncStep` of the positions before it, with the adversary's
frames of round `t`. -/
theorem step_eq (rule : Multiset P → P → Finset P → P) {k : ℕ} (F : Multiset P)
    (e : PlaneRun axes_limited (((hahnProgram rule).run k).at F))
    (hs : IsFSync e.sched) (hf : NoFaults e) (t : ℕ) :
    (fun i => (e.conf (t + 1) i).1.1) =
      fsyncStep rule F (fun i => (e.adv t).frames i) (fun i => (e.conf t i).1.1) := by
  funext i
  have hi : i ∈ e.sched t := by rw [hs t]; exact Set.mem_univ i
  show (e.conf (t + 1) i).1.1 = _
  rw [hf t i, step_active_position _ _ _ _ _ hi]
  rfl

/-- The first unit vector. -/
noncomputable def e1 : P := EuclideanSpace.single 0 1

/-- The first unit vector `e1 := EuclideanSpace.single 0 1` has Euclidean norm `1`. The statement has no hypotheses; it is the unit-length fact used for the two-robot starting configuration `start₂`. -/
theorem norm_e1 : ‖e1‖ = 1 := by simp [e1]

/-- The first unit vector `e1` is not the zero position. The proof uses `norm_e1` and `norm_zero`: if `e1` were `0`, its norm would be `0`, contradicting that its norm is `1`. -/
theorem e1_ne_zero : e1 ≠ 0 := by
  intro h
  have := norm_e1
  rw [h, norm_zero] at this
  norm_num at this

/-- Two robots at distance `1`. -/
noncomputable def start₂ : Config 2 := ![0, e1]

/-- The starting configuration `start₂ := ![0, e1]` assigns distinct positions to distinct robots: it is injective as a function on `Fin 2`. This holds because the two entries `0` and `e1` are different, by `e1_ne_zero`. -/
theorem start₂_injective : Function.Injective start₂ := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [start₂, e1_ne_zero, e1_ne_zero.symm]

/-- Every pair of robots in the starting configuration `start₂ := ![0, e1]` is within distance `1`: for all `i j : Fin 2`, `dist (start₂ i) (start₂ j) ≤ 1`. The distance is `0` when `i = j` and `‖e1‖ = 1`, by `norm_e1`, when `i` and `j` are the two different indices. -/
theorem start₂_near : ∀ i j, dist (start₂ i) (start₂ j) ≤ 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [start₂, norm_e1, dist_comm]

/-- A nonempty pattern of diameter at most `1` is connected in the unit-disc graph. -/
theorem unitDiscConnected_of_near {F : Multiset P} {p : P} (hp : p ∈ F)
    (h : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1) : UnitDiscConnected F := by
  have : Nonempty {x : P // x ∈ F} := ⟨⟨p, hp⟩⟩
  refine ⟨fun a b => ?_⟩
  by_cases hab : a = b
  · rw [hab]
  · exact SimpleGraph.Adj.reachable (SimpleGraph.fromRel_adj _ a b |>.2 ⟨hab, Or.inl (h _ a.2 _ b.2)⟩)

/-- A world of the variant: two robots at distance `1`, their own positions as the pattern. -/
noncomputable def w₀ : model_limited.World :=
  ⟨⟨2, ⟨start₂, strongSnapshot start₂⟩⟩, by
    refine ⟨by simp [TeamOk, goal_limited, Problems.GatherAny], trivial, ?_⟩
    refine ⟨?_, start₂_injective, fun _ => ?_⟩
    · simp [strongSnapshot]
    · exact (Multiset.Nodup.map start₂_injective Finset.univ.nodup :
        (strongSnapshot start₂).Nodup)⟩

/-- `w₀` is in the class of the rows. -/
theorem w₀_class : (∀ i j, dist (w₀.1.2.start i) (w₀.1.2.start j) ≤ 1) ∧
    SymmetricityDivides w₀.1.2.start w₀.1.2.pattern ∧ UnitDiscConnected w₀.1.2.pattern := by
  refine ⟨start₂_near, dvd_refl _, ?_⟩
  show UnitDiscConnected (strongSnapshot start₂)
  refine unitDiscConnected_of_near (p := start₂ 0) (Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)) ?_
  intro x hx y hy
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hy
  exact start₂_near i j

/-- **The engine bridge**: a rule that forms every pattern of the class gives the bound row. -/
theorem claim_of_forms (rule : Multiset P → P → Finset P → P) (hR : Forms rule) :
    Claims.pattern_formation.obligation_Hahn2024Large_limited_0_at_model := by
  let u : Compose.UniformAlgo (parts_limited.readings axes_limited goal_limited) goal_limited :=
    ⟨hahnProgram rule, parts_limited.uniform_admissible axes_limited goal_limited rfl _⟩
  refine ⟨u, 0, ⟨⟨w₀, ⟨@Compose.composeT_admits axes_limited goal_limited parts_limited rfl u w₀,
    trivial⟩, w₀_class⟩, fun _ _ => le_of_eq rfl, trivial, trivial, ?_⟩⟩
  rintro w ⟨-, hcls⟩
  have hkT : TeamOk goal_limited.team w.1.1 := w.2.1
  have hrun : Compose.uniformRun axes_limited goal_limited
      (parts_limited.readings axes_limited goal_limited)
      (parts_limited.admitsIdle axes_limited goal_limited rfl) u () w.1.1 =
      ⟨w.1.1, u.1.run w.1.1, u.2 _ hkT⟩ := by
    simp only [Compose.uniformRun, hkT, ↓reduceDIte]
    rfl
  show (Compose.modelOf axes_limited goal_limited
    (parts_limited.readings axes_limited goal_limited)).Solves
    (Compose.uniformRun axes_limited goal_limited
      (parts_limited.readings axes_limited goal_limited)
      (parts_limited.admitsIdle axes_limited goal_limited rfl) u () w.1.1) w
  rw [hrun]
  show _ = _ ∧ (if (parts_limited.readings axes_limited goal_limited).events then _ else _)
  refine ⟨rfl, ?_⟩
  have hev : ¬ (parts_limited.readings axes_limited goal_limited).events :=
    fun h => MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync.eventGuard_iff.1 h.1
  simp only [hev, ↓reduceIte]
  intro h e h0 hsched hfr hflt
  obtain ⟨hcard, hinj, hset⟩ :
      w.1.2.pattern.card = w.1.1 ∧ Function.Injective w.1.2.start ∧
        (goal_limited.patternSet = true → w.1.2.pattern.Nodup) := w.2.2.2
  have hp0 : (fun i => (e.conf 0 i).1.1) = w.1.2.start := by
    funext i
    rw [h0]
    rfl
  have hfr' : ∀ t i, UnitChiralFrame ((e.adv t).frames i) := fun t i =>
    ⟨mem_chiralityFrames_similarity.1
      (show ((e.adv t).frames i).similarity ∈ Common.Plane.chiralityFrames from hfr.1 t i),
      hfr.2 t i⟩
  show GoalTerminating (fun t i => (e.conf t i).1.1) w.1.2.pattern
  refine hR w.1.2.pattern (fun t i => (e.conf t i).1.1) (fun t i => (e.adv t).frames i)
    ?_ hfr' (step_eq rule _ e (show IsFSync e.sched from hsched) (show NoFaults e from hflt))
  rw [hp0]
  exact ⟨hcard, hset rfl, hinj, hcls.1, hcls.2.1, hcls.2.2⟩

/-- **Row `obligation_Hahn2024Large_limited_0`** ([Hahn2024Large] Thm 1.1, sufficiency). -/
theorem proof_Hahn2024Large_limited_0 :
    Claims.pattern_formation.obligation_Hahn2024Large_limited_0_at_model := by
  obtain ⟨rule, hR⟩ := hahn_forms
  exact claim_of_forms rule hR

/-- **Row `obligation_optimal_colours_limited`**: the same statement (0 colours; the lower half
of the tightness is vacuous at 0). -/
theorem proof_optimal_colours_limited :
    Claims.pattern_formation.obligation_optimal_colours_limited_at_model :=
  proof_Hahn2024Large_limited_0

/-- The class of `obligation_Hahn2024Large_limited_0_at_model` is inhabited. -/
theorem proof_Hahn2024Large_limited_0_inhabited :
    Claims.pattern_formation.obligation_Hahn2024Large_limited_0_at_model_inhabited := by
  let u : model_limited.Algo :=
    ⟨hahnProgram (fun _ p _ => p), parts_limited.uniform_admissible axes_limited goal_limited rfl _⟩
  exact ⟨u, w₀, Compose.composeT_admits _ rfl u w₀, w₀_class⟩

/-- The class of `obligation_optimal_colours_limited_at_model` is inhabited. -/
theorem proof_optimal_colours_limited_inhabited :
    Claims.pattern_formation.obligation_optimal_colours_limited_at_model_inhabited :=
  proof_Hahn2024Large_limited_0_inhabited

end MobilityMatters.Survey.PatternFormation.LimitedRemaining
