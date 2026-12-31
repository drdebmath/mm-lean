module

public import MobilityMatters.Survey.Dispersion.TourWalkRows
public import MobilityMatters.Survey.Dispersion.Models.DynamicRing
public import MobilityMatters.Formalization.Claims.Dispersion.DynamicRing

@[expose] public section

/-!
# The variant `dynamic-ring` (11 Nov 2026)

**Since the dynamics environment (11 Nov 2026, `Assemble/GraphAgentsDynamic.lean`)**
`model_dynamic_ring` runs on dynamic rings: the adversary removes edges each round (the ring stays
connected), and a move through a removed edge is blocked; since the second batch of that day it is
the capability model (`assembleCap`).  The lower bound is proved on it in `CapTimeLower`
(`…_vacuous`: no solver is known); the upper bounds below are
theorems about the **static** model `staticDR` only (`…_static_engine`), not about the generated
model.  The text below is the account of the static engine, kept for the record.

* **The lower bound** `lb_Mondal2025DkDDynamicRing_dynamic_ring_0` (`Ω(n)` rounds when `k = n`)
  is proved over the generated model, with one constant (`c = 2`) for every program
  (`full_ring_time`: on the ring of `n = m + 3` nodes with all `n` agents on one node, after `r`
  synchronous rounds at most `2 r + 1` nodes are occupied).  A static ring is a `1`-interval
  connected dynamic ring whose adversary removes no edge, so the bound holds a fortiori for the
  dynamic rings of the survey.  Non-vacuity: the tour walker meets the goal on every admitted
  instance of the model (`solver_dynamic_ring`).
* **The upper bounds** of the variant (`Agarwalla2018DynamicRings_dynamic_ring_0`,
  `Mondal2025DkDDynamicRing_dynamic_ring_1`, `Mondal2025SimulatingChirality_dynamic_ring_2`,
  `optimal_memory_dynamic_ring`, `optimal_time_dynamic_ring`) are proved as generated, **but over
  static rings only**: the tour walker would not survive an adversary that removes the edge in
  front of a lone walker in every round.  They are theorems about the model as assembled, not
  about the survey's dynamic rings (`…_static`), and are booked with the qualifier
  `(STATIC ENGINE)`.
-/

namespace MobilityMatters.Survey.Dispersion.TourWalkDynamicRing

open Classical
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.RingTimeLower
open MobilityMatters.Survey.Dispersion.TourWalkRows

/-! ## The time lower bound with `k = n` -/

/-- **On the ring of `m + 3` nodes with `m + 3` agents on one node, the time is at least
`(n - 2) / 2`**, for every program of the fixed-team assembler that solves that instance. -/
theorem full_ring_time (axes : GraphAgentAxes)
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique) (hf : axes.faults = .none)
    (hin : axes.initial = .arbitrary ∨ axes.initial = .rooted)
    (ht : axes.topology = .arbitrary ∨ axes.topology = .ring)
    (hteam : axes.team = .any) (hsync : axes.timing = .sync)
    (hmem : axes.nodeMemory = .none) (m : ℕ)
    (alg : (compose axes familyGoal false (partsOf axes familyGoal)).Algo) (hk : alg.1.program.agents = m + 3)
    (hsol : (compose axes familyGoal false (partsOf axes familyGoal)).Solves alg (ringInst m (m + 3) (by omega)))
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    m + 3 ≤ 2 * (compose axes familyGoal false (partsOf axes familyGoal)).time alg (ringInst m (m + 3) (by omega)) + 2 := by
  classical
  have hk1 : 1 ≤ m + 3 := by omega
  let w := ringInst m (m + 3) hk1
  have h : alg.1.program.agents = w.team := hk
  have hS := hsol
  change (partsOf axes familyGoal).graphTask axes alg.1 w
    (fun e => (partsOf axes familyGoal).read alg.1 w e) at hS
  set E := (graphAgentExecution w alg.1.program ((partsOf axes familyGoal).initialConf w alg.1.program h)).toRelaxed
  have hadmE := syncExecution_admitted axes familyGoal (a := alg.1) h hsync hf (by decide) hglob
  have hread := hS.2.2.2.2 h E hadmE.1 hadmE.2.1 hadmE.2.2
  change GoodDisperses (goodTeam (a := alg.1) (w := w)) (trajectory E) at hread
  obtain ⟨T, hdT, hstay⟩ := hread
  have hgood : ∀ a : Fin alg.1.program.agents, a ∈ goodTeam (a := alg.1) (w := w) := by
    intro a
    simp only [goodTeam, goodTeamOf, Finset.mem_filter, Finset.mem_univ, true_and]
    have := a.isLt
    change a.val < m + 3
    omega
  have hholds_iff : ∀ (e : GraphAgentExecution alg.1 w) r,
      (partsOf axes familyGoal).holdsAt e r ↔
        ((∀ a b, a ≠ b → agentPosition e r a ≠ agentPosition e r b) ∧
          ∀ t' ≥ r, ∀ a, agentPosition e t' a = agentPosition e r a) := by
    intro e r
    change ((∀ a b, a ∈ goodTeamOf (p := alg.1.program) (w := w) →
        b ∈ goodTeamOf (p := alg.1.program) (w := w) → a ≠ b →
          agentPosition e r a ≠ agentPosition e r b) ∧
        ∀ t' ≥ r, ∀ a ∈ goodTeamOf (p := alg.1.program) (w := w),
          agentPosition e t' a = agentPosition e r a) ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun a b hab => h1 a b (hgood a) (hgood b) hab,
        fun t' ht' a => h2 t' ht' a (hgood a)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun a b _ _ hab => h1 a b hab, fun t' ht' a _ => h2 t' ht' a⟩
  have hcongr : ∀ (e e' : GraphAgentExecution alg.1 w) r,
      (∀ t, e.conf t = e'.conf t) → (partsOf axes familyGoal).holdsAt e r →
        (partsOf axes familyGoal).holdsAt e' r := by
    intro e e' r hc he
    rw [hholds_iff] at he ⊢
    simpa only [agentPosition, hc] using he
  have hreach : (partsOf axes familyGoal).holdsAt E T := by
    rw [hholds_iff]
    exact ⟨fun a b hab => hdT a b (hgood a) (hgood b) hab,
      fun t' ht' a => hstay t' ht' a (hgood a)⟩
  have hlate : ∀ r < (m + 3) / 2, ¬ (partsOf axes familyGoal).holdsAt E r := by
    intro r hr hhold
    rw [hholds_iff] at hhold
    have := card_le_of_dispersed axes alg.1.program m (m + 3) hk1 h r hhold.1
    omega
  have hge := instanceTime_ge_of_sync axes familyGoal alg.1 w h hsync hf hmem (by decide)
    hcongr T hreach ((m + 3) / 2) hlate hglob
  change m + 3 ≤ 2 * leastTime ((partsOf axes familyGoal).TimeBound axes alg.1 w) + 2
  omega

/-! ## The solver -/

/-- **The static engine's model of the variant** (the generated `model_dynamic_ring` before
11 Nov 2026).  Since then the generated model runs on dynamic graphs
(`assembleCap`, the capability model); the theorems `…_static_engine` below are about this static model. -/
noncomputable abbrev staticDR : Model := composeU axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal)

/-- The assumptions the static engine's model `staticDR` records are exactly the survey's
`assumptions_dynamic_ring` of the generated claims, closed by `decide`.  It is the assumptions
argument of the `…_static_engine` rows below (the lower bound and the four upper-bound rows). -/
theorem staticDR_assumptions :
    staticDR.assumptions = Claims.dispersion.assumptions_dynamic_ring := by
  decide

/-- The tour walker in the model of the variant `dynamic-ring`. -/
noncomputable abbrev walkDR : (partsOf axes_dynamic_ring familyGoal).UniformAlgo :=
  walkAlg axes_dynamic_ring (by decide)

/-- The tour walker `walkDR` solves every instance of the variant `dynamic-ring` that the model
admits (`instanceOk`), in `staticDR`'s composed model; this is `walk_solves` specialised to
`axes_dynamic_ring`.  Used by `solver_dynamic_ring_static_engine` and by the correctness part of
`claim_full_static` and the `Mondal2025` row proofs below. -/
theorem dr_solves (w : GraphAgentInstance) (hw : (partsOf axes_dynamic_ring familyGoal).instanceOk axes_dynamic_ring w) :
    (composeU axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal)).Solves walkDR w :=
  walk_solves axes_dynamic_ring (by decide) rfl rfl rfl rfl w hw _ (settling_ring rfl w hw)

/-- On every admitted instance the tour walker takes at most `w.team` rounds, and the time is bounded
(`timeBounded`); this is `walk_time_le_of` specialised to `axes_dynamic_ring`.  Used for the
`O(n)` time bounds in `claim_full_static` and in the `Mondal2025` rows below. -/
theorem dr_time (w : GraphAgentInstance) (hw : (partsOf axes_dynamic_ring familyGoal).instanceOk axes_dynamic_ring w) :
    (composeU axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal)).time walkDR w ≤ w.team ∧
      (composeU axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal)).timeBounded walkDR w :=
  walk_time_le_of axes_dynamic_ring (by decide) rfl rfl rfl rfl w hw _ (settling_ring rfl w hw)

/-- On every admitted instance the tour walker uses at most `3` bits of memory per agent; this is
`ring_bits_of` specialised to `axes_dynamic_ring`.  Used for the `O(1)` memory bound in
`claim_full_static`. -/
theorem dr_bits (w : GraphAgentInstance) (hw : (partsOf axes_dynamic_ring familyGoal).instanceOk axes_dynamic_ring w) :
    (composeU axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal)).bits walkDR w ≤ 3 :=
  ring_bits_of axes_dynamic_ring (by decide) rfl rfl rfl (by decide) rfl w hw

/-- The tour walker meets the goal on every admitted instance of the **static** model
(`staticDR`); it is not a solver of the dynamic `model_dynamic_ring`. -/
theorem solver_dynamic_ring_static_engine :
    ∃ u : staticDR.Algo, ∀ w, staticDR.admits u w → staticDR.Solves u w := by
  exact ⟨walkDR, fun w hw => dr_solves w ((composeU_admits _ _ _ _ _ _).1 hw)⟩

/-! ## The lower bound row -/

/-- **`Ω(n)` rounds when `k = n` on the static rings** (`staticDR`), one constant (`c = 2`). -/
theorem lb_dynamic_ring_0_static_engine :
    Claims.dispersion.obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0 staticDR
      staticDR_assumptions (fun w => MobilityMatters.Graphs.Rooted w.start) := by
  unfold Claims.dispersion.obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0
  intro u hsol
  refine ⟨2, by norm_num, fun N => ?_⟩
  have hk1 : 1 ≤ N + 3 := by omega
  let w := ringInst N (N + 3) hk1
  have hw : (partsOf axes_dynamic_ring familyGoal).instanceOk axes_dynamic_ring w :=
    ringInst_ok axes_dynamic_ring N (N + 3) hk1 le_rfl rfl rfl rfl (Or.inl rfl) (Or.inr rfl) rfl
  have hadm : (composeU axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal)).admits u w :=
    (composeU_admits _ _ _ _ _ _).2 hw
  have hP : (composeU axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal)).team w =
      (composeU axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal)).size w ∧
      MobilityMatters.Graphs.Rooted w.start := ⟨rfl, fun _ _ => rfl⟩
  refine ⟨w, hadm, hP, show N ≤ N + 3 by omega, Or.inr ?_⟩
  have hsw := hsol w hadm hP
  change (compose axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal)).Solves
    ((partsOf axes_dynamic_ring familyGoal).uniformRun (axes := axes_dynamic_ring)
      (goal := familyGoal) (epochs := false) u () (N + 3)) w at hsw
  have hle := full_ring_time axes_dynamic_ring rfl rfl rfl (Or.inl rfl) (Or.inr rfl) rfl rfl rfl N
    ((partsOf axes_dynamic_ring familyGoal).uniformRun (axes := axes_dynamic_ring)
      (goal := familyGoal) (epochs := false) u () (N + 3)) (Nat.max_eq_right hk1) hsw
  change N + 3 ≤ 2 * (compose axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal)).time
    ((partsOf axes_dynamic_ring familyGoal).uniformRun (axes := axes_dynamic_ring)
      (goal := familyGoal) (epochs := false) u () (N + 3)) w + 2
  exact hle

/- Row `lb_Mondal2025DkDDynamicRing_dynamic_ring_0` over the generated model: since 11 Nov 2026
(second batch) `model_dynamic_ring` is the capability model (`assembleCap`: full visibility of the
ring, present-edge sensing), and the row is proved there by the locality argument:
`DynRingRows.obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0_nonvacuous`. -/

/-! ## The upper rows, over the static rings of the engine -/

/-- The claim of rows `dynamic_ring_0` and `optimal_memory_dynamic_ring` (memory `O(1)`, time
`O(n)`, `k = n`), over the **static** rings of the engine. -/
theorem claim_full_static :
    ∃ alg : staticDR.Algo, ∃ C : ℕ, MeetsOn staticDR
      (fun w => Covers staticDR Bound.finite C alg w ∧
        staticDR.team w = staticDR.size w)
      (Bound.finite) (Bound.bigO (fun _ => 1)) (Bound.bigO (fun w => staticDR.size w))
      alg := by
  have hadm : ∀ w, Covers (composeU axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal)) .finite 0 walkDR w →
      (partsOf axes_dynamic_ring familyGoal).instanceOk axes_dynamic_ring w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨walkDR, 0, ⟨⟨ringInst 0 3 (by norm_num), ?_, rfl⟩, trivial, ⟨3, fun w hw => ?_⟩,
    ⟨⟨1, fun w hw => ?_⟩, fun w hw => (dr_time w (hadm w hw.1)).2⟩,
    fun w hw => dr_solves w (hadm w hw.1)⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2
      (ringInst_ok axes_dynamic_ring 0 3 (by norm_num) le_rfl rfl rfl rfl (Or.inl rfl)
        (Or.inr rfl) rfl))
  · exact (dr_bits w (hadm w hw.1)).trans (by omega)
  · have h1 := (dr_time w (hadm w hw.1)).1
    have h2 : w.team = w.n := hw.2
    show (composeU axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal)).time walkDR w ≤ 1 * w.n + 1
    omega

/-- Row `Agarwalla2018DynamicRings_dynamic_ring_0`, over the static rings of the engine. -/
theorem obligation_Agarwalla2018DynamicRings_dynamic_ring_0_static_engine :
    Claims.dispersion.obligation_Agarwalla2018DynamicRings_dynamic_ring_0 staticDR
      staticDR_assumptions :=
  claim_full_static

/-- Row `optimal_memory_dynamic_ring`, over the static rings of the engine. -/
theorem obligation_optimal_memory_dynamic_ring_static_engine :
    Claims.dispersion.obligation_optimal_memory_dynamic_ring_upper staticDR
      staticDR_assumptions :=
  claim_full_static

/-- Row `optimal_time_dynamic_ring`, over the static rings of the engine: the claim (static) and
the lower bound (valid for dynamic rings too). -/
theorem obligation_optimal_time_dynamic_ring_static_engine :
    Claims.dispersion.obligation_optimal_time_dynamic_ring staticDR
      staticDR_assumptions (fun w => MobilityMatters.Graphs.Rooted w.start) :=
  ⟨claim_full_static, lb_dynamic_ring_0_static_engine⟩

/-- Row `Mondal2025DkDDynamicRing_dynamic_ring_1` (time `O(n)`, every team), over the static
rings of the engine. -/
theorem obligation_Mondal2025DkDDynamicRing_dynamic_ring_1_static_engine :
    Claims.dispersion.obligation_Mondal2025DkDDynamicRing_dynamic_ring_1 staticDR
      staticDR_assumptions := by
  unfold Claims.dispersion.obligation_Mondal2025DkDDynamicRing_dynamic_ring_1
  have hadm : ∀ w, Covers (composeU axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal)) .finite 0 walkDR w →
      (partsOf axes_dynamic_ring familyGoal).instanceOk axes_dynamic_ring w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨walkDR, 0, ⟨⟨ringInst 0 1 le_rfl, ?_⟩, trivial, trivial,
    ⟨⟨1, fun w hw => ?_⟩, fun w hw => (dr_time w (hadm w hw)).2⟩,
    fun w hw => dr_solves w (hadm w hw)⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2
      (ringInst_ok axes_dynamic_ring 0 1 le_rfl (by omega) rfl rfl rfl (Or.inl rfl)
        (Or.inr rfl) rfl))
  · have hw' := hadm w hw
    have h1 := (dr_time w hw').1
    have h2 : w.team ≤ w.n := by have := hw'.1; exact this.2
    show (composeU axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal)).time walkDR w ≤ 1 * w.n + 1
    omega

/-- Row `Mondal2025SimulatingChirality_dynamic_ring_2` (teams of at least `3`, time `O(k n)`
since 12 Nov 2026), over the static rings of the engine. -/
theorem obligation_Mondal2025SimulatingChirality_dynamic_ring_2_static_engine :
    Claims.dispersion.obligation_Mondal2025SimulatingChirality_dynamic_ring_2 staticDR
      staticDR_assumptions := by
  unfold Claims.dispersion.obligation_Mondal2025SimulatingChirality_dynamic_ring_2
  have hadm : ∀ w, Covers (composeU axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal))
      (.atLeast (fun _ => 3)) 0 walkDR w → (partsOf axes_dynamic_ring familyGoal).instanceOk axes_dynamic_ring w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 hw.1
  refine ⟨walkDR, 0, ⟨⟨ringInst 0 3 (by norm_num), ?_⟩, trivial, trivial,
    ⟨⟨1, fun w hw => ?_⟩, fun w hw => (dr_time w (hadm w hw)).2⟩,
    fun w hw => dr_solves w (hadm w hw)⟩⟩
  · refine ⟨(composeU_admits _ _ _ _ _ _).2
      (ringInst_ok axes_dynamic_ring 0 3 (by norm_num) le_rfl rfl rfl rfl (Or.inl rfl)
        (Or.inr rfl) rfl), ?_⟩
    show 3 ≤ 3
    exact le_rfl
  · -- since 12 Nov 2026 the generated row carries the source's time `O(ℓ n)`, `ℓ = k`
    -- (`VALUE_REWRITE`); the tour walker takes at most `k ≤ k n` rounds
    have hw' := hadm w hw
    have h1 := (dr_time w hw').1
    have h2 : w.team ≤ w.n := by have := hw'.1; exact this.2
    have h3 : w.team ≤ w.team * w.n := Nat.le_mul_of_pos_right _ (by have := w.hteam; omega)
    show (composeU axes_dynamic_ring familyGoal false (partsOf axes_dynamic_ring familyGoal)).time walkDR w ≤ 1 * (w.team * w.n) + 1
    omega

#print axioms obligation_Agarwalla2018DynamicRings_dynamic_ring_0_static_engine
#print axioms obligation_optimal_memory_dynamic_ring_static_engine
#print axioms obligation_optimal_time_dynamic_ring_static_engine
#print axioms obligation_Mondal2025DkDDynamicRing_dynamic_ring_1_static_engine
#print axioms obligation_Mondal2025SimulatingChirality_dynamic_ring_2_static_engine

end MobilityMatters.Survey.Dispersion.TourWalkDynamicRing
