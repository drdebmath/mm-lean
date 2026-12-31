module

public import MobilityMatters.Survey.Dispersion.DynGlobalRows

@[expose] public section

/-!
# The memory of `dynamic-global`: `Θ(log k)` bits (11 Nov 2026)

The model counts the identifier: a program that reads labels is charged `⌈log₂ k⌉` bits
(`capLabelCharge`), a label-blind one nothing.  A **label-blind program cannot disperse** two agents
that start on one node: in the synchronous run with every edge present, two co-located agents with
the same state and the same light up to the label see the same view up to the labels
(`capLook_erase_congr`), so they compute the same state, the same light up to the label and the
same action, and move together forever (`sync_symmetric`).  So every program that meets the goal
reads labels, and its memory is at least `⌈log₂ k⌉ ≥ log₂ k` bits: the row
`lb_Kshemkalyani2020Dynamic_dynamic_global_1` (`Ω(log k)`), and with the shifting program
(`DynGlobalRows`, `O(log k)`) the row `optimal_memory_dynamic_global`.
-/

namespace MobilityMatters.Survey.Dispersion.DynGlobalMemory

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.Models MobilityMatters.Survey.Dispersion.RingTimeLower
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.CapTimeLower (syncRunP syncRunP_admitted oneInterval_full)

section symmetry

variable (caps : DynCaps) (w : GraphAgentInstance) {k d : ℕ} {R : Type}
  (G : SimpleGraph (Fin w.n)) (board : Fin w.n → ℕ) (c : Fin k → Fin w.n × GraphAgentMem d w.D R)

/-- **Co-located agents with the same light up to the label see the same view up to the labels.** -/
theorem capLook_erase_congr (i j : Fin k) (hpos : (c i).1 = (c j).1)
    (hown : eraseLabelLight (c i).2 = eraseLabelLight (c j).2)
    (hoth : (capLightsAt w c (c j).1 i).map eraseLabelLight =
      (capLightsAt w c (c j).1 j).map eraseLabelLight) :
    (capLook caps w G board c i).eraseLabels = (capLook caps w G board c j).eraseLabels := by
  have hmem : (c i).2.mem = (c j).2.mem := by
    have := congrArg AgentLight.mem hown
    exact this
  simp only [CapView.eraseLabels, capLook, hpos]
  rw [hmem, hown, hoth, hpos]

/-- The lights at a node of all the agents, but one, up to the labels: `k - 1` copies. -/
theorem lights_erase_replicate (x : Fin w.n) (ℓ : GraphAgentMem d w.D R)
    (hall : ∀ a, (c a).1 = x) (hl : ∀ a, eraseLabelLight (c a).2 = ℓ) (i : Fin k) :
    (capLightsAt w c x i).map eraseLabelLight = Multiset.replicate (k - 1) ℓ := by
  classical
  rw [Multiset.eq_replicate]
  have hA : capAgentsAt w c x = Finset.univ := by
    ext a; simp [capAgentsAt, hall a]
  constructor
  · simp only [capLightsAt, Multiset.card_map, Finset.card_val, hA]
    rw [Finset.filter_ne' Finset.univ i, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  · intro b hb
    simp only [capLightsAt, Multiset.map_map, Multiset.mem_map, Function.comp_apply] at hb
    obtain ⟨a, -, rfl⟩ := hb
    exact hl a

end symmetry

/-- **A label-blind program keeps co-located agents together** in the synchronous run with every
edge present, from a start with every agent on one node (the run over the parts of the axes,
`CapTimeLower.syncRunP`; task 90). -/
theorem sync_symmetric (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (w : GraphAgentInstance) (hstart : ∀ i j, w.start i = w.start j) (hb : u.LabelBlind) :
    ∀ t (i j : Fin w.team),
      ((syncRunP (partsOf axes familyGoal) axes caps u w).conf t i).1.1 =
        ((syncRunP (partsOf axes familyGoal) axes caps u w).conf t j).1.1 ∧
      eraseLabelLight ((syncRunP (partsOf axes familyGoal) axes caps u w).conf t i).1.2 =
        eraseLabelLight ((syncRunP (partsOf axes familyGoal) axes caps u w).conf t j).1.2 ∧
      ((syncRunP (partsOf axes familyGoal) axes caps u w).conf t i).2 =
        ((syncRunP (partsOf axes familyGoal) axes caps u w).conf t j).2 := by
  set ρ := syncRunP (partsOf axes familyGoal) axes caps u w with hρ
  intro t
  induction t with
  | zero =>
    intro i j
    exact ⟨hstart i j, rfl, rfl⟩
  | succ t ih =>
    intro i j
    set c := fun a => (ρ.conf t a).1 with hc
    -- the views agree up to the labels
    have hall : ∀ a, (c a).1 = (c j).1 := fun a => (ih a j).1
    have hl : ∀ a, eraseLabelLight (c a).2 = eraseLabelLight (c j).2 := fun a => (ih a j).2.1
    have hview : (capLook caps w w.H (fun _ => 0) c i).eraseLabels =
        (capLook caps w w.H (fun _ => 0) c j).eraseLabels := by
      apply capLook_erase_congr caps w w.H _ c i j (hall i) (hl i)
      rw [lights_erase_replicate w c _ _ hall hl i, lights_erase_replicate w c _ _ hall hl j]
    have hs : (ρ.conf t i).2 =
        (ρ.conf t j).2 :=
      (ih i j).2.2
    -- the round
    have hconf : ρ.conf (t + 1) =
        Common.step (capSystem caps w u w.team) (u.toAlgorithm caps w w.team) Set.univ
          ⟨fun _ => 0, w.H⟩ (ρ.conf t) := rfl
    have pos_eq : ∀ a, (ρ.conf (t + 1) a).1.1 =
        capMove w w.H (c a).1 (u.compute w.D (ρ.conf t a).2
          (capLook caps w w.H (fun _ => 0) c a)).2.2 := by
      intro a
      rw [hconf]
      exact Common.step_active_position _ _ _ _ _ (Set.mem_univ a)
    have light_eq : ∀ a, eraseLabelLight (ρ.conf (t + 1) a).1.2 =
        eraseLabelLight (u.compute w.D (ρ.conf t a).2
          (capLook caps w w.H (fun _ => 0) c a)).2.1 := by
      intro a
      have h := Common.step_active_light (capSystem caps w u w.team) (u.toAlgorithm caps w w.team)
        Set.univ ⟨fun _ => 0, w.H⟩ (ρ.conf t) (Set.mem_univ a)
      rw [hconf, h]
      rfl
    have state_eq : ∀ a, (ρ.conf (t + 1) a).2 =
        (u.compute w.D (ρ.conf t a).2
          (capLook caps w w.H (fun _ => 0) c a)).1 := by
      intro a
      rw [hconf]
      exact Common.step_active _ _ _ _ _ (Set.mem_univ a)
    -- the outputs of `Compute` agree
    obtain ⟨hs1, hl1, ha1⟩ := hb w.D (ρ.conf t i).2
      (capLook caps w w.H (fun _ => 0) c i)
    obtain ⟨hs2, hl2, ha2⟩ := hb w.D (ρ.conf t j).2
      (capLook caps w w.H (fun _ => 0) c j)
    refine ⟨?_, ?_, ?_⟩
    · rw [pos_eq i, pos_eq j, hall i, ha1, ha2, hview, hs]
    · rw [light_eq i, light_eq j, hl1, hl2, hview, hs]
    · rw [state_eq i, state_eq j, hs1, hs2, hview, hs]

/-- **Every program that solves `model_dynamic_global` reads labels.** -/
theorem not_labelBlind (u : CapProgram)
    (hsol : ∀ w, model_dynamic_global.admits u w → model_dynamic_global.Solves u w) :
    ¬ u.LabelBlind := by
  intro hb
  let w := ringInst 0 2 (by norm_num)
  have hw : model_dynamic_global.admits u w :=
    ⟨ringInst_ok axes_dynamic_global 0 2 (by norm_num) (by norm_num) rfl rfl rfl (Or.inl rfl)
      (Or.inl rfl) rfl, fun h => by cases h⟩
  have hsw : parts_dynamic_global.capTask Assumptions.Model.Dynamics.OneInterval.reading
      axes_dynamic_global DynGlobalSolver.capsG u w := hsol w hw
  have hconn : w.H.Connected := SimpleGraph.cycleGraph_connected (n := 2)
  obtain ⟨r, hinj, -⟩ := hsw.2 _
    (syncRunP_admitted axes_dynamic_global familyGoal _ DynGlobalSolver.capsG u w rfl
      (oneInterval_full w hconn))
  have h01 := (sync_symmetric axes_dynamic_global DynGlobalSolver.capsG u w (fun _ _ => rfl) hb r
    ⟨0, show 0 < 2 by norm_num⟩ ⟨1, show 1 < 2 by norm_num⟩).1
  have := hinj h01
  exact absurd (congrArg Fin.val this) (by norm_num)

/-- **Row `lb_Kshemkalyani2020Dynamic_dynamic_global_1`** (`Ω(log k)` bits, the identifier
counted), exactly as generated: one constant (`c = 1`) for every solver. -/
theorem obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1 :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1 model_dynamic_global
      model_dynamic_global_assumptions := by
  intro u hsol
  have hnb := not_labelBlind u fun w hw => hsol w hw trivial
  refine ⟨1, by norm_num, fun N => ?_⟩
  have hk : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  let w := ringInst (2 ^ N) (2 ^ N) hk
  refine ⟨w, ⟨ringInst_ok axes_dynamic_global (2 ^ N) (2 ^ N) hk (by omega) rfl rfl rfl
    (Or.inl rfl) (Or.inl rfl) rfl, fun h => by cases h⟩, trivial, ?_, ?_⟩
  · change N ≤ Nat.log2 (2 ^ N)
    rw [Nat.log2_eq_log_two, Nat.log_pow (by norm_num)]
  · change Nat.log2 (2 ^ N) ≤ 1 * (parts_dynamic_global.capBits
      Assumptions.Model.Dynamics.OneInterval.reading axes_dynamic_global DynGlobalSolver.capsG u w +
      (if true then capLabelCharge u w else 0)) + 1
    have hcharge : capLabelCharge u w = Nat.clog 2 (2 ^ N) := by
      unfold capLabelCharge
      exact ite_eq_right hnb
    rw [ite_eq_left rfl, hcharge, Nat.log2_eq_log_two]
    have := Nat.log_le_clog 2 (2 ^ N)
    omega

/-- Row `lb_Kshemkalyani2020Dynamic_dynamic_global_1` with its non-vacuity witness in the same
model (the shifting program). -/
theorem obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1_nonvacuous :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1 model_dynamic_global
        model_dynamic_global_assumptions ∧
      ∃ u : model_dynamic_global.Algo, ∀ w, model_dynamic_global.admits u w →
        model_dynamic_global.Solves u w :=
  ⟨obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1, DynGlobalRows.solver_dynamic_global⟩

/-- **Row `optimal_memory_dynamic_global`** (`Θ(log k)`), exactly as generated. -/
theorem obligation_optimal_memory_dynamic_global :
    Claims.dispersion.obligation_optimal_memory_dynamic_global model_dynamic_global
      model_dynamic_global_assumptions :=
  ⟨DynGlobalRows.claim_log_k, obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1⟩

#print axioms obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1
#print axioms obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1_nonvacuous
#print axioms obligation_optimal_memory_dynamic_global

end MobilityMatters.Survey.Dispersion.DynGlobalMemory
