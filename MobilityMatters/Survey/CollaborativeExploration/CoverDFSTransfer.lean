module

public import MobilityMatters.Survey.Dispersion.CoverDFSBounds
public import MobilityMatters.Survey.CollaborativeExploration.GroupDFSTransfer

@[expose] public section

namespace MobilityMatters.Survey.CollaborativeExploration.CoverDFSTransfer

open Classical MobilityMatters.Common MobilityMatters.Formalization
open MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Survey.CollaborativeExploration.GroupDFSTransfer
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverDFSEngine
open MobilityMatters.Survey.Dispersion.CoverDFSRows

noncomputable def coverAlgC : (partsOf axC familyGoal).UniformAlgo :=
  ⟨coverProgram, fun hc =>
    coverProgram_admissible axC (by decide) (cast (communicationOf_isNone _) hc)⟩

/-- Dispersion of `n` agents implies that every node has been visited. -/
theorem explores_within (w : GraphAgentInstance) (hw : (partsOf axC familyGoal).instanceOk axC w)
    (h : (P w.team).agents = w.team) (e : Exec w w.team)
    (htime : (timingOf axC.timing).predicate e.sched)
    (h0 : e.conf 0 = (partsOf axC familyGoal).initialConf w (P w.team) h)
    (hok : (partsOf axC familyGoal).execOk axC w h e) :
    ∃ T, T ≤ 48 * w.n + 12 ∧ Specs.TeamExploresBy (agentPosition e) T := by
  have hokD := execOk_D h e hok
  have hn : NoFaults e := execOk_noFaults rfl hokD
  obtain ⟨T, hT, hd, -⟩ := admitted_run axD w rfl rfl rfl rfl rfl trivial
    (instanceOk_D hw) h e htime h0 hn
  refine ⟨T, by rw [team_eq_n hw] at hT; exact hT, fun v => ⟨T, le_rfl, ?_⟩⟩
  have hinj : Function.Injective (ePos e T) := by
    intro a b hab
    by_contra hne
    exact hd a b hne hab
  have hcard : Fintype.card (Fin (P w.team).agents) = Fintype.card (Fin w.n) := by
    simp only [Fintype.card_fin]
    rw [h, team_eq_n hw]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2 v

/-- The registers counted for exploration are also counted for the dispersion axes. -/
theorem usedRegs_sub (w : GraphAgentInstance) (p : GraphAgentProgram) :
    (partsOf axC familyGoal).usedRegs axC w p ⊆ (partsOf axD Dispersion.Models.familyGoal).usedRegs axD w p := by
  intro r hr
  obtain ⟨h, e, t, i, ht, h0, hok, hf, _, hr⟩ := hr
  refine ⟨h, e, t, i, ?_, h0, execOk_D h e hok, hf, ?_, hr⟩
  · exact ht
  · exact Parts.memoryHorizon_whole _ e
      (fun hc => absurd (cast (goalOf_isExploration _) hc.1) (by decide)) t

/-- Register boundedness and its actual-degree size bound for exploration. -/
theorem register_bound_C (w : GraphAgentInstance) (hw : (partsOf axC familyGoal).instanceOk axC w) :
    (partsOf axC familyGoal).RegBoundedOn axC w (P w.team) ∧
      (partsOf axC familyGoal).registerBits axC w (P w.team) ≤ 64 * Nat.size (w.n + w.team + 4) := by
  have hb : ∀ z ∈ (P w.team).regBits '' (partsOf axC familyGoal).usedRegs axC w (P w.team),
      z ≤ 64 * Nat.size (w.n + w.team + 4) := by
    rintro _ ⟨r, hr, rfl⟩
    exact usedRegs_size_degree axD Dispersion.Models.familyGoal w (by decide)
      rfl rfl rfl rfl rfl trivial (instanceOk_D hw) r (usedRegs_sub w _ hr)
  exact ⟨⟨_, hb⟩, csSup_le' hb⟩

/-- The cover algorithm `coverAlgC` solves the collaborative-exploration task on every admissible
instance: the team has the expected size, the run is silent with bounded registers, and every
execution explores the graph (via `explores_within`). Used in
`obligation_Kshemkalyani2025Almost_anonymous_n_agents_1_cover`. -/
theorem cover_solves_C (w : GraphAgentInstance) (hw : (partsOf axC familyGoal).instanceOk axC w) :
    (composeU axC familyGoal false (partsOf axC familyGoal)).Solves coverAlgC w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf axC familyGoal).graphTask axC
    ((partsOf axC familyGoal).uniformRun (axes := axC) (goal := familyGoal) (epochs := false)
      coverAlgC () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent coverProgram coverAlgC.2 w.team, (register_bound_C w hw).1⟩,
    fun h => ((by decide : GraphAgentFamily.collaborativeExploration ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.collaborativeExploration ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  obtain ⟨T, -, hT⟩ := explores_within w hw h e htime h0 hok
  exact ⟨T, hT⟩

/-- On admissible instances `coverAlgC` is time-bounded and its time is at most `48 * n + 12`.
The bound is obtained from `explores_within`. Used in
`obligation_Kshemkalyani2025Almost_anonymous_n_agents_1_cover` for the linear-time claim. -/
theorem cover_time_C (w : GraphAgentInstance) (hw : (partsOf axC familyGoal).instanceOk axC w) :
    (composeU axC familyGoal false (partsOf axC familyGoal)).time coverAlgC w ≤ 48 * w.n + 12 ∧
      (composeU axC familyGoal false (partsOf axC familyGoal)).timeBounded coverAlgC w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hT : (partsOf axC familyGoal).TimeBound axC
      ((partsOf axC familyGoal).uniformRun (axes := axC) (goal := familyGoal) (epochs := false)
        coverAlgC () w.team).1 w hag
      (48 * w.n + 12) := by
    intro e ht h0 hok
    obtain ⟨T, hT, hgoal⟩ := explores_within w hw hag e ht h0 hok
    exact ⟨T, by omega, hgoal⟩
  exact ⟨leastTime_le hag _ hT, ⟨hag, _, hT⟩⟩

/-- For `n > 0`, the binary length of `n + n + 4` is at most `Nat.log2 n + 4`. It turns the
register-size bound of `register_bound_C` into a logarithmic one in `cover_bits_C`. -/
theorem size_twice_add_four (n : ℕ) (hn : 0 < n) :
    Nat.size (n + n + 4) ≤ Nat.log2 n + 4 := by
  apply Nat.size_le.mpr
  rw [Nat.log2_eq_log_two]
  have hp := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  have : n + n + 4 < 8 * 2 ^ (Nat.log 2 n).succ := by omega
  calc n + n + 4 < 8 * 2 ^ (Nat.log 2 n).succ := this
    _ = 2 ^ (Nat.log 2 n + 4) := by rw [pow_add, pow_succ]; ring

/-- On admissible instances the memory of `coverAlgC` is at most `64 * Nat.log2 n + 256` bits.
The register bits come from `register_bound_C` and `size_twice_add_four`; the used-memory term
vanishes because the used-memory set has at most one element. Used in
`obligation_Kshemkalyani2025Almost_anonymous_n_agents_1_cover` for the logarithmic-memory claim. -/
theorem cover_bits_C (w : GraphAgentInstance) (hw : (partsOf axC familyGoal).instanceOk axC w) :
    (composeU axC familyGoal false (partsOf axC familyGoal)).bits coverAlgC w ≤ 64 * Nat.log2 w.n + 256 := by
  change (partsOf axC familyGoal).instanceBits axC w (P w.team) ≤ _
  have hb := (register_bound_C w hw).2
  have hsize : w.n + w.team + 4 = w.n + w.n + 4 := by rw [team_eq_n hw]
  rw [hsize] at hb
  have hn : 0 < w.n := by have := w.hteam; rw [team_eq_n hw] at this; omega
  have hs := size_twice_add_four w.n hn
  have hc : Nat.clog 2 ((partsOf axC familyGoal).usedMemory axC w (P w.team)).card = 0 := by
    apply Nat.eq_zero_of_le_zero
    calc Nat.clog 2 ((partsOf axC familyGoal).usedMemory axC w (P w.team)).card ≤ Nat.clog 2 1 :=
      Nat.clog_mono_right _ (usedMemory_card_le_one axC familyGoal w rfl rfl)
      _ = 0 := by decide
  unfold Parts.instanceBits
  change Nat.clog 2 ((partsOf axC familyGoal).usedMemory axC w (P w.team)).card + _ ≤ _
  rw [hc]
  omega

/-- The generated linear-time, logarithmic-memory exploration claim. -/
theorem obligation_Kshemkalyani2025Almost_anonymous_n_agents_1_cover :
    Claims.collaborative_exploration.obligation_Kshemkalyani2025Almost_anonymous_n_agents_1
      model_anonymous_n_agents model_anonymous_n_agents_assumptions := by
  unfold Claims.collaborative_exploration.obligation_Kshemkalyani2025Almost_anonymous_n_agents_1
  rw [show model_anonymous_n_agents = composeTSpace axes_anonymous_n_agents familyGoal false
    (partsOf axes_anonymous_n_agents familyGoal) from rfl]
  have hadm : ∀ w, Covers (composeTSpace axC familyGoal false (partsOf axC familyGoal))
      (Bound.atLeast (fun _ => 1)) 0
      coverAlgC w → (partsOf axC familyGoal).instanceOk axC w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 hw.1
  refine ⟨coverAlgC, 0, ⟨⟨Dispersion.GraphFacts.oneDispInst, ?_, ?_⟩, trivial, ?_,
    ⟨⟨48, fun w hw => ?_⟩, fun w hw => (cover_time_C w (hadm w hw)).2⟩,
    fun w hw => cover_solves_C w (hadm w hw)⟩⟩
  · exact (composeU_admits _ _ _ _ _ _).2
      (Dispersion.GraphFacts.oneDispInst_ok axC rfl (Or.inl rfl))
  · show 1 ≤ 1
    exact le_rfl
  · refine ⟨260, fun w hw => ?_⟩
    have h := cover_bits_C w (hadm w hw)
    have hl := GroupDFSTransfer.labelCharge_C (hadm w hw)
    show (composeU axC familyGoal false (partsOf axC familyGoal)).bits coverAlgC w +
      labelCharge' axC.labelSpace w ≤
      260 * Nat.log2 (instanceSize w) + 260
    unfold instanceSize
    omega
  · have h := (cover_time_C w (hadm w hw)).1
    show (composeU axC familyGoal false (partsOf axC familyGoal)).time coverAlgC w ≤ 48 * instanceSize w + 48
    unfold instanceSize
    omega

/-- The matching lower bound makes the generated time complexity tight. -/
theorem obligation_optimal_time_anonymous_n_agents_cover :
    Claims.collaborative_exploration.obligation_optimal_time_anonymous_n_agents
      model_anonymous_n_agents model_anonymous_n_agents_assumptions :=
  ⟨obligation_Kshemkalyani2025Almost_anonymous_n_agents_1_cover,
    GroupDFSTransfer.obligation_lb_Kshemkalyani2019Efficient_anonymous_n_agents_0_ring⟩

end MobilityMatters.Survey.CollaborativeExploration.CoverDFSTransfer
