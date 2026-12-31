module

public import MobilityMatters.Survey.Rendezvous.RingCodeLower
public import MobilityMatters.Survey.Rendezvous.TreeLabelLower
public import MobilityMatters.Formalization.Bound.Rendezvous.Labelled

@[expose] public section

/-! Hub task #907 subtask: the row `obligation_lb_Dessmark2006Deterministic_labelled_2` at the variant's model `model_labelled`. -/

/-!
# Rendezvous, variant `labelled`: the `Ω(n²)` time lower bound (hub task #2135)

The row `obligation_lb_Dessmark2006Deterministic_labelled_2` is
`NeedsOmegaTime model_labelled (fun w => size w ^ 2)`: every solver of the model has a constant
`c > 0` and, for every `N`, an admitted instance of size at least `N` on which its time is
unbounded or at least `size² / c` (minus `c`).  The labels of the witnesses are not
constrained by the statement.

**Witness.**  The proof does not use the source's two-clique graph ([Dessmark2006Deterministic]
Theorem 4.4).  It uses the labelled-ring block-code argument of `RingCodeLower` (the source's
Theorem 3.1): on the ring of `8N + 3` nodes with consistent ports, two agents at distance `4N`
whose labels (in `[4^N, 2·4^N)`) share a block code do not meet before round `N²`
(`RingCodeLower.apart`; a crossing inside an edge is not a meeting).  The ring is an admitted
instance of `model_labelled` (connected, two agents, distinct positive labels), its size is
`8N + 3`, and `(8N + 3)² ≤ 121 (N² + 1)`.  The witnesses' labels grow with `N`, so this
establishes the row's statement (size-only `Ω(n²)` on some instance family), not the source's
stronger "for all pairs of labels" clique bound.

The synchronous bound (simultaneous start) carries over to the model with adversarial
wake-ups by `needsOmegaTime_D_parts` (delay 0; the `NeedsOmegaTime` form of
`TreeLabelLower.needsOmegaTimeT_D_parts`).  A lower bound is unaffected by the dormant-agent
qualification (#310 M1).
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.LabelledCliquesLower

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Graphs.AgentsRound MobilityMatters.Schedule MobilityMatters.Survey.Rendezvous.RingCodeLower MobilityMatters.Survey.Rendezvous.TreeLabelLower in
/-- The synchronous model of the variant `labelled` (no start delay). -/
noncomputable abbrev syncLab : Formalization.Model :=
  composeArbitrary Models.axes_labelled Models.familyGoal false
    (partsOf Models.axes_labelled Models.familyGoal)

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Graphs.AgentsRound MobilityMatters.Schedule MobilityMatters.Survey.Rendezvous.RingCodeLower MobilityMatters.Survey.Rendezvous.TreeLabelLower in
/-- The ring `codeRing m d a b` is an admitted instance of the `labelled` model: for positive, distinct labels `a ≠ b` it has two agents, consistent ports, a connected graph and a valid size and label space. -/
theorem codeRing_ok_labelled (m d a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (partsOf Models.axes_labelled Models.familyGoal).arbitraryInstanceOk
      Models.axes_labelled (codeRing m d a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩
  · show 1 ≤ 2; norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [codeRing]
  · intro i
    show 0 < (if i.val = 0 then a else b)
    split_ifs <;> assumption
  · exact ⟨by show 1 ≤ 2; norm_num, le_rfl, fun _ => rfl⟩
  · trivial
  · exact SimpleGraph.cycleGraph_connected
  · intro _; exact SimpleGraph.cycleGraph_connected
  · intro _ u v huv; exact huv.symm
  · show 1 ≤ 2; norm_num

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Graphs.AgentsRound MobilityMatters.Schedule MobilityMatters.Survey.Rendezvous.RingCodeLower MobilityMatters.Survey.Rendezvous.TreeLabelLower in
/-- The ring `ringK k hk` with `k ≥ 1` agents is an admitted instance of the `labelled` model: labels are the positive successors of the agent indices, hence distinct, and the graph is a connected cycle. -/
theorem ringK_ok_labelled (k : ℕ) (hk : 1 ≤ k) :
    (partsOf Models.axes_labelled Models.familyGoal).arbitraryInstanceOk
      Models.axes_labelled (ringK k hk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩
  · exact hk
  · intro i j hij
    have : i.val + 1 = j.val + 1 := hij
    exact Fin.ext (by omega)
  · intro i; exact Nat.succ_pos _
  · exact ⟨hk, le_rfl, fun _ => rfl⟩
  · trivial
  · exact SimpleGraph.cycleGraph_connected
  · intro _; exact SimpleGraph.cycleGraph_connected
  · intro _ u v huv; exact huv.symm
  · exact hk

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Graphs.AgentsRound MobilityMatters.Schedule MobilityMatters.Survey.Rendezvous.RingCodeLower MobilityMatters.Survey.Rendezvous.TreeLabelLower in
/-- The ring of `8N + 3` nodes: its size squared is at most `121 (N² + 1)`. -/
theorem sq_le_of_time (N T : ℕ) (hN : 1 ≤ N) (hT : N * N + 1 ≤ T) :
    (8 * N + 3) ^ 2 ≤ 121 * T + 121 := by
  nlinarith

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Graphs.AgentsRound MobilityMatters.Schedule MobilityMatters.Survey.Rendezvous.RingCodeLower MobilityMatters.Survey.Rendezvous.TreeLabelLower in
/-- **The synchronous bound**: on the ring of `8N + 3` nodes, two agents at distance `4N`
whose labels share a block code do not meet for `N²` rounds. -/
theorem lb_sync_sq : NeedsOmegaTime syncLab (fun w => syncLab.size w ^ 2) := by
  intro A hsol
  refine ⟨121, by norm_num, fun N0 => ?_⟩
  by_cases hA : A.1.program.agents = 2
  · obtain ⟨N, hNdef⟩ : ∃ N, N = N0 + 1 := ⟨_, rfl⟩
    have hN : 1 ≤ N := by omega
    obtain ⟨a, b, ha1, ha2, hb1, hb2, hab, hc⟩ :=
      exists_same_code A.1.program N N hN (by omega)
    have h4 : 0 < 4 ^ N := by positivity
    have hadm : syncLab.admits A (codeRing (8 * N) (4 * N) a b) :=
      ⟨hA.symm, codeRing_ok_labelled _ _ _ _ (by omega) (by omega) hab⟩
    have hsize : syncLab.size (codeRing (8 * N) (4 * N) a b) = 8 * N + 3 := rfl
    refine ⟨codeRing (8 * N) (4 * N) a b, hadm, ?_, ?_⟩
    · rw [hsize]; omega
    · by_cases hb : syncLab.timeBounded A (codeRing (8 * N) (4 * N) a b)
      · right
        obtain ⟨h, t, ht⟩ : ∃ h : A.1.program.agents = (codeRing (8 * N) (4 * N) a b).team,
            ∃ t, (partsOf Models.axes_labelled Models.familyGoal).TimeBound Models.axes_labelled
              A.1 (codeRing (8 * N) (4 * N) a b) h t := hb
        have hex : ∃ t, (partsOf Models.axes_labelled Models.familyGoal).TimeBound
            Models.axes_labelled A.1 (codeRing (8 * N) (4 * N) a b) h t := ⟨t, ht⟩
        have hkey : N * N + 1 ≤ leastTime ((partsOf Models.axes_labelled
            Models.familyGoal).TimeBound Models.axes_labelled A.1
              (codeRing (8 * N) (4 * N) a b)) := by
          let e : Common.RelaxedExecution
              (graphAgentSystem (codeRing (8 * N) (4 * N) a b) A.1.program)
              (A.1.program.toAlgorithm (codeRing (8 * N) (4 * N) a b)) :=
            { conf := syncConf (8 * N) (4 * N) a b A.1.program h
              sched := fun _ => Set.univ
              adv := fun _ => env0 (8 * N) (4 * N) a b A.1.program }
          have hfs : IsFSync e.sched := fun _ => rfl
          obtain ⟨r, hr, hmeet⟩ := leastTime_spec h hex e hfs rfl
            ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun hs => absurd hs (by decide),
              fun hf => absurd hf (by decide)⟩
          rw [execDelay_of_FSync e hfs, zero_add] at hr
          obtain ⟨i, j, -, -, hij, hpos⟩ := hmeet
          by_contra hlt
          exact apart N a b A.1.program h hN hc r (by omega) i j hij hpos
        have htime : syncLab.time A (codeRing (8 * N) (4 * N) a b) =
            leastTime ((partsOf Models.axes_labelled Models.familyGoal).TimeBound
              Models.axes_labelled A.1 (codeRing (8 * N) (4 * N) a b)) := rfl
        show syncLab.size (codeRing (8 * N) (4 * N) a b) ^ 2 ≤
          121 * syncLab.time A (codeRing (8 * N) (4 * N) a b) + 121
        rw [hsize]
        exact sq_le_of_time N _ hN (le_of_le_of_eq hkey htime.symm)
      · left; exact hb
  · exfalso
    have hk : 1 ≤ A.1.program.agents := A.1.program.hagents
    have hS := hsol (ringK A.1.program.agents hk) ⟨rfl, ringK_ok_labelled _ hk⟩
    have h2 : (ringK A.1.program.agents hk).team = 2 := hS.2.2.2.1 rfl
    exact hA h2

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Graphs.AgentsRound MobilityMatters.Schedule MobilityMatters.Survey.Rendezvous.RingCodeLower MobilityMatters.Survey.Rendezvous.TreeLabelLower in
/-- The synchronous `Ω` time bound carries over to the model with adversarial start delays
(every synchronous run is a delayed run with zero delays). -/
theorem needsOmegaTime_D_parts (axes : GraphAgentAxes) (htime : axes.timing = .sync)
    (f : (composeDelay axes Models.familyGoal (partsOf axes Models.familyGoal)).World → ℕ)
    (h : NeedsOmegaTime
      (composeArbitrary axes Models.familyGoal false (partsOf axes Models.familyGoal)) f) :
    NeedsOmegaTime (composeDelay axes Models.familyGoal (partsOf axes Models.familyGoal)) f := by
  intro alg hsol
  have hsol' : ∀ w,
      (composeArbitrary axes Models.familyGoal false (partsOf axes Models.familyGoal)).admits alg w →
        (composeArbitrary axes Models.familyGoal false (partsOf axes Models.familyGoal)).Solves
          alg w :=
    fun w hw => Proofs.taskD_task axes _ htime alg.1 w _ (hsol w hw)
  obtain ⟨c, hc, hN⟩ := h alg hsol'
  refine ⟨c, hc, fun N => ?_⟩
  obtain ⟨w, hw, hNf, hor⟩ := hN N
  refine ⟨w, hw, hNf, ?_⟩
  by_cases hb : (composeDelay axes Models.familyGoal (partsOf axes Models.familyGoal)).timeBounded
      alg w
  · right
    obtain ⟨hteam, t, ht⟩ := hb
    have hsyncb : (composeArbitrary axes Models.familyGoal false
        (partsOf axes Models.familyGoal)).timeBounded alg w :=
      ⟨hteam, t, timeBoundD_timeBound_parts axes _ htime alg.1 w hteam t ht⟩
    rcases hor with hor | hor
    · exact absurd hsyncb hor
    · have hle := instanceTime_le_D_parts axes _ htime alg.1 w hteam ⟨t, ht⟩
      have : (composeArbitrary axes Models.familyGoal false (partsOf axes Models.familyGoal)).time
          alg w = leastTime ((partsOf axes Models.familyGoal).TimeBound axes alg.1 w) := rfl
      rw [this] at hor
      show f w ≤ c * (partsOf axes Models.familyGoal).instanceTimeD axes alg.1 w + c
      nlinarith
  · left; exact hb

/-- The row `obligation_lb_Dessmark2006Deterministic_labelled_2` at the model `model_labelled`: the `Ω(n²)` time lower bound, obtained by lifting the synchronous ring bound `lb_sync_sq` through `needsOmegaTime_D_parts`. -/
theorem obligation_lb_Dessmark2006Deterministic_labelled_2 :
    Claims.rendezvous.obligation_lb_Dessmark2006Deterministic_labelled_2_at_model :=
  needsOmegaTime_D_parts _ rfl _ lb_sync_sq

end MobilityMatters.Survey.Rendezvous.Rows.LabelledCliquesLower
