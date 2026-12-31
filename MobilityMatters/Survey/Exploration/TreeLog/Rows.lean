module

public import MobilityMatters.Survey.Exploration.TreeLog.World
public import MobilityMatters.Survey.Exploration.TreeDiks
public import MobilityMatters.Survey.Exploration.Models.Assumptions.TreesStop

@[expose] public section

/-!
# Exploration of trees in `O(log n)` bits: rows 17 (`trees-stop`), 20 and 22 (`trees-return`)

The survey's rows `obligation_Ambuhl2011Tree_trees_stop_0` and
`obligation_Ambuhl2011Tree_trees_return_1` ([Ambuhl2011Tree], memory `O(log n)`), in the
generated models `model_trees_stop` and `model_trees_return`, and the tightness row
`obligation_optimal_memory_trees_return` (with the lower half of `TreeDiks`):

* `log_explores`: the explorer `logAlgorithm` explores every admitted tree and halts at its
  start, under every fair asynchronous schedule;
* `log_bits_le`: on **every** instance (admitted or not) it uses at most `CL · log₂ n + CL` bits:
  on a run that halts, by `size_halting` / `size_deg0`; on a run that never halts, the level
  `q` is unbounded (`run_unbounded`), so the model's `registerBits` is `0`.

The algorithm is not Ambühl et al.'s: it certifies a guessed Euler tour of the tree level by
level (`proof/tree-polylog-progress.md`, Part II).
-/

namespace MobilityMatters.Survey.Exploration.TreeLog

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Exploration.TreePolylog
open MobilityMatters.Schedule
open MobilityMatters.Problems

attribute [local irreducible] regL decL lstep vcode Lc

/-- The two variants. -/
def TAx (axes : GraphAgentAxes) : Prop := axes = axes_trees_return ∨ axes = axes_trees_stop

section engine

variable {w : GraphAgentInstance}

/-- The abstract initial configuration of agent i: under h : logProgram.agents = w.team, absL of (partsOf axes familyGoal).initialConf w logProgram h i is the pair of the agent's start node w.start (Fin.cast h i) and the initial abstract state lst0, for any axes. -/
theorem initL_absL (axes : GraphAgentAxes) (h : logProgram.agents = w.team)
    (i : Fin logProgram.agents) :
    absL ((partsOf axes familyGoal).initialConf w logProgram h i) = (w.start (Fin.cast h i), lst0) := by
  show (w.start (Fin.cast h i), decL (regL lst0)) = _
  rw [decL_regL]

/-- The initial configuration of agent i satisfies RegOKL: its register is regL lst0, witnessed by lst0 itself, under h : logProgram.agents = w.team. -/
theorem initL_regOK (axes : GraphAgentAxes) (h : logProgram.agents = w.team)
    (i : Fin logProgram.agents) : RegOKL ((partsOf axes familyGoal).initialConf w logProgram h i) := ⟨lst0, rfl⟩

/-- Any two agents a b : Fin logProgram.agents are equal, since logProgram.agents = 1 and both indices are < 1. -/
theorem fin1L_eq (a b : Fin logProgram.agents) : a = b := by
  have ha := a.isLt; have hb := b.isLt
  change a.val < 1 at ha; change b.val < 1 at hb
  exact Fin.ext (by omega)

/-- Any two control states a b : logProgram.stateType are equal, since logProgram.stateType has one element (logProgram.states = 1). -/
theorem stateL_eq (a b : logProgram.stateType) : a = b := by
  have ha := a.isLt; have hb := b.isLt
  change a.val < 1 at ha; change b.val < 1 at hb
  exact Fin.ext (by omega)

/-- Any two data values a b : Fin logProgram.dataStates are equal, since logProgram.dataStates = 1 and both indices are < 1. -/
theorem dataL_eq (a b : Fin logProgram.dataStates) : a = b := by
  have ha := a.isLt; have hb := b.isLt
  change a.val < 1 at ha; change b.val < 1 at hb
  exact Fin.ext (by omega)

/-- The followed steps of an admitted run. -/
theorem followsL_of_ok {axes : GraphAgentAxes} (hax : TAx axes) (h : logProgram.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w logProgram) (logProgram.toAlgorithm w))
    (hok : (partsOf axes familyGoal).execOk axes w h e) (i : Fin logProgram.agents) :
    ∀ t, e.FollowsStep t i := by
  rcases hax with rfl | rfl
  all_goals
    obtain ⟨F, hF, hfol, -⟩ := hok.1
    have hi : i ∉ F := by
      intro hin
      have h1 : 0 < F.ncard := (Set.ncard_pos hF.1).2 ⟨i, hin⟩
      have h2 : F.ncard ≤ 0 := hF.2
      omega
    exact fun t => hfol t i hi

/-- **Every register of an admitted run is the code of a state of the run from the start.** -/
theorem usedRegL_eq {axes : GraphAgentAxes} (r : logProgram.Reg)
    (hr : r ∈ (partsOf axes familyGoal).usedRegs axes w logProgram)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ∃ (h : logProgram.agents = w.team) (j : ℕ),
      (r : ℕ) = regL ((Fl w.G)^[j] (w.start (Fin.cast h ⟨0, logProgram.hagents⟩), lst0)).2 := by
  obtain ⟨h, e, t, i, -, h0, hok, hf, -, hr⟩ := hr
  obtain ⟨j, hj⟩ := confL_iter e i t (fun s hs => cond_of_false hglob (hf s hs))
  refine ⟨h, j, ?_⟩
  rw [← hr, hj, h0]
  have hreg := regL_eq_of_ok _ (regOKL_iter w _ (initL_regOK axes h i) j)
  rw [hreg, absL_iter, initL_absL, fin1L_eq i ⟨0, logProgram.hagents⟩]

/-- The synchronous run applies `pL` at every round. -/
theorem syncL_iter (axes : GraphAgentAxes) (h : logProgram.agents = w.team) (t : ℕ)
    (i : Fin logProgram.agents) :
    graphAgentRun w logProgram ((partsOf axes familyGoal).initialConf w logProgram h) t i =
      (pL w)^[t] ((partsOf axes familyGoal).initialConf w logProgram h i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hs := stepL_active w Set.univ ⟨fun _ => 0, ()⟩
      (graphAgentRun w logProgram ((partsOf axes familyGoal).initialConf w logProgram h) t) i (Set.mem_univ _)
    rw [ih] at hs
    exact hs.trans (Function.iterate_succ_apply' _ _ _).symm

/-- **Without a passing level, the register is unbounded.** -/
theorem unboundedL {axes : GraphAgentAxes} (hax : TAx axes) (h : logProgram.agents = w.team)
    (h0 : 0 < w.G.degree (w.start (Fin.cast h ⟨0, logProgram.hagents⟩)))
    (hng : ∀ q, 1 ≤ q → ¬ Pass w.G (w.start (Fin.cast h ⟨0, logProgram.hagents⟩)) h0 q) :
    ¬ BddAbove (logProgram.regBits '' (partsOf axes familyGoal).usedRegs axes w logProgram) := by
  rintro ⟨B, hB⟩
  set s := w.start (Fin.cast h ⟨0, logProgram.hagents⟩)
  obtain ⟨t, st, ht⟩ := run_unbounded s h0 hng (2 ^ B) Nat.one_le_two_pow
  set c₀ := (partsOf axes familyGoal).initialConf w logProgram h
  set E := (graphAgentExecution w logProgram c₀).toRelaxed
  have : Nonempty (Fin logProgram.agents) := ⟨⟨0, logProgram.hagents⟩⟩
  let i0 : Fin logProgram.agents := ⟨0, logProgram.hagents⟩
  have hmem : (E.conf t i0).1.2.reg ∈ (partsOf axes familyGoal).usedRegs axes w logProgram := by
    rcases hax with rfl | rfl
    all_goals
      have hT : (timingOf axes_trees_return.timing).predicate E.sched :=
        (IsFSync.isSSync (fun _ => rfl)).2
      exact ⟨h, E, t, i0, hT, rfl,
        ⟨⟨∅, AtMostFaulty.empty _, fun t i _ => Execution.noFaults _ t i,
          fun i hi => absurd hi (Set.notMem_empty i), fun _ i hi => absurd hi (Set.notMem_empty i)⟩,
      fun _ t v => rfl,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
        fun r _ => Execution.noFaults _ r i0,
        Parts.memoryHorizon_whole _ _ (fun hc => absurd hc.2 (by decide)) t, rfl⟩
  have hbits := hB ⟨_, hmem, rfl⟩
  have hconf : E.conf t i0 = (pL w)^[t] (c₀ i0) := syncL_iter axes h t i0
  have hreg : ((E.conf t i0).1.2.reg : ℕ) = regL ((Fl w.G)^[t] (s, lst0)).2 := by
    rw [hconf, regL_eq_of_ok _ (regOKL_iter w _ (initL_regOK _ h i0) t), absL_iter, initL_absL]
  have hk := q_le_regL ((Fl w.G)^[t] (s, lst0)).2
  have hq : ((Fl w.G)^[t] (s, lst0)).2.q = 2 ^ B := by rw [ht]; rfl
  rw [hq, ← hreg] at hk
  have hs : Nat.size (2 ^ B) ≤ Nat.size ((E.conf t i0).1.2.reg : ℕ) := Nat.size_le_size hk
  rw [Nat.size_pow] at hs
  change Nat.size ((E.conf t i0).1.2.reg : ℕ) ≤ B at hbits
  omega

/-- The register bound of a run from a start. -/
theorem size_run (s : Fin w.n) (hsome : ∀ h0 : 0 < w.G.degree s, ∃ q, 1 ≤ q ∧ Pass w.G s h0 q)
    (j : ℕ) : Nat.size (regL ((Fl w.G)^[j] (s, lst0)).2) ≤ CL * Nat.log2 w.n + CL := by
  by_cases h0 : w.G.degree s = 0
  · exact size_deg0 w s h0 j
  · have h0' : 0 < w.G.degree s := Nat.pos_of_ne_zero h0
    obtain ⟨Q, hQ, hP, hng⟩ := first_pass w h0' (hsome h0')
    exact size_halting w s h0' Q hQ hP hng j

/-- **The register bound on every instance.** -/
theorem regBitsL_le {axes : GraphAgentAxes} (hax : TAx axes) (w : GraphAgentInstance) :
    (partsOf axes familyGoal).registerBits axes w logProgram ≤ CL * Nat.log2 w.n + CL := by
  by_cases hb : BddAbove (logProgram.regBits '' (partsOf axes familyGoal).usedRegs axes w logProgram)
  · unfold Parts.registerBits
    apply csSup_le'
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨h, j, hj⟩ := usedRegL_eq r hr (by rcases hax with rfl | rfl <;> decide)
    set s := w.start (Fin.cast h ⟨0, logProgram.hagents⟩)
    have hsome : ∀ h0 : 0 < w.G.degree s, ∃ q, 1 ≤ q ∧ Pass w.G s h0 q := by
      intro h0
      by_contra hc
      push Not at hc
      exact unboundedL hax h h0 (fun q hq => hc q hq) hb
    show Nat.size (r : ℕ) ≤ _
    rw [hj]
    exact size_run s hsome j
  · unfold Parts.registerBits
    rw [Nat.sSup_of_not_bddAbove hb]
    exact Nat.zero_le _

/-- The memory contents the agent takes: one. -/
theorem usedMemoryL_card_le {axes : GraphAgentAxes} (hax : TAx axes) (w : GraphAgentInstance) :
    ((partsOf axes familyGoal).usedMemory axes w logProgram).card ≤ 1 := by
  classical
  apply Finset.card_le_one.2
  intro a ha b hb
  simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  obtain ⟨h, e, t, i, -, h0, hok, -, rfl⟩ := ha
  obtain ⟨h', e', t', i', -, h0', hok', -, rfl⟩ := hb
  have hent : ∀ (h : logProgram.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w logProgram) (logProgram.toAlgorithm w))
      (t : ℕ) (i : Fin logProgram.agents), e.conf 0 = (partsOf axes familyGoal).initialConf w logProgram h →
      (partsOf axes familyGoal).execOk axes w h e → (e.conf t i).1.2.mem.entry = none := by
    intro h e t i h0 hok
    obtain ⟨j, hj⟩ := confL_iter e i t (fun r _ => followsL_of_ok hax h e hok i r)
    have hm := memL_iter w (e.conf 0 i) j
    rw [← hj, h0] at hm
    rw [hm]
    rfl
  refine Prod.ext (stateL_eq _ _) (Prod.ext (dataL_eq _ _) ?_)
  show (e.conf t i).1.2.mem.entry = (e'.conf t' i').1.2.mem.entry
  rw [hent h e t i h0 hok, hent h' e' t' i' h0' hok']

end engine

/-! ## Exploration with return of every admitted tree -/

/-- If X : LCfg w satisfies RegOKL X and its abstract configuration is a fixed point of the abstract step, Fl w.G (absL X) = absL X, then one activation leaves the configuration unchanged: pL w X = X. -/
theorem pL_fixed {w : GraphAgentInstance} (X : LCfg w) (hX : RegOKL X)
    (hfix : Fl w.G (absL X) = absL X) : pL w X = X := by
  obtain ⟨st, hst⟩ := hX
  have hdec : decL X.1.2.reg = st := by rw [hst, decL_regL]
  have habs : absL X = (X.1.1, st) := by
    show (X.1.1, decL X.1.2.reg) = (X.1.1, st)
    rw [hdec]
  rw [habs] at hfix
  have hm : moveAt w.G X.1.1 (lstep (w.G.degree X.1.1) (rvAt w.G X.1.1) st).1 = X.1.1 :=
    congrArg Prod.fst hfix
  have hs : (lstep (w.G.degree X.1.1) (rvAt w.G X.1.1) st).2 = st := congrArg Prod.snd hfix
  unfold pL
  rw [hdec]
  refine Prod.ext (Prod.ext hm ?_) (stateL_eq _ _)
  show ({ X.1.2 with reg := regL (lstep (w.G.degree X.1.1) (rvAt w.G X.1.1) st).2 } :
    logProgram.Mem w.D) = X.1.2
  rw [hs, ← hst]
  rfl

/-- **The run of the explorer on a tree halts at its start after visiting every node.** -/
theorem logRun_tree {w : GraphAgentInstance} (htree : w.H.IsTree) (s : Fin w.n) :
    ∃ m S, (Fl w.G)^[m] (s, lst0) = (s, S) ∧ S.mode = 3 ∧
      ∀ v, ∃ t ≤ m, ((Fl w.G)^[t] (s, lst0)).1 = v := by
  by_cases h0 : w.G.degree s = 0
  · refine ⟨1, { lst0 with mode := 3 }, deg0_run w s h0 1 le_rfl, rfl, fun v => ⟨0, by omega, ?_⟩⟩
    rcases tree_cover htree w.compat s v with h1 | ⟨c, hc, -⟩
    · exact h1.symm
    · omega
  · have h0' : 0 < w.G.degree s := Nat.pos_of_ne_zero h0
    obtain ⟨Q, hQ, hP, hng⟩ := first_pass w h0' (pass_of_tree w htree s h0')
    obtain ⟨m, st, hm, hv⟩ := run_halts s h0' Q hQ hP hng
    have hfix : ∀ j, m ≤ j → (Fl w.G)^[j] (s, lst0) = (s, ⟨3, Q, Lc, st, f0⟩) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact hm
      | succ j _ ih => rw [Function.iterate_succ_apply', ih, halt_fixed _ _ rfl]
    refine ⟨m, _, hm, rfl, fun v => ?_⟩
    have hcov := (sound s h0' Q hQ _ ((pass_iff s h0' Q).1 hP)).2
    have hvis : ∃ i ≤ Q, nd w.G (dart0 s h0') i = v := by
      rcases tree_cover htree w.compat s v with h1 | ⟨c, hc, hin⟩
      · exact ⟨0, by omega, h1.symm⟩
      · exact hcov c hc v hin
    obtain ⟨i, hi, hiv⟩ := hvis
    obtain ⟨t, ht⟩ := hv i hi
    by_cases htm : t ≤ m
    · exact ⟨t, htm, ht.trans hiv⟩
    · refine ⟨m, le_rfl, ?_⟩
      rw [hm]
      have := hfix t (by omega)
      rw [this] at ht
      exact ht.trans hiv

/-- On a tree instance htree : w.H.IsTree, a fair relaxed execution e of logProgram starting from the initial configuration (h0) in which agent i follows every step (hf) has position trace (fun t => (e.conf t i).1.1) satisfying ExploreReturn: the agent visits every node and returns to its start. -/
theorem log_explores {axes : GraphAgentAxes} {w : GraphAgentInstance} (htree : w.H.IsTree)
    (h : logProgram.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w logProgram) (logProgram.toAlgorithm w))
    (i : Fin logProgram.agents) (hfair : e.sched.Fair)
    (h0 : e.conf 0 = (partsOf axes familyGoal).initialConf w logProgram h) (hf : ∀ t, e.FollowsStep t i) :
    ExploreReturn (fun t => (e.conf t i).1.1) := by
  set s := w.start (Fin.cast h i)
  have habs0 : absL (e.conf 0 i) = (s, lst0) := by rw [h0]; exact initL_absL _ h i
  have hreg0 : RegOKL (e.conf 0 i) := by rw [h0]; exact initL_regOK _ h i
  obtain ⟨m, S, hm, hS3, hcov⟩ := logRun_tree htree s
  have hXabs : absL ((pL w)^[m] (e.conf 0 i)) = (s, S) := by
    rw [absL_iter, habs0]; exact hm
  have hXfix : pL w ((pL w)^[m] (e.conf 0 i)) = (pL w)^[m] (e.conf 0 i) :=
    pL_fixed _ (regOKL_iter w _ hreg0 m) (by rw [hXabs]; exact halt_fixed _ _ hS3)
  obtain ⟨T, hT⟩ := confL_reaches e i hfair hf m
  have hafter := confL_after e i hf T _ hT hXfix
  have hpos : ∀ j, ((pL w)^[j] (e.conf 0 i)).1.1 = ((Fl w.G)^[j] (s, lst0)).1 := by
    intro j
    have := absL_iter w (e.conf 0 i) j
    rw [habs0] at this
    exact congrArg Prod.fst this
  refine ⟨T, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨j, -, hjv⟩ := hcov v
    obtain ⟨t, ht⟩ := confL_reaches e i hfair hf j
    by_cases htT : t ≤ T
    · exact ⟨t, htT, by show (e.conf t i).1.1 = v; rw [ht, hpos]; exact hjv⟩
    · refine ⟨T, le_rfl, ?_⟩
      show (e.conf T i).1.1 = v
      have h1 := hafter t (by omega)
      rw [hT, ← h1, ht, hpos]; exact hjv
  · intro t ht
    show (e.conf t i).1.1 = (e.conf T i).1.1
    rw [hafter t ht, hT]
  · show (e.conf T i).1.1 = (e.conf 0 i).1.1
    rw [hT]
    have h1 := congrArg Prod.fst hXabs
    have h2 := congrArg Prod.fst habs0
    exact h1.trans h2.symm

/-! ## The models -/

/-- The algorithm, in the generated model of `trees-return`. -/
noncomputable def logAlgR : model_trees_return.Algo := ⟨logAlgorithm, log_admissible axes_trees_return⟩

/-- The algorithm, in the generated model of `trees-stop`. -/
noncomputable def logAlgS : model_trees_stop.Algo := ⟨logAlgorithm, log_admissible axes_trees_stop⟩

/-- The trees-return axes axes_trees_return satisfy TAx, by the left disjunct. -/
theorem taxR : TAx axes_trees_return := Or.inl rfl
/-- The trees-stop axes axes_trees_stop satisfy TAx, by the right disjunct. -/
theorem taxS : TAx axes_trees_stop := Or.inr rfl

/-- For any axes satisfying hax : TAx axes and any instance w, the total memory charge Nat.clog 2 ((partsOf axes familyGoal).usedMemory axes w logProgram).card + (partsOf axes familyGoal).registerBits axes w logProgram is at most CL * Nat.log2 w.n + CL. -/
theorem bitsL_le {axes : GraphAgentAxes} (hax : TAx axes) (w : GraphAgentInstance) :
    Nat.clog 2 ((partsOf axes familyGoal).usedMemory axes w logProgram).card +
      (partsOf axes familyGoal).registerBits axes w logProgram ≤ CL * Nat.log2 w.n + CL := by
  have h1 := usedMemoryL_card_le hax w
  have h2 : Nat.clog 2 ((partsOf axes familyGoal).usedMemory axes w logProgram).card = 0 :=
    Nat.clog_of_right_le_one h1 2
  rw [h2, zero_add]
  exact regBitsL_le hax w

/-- **The bits on every instance** (`trees-return`). -/
theorem logR_bits_le (w : GraphAgentInstance) :
    model_trees_return.bits logAlgR w ≤ CL * Nat.log2 (model_trees_return.size w) + CL :=
  bitsL_le taxR w

/-- **The bits on every instance** (`trees-stop`). -/
theorem logS_bits_le (w : GraphAgentInstance) :
    model_trees_stop.bits logAlgS w ≤ CL * Nat.log2 (model_trees_stop.size w) + CL :=
  bitsL_le taxS w

/-- The registers of an admitted tree are bounded. -/
theorem regs_tree {axes : GraphAgentAxes} {w : GraphAgentInstance} (htree : w.H.IsTree)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ∀ b ∈ logProgram.regBits '' (partsOf axes familyGoal).usedRegs axes w logProgram, b ≤ CL * Nat.log2 w.n + CL := by
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨h, j, hj⟩ := usedRegL_eq r hr hglob
  show Nat.size (r : ℕ) ≤ _
  rw [hj]
  exact size_run _ (fun h0 => pass_of_tree w htree _ h0) j

/-- **The explorer solves every admitted instance of `model_trees_return`.** -/
theorem logR_solves (w : GraphAgentInstance) (hw : model_trees_return.admits logAlgR w) :
    model_trees_return.Solves logAlgR w := by
  obtain ⟨hteam, hok⟩ := hw
  have hteam1 : w.team = 1 := hteam
  obtain ⟨-, -, -, -, -, htopo, -, -, -, -⟩ := hok
  have htree : w.H.IsTree := htopo
  refine ⟨hteam.symm, ⟨log_admissible axes_trees_return, ?_⟩, fun _ => hteam1, fun h => absurd h (by decide), ?_⟩
  · exact ⟨CL * Nat.log2 w.n + CL, regs_tree (axes := axes_trees_return) htree⟩
  · intro h e hT h0 hexec
    have hfair : e.sched.Fair := hT
    exact log_explores (axes := axes_trees_return) htree h e ⟨0, logProgram.hagents⟩ hfair h0
      (followsL_of_ok taxR h e hexec ⟨0, logProgram.hagents⟩)

/-- **The explorer solves every admitted instance of `model_trees_stop`.** -/
theorem logS_solves (w : GraphAgentInstance) (hw : model_trees_stop.admits logAlgS w) :
    model_trees_stop.Solves logAlgS w := by
  obtain ⟨hteam, hok⟩ := hw
  have hteam1 : w.team = 1 := hteam
  obtain ⟨-, -, -, -, -, htopo, -, -, -, -⟩ := hok
  have htree : w.H.IsTree := htopo
  refine ⟨hteam.symm, ⟨log_admissible axes_trees_stop, ?_⟩, fun _ => hteam1, fun h => absurd h (by decide), ?_⟩
  · exact ⟨CL * Nat.log2 w.n + CL, regs_tree (axes := axes_trees_stop) htree⟩
  · intro h e hT h0 hexec
    have hfair : e.sched.Fair := hT
    obtain ⟨T, h1, h2, -⟩ := log_explores (axes := axes_trees_stop) htree h e ⟨0, logProgram.hagents⟩ hfair h0
      (followsL_of_ok taxS h e hexec ⟨0, logProgram.hagents⟩)
    exact ⟨T, h1, h2⟩

/-! ## The rows -/

/-- **Row 20** (`obligation_Ambuhl2011Tree_trees_return_1`, [Ambuhl2011Tree]: exploration with
return of trees in `O(log n)` bits), in the generated model `model_trees_return`. -/
theorem obligation_Ambuhl2011Tree_trees_return_1_claim :
    Claim model_trees_return (Bound.finite) (Bound.finite)
      (Bound.bigO (fun w => Nat.log2 (model_trees_return.size w))) (Bound.finite) := by
  refine ⟨logAlgR, trivial, trivial, ⟨CL, fun w => logR_bits_le w⟩, trivial, ?_, logR_solves⟩
  exact ⟨TreeDiks.pathInst 2 (by omega) logProgram.agents logProgram.hagents, rfl,
    TreeDiks.pathInst_ok 2 (by omega) _ _⟩

/-- Row 20 as generated (read on the admitted instances, defect queue item 30). -/
theorem obligation_Ambuhl2011Tree_trees_return_1_generated :
    Claims.exploration.obligation_Ambuhl2011Tree_trees_return_1 model_trees_return
      model_trees_return_assumptions :=
  MobilityMatters.Formalization.Claim.claimT_of_admitted (fun _ _ h => by first | rfl | exact h.1)
    (fun _ _ _ => rfl)
    obligation_Ambuhl2011Tree_trees_return_1_claim

/-- **Row 17** (`obligation_Ambuhl2011Tree_trees_stop_0`, [Ambuhl2011Tree]: exploration with
stop of trees in `O(log n)` bits), in the generated model `model_trees_stop`. -/
theorem obligation_Ambuhl2011Tree_trees_stop_0_generated :
    Claims.exploration.obligation_Ambuhl2011Tree_trees_stop_0 model_trees_stop
      model_trees_stop_assumptions := by
  refine MobilityMatters.Formalization.Claim.claimT_of_admitted (fun _ _ h => by first | rfl | exact h.1)
    (fun _ _ _ => rfl) ?_
  refine ⟨logAlgS, trivial, trivial, ⟨CL, fun w => logS_bits_le w⟩, trivial, ?_, logS_solves⟩
  exact ⟨TreeDiks.pathInst 2 (by omega) logProgram.agents logProgram.hagents, rfl,
    TreeDiks.pathInst_ok_stop 2 (by omega) _ _⟩

/-- **Row 22** (`obligation_optimal_memory_trees_return`: `Θ(log n)` bits for exploration with
return of trees), from row 20 and the lower half (`TreeDiks`). -/
theorem obligation_optimal_memory_trees_return_generated :
    Claims.exploration.obligation_optimal_memory_trees_return model_trees_return
      model_trees_return_assumptions :=
  TreeDiks.obligation_optimal_memory_trees_return_of_upper
    obligation_Ambuhl2011Tree_trees_return_1_claim

end MobilityMatters.Survey.Exploration.TreeLog
