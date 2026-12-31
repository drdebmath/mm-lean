module

public import MobilityMatters.Survey.Exploration.TreePolylog.World
public import MobilityMatters.Survey.Exploration.TreeDiks

@[expose] public section

/-!
# Exploration with return of trees in `O(log² n)` bits: row 19 (`trees-return`)

The survey's row `obligation_Diks2004Tree_trees_return_0` ([Diks2004Tree], memory `O(log² n)`),
in the generated model `model_trees_return`:

* `poly_solves`: the explorer `polyAlgorithm` explores with return every admitted tree, under
  every fair asynchronous schedule;
* `poly_bits_le`: on **every** instance (admitted or not) it uses at most
  `10000 · (log₂ n)² + 10000` bits: on a run that halts, by `size_halting`; on a run that never
  halts, the register is unbounded (`unbounded_of_no_good`), so the model's `registerBits` is `0`;
* `obligation_Diks2004Tree_trees_return_0_generated`: the row.

The algorithm is a corrected variant of Diks et al.'s `EXPLORE` (`proof/tree-polylog-progress.md`).
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Schedule
open MobilityMatters.Problems

attribute [local irreducible] regOf decReg mstep

/-- The algorithm, in the generated model. -/
noncomputable def polyAlg : model_trees_return.Algo := ⟨polyAlgorithm, poly_admissible axes_trees_return⟩

section engine

variable {w : GraphAgentInstance}

/-- The abstraction `absC` of every agent's initial configuration is its start node paired with the initial state `st0`. -/
theorem init_absC (axes : GraphAgentAxes) (h : polyProgram.agents = w.team)
    (i : Fin polyProgram.agents) :
    absC ((partsOf axes familyGoal).initialConf w polyProgram h i) = (w.start (Fin.cast h i), st0) := by
  show (w.start (Fin.cast h i), decReg (regOf st0)) = _
  rw [decReg_regOf]

/-- Every agent's initial configuration has a register that is the code `regOf st0` of a state (`RegOK`). -/
theorem init_regOK (axes : GraphAgentAxes) (h : polyProgram.agents = w.team)
    (i : Fin polyProgram.agents) : RegOK ((partsOf axes familyGoal).initialConf w polyProgram h i) := ⟨st0, rfl⟩

/-- The program has one agent, so any two agent indices are equal. -/
theorem fin1_eq (a b : Fin polyProgram.agents) : a = b := by
  have ha := a.isLt; have hb := b.isLt
  change a.val < 1 at ha; change b.val < 1 at hb
  exact Fin.ext (by omega)

/-- The program has a single control state, so any two of its states are equal. -/
theorem state_eq (a b : polyProgram.stateType) : a = b := by
  have ha := a.isLt; have hb := b.isLt
  change a.val < 1 at ha; change b.val < 1 at hb
  exact Fin.ext (by omega)

/-- The program has a single data state, so any two of its data states are equal. -/
theorem data_eq (a b : Fin polyProgram.dataStates) : a = b := by
  have ha := a.isLt; have hb := b.isLt
  change a.val < 1 at ha; change b.val < 1 at hb
  exact Fin.ext (by omega)

/-- The followed steps of an admitted run. -/
theorem follows_of_ok (h : polyProgram.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w polyProgram) (polyProgram.toAlgorithm w))
    (hok : (partsOf axes_trees_return familyGoal).execOk axes_trees_return w h e) (i : Fin polyProgram.agents) :
    ∀ t, e.FollowsStep t i := by
  obtain ⟨F, hF, hfol, -⟩ := hok.1
  have hi : i ∉ F := by
    intro hin
    have h1 : 0 < F.ncard := (Set.ncard_pos hF.1).2 ⟨i, hin⟩
    have h2 : F.ncard ≤ 0 := hF.2
    omega
  exact fun t => hfol t i hi

/-- **Every register of an admitted run is the code of a state of the run from the start.** -/
theorem usedReg_eq (r : polyProgram.Reg)
    (hr : r ∈ (partsOf axes_trees_return familyGoal).usedRegs axes_trees_return w polyProgram) :
    ∃ (h : polyProgram.agents = w.team) (j : ℕ),
      (r : ℕ) = regOf ((Fs w.G)^[j] (w.start (Fin.cast h ⟨0, polyProgram.hagents⟩), st0)).2 := by
  obtain ⟨h, e, t, i, -, h0, hok, hf, -, hr⟩ := hr
  obtain ⟨j, hj⟩ := conf_iter e i t hf
  refine ⟨h, j, ?_⟩
  rw [← hr, hj, h0]
  have hreg := reg_eq_of_regOK _ (regOK_iter w _ (init_regOK axes_trees_return h i) j)
  rw [hreg, absC_iter, init_absC, fin1_eq i ⟨0, polyProgram.hagents⟩]

/-- The synchronous run applies `pF` at every round. -/
theorem sync_iter (h : polyProgram.agents = w.team) (t : ℕ) (i : Fin polyProgram.agents) :
    graphAgentRun w polyProgram ((partsOf axes_trees_return familyGoal).initialConf w polyProgram h) t i =
      (pF w)^[t] ((partsOf axes_trees_return familyGoal).initialConf w polyProgram h i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hs := step_active w Set.univ ⟨fun _ => 0, ()⟩
      (graphAgentRun w polyProgram ((partsOf axes_trees_return familyGoal).initialConf w polyProgram h) t) i
      (Set.mem_univ _)
    rw [ih] at hs
    exact hs.trans (Function.iterate_succ_apply' _ _ _).symm

/-- **Without a good level, the register is unbounded.** -/
theorem unbounded_of_no_good (h : polyProgram.agents = w.team)
    (hng : ∀ k, 1 ≤ k → ¬ good w.G (w.start (Fin.cast h ⟨0, polyProgram.hagents⟩)) k) :
    ¬ BddAbove (polyProgram.regBits '' (partsOf axes_trees_return familyGoal).usedRegs axes_trees_return w polyProgram) := by
  rintro ⟨B, hB⟩
  set s := w.start (Fin.cast h ⟨0, polyProgram.hagents⟩)
  obtain ⟨t, ht⟩ := run_levels (G := w.G) s hng (2 ^ B) (Nat.one_le_two_pow)
  have ht' : ((Fs w.G)^[t] (s, st0)).2.1.k = 2 ^ B := ht
  set c₀ := (partsOf axes_trees_return familyGoal).initialConf w polyProgram h
  set E := (graphAgentExecution w polyProgram c₀).toRelaxed
  have : Nonempty (Fin polyProgram.agents) := ⟨⟨0, polyProgram.hagents⟩⟩
  have hT : (timingOf axes_trees_return.timing).predicate E.sched :=
    (IsFSync.isSSync (fun _ => rfl)).2
  have hok : (partsOf axes_trees_return familyGoal).execOk axes_trees_return w h E := by
    refine ⟨⟨∅, AtMostFaulty.empty _, fun t i _ => Execution.noFaults _ t i,
      fun i hi => absurd hi (Set.notMem_empty i), fun _ i hi => absurd hi (Set.notMem_empty i)⟩,
      fun _ t v => rfl,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  let i0 : Fin polyProgram.agents := ⟨0, polyProgram.hagents⟩
  have hmem : (E.conf t i0).1.2.reg ∈ (partsOf axes_trees_return familyGoal).usedRegs axes_trees_return w polyProgram :=
    ⟨h, E, t, i0, hT, rfl, hok,
      fun r _ => Execution.noFaults _ r i0,
      Parts.memoryHorizon_whole _ _ (fun hc => absurd hc.2 (by decide)) t, rfl⟩
  have hbits := hB ⟨_, hmem, rfl⟩
  have hconf : E.conf t i0 = (pF w)^[t] (c₀ i0) := sync_iter h t i0
  have hreg : ((E.conf t i0).1.2.reg : ℕ) = regOf ((Fs w.G)^[t] (s, st0)).2 := by
    rw [hconf, reg_eq_of_regOK _ (regOK_iter w _ (init_regOK _ h i0) t), absC_iter, init_absC]
  have hk := k_le_regOf ((Fs w.G)^[t] (s, st0)).2
  rw [ht', ← hreg] at hk
  have hs : Nat.size (2 ^ B) ≤ Nat.size ((E.conf t i0).1.2.reg : ℕ) := Nat.size_le_size hk
  rw [Nat.size_pow] at hs
  change Nat.size ((E.conf t i0).1.2.reg : ℕ) ≤ B at hbits
  omega

/-- **The register bound on every instance.** -/
theorem regBits_le (w : GraphAgentInstance) :
    (partsOf axes_trees_return familyGoal).registerBits axes_trees_return w polyProgram ≤
      Cst * Nat.log2 w.n ^ 2 + Cst := by
  by_cases hb : BddAbove (polyProgram.regBits '' (partsOf axes_trees_return familyGoal).usedRegs axes_trees_return w polyProgram)
  · unfold Parts.registerBits
    apply csSup_le'
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨h, j, hj⟩ := usedReg_eq r hr
    set s := w.start (Fin.cast h ⟨0, polyProgram.hagents⟩)
    have hg : ∃ k, 1 ≤ k ∧ good w.G s k := by
      by_contra hc
      push Not at hc
      exact unbounded_of_no_good h (fun k hk => hc k hk) hb
    obtain ⟨K, hK, hgood, hng⟩ := first_good w hg
    show Nat.size (r : ℕ) ≤ _
    rw [hj]
    exact size_halting w s K hK hgood hng j
  · unfold Parts.registerBits
    rw [Nat.sSup_of_not_bddAbove hb]
    exact Nat.zero_le _

/-- The memory contents the agent takes: one. -/
theorem usedMemory_card_le (w : GraphAgentInstance) :
    ((partsOf axes_trees_return familyGoal).usedMemory axes_trees_return w polyProgram).card ≤ 1 := by
  classical
  apply Finset.card_le_one.2
  intro a ha b hb
  simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  obtain ⟨h, e, t, i, -, h0, hok, -, rfl⟩ := ha
  obtain ⟨h', e', t', i', -, h0', hok', -, rfl⟩ := hb
  have hent : ∀ (h : polyProgram.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w polyProgram) (polyProgram.toAlgorithm w))
      (t : ℕ) (i : Fin polyProgram.agents), e.conf 0 = (partsOf axes_trees_return familyGoal).initialConf w polyProgram h →
      (partsOf axes_trees_return familyGoal).execOk axes_trees_return w h e → (e.conf t i).1.2.mem.entry = none := by
    intro h e t i h0 hok
    obtain ⟨j, hj⟩ := conf_iter e i t (fun r _ => follows_of_ok h e hok i r)
    have hm := mem_iter w (e.conf 0 i) j
    rw [← hj, h0] at hm
    rw [hm]
    rfl
  refine Prod.ext (state_eq _ _) (Prod.ext (data_eq _ _) ?_)
  show (e.conf t i).1.2.mem.entry = (e'.conf t' i').1.2.mem.entry
  rw [hent h e t i h0 hok, hent h' e' t' i' h0' hok']

/-- **The bits on every instance.** -/
theorem poly_bits_le (w : GraphAgentInstance) :
    model_trees_return.bits polyAlg w ≤ Cst * Nat.log2 (model_trees_return.size w) ^ 2 + Cst := by
  change Nat.clog 2 ((partsOf axes_trees_return familyGoal).usedMemory axes_trees_return w polyProgram).card +
      (partsOf axes_trees_return familyGoal).registerBits axes_trees_return w polyProgram ≤ Cst * Nat.log2 w.n ^ 2 + Cst
  have h1 := usedMemory_card_le w
  have h2 : Nat.clog 2 ((partsOf axes_trees_return familyGoal).usedMemory axes_trees_return w polyProgram).card = 0 :=
    Nat.clog_of_right_le_one h1 2
  rw [h2, zero_add]
  exact regBits_le w

end engine

/-! ## Exploration with return of every admitted tree -/

/-- If a configuration has a register that codes a state and its abstraction is fixed by `Fs w.G`, then the step `pF w` leaves the configuration unchanged. -/
theorem pF_fixed {w : GraphAgentInstance} (X : PCfg w) (hX : RegOK X)
    (hfix : Fs w.G (absC X) = absC X) : pF w X = X := by
  obtain ⟨st, hst⟩ := hX
  have hdec : decReg X.1.2.reg = st := by rw [hst, decReg_regOf]
  have habs : absC X = (X.1.1, st) := by
    show (X.1.1, decReg X.1.2.reg) = (X.1.1, st)
    rw [hdec]
  rw [habs] at hfix
  have hm : moveAt w.G X.1.1 (mstep (w.G.degree X.1.1) (rvAt w.G X.1.1) st).1 = X.1.1 :=
    congrArg Prod.fst hfix
  have hs : (mstep (w.G.degree X.1.1) (rvAt w.G X.1.1) st).2 = st := congrArg Prod.snd hfix
  unfold pF
  rw [hdec]
  refine Prod.ext (Prod.ext hm ?_) (state_eq _ _)
  show ({ X.1.2 with reg := regOf (mstep (w.G.degree X.1.1) (rvAt w.G X.1.1) st).2 } :
    polyProgram.Mem w.D) = X.1.2
  rw [hs, ← hst]
  rfl

/-- On a tree, in a fair run from the initial configuration in which agent `i` follows every step, its position sequence explores the tree and returns to the start (`ExploreReturn`). -/
theorem poly_explores {w : GraphAgentInstance} (htree : w.H.IsTree)
    (h : polyProgram.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w polyProgram) (polyProgram.toAlgorithm w))
    (i : Fin polyProgram.agents) (hfair : e.sched.Fair)
    (h0 : e.conf 0 = (partsOf axes_trees_return familyGoal).initialConf w polyProgram h) (hf : ∀ t, e.FollowsStep t i) :
    ExploreReturn (fun t => (e.conf t i).1.1) := by
  set s := w.start (Fin.cast h i)
  have habs0 : absC (e.conf 0 i) = (s, st0) := by rw [h0]; exact init_absC _ h i
  have hreg0 : RegOK (e.conf 0 i) := by rw [h0]; exact init_regOK _ h i
  obtain ⟨K, hK, hgood, hng⟩ := first_good w (good_of_tree w htree s)
  obtain ⟨m, hm, -, hcov⟩ := run_halts (G := w.G) s K hK hgood hng
  have hXabs : absC ((pF w)^[m] (e.conf 0 i)) = (s, hState K (w.G.degree s)) := by
    rw [absC_iter, habs0]; exact hm
  have hXfix : pF w ((pF w)^[m] (e.conf 0 i)) = (pF w)^[m] (e.conf 0 i) :=
    pF_fixed _ (regOK_iter w _ hreg0 m) (by rw [hXabs]; exact halt_fixed _ _ _)
  obtain ⟨T, hT⟩ := conf_reaches e i hfair hf m
  have hafter := conf_after e i hf T _ hT hXfix
  have hpos : ∀ j, ((pF w)^[j] (e.conf 0 i)).1.1 = ((Fs w.G)^[j] (s, st0)).1 := by
    intro j
    have := absC_iter w (e.conf 0 i) j
    rw [habs0] at this
    exact congrArg Prod.fst this
  refine ⟨T, ?_, ?_, ?_⟩
  · intro v
    have hv : v ∈ allSet w.G s := by
      rcases tree_cover htree w.compat s v with h1 | ⟨c, hc, hin⟩
      · left; exact h1
      · right; exact ⟨c, hc, hin⟩
    obtain ⟨j, hj, hjv⟩ := hcov v hv
    obtain ⟨t, ht⟩ := conf_reaches e i hfair hf j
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

/-- **The explorer solves every admitted instance of `model_trees_return`.** -/
theorem poly_solves (w : GraphAgentInstance) (hw : model_trees_return.admits polyAlg w) :
    model_trees_return.Solves polyAlg w := by
  obtain ⟨hteam, hok⟩ := hw
  have hteam1 : w.team = 1 := hteam
  obtain ⟨-, -, -, -, -, htopo, -, -, -, -⟩ := hok
  have htree : w.H.IsTree := htopo
  refine ⟨hteam.symm, ⟨poly_admissible axes_trees_return, ?_⟩, fun _ => hteam1, fun h => absurd h (by decide), ?_⟩
  · refine ⟨Cst * Nat.log2 w.n ^ 2 + Cst, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨h, j, hj⟩ := usedReg_eq r hr
    obtain ⟨K, hK, hgood, hng⟩ := first_good w (good_of_tree w htree (w.start (Fin.cast h ⟨0, polyProgram.hagents⟩)))
    show Nat.size (r : ℕ) ≤ _
    rw [hj]
    exact size_halting w _ K hK hgood hng j
  · intro h e hT h0 hexec
    have hfair : e.sched.Fair := hT
    exact poly_explores htree h e ⟨0, polyProgram.hagents⟩ hfair h0
      (follows_of_ok h e hexec ⟨0, polyProgram.hagents⟩)

/-! ## The row -/

/-- **Row 19** (`obligation_Diks2004Tree_trees_return_0`, [Diks2004Tree] Theorem 4.3: exploration
with return of trees in `O(log² n)` bits), in the generated model `model_trees_return`. -/
theorem obligation_Diks2004Tree_trees_return_0_generated :
    Claims.exploration.obligation_Diks2004Tree_trees_return_0 model_trees_return
      model_trees_return_assumptions := by
  refine MobilityMatters.Formalization.Claim.claimT_of_admitted (fun _ _ h => by first | rfl | exact h.1)
    (fun _ _ _ => rfl) ?_
  refine ⟨polyAlg, trivial, trivial, ⟨Cst, fun w => poly_bits_le w⟩, trivial, ?_, poly_solves⟩
  exact ⟨TreeDiks.pathInst 2 (by omega) polyProgram.agents polyProgram.hagents, rfl,
    TreeDiks.pathInst_ok 2 (by omega) _ _⟩

end MobilityMatters.Survey.Exploration.TreePolylog
