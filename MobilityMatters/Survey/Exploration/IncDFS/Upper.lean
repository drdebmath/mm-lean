module

public import MobilityMatters.Survey.Exploration.IncDFS.Engine
public import MobilityMatters.Survey.Exploration.ProofsLemmas
public import MobilityMatters.Survey.Exploration.Models.Perpetual
public import MobilityMatters.Formalization.Claims.Exploration.Perpetual
public import MobilityMatters.Survey.Exploration.Models.Assumptions.Perpetual

@[expose] public section

/-!
# Row 1: perpetual exploration in `O(D log Δ)` bits until coverage ([Fraigniaud2005Automaton] Thm 6)

* `confD_index`: the state of an agent at round `t` is the abstract state of some index `j`, and
  every smaller index occurs at an earlier round;
* `usedRegD`: a register measured until coverage is the code of an abstract state whose index is
  at most every covering index (else the agent had covered the graph before);
* on a connected instance every measured register has `lim ≤ R`, `R = max_v dist(s, v) ≤ diam`
  (`cover`), so it has at most `100 · (diam · log₂ D) + 100` bits (`size_bound`); on a
  disconnected one the agent never covers, every round is measured and `lim` is unbounded,
  so `registerBits = 0` (`unboundedD`);
* `dfs_solves`: increasing DFS explores every admitted instance perpetually.
-/

namespace MobilityMatters.Survey.Exploration.IncDFS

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
open Function

section engine

variable {w : GraphAgentInstance}

/-- The initial configuration of the lone agent has a register that codes a good state, namely the
initial state `ds0` (`good_ds0`). Used by `usedRegD`, `unboundedD` and `dfs_explores`. -/
theorem initD_regOK (axes : GraphAgentAxes) (h : dfsProgram.agents = w.team)
    (i : Fin dfsProgram.agents) : RegOKD ((partsOf axes familyGoal).initialConf w dfsProgram h i) :=
  ⟨ds0, good_ds0, rfl⟩

/-- At the initial configuration the abstract state is the start node of the lone agent paired with
the initial state `ds0`. Used by `usedRegD`, `unboundedD` and `dfs_explores`. -/
theorem initD_absD (axes : GraphAgentAxes) (h : dfsProgram.agents = w.team)
    (i : Fin dfsProgram.agents) :
    absD ((partsOf axes familyGoal).initialConf w dfsProgram h i) = (w.start (Fin.cast h i), ds0) :=
  absD_of_ok _ ds0 good_ds0 rfl

/-- `dfsProgram` has one agent, so any two indices `Fin dfsProgram.agents` are equal. Used by `usedRegD`. -/
theorem fin1D_eq (a b : Fin dfsProgram.agents) : a = b := by
  have ha := a.isLt; have hb := b.isLt
  change a.val < 1 at ha; change b.val < 1 at hb
  exact Fin.ext (by omega)

/-- `dfsProgram` has one control state, so any two values of its `stateType` are equal. Used by
`usedMemoryD_card_le`. -/
theorem stateD_eq (a b : dfsProgram.stateType) : a = b := by
  have ha := a.isLt; have hb := b.isLt
  change a.val < 1 at ha; change b.val < 1 at hb
  exact Fin.ext (by omega)

/-- `dfsProgram` has one data state, so any two values of `Fin dfsProgram.dataStates` are equal. Used by
`usedMemoryD_card_le`. -/
theorem dataD_eq (a b : Fin dfsProgram.dataStates) : a = b := by
  have ha := a.isLt; have hb := b.isLt
  change a.val < 1 at ha; change b.val < 1 at hb
  exact Fin.ext (by omega)

/-- **Indices and rounds.** -/
theorem confD_index
    (e : Common.RelaxedExecution (graphAgentSystem w dfsProgram) (dfsProgram.toAlgorithm w))
    (i : Fin dfsProgram.agents) : ∀ t, (∀ r < t, e.FollowsStep r i) →
    ∃ j, e.conf t i = (pD w)^[j] (e.conf 0 i) ∧
      ∀ k < j, ∃ s < t, e.conf s i = (pD w)^[k] (e.conf 0 i) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨0, rfl, fun k hk => absurd hk (by omega)⟩
  | succ t ih =>
    intro hf
    obtain ⟨j, hj, hk⟩ := ih (fun r hr => hf r (by omega))
    rcases confD_succ e i t (hf t (by omega)) with h | h
    · refine ⟨j + 1, by rw [h, hj, iterate_succ_apply'], fun k hkj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hkj with hlt | rfl
      · obtain ⟨s, hs, hs'⟩ := hk k hlt; exact ⟨s, by omega, hs'⟩
      · exact ⟨t, by omega, hj⟩
    · refine ⟨j, h.trans hj, fun k hkj => ?_⟩
      obtain ⟨s, hs, hs'⟩ := hk k hkj; exact ⟨s, by omega, hs'⟩

/-- For `axes_perpetual` the task measures memory until coverage (the `coverage` flag of the parts
holds). Used by `usedRegD`. -/
theorem coverage_perpetual : (partsOf axes_perpetual familyGoal).coverage := ⟨rfl, rfl⟩

/-- The start of the lone agent. -/
noncomputable abbrev st0 (w : GraphAgentInstance) (h : dfsProgram.agents = w.team) : Fin w.n :=
  w.start (Fin.cast h ⟨0, dfsProgram.hagents⟩)

/-- **A register measured until coverage.** -/
theorem usedRegD (r : dfsProgram.Reg)
    (hr : r ∈ (partsOf axes_perpetual familyGoal).usedRegs axes_perpetual w dfsProgram) :
    ∃ (h : dfsProgram.agents = w.team) (j : ℕ),
      (r : ℕ) = regD w.D ((Fd w.G)^[j] (st0 w h, ds0)).2 ∧
      ∀ J, (∀ v, Vis w.G (st0 w h, ds0) J v) → j ≤ J := by
  obtain ⟨h, e, t, i, -, h0, -, hf, hhor, hr⟩ := hr
  have hi : i = ⟨0, dfsProgram.hagents⟩ := fin1D_eq _ _
  subst hi
  obtain ⟨j, hj, hk⟩ := confD_index e _ t hf
  have hok0 : RegOKD (e.conf 0 ⟨0, dfsProgram.hagents⟩) := by rw [h0]; exact initD_regOK _ h _
  have habs0 : absD (e.conf 0 ⟨0, dfsProgram.hagents⟩) = (st0 w h, ds0) := by
    rw [h0]; exact initD_absD _ h _
  have hiter := absD_iter w _ hok0
  refine ⟨h, j, ?_, fun J hJ => ?_⟩
  · rw [← hr, hj, regD_eq_of_ok _ (hiter j).2, (hiter j).1, habs0]
  · by_contra hlt
    push Not at hlt
    have hpos : ∀ k, k < j → ∀ v, ((Fd w.G)^[k] (st0 w h, ds0)).1 = v →
        ∃ s < t, (e.conf s ⟨0, dfsProgram.hagents⟩).1.1 = v := by
      intro k hkj v hv
      obtain ⟨s, hs, hs'⟩ := hk k hkj
      refine ⟨s, hs, ?_⟩
      have := congrArg Prod.fst (hiter k).1
      rw [habs0] at this
      rw [hs', ← hv]
      exact this
    have ht1 : 1 ≤ t := by
      obtain ⟨s, hs, -⟩ := hk 0 (by omega); omega
    refine hhor coverage_perpetual (t - 1) (by omega) (fun v => ?_)
    obtain ⟨k, hkJ, hkv⟩ := hJ v
    obtain ⟨s, hs, hsv⟩ := hpos k (by omega) v hkv
    exact ⟨s, by omega, hsv⟩

/-- The synchronous run applies `pD` at every round. -/
theorem syncD_iter (axes : GraphAgentAxes) (h : dfsProgram.agents = w.team) (t : ℕ)
    (i : Fin dfsProgram.agents) :
    graphAgentRun w dfsProgram ((partsOf axes familyGoal).initialConf w dfsProgram h) t i =
      (pD w)^[t] ((partsOf axes familyGoal).initialConf w dfsProgram h i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hs := stepD_active w Set.univ ⟨fun _ => 0, ()⟩
      (graphAgentRun w dfsProgram ((partsOf axes familyGoal).initialConf w dfsProgram h) t) i (Set.mem_univ _)
    rw [ih] at hs
    exact hs.trans (Function.iterate_succ_apply' _ _ _).symm

/-- **On a disconnected instance the register is unbounded.** -/
theorem unboundedD (h : dfsProgram.agents = w.team) (hnc : ¬ w.H.Connected) :
    ¬ BddAbove (dfsProgram.regBits '' (partsOf axes_perpetual familyGoal).usedRegs axes_perpetual w dfsProgram) := by
  rintro ⟨B, hB⟩
  set s := st0 w h
  obtain ⟨v, hv⟩ : ∃ v, ¬ w.H.Reachable s v := by
    by_contra hc
    push Not at hc
    haveI : Nonempty (Fin w.n) := ⟨s⟩
    exact hnc (SimpleGraph.Connected.mk (fun a b => (hc a).symm.trans (hc b)))
  obtain ⟨t, ht⟩ := run_phase w.G w.compat s (2 ^ B)
  set c₀ := (partsOf axes_perpetual familyGoal).initialConf w dfsProgram h
  set E := (graphAgentExecution w dfsProgram c₀).toRelaxed
  have : Nonempty (Fin dfsProgram.agents) := ⟨⟨0, dfsProgram.hagents⟩⟩
  let i0 : Fin dfsProgram.agents := ⟨0, dfsProgram.hagents⟩
  have hconf : ∀ u, E.conf u i0 = (pD w)^[u] (c₀ i0) := fun u => syncD_iter axes_perpetual h u i0
  have hiter := absD_iter w (c₀ i0) (initD_regOK _ h i0)
  have habs0 : absD (c₀ i0) = (s, ds0) := initD_absD _ h i0
  have hposu : ∀ u, (E.conf u i0).1.1 = ((Fd w.G)^[u] (s, ds0)).1 := by
    intro u
    have := congrArg Prod.fst (hiter u).1
    rw [habs0] at this
    rw [hconf]; exact this
  have hmem : (E.conf t i0).1.2.reg ∈ (partsOf axes_perpetual familyGoal).usedRegs axes_perpetual w dfsProgram := by
    have hT : (timingOf axes_perpetual.timing).predicate E.sched := (IsFSync.isSSync (fun _ => rfl)).2
    refine ⟨h, E, t, i0, hT, rfl,
      ⟨⟨∅, AtMostFaulty.empty _, fun t i _ => Execution.noFaults _ t i,
        fun i hi => absurd hi (Set.notMem_empty i), fun _ i hi => absurd hi (Set.notMem_empty i)⟩,
      fun _ t v => rfl,
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      fun r _ => Execution.noFaults _ r i0, fun _ u _ hcov => ?_, rfl⟩
    obtain ⟨u', -, hu'⟩ := hcov v
    apply hv
    have := reach_iter w.G w.compat s ds0 u'
    rw [← hposu] at this
    exact hu' ▸ this
  have hbits := hB ⟨_, hmem, rfl⟩
  have hreg : ((E.conf t i0).1.2.reg : ℕ) = regD w.D ((Fd w.G)^[t] (s, ds0)).2 := by
    rw [hconf, regD_eq_of_ok _ (hiter t).2, (hiter t).1, habs0]
  have hk := lim_le_regD w.D ((Fd w.G)^[t] (s, ds0)).2
  have hlim : ((Fd w.G)^[t] (s, ds0)).2.lim = 2 ^ B := by rw [ht]
  rw [hlim, ← hreg] at hk
  have hs : Nat.size (2 ^ B) ≤ Nat.size ((E.conf t i0).1.2.reg : ℕ) := Nat.size_le_size hk
  rw [Nat.size_pow] at hs
  change Nat.size ((E.conf t i0).1.2.reg : ℕ) ≤ B at hbits
  omega

/-- With ports `≤ 1`, two connected nodes are at distance `≤ 1`. -/
theorem dist_le_one (hD : w.D ≤ 1) (u v : Fin w.n) (hr : w.H.Reachable u v) : w.H.dist u v ≤ 1 := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  by_contra hc
  cases p with
  | nil => simp at hc
  | cons h1 q =>
    cases q with
    | nil => simp at hp; omega
    | cons h2 q' =>
      rename_i a b
      simp only [SimpleGraph.Walk.length_cons] at hp
      by_cases hub : u = b
      · have h3 := SimpleGraph.dist_le q'
        have h4 : w.H.dist u v = w.H.dist b v := by rw [hub]
        omega
      · obtain ⟨p1, hp1, he1⟩ := (w.compat _ _).1 h1.symm
        obtain ⟨p2, hp2, he2⟩ := (w.compat _ _).1 h2
        have hd := w.G.degree_le a
        have : p1 = p2 := Fin.ext (by omega)
        rw [this, he2] at he1
        exact hub he1.symm

/-- The bit length of `n` is at most `Nat.log2 n + 1`. Used by `num_bound`. -/
theorem size_le_log2 (n : ℕ) : Nat.size n ≤ Nat.log2 n + 1 := by
  rw [Nat.size_le]
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  have hL : Nat.log2 n = Nat.log 2 n := Nat.log2_eq_log_two
  rw [hL]; exact this

/-- The arithmetic of the bound. -/
theorem num_bound (R D L C m : ℕ) (hR1 : 1 ≤ R) (hL : L ≤ R) (hm : m ≤ R) (hC : C ≤ D)
    (hsmall : D ≤ 1 → R ≤ 1) :
    8 * (Nat.size L + Nat.size C + Nat.size m + m * Nat.size (D + 1)) + 30 ≤
      100 * (R * Nat.log2 D) + 100 := by
  have sL : Nat.size L ≤ L := size_le_self L
  have sm : Nat.size m ≤ m := size_le_self m
  have sC : Nat.size C ≤ Nat.size D := Nat.size_le_size hC
  rcases Nat.lt_or_ge D 2 with hD | hD
  · have hR := hsmall (by omega)
    have h1 : Nat.size D ≤ 1 := by
      rw [Nat.size_le]; have : D ≤ 1 := by omega
      interval_cases D <;> norm_num
    have h2 : Nat.size (D + 1) ≤ 2 := by
      rw [Nat.size_le]; omega
    have : m * Nat.size (D + 1) ≤ 2 := by
      have : m ≤ 1 := by omega
      calc m * Nat.size (D + 1) ≤ 1 * 2 := Nat.mul_le_mul this h2
        _ = 2 := by norm_num
    omega
  · set ℓ := Nat.log2 D
    have hℓ : 1 ≤ ℓ := by
      have := (Nat.le_log2 (by omega)).2 (show 2 ^ 1 ≤ D by omega); simpa using this
    have hD1 : D < 2 ^ (ℓ + 1) := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) D
      have hL : Nat.log2 D = Nat.log 2 D := Nat.log2_eq_log_two
      rw [show ℓ = Nat.log 2 D from hL]; exact this
    have sD : Nat.size D ≤ ℓ + 1 := size_le_log2 D
    have sD1 : Nat.size (D + 1) ≤ ℓ + 2 := by
      rw [Nat.size_le, pow_succ]; omega
    have h3 : m * Nat.size (D + 1) ≤ R * (ℓ + 2) := Nat.mul_le_mul hm sD1
    nlinarith

/-- **The register bound on a connected instance.** -/
theorem regs_connected (hc : w.H.Connected) :
    ∀ b ∈ dfsProgram.regBits '' (partsOf axes_perpetual familyGoal).usedRegs axes_perpetual w dfsProgram,
      b ≤ 100 * (graphDiameter w.H * Nat.log2 w.D) + 100 := by
  classical
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨h, j, hj, hmin⟩ := usedRegD r hr
  set s := st0 w h
  set R := Finset.univ.sup (fun v => w.H.dist s v)
  have hR : ∀ v, ∃ p : w.H.Walk s v, p.length ≤ R := by
    intro v
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist s v
    exact ⟨p, hp ▸ Finset.le_sup (f := fun v => w.H.dist s v) (Finset.mem_univ v)⟩
  have hRd : R ≤ graphDiameter w.H := Finset.sup_le (fun v _ => dist_le_graphDiameter hc s v)
  obtain ⟨J, hJ, hlimJ, hJ0⟩ := cover w.G w.compat s R hR
  have hjJ := hmin J hJ
  set S := ((Fd w.G)^[j] (s, ds0)).2
  have hgood : Good w.D S := good_iter w.G (s, ds0) good_ds0 j
  have hlim : S.lim ≤ R := by rw [← hlimJ]; exact lim_mono w.G (s, ds0) hjJ
  show Nat.size (r : ℕ) ≤ _
  rw [hj]
  rcases Nat.eq_zero_or_pos R with hR0 | hR0
  · have : j = 0 := by have := hJ0 hR0; omega
    subst this
    show Nat.size (regD w.D ds0) ≤ _
    have : regD w.D ds0 = 0 := by simp [regD, ds0, Nat.pair]
    rw [this]; simp
  · refine (size_regD_le w.D S (good_goodC hgood)).trans ?_
    refine (num_bound R w.D S.lim S.cur S.stk.length hR0 hlim (hgood.1.trans hlim) hgood.2.2
      (fun hD => Finset.sup_le (fun v _ => dist_le_one hD s v (hc s v)))).trans ?_
    have : R * Nat.log2 w.D ≤ graphDiameter w.H * Nat.log2 w.D := Nat.mul_le_mul_right _ hRd
    omega

/-- **The register bound on every instance.** -/
theorem regBitsD_le (w : GraphAgentInstance) :
    (partsOf axes_perpetual familyGoal).registerBits axes_perpetual w dfsProgram ≤
      100 * (graphDiameter w.H * Nat.log2 w.D) + 100 := by
  by_cases hb : BddAbove (dfsProgram.regBits '' (partsOf axes_perpetual familyGoal).usedRegs axes_perpetual w dfsProgram)
  · unfold Parts.registerBits
    apply csSup_le'
    by_cases hc : w.H.Connected
    · exact regs_connected hc
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨h, -⟩ := usedRegD r hr
      exact absurd hb (unboundedD h hc)
  · unfold Parts.registerBits
    rw [Nat.sSup_of_not_bddAbove hb]
    exact Nat.zero_le _

/-- The memory contents the agent takes: one. -/
theorem usedMemoryD_card_le (w : GraphAgentInstance) :
    ((partsOf axes_perpetual familyGoal).usedMemory axes_perpetual w dfsProgram).card ≤ 1 := by
  classical
  apply Finset.card_le_one.2
  intro a ha b hb
  simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  obtain ⟨h, e, t, i, -, h0, hok, -, rfl⟩ := ha
  obtain ⟨h', e', t', i', -, h0', hok', -, rfl⟩ := hb
  have hent : ∀ (h : dfsProgram.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w dfsProgram) (dfsProgram.toAlgorithm w))
      (t : ℕ) (i : Fin dfsProgram.agents), e.conf 0 = (partsOf axes_perpetual familyGoal).initialConf w dfsProgram h →
      (partsOf axes_perpetual familyGoal).execOk axes_perpetual w h e → (e.conf t i).1.2.mem.entry = none := by
    intro h e t i h0 hok
    have hfol : ∀ t, e.FollowsStep t i := by
      obtain ⟨F, hF, hfol, -⟩ := hok.1
      have hi : i ∉ F := by
        intro hin
        have h1 : 0 < F.ncard := (Set.ncard_pos hF.1).2 ⟨i, hin⟩
        have h2 : F.ncard ≤ 0 := hF.2
        omega
      exact fun t => hfol t i hi
    obtain ⟨j, hj⟩ := confD_iter e i t (fun r _ => hfol r)
    have hm := memD_iter w (e.conf 0 i) j
    rw [← hj, h0] at hm
    rw [hm]
    rfl
  refine Prod.ext (stateD_eq _ _) (Prod.ext (dataD_eq _ _) ?_)
  show (e.conf t i).1.2.mem.entry = (e'.conf t' i').1.2.mem.entry
  rw [hent h e t i h0 hok, hent h' e' t' i' h0' hok']

end engine

/-! ## The model and row 1 -/

/-- The algorithm, in the generated model of `perpetual`. -/
noncomputable def dfsAlg : model_perpetual.Algo := ⟨dfsAlgorithm, dfs_admissible axes_perpetual⟩

/-- **The bits on every instance.** -/
theorem dfs_bits_le (w : GraphAgentInstance) :
    model_perpetual.bits dfsAlg w ≤
      100 * (model_perpetual.diameter w * Nat.log2 (model_perpetual.degree w)) + 100 := by
  change Nat.clog 2 ((partsOf axes_perpetual familyGoal).usedMemory axes_perpetual w dfsProgram).card +
      (partsOf axes_perpetual familyGoal).registerBits axes_perpetual w dfsProgram ≤
    100 * (graphDiameter w.H * Nat.log2 w.D) + 100
  have h1 := usedMemoryD_card_le w
  have h2 : Nat.clog 2 ((partsOf axes_perpetual familyGoal).usedMemory axes_perpetual w dfsProgram).card = 0 :=
    Nat.clog_of_right_le_one h1 2
  rw [h2, zero_add]
  exact regBitsD_le w

/-- **Increasing DFS explores every connected instance**, under every fair schedule. -/
theorem dfs_explores {axes : GraphAgentAxes} {w : GraphAgentInstance} (hc : w.H.Connected)
    (h : dfsProgram.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w dfsProgram) (dfsProgram.toAlgorithm w))
    (i : Fin dfsProgram.agents) (hfair : e.sched.Fair)
    (h0 : e.conf 0 = (partsOf axes familyGoal).initialConf w dfsProgram h) (hf : ∀ t, e.FollowsStep t i) :
    ExplorePerpetual (fun t => (e.conf t i).1.1) := by
  classical
  set s := w.start (Fin.cast h i)
  have hok0 : RegOKD (e.conf 0 i) := by rw [h0]; exact initD_regOK _ h i
  have habs0 : absD (e.conf 0 i) = (s, ds0) := by rw [h0]; exact initD_absD _ h i
  have hiter := absD_iter w _ hok0
  set R := Finset.univ.sup (fun v => w.H.dist s v)
  have hR : ∀ v, ∃ p : w.H.Walk s v, p.length ≤ R := by
    intro v
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist s v
    exact ⟨p, hp ▸ Finset.le_sup (f := fun v => w.H.dist s v) (Finset.mem_univ v)⟩
  obtain ⟨J, hJ, -⟩ := cover w.G w.compat s R hR
  intro v
  obtain ⟨k, -, hk⟩ := hJ v
  obtain ⟨t, ht⟩ := confD_reaches e i hfair hf k
  refine ⟨t, ?_⟩
  show (e.conf t i).1.1 = v
  have := congrArg Prod.fst (hiter k).1
  rw [habs0] at this
  rw [ht, ← hk]; exact this

/-- **Increasing DFS solves every admitted instance of `model_perpetual`.** -/
theorem dfs_solves (w : GraphAgentInstance) (hw : model_perpetual.admits dfsAlg w) :
    model_perpetual.Solves dfsAlg w := by
  obtain ⟨hteam, hok⟩ := hw
  have hteam1 : w.team = 1 := hteam
  obtain ⟨-, -, -, -, -, -, hconn, -, -, -⟩ := hok
  have hc : w.H.Connected := hconn trivial
  refine ⟨hteam.symm, ⟨dfs_admissible axes_perpetual, ?_⟩, fun _ => hteam1, fun h => absurd h (by decide), ?_⟩
  · exact ⟨_, regs_connected hc⟩
  · intro h e hT h0 hexec
    have hfair : e.sched.Fair := hT
    have hfol : ∀ t, e.FollowsStep t ⟨0, dfsProgram.hagents⟩ := by
      obtain ⟨F, hF, hfol, -⟩ := hexec.1
      have hi : (⟨0, dfsProgram.hagents⟩ : Fin dfsProgram.agents) ∉ F := by
        intro hin
        have h1 : 0 < F.ncard := (Set.ncard_pos hF.1).2 ⟨_, hin⟩
        have h2 : F.ncard ≤ 0 := hF.2
        omega
      exact fun t => hfol t _ hi
    exact dfs_explores (axes := axes_perpetual) hc h e ⟨0, dfsProgram.hagents⟩ hfair h0 hfol

/-- **Row 1** (`obligation_Fraigniaud2005Automaton_perpetual_0`, [Fraigniaud2005Automaton]
Theorem 6: perpetual exploration in `O(D log Δ)` bits, measured until coverage), in the
generated model `model_perpetual`. -/
theorem obligation_Fraigniaud2005Automaton_perpetual_0_claim :
    Claim model_perpetual (Bound.finite) (Bound.finite)
      (Bound.bigO (fun w => (model_perpetual.diameter w * Nat.log2 (model_perpetual.degree w))))
      (Bound.finite) := by
  refine ⟨dfsAlg, trivial, trivial, ⟨100, fun w => dfs_bits_le w⟩, trivial, ?_, dfs_solves⟩
  exact ⟨Proofs.exploration3Instance dfsProgram.agents dfsProgram.hagents, rfl,
    Proofs.exploration3Instance_ok axes_perpetual _ _ rfl rfl rfl rfl rfl rfl⟩

/-- Row 1 as generated (read on the admitted instances, defect queue item 30). -/
theorem obligation_Fraigniaud2005Automaton_perpetual_0_generated :
    Claims.exploration.obligation_Fraigniaud2005Automaton_perpetual_0 model_perpetual
      model_perpetual_assumptions :=
  MobilityMatters.Formalization.Claim.claimT_of_admitted (fun _ _ h => by first | rfl | exact h.1)
    (fun _ _ _ => rfl)
    obligation_Fraigniaud2005Automaton_perpetual_0_claim

end MobilityMatters.Survey.Exploration.IncDFS
