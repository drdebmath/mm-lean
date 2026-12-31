module

public import MobilityMatters.Survey.Rendezvous.TreeUpper
public import MobilityMatters.Survey.Rendezvous.Shared.StartupVariants

@[expose] public section

/-!
# Labelled rendezvous in trees, agents that appear only at their start round (hub task #7305)

**The reading of the source.** [Dessmark2006Deterministic] §1.1 (PDF p.2): "we assume that agents are
created at their startup time and not waiting in the node before it"; the cost is counted "since the
startup of the later agent". The accepted rows of `TreeUpper.lean` are over `model_labelled_trees`,
where a dormant agent occupies its start node, is seen there and can be met.

**The model** `model_labelled_trees_startup` is `Shared.Startup.composeStartup` at the axes and parts
of the variant: a dormant agent is invisible, a meeting counts only when both agents exist, the time
is counted from the later start.

**The proof.** The program is the one of `TreeUpper.lean` ([Dessmark2006Deterministic] §2,
Rendezvous-in-Trees with Procedure Extend-Labels): its decision rule `tDecide`, unchanged. The
accepted proof meets the dormant agent when the delay is at least the tour. That case is not needed:
an agent that has reached the centre keeps crossing the central edge by its periodic Extend-Labels
sequence, and two distinct sequences differ early under every shift (`ext_differ`), so the parity
argument gives a meeting in the label phase of the later agent for every delay (`solo_meet_late`).

| Source | Lean name | Status |
|---|---|---|
| the model has the assumptions of the variant | `model_labelled_trees_startup_assumptions` | PROVED |
| [Dessmark2006Deterministic] Theorem 2.2 (PDF p.5), `O(n + log λ)`, any delay | `obligation_Dessmark2006Deterministic_labelled_trees_0_startup` | PROVED (constant 4) |
| [Dessmark2006Deterministic] Theorem 2.3 (PDF p.6), `Ω(n)` and `Ω(log λ)` | `obligation_lb_Dessmark2006Deterministic_labelled_trees_0_startup` | PROVED (from the simultaneous start) |
| `Θ(n + log λ)` | `obligation_optimal_time_labelled_trees_startup` | PROVED |
| some algorithm solves every admitted instance, and one is admitted | `labelled_trees_startup_solver` | PROVED |
| some algorithm fails on an admitted instance | `labelled_trees_startup_failing` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.LabelledTreesStartup

open MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound
  MobilityMatters.Survey.Exploration.ChooseNextTree MobilityMatters.Survey.Exploration.TreeLog
  MobilityMatters.Survey.Exploration.TreePolylog
  MobilityMatters.Survey.Rendezvous.LabelledArbitrary
  MobilityMatters.Survey.Rendezvous.TreeUpper MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models
  MobilityMatters.Survey.Rendezvous.Shared.Startup

/-! ## The two walks meet after the later start -/

section two

variable {V : Type*} {D : ℕ} {G : PortGraph V D} [Fintype V] [DecidableEq V]
  {H : SimpleGraph V} [DecidableRel H.Adj] (ht : H.IsTree)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

include ht compat in
/-- **Two solo runs meet when both agents exist, for every delay**: in the label phase of the later
agent, at most `k0 + 2 size(λ) + 4` rounds after its start. -/
theorem solo_meet_late [Nonempty V] (la lb : ℕ) (ha : 1 ≤ la) (hb : 1 ≤ lb) (hab : la ≠ lb)
    (sA sB : V) (hA : 0 < G.degree sA) (hB : 0 < G.degree sB) (wA wB : ℕ) (hw : wA ≤ wB) :
    ∃ r, wB ≤ r ∧
      r ≤ wB + (k0 (2 * (Fintype.card V - 1)) + 2 * Nat.size (min la lb) + 4) ∧
      posAt G la sA wA r = posAt G lb sB wB r := by
  have hLA := tourLen_eq ht compat sA hA
  have hLB := tourLen_eq ht compat sB hB
  set L := 2 * (Fintype.card V - 1)
  set K := k0 L
  set τ := wB - wA
  obtain ⟨aA, haA, hcA, hA'⟩ := solo_after ht compat sA hA la
  obtain ⟨aB, haB, hcB, hB'⟩ := solo_after ht compat sB hB lb
  set cA := wend G sA aA
  set cB := wend G sB aB
  have hposA : ∀ j, posAt G la sA wA (wB + K + j) =
      ((tStep G la)^[k0 (tourLen sA hA) + (τ + j)] (sA, tsInit)).1 := by
    intro j; unfold posAt; rw [hLA]; congr 2; omega
  have hposB : ∀ j, posAt G lb sB wB (wB + K + j) =
      ((tStep G lb)^[k0 (tourLen sB hB) + j] (sB, tsInit)).1 := by
    intro j; unfold posAt; rw [hLB]; congr 2; omega
  have hbnd : ∀ j, j ≤ 2 * Nat.size (min la lb) + 4 →
      wB ≤ wB + K + j ∧ wB + K + j ≤ wB + (K + 2 * Nat.size (min la lb) + 4) := by
    intro j hj; omega
  have hsz : 0 ≤ 2 * Nat.size (min la lb) + 4 := by omega
  revert hA' hB'
  rcases hoA : otherPort (seenT sA hA (tourLen sA hA)) with _ | ⟨pA⟩ <;>
    rcases hoB : otherPort (seenT sB hB (tourLen sB hB)) with _ | ⟨pB⟩
  · rintro ⟨huA, hrA⟩ ⟨-, hrB⟩
    obtain ⟨h1, h2⟩ := hbnd 0 hsz
    refine ⟨wB + K + 0, h1, h2, ?_⟩
    rw [hposA, hposB, hrA, hrB]; exact (huA cB hcB).symm
  · rintro ⟨huA, -⟩ ⟨hpB, -, hcB', hneB, -⟩
    exact absurd ((huA _ hcB').trans (huA cB hcB).symm) hneB
  · rintro ⟨hpA, -, hcA', hneA, -⟩ ⟨huB, -⟩
    exact absurd ((huB _ hcA').trans (huB cA hcA).symm) hneA
  · rintro ⟨hpA, hpdA, hcA', hneA, hrA⟩ ⟨hpB, hpdB, hcB', hneB, hrB⟩
    set cA' := G.nbr cA ⟨pA, hpA⟩
    set cB' := G.nbr cB ⟨pB, hpB⟩
    -- the other agent's two nodes are the same two
    have hBin : cB = cA ∨ cB = cA' := by
      by_contra h; push Not at h
      exact centre_two ht compat cA cA' cB hcA hcA' hcB (Ne.symm hneA) (Ne.symm h.1)
        (Ne.symm h.2)
    have hB'in : cB' = (if cB = cA then cA' else cA) := by
      split_ifs with h
      · by_contra h'
        have : cB' ≠ cA := fun e => hneB (e.trans h.symm)
        exact centre_two ht compat cA cA' cB' hcA hcA' hcB' (Ne.symm hneA) (Ne.symm this) (Ne.symm h')
      · have hcBA' : cB = cA' := hBin.resolve_left h
        by_contra h'
        have : cB' ≠ cA' := fun e => hneB (e.trans hcBA'.symm)
        exact centre_two ht compat cA cA' cB' hcA hcA' hcB' (Ne.symm hneA) (Ne.symm h') (Ne.symm this)
    -- where the two agents are, by the parities of their crossings
    have hmeet : ∀ j, (parQ la lb τ j ↔ cB = cA) →
        posAt G la sA wA (wB + K + j) = posAt G lb sB wB (wB + K + j) := by
      intro j hQ
      rw [hposA, hposB, hrA, hrB, hB'in]
      unfold parQ at hQ
      by_cases hc : cB = cA
      · have hq := hQ.2 hc
        by_cases he : Even (cnt lb j)
        · rw [ite_eq_left (hq.2 he), ite_eq_left he, hc]
        · rw [ite_eq_right (fun h => he (hq.1 h)), ite_eq_right he, ite_eq_left hc]
      · have hq : ¬ (Even (cnt la (τ + j)) ↔ Even (cnt lb j)) := fun h => hc (hQ.1 h)
        have hcB : cB = cA' := hBin.resolve_left hc
        by_cases he : Even (cnt lb j)
        · have : ¬ Even (cnt la (τ + j)) := fun h => hq ⟨fun _ => he, fun _ => h⟩
          rw [ite_eq_right this, ite_eq_left he, hcB]
        · have : Even (cnt la (τ + j)) := by
            by_contra h; exact hq ⟨fun h' => absurd h' h, fun h' => absurd h' he⟩
          rw [ite_eq_left this, ite_eq_right he, ite_eq_right hc]
    obtain ⟨j0, hj0, hd0⟩ := ext_differ la lb ha hb hab τ
    have hex : ∃ j, ext la (τ + j) ≠ ext lb j := ⟨j0, hd0⟩
    obtain ⟨js, hjs, hbefore, hjsle⟩ : ∃ js, ext la (τ + js) ≠ ext lb js ∧
        (∀ j < js, ext la (τ + j) = ext lb j) ∧ js ≤ j0 :=
      ⟨Nat.find hex, Nat.find_spec hex,
        fun j hj => by by_contra h; exact Nat.find_min hex hj h, Nat.find_min' hex hd0⟩
    obtain ⟨hf1, hf2⟩ := parQ_flip la lb τ js hjs hbefore
    by_cases h0 : (parQ la lb τ 0 ↔ cB = cA)
    · obtain ⟨h1, h2⟩ := hbnd 0 hsz
      exact ⟨wB + K + 0, h1, h2, hmeet 0 h0⟩
    · obtain ⟨h1, h2⟩ := hbnd (js + 1) (by omega)
      refine ⟨wB + K + (js + 1), h1, h2, hmeet _ ?_⟩
      tauto

end two

/-- The solo step of the bridge is the solo step of `TreeUpper.lean`. -/
theorem soloStep_eq {V : Type*} {D : ℕ} (G : PortGraph V D) (lab : ℕ) :
    soloStep tDecide G lab = tStep G lab := by
  funext x
  refine Prod.ext ?_ rfl
  show Shared.SoloRun.actTo G x.1 (tDecide lab D (G.degree x.1) (tArrival G x.1) x.2).2 =
    actMove G x.1 (tDecide lab D (G.degree x.1) (tArrival G x.1) x.2).2
  cases (tDecide lab D (G.degree x.1) (tArrival G x.1) x.2).2 <;> rfl

/-- The solo meeting on an instance, for both orders of the start rounds. -/
theorem instance_meet (w : GraphAgentInstance) (hinj : Function.Injective w.labels)
    (hpos : ∀ i, 0 < w.labels i) (htree : w.H.IsTree) (i j : Fin w.team) (hij : i ≠ j)
    (hmin : min (w.labels i) (w.labels j) = minLabelOf w) (wA wB : ℕ) :
    ∃ r, max wA wB ≤ r ∧
      r ≤ max wA wB + (k0 (2 * (w.n - 1)) + 2 * Nat.size (minLabelOf w) + 4) ∧
      (solo tDecide tsInit w.G (w.labels i) (w.start i) (r - wA)).1 =
        (solo tDecide tsInit w.G (w.labels j) (w.start j) (r - wB)).1 := by
  classical
  let := w.hAdj
  unfold solo
  rw [soloStep_eq, soloStep_eq]
  have hne : w.labels i ≠ w.labels j := fun he => hij (hinj he)
  by_cases hone : ∀ x y : Fin w.n, x = y
  · exact ⟨max wA wB, le_rfl, Nat.le_add_right _ _, hone _ _⟩
  · push Not at hone
    obtain ⟨x0, y0, hxy⟩ := hone
    have hdeg : ∀ x : Fin w.n, 0 < w.G.degree x := by
      intro x
      obtain ⟨y, hy⟩ : ∃ y, x ≠ y := by
        by_cases h : x = x0
        · exact ⟨y0, by rw [h]; exact hxy⟩
        · exact ⟨x0, h⟩
      obtain ⟨l, hl, hle⟩ := exists_walk htree w.compat x y
      rcases l with _ | ⟨q, l⟩
      · exact absurd hle hy
      · exact lt_of_le_of_lt (Nat.zero_le _) hl.1
    have : Nonempty (Fin w.n) := ⟨x0⟩
    rcases le_total wA wB with hw | hw
    · obtain ⟨r, h1, h2, h3⟩ := solo_meet_late htree w.compat _ _ (hpos i) (hpos j) hne
        (w.start i) (w.start j) (hdeg _) (hdeg _) wA wB hw
      rw [Fintype.card_fin, hmin] at h2
      exact ⟨r, by rwa [max_eq_right hw], by rwa [max_eq_right hw], h3⟩
    · obtain ⟨r, h1, h2, h3⟩ := solo_meet_late htree w.compat _ _ (hpos j) (hpos i) hne.symm
        (w.start j) (w.start i) (hdeg _) (hdeg _) wB wA hw
      rw [Fintype.card_fin, min_comm, hmin] at h2
      exact ⟨r, by rwa [max_eq_left hw], by rwa [max_eq_left hw], h3.symm⟩

/-! ## The rows -/

/-- The program of [Dessmark2006Deterministic] §2, as an algorithm of the model. -/
def treesAlgo : model_labelled_trees_startup.Algo :=
  ⟨Shared.SoloRun.soloAlgorithm tsInit tDecide, fun _ => soloProgram_silent _ _⟩

/-- On every admitted instance the program solves the task, in time at most
`4 (n + ⌊log₂ λ⌋ + 1)`. -/
theorem trees_instance (w : GraphAgentInstance)
    (hw : model_labelled_trees_startup.admits treesAlgo w) :
    model_labelled_trees_startup.Solves treesAlgo w ∧
      model_labelled_trees_startup.time treesAlgo w ≤
        4 * (model_labelled_trees_startup.size w +
          (Nat.log2 (model_labelled_trees_startup.minLabel w) + 1)) ∧
      model_labelled_trees_startup.timeBounded treesAlgo w := by
  obtain ⟨hteam, hinj, hpos, htree, hgood⟩ := admitted_facts w hw
  obtain ⟨h1, h2⟩ := instance_startup tsInit tDecide (axes := axes_labelled_trees) rfl hteam hgood
    (k0 (2 * (w.n - 1)) + 2 * Nat.size (minLabelOf w) + 4) fun i j hij wA wB =>
      instance_meet w hinj hpos htree i j hij (by
        have := minLabelOf_pair w hteam (Fin.cast hteam i) (Fin.cast hteam j)
          (fun he => hij (Fin.cast_injective hteam he))
        exact this) wA wB
  refine ⟨h1, ?_, ⟨hteam.symm, _, h2⟩⟩
  have htime : model_labelled_trees_startup.time treesAlgo w ≤
      k0 (2 * (w.n - 1)) + 2 * Nat.size (minLabelOf w) + 4 :=
    leastTime_le (B := TimeBoundS parts_labelled_trees treesAlgo.1 w) hteam.symm _ h2
  refine htime.trans ?_
  have hlam : 1 ≤ minLabelOf w := minLabelOf_pos w hteam hpos
  have hsz : Nat.size (minLabelOf w) = Nat.log2 (minLabelOf w) + 1 :=
    RingUpper.size_eq_log2 _ (by omega)
  have hn : 0 < w.n := (w.start ⟨0, by rw [hteam]; decide⟩).pos
  show _ ≤ 4 * (w.n + (Nat.log2 (minLabelOf w) + 1))
  unfold k0
  rw [hsz]
  have : 2 * (w.n - 1) / 2 = w.n - 1 := by omega
  rw [this]
  omega

/-- The two-node path with the labels `1, 2` is admitted. -/
theorem trees_admits : model_labelled_trees_startup.admits treesAlgo
    (LabelBits.relabel ComposeFacts.twoPathInstance) := t_admits_twoPath

/-- **[Dessmark2006Deterministic] Theorem 2.2, agents created at their start round**: rendezvous in
trees in time `O(n + log λ)` from the later start, for every delay. -/
theorem obligation_Dessmark2006Deterministic_labelled_trees_0_startup :
    Claims.rendezvous.obligation_Dessmark2006Deterministic_labelled_trees_0
      model_labelled_trees_startup model_labelled_trees_startup_assumptions := by
  refine ⟨treesAlgo, 0, ⟨⟨_, trees_admits, trivial⟩, trivial, trivial,
    ⟨⟨4, fun w hw => ?_⟩, fun w hw => (trees_instance w hw.1).2.2⟩,
    fun w hw => (trees_instance w hw.1).1⟩⟩
  dsimp only
  have := (trees_instance w hw.1).2.1
  omega

/-- **[Dessmark2006Deterministic] Theorem 2.3, agents created at their start round**: both terms
of the lower bound, from the simultaneous start. -/
theorem obligation_lb_Dessmark2006Deterministic_labelled_trees_0_startup :
    Claims.rendezvous.obligation_lb_Dessmark2006Deterministic_labelled_trees_0
      model_labelled_trees_startup model_labelled_trees_startup_assumptions :=
  ⟨needsOmegaTimeT_startup (axes := axes_labelled_trees) rfl rfl rfl _ _ TreeDistanceLower.lb_trees_size,
    needsOmegaTimeT_startup (axes := axes_labelled_trees) rfl rfl rfl _ _
      TreeLabelLower.lb_trees_label⟩

/-- **`Θ(n + log λ)`, agents created at their start round.** -/
theorem obligation_optimal_time_labelled_trees_startup :
    Claims.rendezvous.obligation_optimal_time_labelled_trees
      model_labelled_trees_startup model_labelled_trees_startup_assumptions :=
  ⟨obligation_Dessmark2006Deterministic_labelled_trees_0_startup,
    obligation_lb_Dessmark2006Deterministic_labelled_trees_0_startup⟩

/-- **The lower row is not vacuous**: an algorithm solves every instance the model admits for it,
and the model admits one. -/
theorem labelled_trees_startup_solver : ∃ alg : model_labelled_trees_startup.Algo,
    (∃ w, model_labelled_trees_startup.admits alg w) ∧
      ∀ w, model_labelled_trees_startup.admits alg w →
        model_labelled_trees_startup.Solves alg w :=
  ⟨treesAlgo, ⟨_, trees_admits⟩, fun w hw => (trees_instance w hw).1⟩

/-- **The task is not trivial**: an algorithm fails on an instance the model admits for it. -/
theorem labelled_trees_startup_failing : ∃ (alg : model_labelled_trees_startup.Algo) (w : _),
    model_labelled_trees_startup.admits alg w ∧ ¬ model_labelled_trees_startup.Solves alg w :=
  ⟨⟨Shared.SoloRun.soloAlgorithm 0 idleRule, fun _ => soloProgram_silent _ _⟩,
    LabelBits.relabel ComposeFacts.twoPathInstance, t_admits_twoPath,
    idle_not_taskS _ _ fun _ _ hij he => hij (Fin.ext (congrArg Fin.val he))⟩

end MobilityMatters.Survey.Rendezvous.LabelledTreesStartup
