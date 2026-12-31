module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.GraphAgents.ArbitraryLabels
public import MobilityMatters.Techniques.GraphInstances.PathInstance
public import MobilityMatters.Survey.Rendezvous.Models.Common
public import MobilityMatters.Survey.Rendezvous.Models.LabelledTrees

@[expose] public section

/-!
# Rendezvous of labelled agents in trees: the size term `Ω(n)`

The generated row `obligation_lb_Dessmark2006Deterministic_labelled_trees_0` reads
[Dessmark2006Deterministic] Theorem 2.3 ("time `Ω(n + log λ)`") since 12 Nov 2026 as two growth
clauses (defect queue item 17): the size term, here, and the label term on the instances of at
most two nodes (`TreeLabelLower`).  On the path of `m + 2` nodes with the two agents at its two ends, every
agent moves at most one node per round, so they cannot meet before round `(m + 1)/2`, in the
fully synchronous execution; the time of every solver is therefore at least `(m + 1)/2`, while
`n + ⌊log₂ λ⌋ + 1 = m + 3` (labels `1, 2`).  A same-model solver exists
(`LabelBits.obligation_Dessmark2006Deterministic_labelled_trees_0_finite_time`).
-/

namespace MobilityMatters.Survey.Rendezvous.TreeDistanceLower

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Schedule
open MobilityMatters.Survey.Dispersion.PathInstance

/-- **The labelled-trees model without a start delay** (simultaneous starts): the lower bounds are
proved here and carried to the generated model, whose runs may also delay a start
(`TreeLabelLower`, 12 Nov 2026).  It is the composed arbitrary-label model of the axes
(task 90: the legacy `GraphAgentsArbitraryLabels.assemble`, equal at the fixed axes). -/
noncomputable abbrev syncTrees : Formalization.Model :=
  composeArbitrary Models.axes_labelled_trees Models.familyGoal false
    (partsOf Models.axes_labelled_trees Models.familyGoal)

/-! ## 1. The path with two agents at its ends -/

/-- The path of `m + 2` nodes with `k` agents: agent `0` on node `0`, the others on node `m + 1`;
labels `1, 2, …`. -/
noncomputable def pairPath (m k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance where
  n := m + 2
  D := 2
  G := pathPG m
  H := SimpleGraph.pathGraph (m + 2)
  hAdj := Classical.decRel _
  compat := path_adj_iff m
  team := k
  hteam := hk
  start := fun i => if i.val = 0 then 0 else ⟨m + 1, by omega⟩
  labels := fun i => i.val + 1
  blackHole := 0
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- The instance `pairPath m k hk` is admissible for the labelled-trees model: it satisfies
`arbitraryInstanceOk` of `partsOf Models.axes_labelled_trees Models.familyGoal` for
`Models.axes_labelled_trees`.  The path is a tree, the labels `i + 1` are distinct and positive, and
the label space is trivially fine.  Used in `lb_trees_size` to show that `syncTrees` admits the
instance. -/
theorem pairPath_ok (m k : ℕ) (hk : 1 ≤ k) :
    (partsOf Models.axes_labelled_trees Models.familyGoal).arbitraryInstanceOk
      Models.axes_labelled_trees (pairPath m k hk) := by
  have htree := pathGraph_isTree (m + 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _, by first | rfl | decide, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact hk
  · intro a b hab
    have : a.val + 1 = b.val + 1 := hab
    exact Fin.ext (by omega)
  · intro i; exact Nat.succ_pos _
  · exact ⟨hk, le_rfl, fun _ => rfl⟩
  · trivial
  · exact htree
  · intro _; exact htree.1
  · intro _ u v huv; exact huv.symm
  · exact hk

/-- The smallest label of the instance is `1`. -/
theorem pairPath_minLabel (m k : ℕ) (hk : 1 ≤ k) :
    Assemble.GraphAgentsArbitraryLabels.minLabel (pairPath m k hk) = 1 := by
  obtain ⟨i, hi⟩ := Assemble.GraphAgentsArbitraryLabels.minLabel_attained (pairPath m k hk)
  have h1 := Assemble.GraphAgentsArbitraryLabels.minLabel_le (pairPath m k hk) ⟨0, (hk : 0 < k)⟩
  have h3 : (pairPath m k hk).labels ⟨0, (hk : 0 < k)⟩ = 1 := rfl
  rw [h3] at h1
  have h2 : (pairPath m k hk).labels i = i.val + 1 := rfl
  rw [h2] at hi
  omega

/-! ## 2. Motion on the path -/

/-- A port move on the path changes the node index by at most one: for `v : Fin (m + 2)` and
`q : Fin 2`, `pnbr m v q` and `v` differ by at most `1` in value.  Used in `sync_close` to bound how
far an agent travels in the synchronous run. -/
theorem pnbr_close (m : ℕ) (v : Fin (m + 2)) (q : Fin 2) :
    (pnbr m v q).val ≤ v.val + 1 ∧ v.val ≤ (pnbr m v q).val + 1 := by
  unfold pnbr
  split_ifs <;> simp <;> omega

/-- A move of the engine stays or follows a port. -/
theorem move_cases (w : GraphAgentInstance) (p : GraphAgentProgram)
    (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i : Fin p.agents) (a : (graphAgentSystem w p).Act) :
    (graphAgentSystem w p).move env c i a = (c i).1 ∨
      ∃ q, (graphAgentSystem w p).move env c i a = w.G.nbr (c i).1 q := by
  cases a with
  | stay => left; rfl
  | leave q =>
    by_cases hq : q.val < w.G.degree (c i).1
    · right; exact ⟨q, ite_eq_left hq⟩
    · left; exact ite_eq_right hq
  | terminate => left; rfl

/-! ## 3. The synchronous execution of any program -/

section exec

variable (m : ℕ) (p : GraphAgentProgram)
  (h : p.agents = (pairPath m 2 (Nat.le_succ 1)).team)

/-- The environment: empty whiteboards. -/
def env0 : (graphAgentSystem (pairPath m 2 (Nat.le_succ 1)) p).Adv := ⟨fun _ => 0, ()⟩

/-- The configurations of the fully synchronous run. -/
noncomputable def syncConf :
    ℕ → Common.Configuration (graphAgentSystem (pairPath m 2 (Nat.le_succ 1)) p) p.stateType
  | 0 => (partsOf Models.axes_labelled_trees Models.familyGoal).initialConf (pairPath m 2 (Nat.le_succ 1)) p h
  | t + 1 => Common.step (graphAgentSystem (pairPath m 2 (Nat.le_succ 1)) p)
      (p.toAlgorithm (pairPath m 2 (Nat.le_succ 1))) Set.univ (env0 m p) (syncConf t)

/-- **The fully synchronous run**: every agent active in every round, empty whiteboards. -/
noncomputable def syncExec :
    Common.RelaxedExecution (graphAgentSystem (pairPath m 2 (Nat.le_succ 1)) p)
      (p.toAlgorithm (pairPath m 2 (Nat.le_succ 1))) where
  conf := syncConf m p h
  sched := fun _ => Set.univ
  adv := fun _ => env0 m p

/-- In the synchronous run every agent stays within `t` nodes of its start. -/
theorem sync_close (t : ℕ) (i : Fin p.agents) :
    ((syncConf m p h t i).1.1).val ≤ ((syncConf m p h 0 i).1.1).val + t ∧
      ((syncConf m p h 0 i).1.1).val ≤ ((syncConf m p h t i).1.1).val + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : (syncConf m p h (t + 1) i).1.1 =
        (graphAgentSystem (pairPath m 2 (Nat.le_succ 1)) p).move (env0 m p)
          (fun j => (syncConf m p h t j).1) i
          ((p.toAlgorithm (pairPath m 2 (Nat.le_succ 1))).compute (syncConf m p h t i).2
            ((graphAgentSystem (pairPath m 2 (Nat.le_succ 1)) p).look (env0 m p)
              (fun j => (syncConf m p h t j).1) i)).2.2 :=
      Common.step_active_position _ _ _ _ _ (Set.mem_univ i)
    rcases move_cases _ _ (env0 m p) (fun j => (syncConf m p h t j).1) i _ with hm | ⟨q, hm⟩
    · rw [hstep, hm]
      constructor <;> omega
    · rw [hstep, hm]
      have := pnbr_close m (syncConf m p h t i).1.1 q
      have e : (pairPath m 2 (Nat.le_succ 1)).G.nbr (syncConf m p h t i).1.1 q =
          pnbr m (syncConf m p h t i).1.1 q := rfl
      rw [e]
      constructor <;> omega

end exec

/-! ## 4. The row -/

/-- **[Dessmark2006Deterministic] Theorem 2.3, the size term** (the first half of the generated
row since 12 Nov 2026, defect queue item 17): every solver of `model_labelled_trees` takes at
least `(m + 1)/2` rounds on the path of `m + 2` nodes with the agents at its ends. -/
theorem lb_trees_size :
    NeedsOmegaTimeT syncTrees (fun w => syncTrees.size w) := by
  intro A hsol
  refine ⟨2, by norm_num, fun N => ?_⟩
  by_cases hA : A.1.program.agents = 2
  · set w := pairPath N 2 (Nat.le_succ 1) with hw
    have hadm : syncTrees.admits A w := ⟨hA.symm, pairPath_ok N 2 _⟩
    have hsize : syncTrees.size w = N + 2 := rfl
    have hlab : syncTrees.minLabel w = 1 := pairPath_minLabel N 2 _
    have hlog : Nat.log2 1 = 0 := by decide
    refine ⟨w, hadm, trivial, ?_, ?_⟩
    · show N ≤ syncTrees.size w
      rw [hsize]; omega
    · by_cases hb : syncTrees.timeBounded A w
      · right
        obtain ⟨h, t, ht⟩ : ∃ h : A.1.program.agents = w.team,
            ∃ t, (partsOf Models.axes_labelled_trees Models.familyGoal).TimeBound Models.axes_labelled_trees A.1 w h t := hb
        have hex : ∃ t, (partsOf Models.axes_labelled_trees Models.familyGoal).TimeBound Models.axes_labelled_trees A.1 w h t :=
          ⟨t, ht⟩
        -- the synchronous run meets only after `(N+1)/2`
        have hkey : N + 1 ≤ 2 * leastTime ((partsOf Models.axes_labelled_trees Models.familyGoal).TimeBound Models.axes_labelled_trees A.1 w) := by
          set e := syncExec N A.1.program h with he
          have hfs : IsFSync e.sched := fun _ => rfl
          obtain ⟨r, hr, hmeet⟩ := leastTime_spec h hex e hfs rfl
            ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun hs => absurd hs (by decide),
              fun hf => absurd hf (by decide)⟩
          rw [execDelay_of_FSync e hfs, zero_add] at hr
          obtain ⟨i, j, -, -, hij, hpos⟩ := hmeet
          have hi := sync_close N A.1.program h r i
          have hj := sync_close N A.1.program h r j
          have h0 : ∀ l : Fin A.1.program.agents, ((syncConf N A.1.program h 0 l).1.1).val =
              if l.val = 0 then 0 else N + 1 := by
            intro l
            change ((pairPath N 2 (Nat.le_succ 1)).start (Fin.cast h l)).val = _
            have hv : (Fin.cast h l).val = l.val := rfl
            show (if (Fin.cast h l).val = 0 then (0 : Fin (N + 2)) else ⟨N + 1, by omega⟩).val = _
            rw [hv]
            split_ifs <;> rfl
          have hpos' : ((syncConf N A.1.program h r i).1.1).val =
              ((syncConf N A.1.program h r j).1.1).val := by
            have : (e.conf r i).1.1 = (e.conf r j).1.1 := hpos
            exact congrArg Fin.val this
          rw [h0] at hi
          rw [h0] at hj
          have hi2 : i.val < 2 := hA ▸ i.isLt
          have hj2 : j.val < 2 := hA ▸ j.isLt
          have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
          split_ifs at hi hj <;> omega
        have htime : syncTrees.time A w =
            leastTime ((partsOf Models.axes_labelled_trees Models.familyGoal).TimeBound Models.axes_labelled_trees A.1 w) := rfl
        show syncTrees.size w ≤ 2 * syncTrees.time A w + 2
        rw [hsize, htime]
        omega
      · left; exact hb
  · exfalso
    have hk : 1 ≤ A.1.program.agents := A.1.program.hagents
    set w := pairPath N A.1.program.agents hk with hw
    have hS := hsol w ⟨rfl, pairPath_ok N _ hk⟩ trivial
    have h2 : w.team = 2 := hS.2.2.2.1 rfl
    exact hA h2

end MobilityMatters.Survey.Rendezvous.TreeDistanceLower

#print axioms MobilityMatters.Survey.Rendezvous.TreeDistanceLower.lb_trees_size
