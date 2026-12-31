module

public import MobilityMatters.Survey.Rendezvous.TreeDistanceLower
public import MobilityMatters.Survey.Rendezvous.LabelledArbitrary
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.LabelledTrees

@[expose] public section

/-!
# Rendezvous of labelled agents in trees: the label term `Ω(log λ)` (12 Nov 2026)

[Dessmark2006Deterministic] Theorem 2.3, the `Ω(log l)` half, "in the simpler case of the two-node
graph": the generated row `obligation_lb_Dessmark2006Deterministic_labelled_trees_0` states it,
since 12 Nov 2026 (defect queue item 17), as a growth clause on the instances of at most two nodes
(`NeedsOmegaTimeT M (fun w => ⌊log₂ λ⌋ + 1) (fun w => M.size w ≤ 2)`), the size term being
`TreeDistanceLower.lb_trees_size`.

The argument is the source's.  On the two-node tree whose nodes have one port each (`k2PG`), a
lone agent sees the same thing at both nodes, so its run is a function of its label (`solo`):
whether it has moved an odd number of times by round `t` (`X ℓ t`) is the only thing its
position depends on.  Among the `2^{K+1}` labels of `[2^{K+1}, 2^{K+2})` two share the parities of
rounds `1 … K` (`exists_same_code`); placed at the two nodes, they are on different nodes up to
round `K` (`apart`), so the time is at least `K + 1` while `⌊log₂ λ⌋ + 1 = K + 2`.
-/

namespace MobilityMatters.Survey.Rendezvous.TreeLabelLower

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Schedule
open MobilityMatters.Survey.Rendezvous.TreeDistanceLower
open MobilityMatters.Survey.Dispersion.PathInstance

/-! ## 1. The two-node tree with one port per node -/

/-- The other node. -/
def k2nbr (v : Fin 2) (_ : Fin 1) : Fin 2 := v + 1

/-- **The two-node tree**: each node has one port, leading to the other. -/
def k2PG : PortGraph (Fin 2) 1 where
  degree := fun _ => 1
  degree_le := fun _ => le_rfl
  nbr := k2nbr
  nbr_inj := by intro v p q _ _ hpq; exact absurd (Subsingleton.elim p q) hpq
  rev := fun _ _ => 0
  rev_valid := by intro v p _; show (0 : ℕ) < 1; norm_num
  rev_spec := by intro v p _; fin_cases v <;> rfl

/-- **The port graph `k2PG` realises the path on two nodes**: nodes `v` and `w` are adjacent in
`SimpleGraph.pathGraph 2` iff some port `p` of `v` (with `p.val < k2PG.degree v`) leads to `w`.
This is the `compat` field of `k2Inst`. -/
theorem k2_adj_iff (v w : Fin 2) :
    (SimpleGraph.pathGraph 2).Adj v w ↔ ∃ p : Fin 1, p.val < k2PG.degree v ∧ k2PG.nbr v p = w := by
  rw [SimpleGraph.pathGraph_adj]
  fin_cases v <;> fin_cases w <;> simp [k2PG, k2nbr] <;> decide

/-- **The instance**: agent `0` on node `0` with label `a`, agent `1` on node `1` with label `b`. -/
noncomputable def k2Inst (a b : ℕ) : GraphAgentInstance where
  n := 2
  D := 1
  G := k2PG
  H := SimpleGraph.pathGraph 2
  hAdj := Classical.decRel _
  compat := k2_adj_iff
  team := 2
  hteam := by norm_num
  start := fun i => if i.val = 0 then 0 else 1
  labels := fun i => if i.val = 0 then a else b
  blackHole := 0
  goodCount := 2
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- **The two-node instance is admissible** in the model `labelled-trees`: for positive distinct
labels `a` and `b` (`ha`, `hb`, `hab`), `k2Inst a b` satisfies `arbitraryInstanceOk` of the parts
of `Models.axes_labelled_trees` (the graph `SimpleGraph.pathGraph 2` is a tree). Used in
`lb_trees_label` to show that a solver admits `k2Inst a b`. -/
theorem k2Inst_ok (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (partsOf Models.axes_labelled_trees Models.familyGoal).arbitraryInstanceOk
      Models.axes_labelled_trees (k2Inst a b) := by
  have htree : (SimpleGraph.pathGraph 2).IsTree := pathGraph_isTree 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _, by first | rfl | decide, LabelSpaceOk.of_zero _ _ rfl⟩
  · show 1 ≤ 2; norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [k2Inst]
  · intro i
    show 0 < (if i.val = 0 then a else b)
    split_ifs <;> assumption
  · exact ⟨by show 1 ≤ 2; norm_num, le_rfl, fun _ => rfl⟩
  · trivial
  · exact htree
  · intro _; exact htree.1
  · intro _ u v huv; exact huv.symm
  · show 1 ≤ 2; norm_num

/-- **The smallest label of `k2Inst a b` is `min a b`.** Used in `lb_trees_label` (and in
`Rows/LabelledRemaining.lean`) to turn the label range of `exists_same_code` into the value of
`⌊log₂ λ⌋`. -/
theorem k2Inst_minLabel (a b : ℕ) :
    Assemble.GraphAgentsArbitraryLabels.minLabel (k2Inst a b) = min a b := by
  obtain ⟨i, hi⟩ := Assemble.GraphAgentsArbitraryLabels.minLabel_attained (k2Inst a b)
  have h0 := Assemble.GraphAgentsArbitraryLabels.minLabel_le (k2Inst a b) ⟨0, by show 0 < 2; norm_num⟩
  have h1 := Assemble.GraphAgentsArbitraryLabels.minLabel_le (k2Inst a b) ⟨1, by show 1 < 2; norm_num⟩
  have e0 : (k2Inst a b).labels ⟨0, by show 0 < 2; norm_num⟩ = a := rfl
  have e1 : (k2Inst a b).labels ⟨1, by show 1 < 2; norm_num⟩ = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  fin_cases i
  · rw [← hi]; rw [e0] at hi ⊢; omega
  · rw [← hi]; rw [e1] at hi ⊢; omega

/-! ## 2. The solo run -/

section solo

variable (p : GraphAgentProgram)

/-- What a lone agent sees on the two-node tree: its entry port, one port, arrival port `0`, its
own light, nobody, an empty whiteboard, one agent — the same at both nodes. -/
def soloView (l : p.Mem 1) : AgentSnap (Fin p.agents) (p.Mem 1) (Fin 1) ℕ ℕ where
  entry := l.mem.entry
  degree := 1
  arrival := fun _ => 0
  own := l
  others := fun _ => none
  board := 0
  extra := 1

/-- Whether an action changes the node. -/
def mvOf : AgentAct (Fin 1) → Fin 2
  | .stay => 0
  | .leave _ => 1
  | .terminate => 0

def light0 (ℓ : ℕ) : p.Mem 1 := ⟨(p.initLight 1).mem, some ℓ, (p.initLight 1).reg⟩

/-- **The solo run** of the label `ℓ`: state, light, and the parity of its moves. -/
noncomputable def solo (ℓ : ℕ) : ℕ → Fin p.states × p.Mem 1 × Fin 2
  | 0 => (p.init, light0 p ℓ, 0)
  | t + 1 =>
    let o := p.computeFixed 1 (solo ℓ t).1 (soloView p (solo ℓ t).2.1)
    (o.1, o.2.1, (solo ℓ t).2.2 + mvOf o.2.2)

noncomputable def X (ℓ t : ℕ) : Fin 2 := (solo p ℓ t).2.2

end solo

/-! ## 3. The synchronous run -/

section sync

variable (a b : ℕ) (p : GraphAgentProgram) (h : p.agents = (k2Inst a b).team)

noncomputable def env0 : (graphAgentSystem (k2Inst a b) p).Adv := ⟨fun _ => 0, ()⟩

noncomputable def syncConf :
    ℕ → Common.Configuration (graphAgentSystem (k2Inst a b) p) p.stateType
  | 0 => (partsOf Models.axes_labelled_trees Models.familyGoal).initialConf (k2Inst a b) p h
  | t + 1 => Common.step (graphAgentSystem (k2Inst a b) p)
      (p.toAlgorithm (k2Inst a b)) Set.univ (env0 a b p) (syncConf t)

def startPos (i : Fin 2) : Fin 2 := if i.val = 0 then 0 else 1

noncomputable def lab (i : Fin p.agents) : ℕ := (k2Inst a b).labels (Fin.cast h i)

/-- **A lone agent's view is the solo view**: in the configuration `c` of the synchronous run on
`k2Inst a b` with adversary `env0 a b p`, if every other agent `j ≠ i` is on another node
(`hapart`), then agent `i` sees exactly `soloView p (c i).2`. Used in `sync_solo`. -/
theorem look_alone (c : Fin p.agents → (graphAgentSystem (k2Inst a b) p).Pos ×
      (graphAgentSystem (k2Inst a b) p).Light) (i : Fin p.agents)
    (hapart : ∀ j, j ≠ i → (c j).1 ≠ (c i).1) :
    (graphAgentSystem (k2Inst a b) p).look (env0 a b p) c i = soloView p (c i).2 := by
  show AgentSnap.mk _ _ _ _ _ _ _ _ = soloView p (c i).2
  unfold soloView
  congr 1
  all_goals first
    | rfl
    | (funext q; exact ite_eq_left q.isLt)
    | (funext j
       split_ifs with h1 h2
       · rfl
       · exact absurd h2 (hapart j h1)
       · rfl)
    | (dsimp only
       rw [Finset.card_eq_one]
       refine ⟨i, ?_⟩
       ext j
       simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
       exact ⟨fun hj => Classical.byContradiction fun hne => hapart j hne hj,
         fun hj => hj ▸ rfl⟩)

/-- **A move on the two-node tree adds `mvOf act` to the node**: from configuration `c`, the action
`act` takes agent `i` from node `(c i).1` to `(c i).1 + mvOf act` (staying or terminating adds
`0`, leaving by the one port adds `1`). Used in `sync_solo`. -/
theorem move_mv (c : Fin p.agents → Fin 2 × p.Mem 1) (i : Fin p.agents) (act : AgentAct (Fin 1)) :
    ((graphAgentSystem (k2Inst a b) p).move (env0 a b p) c i act : Fin 2) = (c i).1 + mvOf act := by
  cases act with
  | stay => show (c i).1 = _; simp [mvOf]
  | terminate => show (c i).1 = _; simp [mvOf]
  | leave q =>
    -- the one port of each node is valid (degree 1)
    refine (ite_eq_left (show q.val < 1 from q.isLt)).trans ?_
    show k2nbr (c i).1 q = _; rfl

/-- **Before the agents meet, the synchronous run is the two solo runs.** -/
theorem sync_solo (t : ℕ)
    (hapart : ∀ s < t, ∀ i j : Fin p.agents, i ≠ j →
      (syncConf a b p h s i).1.1 ≠ (syncConf a b p h s j).1.1)
    (i : Fin p.agents) :
    ((syncConf a b p h t i).1.1 : Fin 2) = startPos (Fin.cast h i) + X p (lab a b p h i) t ∧
      ((syncConf a b p h t i).1.2 : p.Mem 1) = (solo p (lab a b p h i) t).2.1 ∧
      (syncConf a b p h t i).2 = (solo p (lab a b p h i) t).1 := by
  induction t generalizing i with
  | zero =>
    refine ⟨?_, rfl, rfl⟩
    show startPos (Fin.cast h i) = startPos (Fin.cast h i) + _
    simp [X, solo]
  | succ t ih =>
    have hih : ∀ j, _ := fun j => ih (fun s hs => hapart s (by omega)) j
    set c := syncConf a b p h t with hc
    have hlook : (graphAgentSystem (k2Inst a b) p).look (env0 a b p)
        (fun j => (c j).1) i = soloView p (solo p (lab a b p h i) t).2.1 := by
      rw [look_alone a b p (fun j => (c j).1) i (fun j hj => hapart t (by omega) j i hj)]
      rw [(hih i).2.1]
    have hcomp : (p.toAlgorithm (k2Inst a b)).compute (c i).2
        ((graphAgentSystem (k2Inst a b) p).look (env0 a b p) (fun j => (c j).1) i) =
        p.computeFixed 1 (solo p (lab a b p h i) t).1
          (soloView p (solo p (lab a b p h i) t).2.1) := by
      rw [hlook, (hih i).2.2]; rfl
    have hpos := Common.step_active_position (graphAgentSystem (k2Inst a b) p)
      (p.toAlgorithm (k2Inst a b)) Set.univ (env0 a b p) c (Set.mem_univ i)
    have hlight := Common.step_active_light (graphAgentSystem (k2Inst a b) p)
      (p.toAlgorithm (k2Inst a b)) Set.univ (env0 a b p) c (Set.mem_univ i)
    have hst := Common.step_active (graphAgentSystem (k2Inst a b) p)
      (p.toAlgorithm (k2Inst a b)) Set.univ (env0 a b p) c (Set.mem_univ i)
    have hpos' : ((Common.step (graphAgentSystem (k2Inst a b) p)
        (p.toAlgorithm (k2Inst a b)) Set.univ (env0 a b p) c i).1.1 : Fin 2) =
        @id (Fin 2) (c i).1.1 + mvOf (p.computeFixed 1 (solo p (lab a b p h i) t).1
          (soloView p (solo p (lab a b p h i) t).2.1)).2.2 := by
      rw [hpos, ← hcomp]
      exact move_mv a b p (fun j => (c j).1) i _
    refine ⟨?_, ?_, ?_⟩
    · show ((Common.step _ _ Set.univ (env0 a b p) c i).1.1 : Fin 2) = _
      rw [hpos', (hih i).1]
      show _ = _ + ((solo p (lab a b p h i) t).2.2 + _)
      simp only [id_eq, X]
      abel
    · show (Common.step _ _ Set.univ (env0 a b p) c i).1.2 = _
      rw [hlight]
      exact congrArg (fun o => o.2.1) hcomp
    · show (Common.step _ _ Set.univ (env0 a b p) c i).2 = _
      rw [hst]
      exact congrArg (fun o => o.1) hcomp

end sync

/-! ## 4. Parity codes -/

/-- The parities of the moves of label `ℓ` at the rounds `1 … K`. -/
noncomputable def code (p : GraphAgentProgram) (K ℓ : ℕ) : Fin K → Fin 2 := fun s => X p ℓ (s.val + 1)

/-- **Two labels share a code** (pigeonhole): among the `2^{K+1}` labels of `[2^{K+1}, 2^{K+2})`
and the `2^K` codes `Fin K → Fin 2`, there are distinct labels `a ≠ b` in that range with
`code p K a = code p K b`. Used in `lb_trees_label` (and in `Rows/LabelledRemaining.lean`). -/
theorem exists_same_code (p : GraphAgentProgram) (K : ℕ) :
    ∃ a b : ℕ, 2 ^ (K + 1) ≤ a ∧ a < 2 ^ (K + 2) ∧ 2 ^ (K + 1) ≤ b ∧ b < 2 ^ (K + 2) ∧ a ≠ b ∧
      code p K a = code p K b := by
  classical
  set S : Finset ℕ := Finset.Ico (2 ^ (K + 1)) (2 ^ (K + 2)) with hS
  have hTc : (Finset.univ : Finset (Fin K → Fin 2)).card = 2 ^ K := by simp
  have hSc : S.card = 2 ^ (K + 1) := by
    rw [hS, Nat.card_Ico, pow_succ 2 (K + 1)]; omega
  have hlt : (Finset.univ : Finset (Fin K → Fin 2)).card < S.card := by
    rw [hTc, hSc]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨a, ha, b, hb, hab, hcode⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (fun ℓ _ => Finset.mem_univ (code p K ℓ))
  rw [hS, Finset.mem_Ico] at ha hb
  exact ⟨a, b, ha.1, ha.2, hb.1, hb.2, hab, hcode⟩

/-- **Labels with the same code are on different nodes up to round `K`.** -/
theorem apart (K a b : ℕ) (p : GraphAgentProgram) (h : p.agents = (k2Inst a b).team)
    (hc : code p K a = code p K b) :
    ∀ t, t ≤ K → ∀ i j : Fin p.agents, i ≠ j →
      (syncConf a b p h t i).1.1 ≠ (syncConf a b p h t j).1.1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht i j hij heq
  have hprev : ∀ s < t, ∀ i j : Fin p.agents, i ≠ j →
      (syncConf a b p h s i).1.1 ≠ (syncConf a b p h s j).1.1 := fun s hs => ih s hs (by omega)
  have hi := (sync_solo a b p h t hprev i).1
  have hj := (sync_solo a b p h t hprev j).1
  have hX : X p a t = X p b t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; rfl
    · have := congrFun hc ⟨t - 1, by omega⟩
      simp only [code] at this
      rwa [show t - 1 + 1 = t by omega] at this
  have h2 : p.agents = 2 := h
  have hiv : i.val < 2 := h2 ▸ i.isLt
  have hjv : j.val < 2 := h2 ▸ j.isLt
  have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
  have e : startPos (Fin.cast h i) + X p (lab a b p h i) t =
      startPos (Fin.cast h j) + X p (lab a b p h j) t := by
    rw [← hi, ← hj]; exact heq
  have hsi : startPos (Fin.cast h i) = if i.val = 0 then 0 else 1 := rfl
  have hsj : startPos (Fin.cast h j) = if j.val = 0 then 0 else 1 := rfl
  have hli : lab a b p h i = if i.val = 0 then a else b := rfl
  have hlj : lab a b p h j = if j.val = 0 then a else b := rfl
  rw [hsi, hsj, hli, hlj] at e
  by_cases hi0 : i.val = 0
  · have hj1 : j.val ≠ 0 := by omega
    simp only [hi0, hj1, ↓reduceIte] at e
    rw [hX] at e
    have := congrArg (fun z => z - X p b t) e
    simp at this
  · have hj0 : j.val = 0 := by omega
    simp only [hi0, hj0, ↓reduceIte] at e
    rw [hX] at e
    have := congrArg (fun z => z - X p b t) e
    simp at this

/-! ## 5. The label half of the row -/

/-- **[Dessmark2006Deterministic] Theorem 2.3, the label term**: on the instances of at most two
nodes every solver takes at least `⌊log₂ λ⌋ + 1 − 1` rounds. -/
theorem lb_trees_label :
    NeedsOmegaTimeT syncTrees
      (fun w => Nat.log2 (syncTrees.minLabel w) + 1)
      (fun w => syncTrees.size w ≤ 2) := by
  intro A hsol
  refine ⟨1, by norm_num, fun K => ?_⟩
  by_cases hA : A.1.program.agents = 2
  · obtain ⟨a, b, ha1, ha2, hb1, hb2, hab, hc⟩ := exists_same_code A.1.program K
    have hp : 0 < 2 ^ (K + 1) := by positivity
    have hadm : syncTrees.admits A (k2Inst a b) :=
      ⟨hA.symm, k2Inst_ok a b (by omega) (by omega) hab⟩
    have hml : syncTrees.minLabel (k2Inst a b) = min a b := k2Inst_minLabel a b
    have hmin1 : 2 ^ (K + 1) ≤ min a b := le_min ha1 hb1
    have hmin2 : min a b < 2 ^ (K + 2) := lt_of_le_of_lt (min_le_left a b) ha2
    have hlog1 : K + 1 ≤ Nat.log2 (min a b) := (Nat.le_log2 (by omega)).2 hmin1
    have hlog2 : Nat.log2 (min a b) < K + 2 := (Nat.log2_lt (by omega)).2 hmin2
    refine ⟨k2Inst a b, hadm, (le_refl 2 : (2 : ℕ) ≤ 2), ?_, ?_⟩
    · show K ≤ Nat.log2 (syncTrees.minLabel (k2Inst a b)) + 1
      rw [hml]; omega
    · by_cases hb : syncTrees.timeBounded A (k2Inst a b)
      · right
        obtain ⟨h, t, ht⟩ : ∃ h : A.1.program.agents = (k2Inst a b).team,
            ∃ t, (partsOf Models.axes_labelled_trees Models.familyGoal).TimeBound Models.axes_labelled_trees A.1 (k2Inst a b) h t := hb
        have hex : ∃ t, (partsOf Models.axes_labelled_trees Models.familyGoal).TimeBound Models.axes_labelled_trees A.1 (k2Inst a b) h t :=
          ⟨t, ht⟩
        have hkey : K + 1 ≤ leastTime ((partsOf Models.axes_labelled_trees Models.familyGoal).TimeBound
            Models.axes_labelled_trees A.1 (k2Inst a b)) := by
          let e : Common.RelaxedExecution (graphAgentSystem (k2Inst a b) A.1.program)
              (A.1.program.toAlgorithm (k2Inst a b)) :=
            { conf := syncConf a b A.1.program h
              sched := fun _ => Set.univ
              adv := fun _ => env0 a b A.1.program }
          have hfs : IsFSync e.sched := fun _ => rfl
          obtain ⟨r, hr, hmeet⟩ := leastTime_spec h hex e hfs rfl
            ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun hs => absurd hs (by decide),
              fun hf => absurd hf (by decide)⟩
          rw [execDelay_of_FSync e hfs, zero_add] at hr
          obtain ⟨i, j, -, -, hij, hpos⟩ := hmeet
          by_contra hlt
          exact apart K a b A.1.program h hc r (by omega) i j hij hpos
        have htime : syncTrees.time A (k2Inst a b) =
            leastTime ((partsOf Models.axes_labelled_trees Models.familyGoal).TimeBound Models.axes_labelled_trees A.1 (k2Inst a b)) := rfl
        show Nat.log2 (syncTrees.minLabel (k2Inst a b)) + 1 ≤
          1 * syncTrees.time A (k2Inst a b) + 1
        rw [hml, htime]
        omega
      · left; exact hb
  · exfalso
    have hk : 1 ≤ A.1.program.agents := A.1.program.hagents
    set w := pairPath 0 A.1.program.agents hk with hw
    have hS := hsol w ⟨rfl, pairPath_ok 0 _ hk⟩ (le_refl 2 : (0 + 2 : ℕ) ≤ 2)
    have h2 : w.team = 2 := hS.2.2.2.1 rfl
    exact hA h2

/-! ## The synchronous lower bounds carry over to the delayed runs

The legacy `GraphAgentsDelay.timeBoundD_timeBound`, `instanceTime_le_D` and `needsOmegaTimeT_D`,
at the parts of the axes (task 90, round 2); the proofs are the legacy ones. -/

/-- A time bound over the delayed runs is one over the synchronous runs (the legacy
`GraphAgentsDelay.timeBoundD_timeBound`, at the parts). -/
theorem timeBoundD_timeBound_parts (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (htime : axes.timing = .sync) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (h : a.program.agents = w.team) (t : ℕ)
    (ht : (partsOf axes goal).TimeBoundD axes a w h t) :
    (partsOf axes goal).TimeBound axes a w h t := by
  intro e hT h0 hok
  have hT' : (timingOf axes.timing).predicate e.sched := hT
  rw [htime] at hT'
  exact ht e (Assemble.GraphAgentsDelay.isDelayedFSync_of_FSync hT') h0 hok

/-- **The delayed time is at least the synchronous one** (the legacy
`GraphAgentsDelay.instanceTime_le_D`, at the parts). -/
theorem instanceTime_le_D_parts (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (htime : axes.timing = .sync) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (h : a.program.agents = w.team)
    (hex : ∃ t, (partsOf axes goal).TimeBoundD axes a w h t) :
    leastTime ((partsOf axes goal).TimeBound axes a w) ≤
      (partsOf axes goal).instanceTimeD axes a w := by
  classical
  have hspec : (partsOf axes goal).TimeBoundD axes a w h
      ((partsOf axes goal).instanceTimeD axes a w) := by
    unfold Parts.instanceTimeD
    rw [dite_eq_left h, dite_eq_left hex]
    exact Nat.find_spec hex
  exact leastTime_le h _ (timeBoundD_timeBound_parts axes goal htime a w h _ hspec)

/-- **The lower bounds of the synchronous model carry over** to the model with a delay, for the
family `rendezvous` (the legacy `GraphAgentsDelay.needsOmegaTimeT_D`, at the parts of the axes and
the rendezvous goal). -/
theorem needsOmegaTimeT_D_parts (axes : GraphAgentAxes) (htime : axes.timing = .sync)
    (f : (composeDelay axes Models.familyGoal (partsOf axes Models.familyGoal)).World → ℕ)
    (P : (composeDelay axes Models.familyGoal (partsOf axes Models.familyGoal)).World → Prop)
    (h : NeedsOmegaTimeT
      (composeArbitrary axes Models.familyGoal false (partsOf axes Models.familyGoal)) f P) :
    NeedsOmegaTimeT (composeDelay axes Models.familyGoal (partsOf axes Models.familyGoal)) f P := by
  intro alg hsol
  have hsol' : ∀ w,
      (composeArbitrary axes Models.familyGoal false (partsOf axes Models.familyGoal)).admits alg w →
        P w →
        (composeArbitrary axes Models.familyGoal false (partsOf axes Models.familyGoal)).Solves
          alg w :=
    fun w hw hP => Proofs.taskD_task axes _ htime alg.1 w _ (hsol w hw hP)
  obtain ⟨c, hc, hN⟩ := h alg hsol'
  refine ⟨c, hc, fun N => ?_⟩
  obtain ⟨w, hw, hP, hNf, hor⟩ := hN N
  refine ⟨w, hw, hP, hNf, ?_⟩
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

/-- **[Dessmark2006Deterministic] Theorem 2.3, the generated row** (both terms, defect queue
item 17). -/
theorem lb_Dessmark2006Deterministic_labelled_trees_0 :
    Claims.rendezvous.obligation_lb_Dessmark2006Deterministic_labelled_trees_0
      Models.model_labelled_trees Models.model_labelled_trees_assumptions :=
  ⟨needsOmegaTimeT_D_parts _ rfl _ _ lb_trees_size,
    needsOmegaTimeT_D_parts _ rfl _ _ lb_trees_label⟩

/-- **Not vacuous**: an algorithm of the same model solves every instance it admits
(`LabelBits`, the label-bit walker), and admits one. -/
theorem lb_Dessmark2006Deterministic_labelled_trees_0_solver_sync :
    ∃ alg : syncTrees.Algo,
      (∃ w, syncTrees.admits alg w) ∧
        ∀ w, syncTrees.admits alg w → syncTrees.Solves alg w := by
  obtain ⟨alg, -, -, -, -, hw, hall⟩ :=
    LabelBits.obligation_Dessmark2006Deterministic_labelled_trees_0_finite_time
  exact ⟨alg, hw, hall⟩

end MobilityMatters.Survey.Rendezvous.TreeLabelLower
