module

public import MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition

@[expose] public section

/-!
# Silent agents on trees: the `O(k)`-competitive traversal (6 Nov 2026)

The variant `tree-silent` of `collaborative-exploration` (trees, no communication,
synchronous rounds, a rooted team of any size `k`).  The survey records
[Fraigniaud2006Collective]: without communication the team is `O(k)`-competitive, i.e. its
time is at most `C · k` times the offline optimum; the generated statement is
`CompetitiveUpper M measures` over the family's measures (`Assemble.CollaborativeExploration`:
the offline optimum `offlineTime` is the least `T` such that some offline plan of the `k`
agents, from the rooted start, moving along edges, covers the tree by the round `T`).

The witness is the single depth-first traversal that [Fraigniaud2006Collective] use as the
baseline: every agent runs CHOOSE-NEXT (`TeamShapes.cnU`), so the team has visited every node
within `2 (n − 1)` rounds (`TreeClaims.cnTeam_time_le_two_n`).  On the other side, an offline
plan of `k` agents from one node visits at most `1 + k · T` nodes by the round `T`
(`card_le_of_offlineBound`), so `n − 1 ≤ k · opt`; and the CHOOSE-NEXT walk itself is an
offline plan (`cnPlan`), so the optimum exists.  Hence `time ≤ 2 (n − 1) ≤ 2 · k · opt`.

* `obligation_Fraigniaud2006Collective_tree_silent_0_cn` — the generated statement, over the
  generated model and the family's measures (`TreeSilentPrecondition.partsMeasures`: the
  family's `Assemble.CollaborativeExploration.measures` over the parts of the axes),
  with `C = 2`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeSilentCompetitive

open Classical
open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Survey.CollaborativeExploration.TreeClaims
open MobilityMatters.Survey.CollaborativeExploration.TeamShapes
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition
open MobilityMatters.Survey.Exploration.ChooseNext
open MobilityMatters.Survey.Exploration.ChooseNextTree

/-! ## The offline side -/

/-- **An offline plan from a rooted start visits at most `1 + k · T` nodes by the round `T`**:
at the round `0` every agent is on the root, and at each later round each agent is on one
node. -/
theorem card_le_of_offlineBound (w : GraphAgentInstance) (r : Fin w.n)
    (hr : ∀ i, w.start i = r) (T : ℕ) (hb : OfflineBound w T) :
    w.n ≤ 1 + w.team * T := by
  obtain ⟨p, hp⟩ := hb
  let g : Option (Fin T × Fin w.team) → Fin w.n := fun o =>
    match o with
    | none => r
    | some (s, i) => p.position (s.val + 1) i
  have hsurj : Function.Surjective g := by
    intro v
    obtain ⟨t, ht, i, hti⟩ := hp v
    cases t with
    | zero =>
      refine ⟨none, ?_⟩
      show r = v
      rw [← hti, p.initial i, hr i]
    | succ s =>
      exact ⟨some (⟨s, by omega⟩, i), hti⟩
  have := Fintype.card_le_of_surjective g hsurj
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] at this
  rw [Nat.mul_comm] at this
  omega

/-- **The CHOOSE-NEXT walk from the root, as an offline plan**: every agent follows it. -/
def cnPlan (w : GraphAgentInstance) (r : Fin w.n) (hr : ∀ i, w.start i = r) :
    OfflinePlan w where
  position t _ := ((cnStep w.G)^[t] (r, none)).1
  initial i := (hr i).symm
  step t _ := by
    rw [Function.iterate_succ_apply']
    generalize (cnStep w.G)^[t] (r, none) = x
    unfold cnStep
    split_ifs with h
    · exact Or.inr ((w.compat _ _).2 ⟨_, h.1, rfl⟩)
    · exact Or.inl rfl

/-- **The CHOOSE-NEXT walk from the root covers a tree within the number of darts.** -/
theorem cnPlan_covers (w : GraphAgentInstance) (htree : w.H.IsTree) (r : Fin w.n)
    (v : Fin w.n) : ∃ t ≤ Nat.card (Dart w.G), ((cnStep w.G)^[t] (r, none)).1 = v := by
  by_cases hdeg : 0 < w.G.degree r
  · have hD : 0 < w.D := Nat.lt_of_lt_of_le hdeg (w.G.degree_le r)
    let d0 : Dart w.G := ⟨(r, ⟨0, hD⟩), hdeg⟩
    have hgood : Good w.G (r, none) d0 := ⟨rfl, rfl⟩
    obtain ⟨j, hj⟩ := orbit_visits w.G w.H w.compat htree d0 v
    obtain ⟨j', hj'lt, hj'⟩ := orb_within w.G d0 j
    refine ⟨j', hj'lt.le, ?_⟩
    have hg := (iterate_good w.G _ d0 hgood j').1
    exact hg.trans ((congrArg (fun d : Dart w.G => d.1.1) hj').trans hj)
  · have hvr : v = r := by
      obtain ⟨wk⟩ := htree.connected.preconnected r v
      cases wk with
      | nil => rfl
      | cons hadj _ =>
        obtain ⟨p, hp, -⟩ := (w.compat _ _).1 hadj
        omega
    exact ⟨0, Nat.zero_le _, hvr.symm⟩

/-- **On a rooted tree the offline optimum exists, and `n ≤ 1 + k · opt`.** -/
theorem offline_opt (w : GraphAgentInstance) (htree : w.H.IsTree) (r : Fin w.n)
    (hr : ∀ i, w.start i = r) :
    ∃ opt, offlineTime w = some opt ∧ w.n ≤ 1 + w.team * opt := by
  have hex : ∃ T, OfflineBound w T :=
    ⟨Nat.card (Dart w.G), cnPlan w r hr, fun v => by
      obtain ⟨t, ht, hv⟩ := cnPlan_covers w htree r v
      exact ⟨t, ht, ⟨0, w.hteam⟩, hv⟩⟩
  have hsome : offlineTime w = some (Nat.find hex) := by
    unfold offlineTime
    simp only [hex, ↓reduceDIte]
  exact ⟨Nat.find hex, hsome,
    card_le_of_offlineBound w r hr _ (offlineTime_spec w _ hsome)⟩

/-! ## The row -/

/-- The axes of the variant `tree-silent`. -/
abbrev ax : GraphAgentAxes := axes_tree_silent

/-- **[Fraigniaud2006Collective] on `tree-silent`: `O(k)`-competitive** — PROVED over the
generated model and the family's measures, as generated (`CompetitiveUpper`, `C = 2`): the
single depth-first traversal (CHOOSE-NEXT, run by every agent) takes at most `2 (n − 1)`
rounds, and every offline plan of the `k` rooted agents needs `n − 1 ≤ k · opt`. -/
theorem obligation_Fraigniaud2006Collective_tree_silent_0_cn :
    Claims.collaborative_exploration.obligation_Fraigniaud2006Collective_tree_silent_0
      model_tree_silent model_tree_silent_assumptions (partsMeasures ax (by decide)) := by
  unfold Claims.collaborative_exploration.obligation_Fraigniaud2006Collective_tree_silent_0
  show CompetitiveUpper (composeU ax collaborativeExplorationGoal false (partsOf ax collaborativeExplorationGoal))
    (partsUniformMeasures ax)
  refine ⟨cnU ax, ⟨twoPathTeam 1 le_rfl, (composeU_admits _ _ _ _ _ _).2
    (twoPathTeam_ok ax rfl rfl rfl rfl rfl rfl 1 le_rfl)⟩, 2, fun w hw => ?_⟩
  have hok : (partsOf ax collaborativeExplorationGoal).instanceOk ax w := (composeU_admits _ _ _ _ _ _).1 hw
  have hleg : (compose ax collaborativeExplorationGoal false (partsOf ax collaborativeExplorationGoal)).admits
      (cnTeamAlgo ax w.team w.hteam) w := by
    have := ((composeU_run_transfer ax collaborativeExplorationGoal _ (cnU ax) w).1).1 hw
    rwa [cnU_run _ _ w.hteam] at this
  have htree := tree_of_instanceOk ax rfl hok
  have hroot : ∀ i, w.start i = w.start ⟨0, w.hteam⟩ := fun i => hok.2.2.2.2.1 i _
  obtain ⟨hb, htime⟩ := cnTeam_time_le_two_n ax rfl rfl rfl w.team w.hteam w hleg
  obtain ⟨opt, hopt, hn⟩ := offline_opt w htree _ hroot
  have hsolves := cnTeam_solves ax rfl rfl w.team w.hteam w hleg
  refine ⟨?_, ?_, opt, hopt, ?_⟩
  · change (compose ax collaborativeExplorationGoal false (partsOf ax collaborativeExplorationGoal)).Solves
      ((partsOf ax collaborativeExplorationGoal).uniformRun (cnU ax) () w.team) w
    rw [cnU_run _ _ w.hteam]
    exact hsolves
  · change (compose ax collaborativeExplorationGoal false (partsOf ax collaborativeExplorationGoal)).timeBounded
      ((partsOf ax collaborativeExplorationGoal).uniformRun (cnU ax) () w.team) w
    rw [cnU_run _ _ w.hteam]
    exact hb
  · change (compose ax collaborativeExplorationGoal false (partsOf ax collaborativeExplorationGoal)).time
      ((partsOf ax collaborativeExplorationGoal).uniformRun (cnU ax) () w.team) w ≤
        2 * w.team * opt
    rw [cnU_run _ _ w.hteam]
    change _ + 2 ≤ 2 * w.n at htime
    rw [Nat.mul_assoc]
    omega

end MobilityMatters.Survey.CollaborativeExploration.TreeSilentCompetitive

#print axioms MobilityMatters.Survey.CollaborativeExploration.TreeSilentCompetitive.obligation_Fraigniaud2006Collective_tree_silent_0_cn
