module

public import MobilityMatters.Formalization.CollaborativeLower
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.NbrIdsCounterexample
public import MobilityMatters.Survey.CollaborativeExploration.Shared.RunStaysInFirst

@[expose] public section

/-!
# The synchronous run of the neighbour-identifier counterexample, over any parts

One copy of the run lemmas used by `LargeGlobal/NbrIdsCounterexample.lean` and
`LargeLocal/NbrIdsCounterexample.lean` (cleanup task 6495). The two files differ only in the
`Compose.Parts` of their variant (`parts_large_global`, `parts_large_local`); here the parts are
a variable `X`.

| source | Lean name | status |
|---|---|---|
| [Dereniowski2015Fast] Thm 3.4 counterexample (GA-nbr-ids), run | `syncRun`, `syncRun_succ_pos` | DEFINED / PROVED (lemma) |
| same, the run stays in copy `0` | `run_stays_in_first` | PROVED (lemma) |
| same, one probed edge index per agent and round | `probeIndex` | DEFINED |
| same, copy `1` is not visited within `T` rounds | `no_visit_after_switch` | PROVED (lemma) |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.NbrIdsRun
open MobilityMatters.Survey.CollaborativeExploration.NbrIdsShared
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration
open MobilityMatters.Graphs.AgentsRound

/-- The fully synchronous, fault-free run of program `p` on instance `w`, given `h : p.agents = w.team`, for the parts `X`: every round all agents are scheduled (`Set.univ`), the adversary supplies `zeroBoards w.n`, and the configuration starts from `X.initialConf w p h` and advances by `MobilityMatters.Common.step`. -/
noncomputable def syncRun (X : Parts) (p : GraphAgentProgram) (w : GraphAgentInstance)
    (h : p.agents = w.team) :
    MobilityMatters.Common.Execution (graphAgentSystem w p) (p.toAlgorithm w) where
  conf := fun t => Nat.rec (X.initialConf w p h)
    (fun _ c => MobilityMatters.Common.step (graphAgentSystem w p) (p.toAlgorithm w)
      Set.univ (zeroBoards w.n) c) t
  sched := fun _ => Set.univ
  adv := fun _ => zeroBoards w.n
  step_eq := fun _ => rfl

/-- The position of agent `i` after round `t + 1` of `syncRun X p w h`: the neighbour of its position through the port it chose, if that port exists, and its position otherwise. -/
theorem syncRun_succ_pos (X : Parts) (p : GraphAgentProgram) (w : GraphAgentInstance)
    (h : p.agents = w.team) (t : ℕ) (i : Fin p.agents) :
    ((syncRun X p w h).conf (t + 1) i).1.1 =
      match action p w ((syncRun X p w h).conf t) i with
      | .leave q => if q.val < w.G.degree ((syncRun X p w h).conf t i).1.1 then
          w.G.nbr ((syncRun X p w h).conf t i).1.1 q else ((syncRun X p w h).conf t i).1.1
      | .stay | .terminate => ((syncRun X p w h).conf t i).1.1 := by
  rw [(syncRun X p w h).step_eq t]
  rw [MobilityMatters.Common.step_active_position _ _ _ _ _ (by trivial)]
  change (graphAgentSystem w p).move (zeroBoards w.n) (fun j => ((syncRun X p w h).conf t j).1)
    i (action p w ((syncRun X p w h).conf t) i) = _
  cases action p w ((syncRun X p w h).conf t) i <;> rfl

/-- On the unswitched graph `world m k hm hk none` every agent stays in copy `0` in every round. -/
theorem run_stays_in_first (X : Parts) (m k : ℕ) (hm : 0 < m) (hk : 1 ≤ k)
    (p : GraphAgentProgram) (ha : p.agents = k) (t : ℕ) (i : Fin p.agents) :
    copy ((syncRun X p (world m k hm hk none) ha).conf t i).1.1 = 0 := by
  refine MobilityMatters.Survey.CollaborativeExploration.Shared.stays_in_first_copy copy
    (portGraph m none).nbr (fun t i => ((syncRun X p (world m k hm hk none) ha).conf t i).1.1)
    (fun _ => copy_root m hm) copy_nbr_none ?_ t i
  intro t i
  erw [syncRun_succ_pos X p (world m k hm hk none) ha t i]
  cases action p (world m k hm hk none) ((syncRun X p (world m k hm hk none) ha).conf t) i with
  | stay | terminate => exact Or.inl rfl
  | leave q => exact Or.inr ⟨q, by simp [portGraph]⟩

/-- Every round and agent probes at most one edge. Map idle actions to an arbitrary index. -/
noncomputable def probeIndex (X : Parts) (m k : ℕ) (hm : 0 < m) (hk : 1 ≤ k)
    (p : GraphAgentProgram) (ha : p.agents = k) (t : ℕ) (i : Fin p.agents) : Fin m × Fin m :=
  let w := world m k hm hk none
  let c := (syncRun X p w ha).conf t
  match action p w c i with
  | .leave q => edgeIndex (c i).1.1 q
  | .stay | .terminate => (⟨0, hm⟩, ⟨0, hm⟩)

/-- If `T * k < m * m` (and the identifiers `X.ids.visible` agree on the switched and unswitched worlds, `hid`), some switch index `q` is never probed in `T` rounds, so on the graph switched at `q` no agent reaches copy `1` within `T` rounds. -/
theorem no_visit_after_switch (X : Parts)
    (hid : ∀ (m k : ℕ) (hm : 0 < m) (hk : 1 ≤ k) (q : Fin m × Fin m) (i : Fin k),
      X.ids.visible (world m k hm hk (some q)) i = X.ids.visible (world m k hm hk none) i)
    (m k T : ℕ) (hm : 0 < m) (hk : 1 ≤ k)
    (p : GraphAgentProgram) (ha : p.agents = k) (hbudget : T * k < m * m) :
    ∃ q : Fin m × Fin m,
      ∀ r ≤ T, ¬ MobilityMatters.Specs.TeamExploresBy
        (agentPosition (syncRun X p (world m k hm hk (some q)) ha).toRelaxed) r := by
  classical
  obtain ⟨q, hq⟩ := exists_unread
    (fun x : Fin T × Fin k => probeIndex X m k hm hk p ha x.1 (Fin.cast ha.symm x.2)) hbudget
  let w₀ := world m k hm hk none
  let w₁ := world m k hm hk (some q)
  let e₀ := syncRun X p w₀ ha
  let e₁ := syncRun X p w₁ ha
  have hconf : ∀ t ≤ T, e₁.conf t = e₀.conf t := by
    intro t
    induction t with
    | zero =>
      intro _
      change X.initialConf (world m k hm hk (some q)) p ha =
        X.initialConf (world m k hm hk none) p ha
      unfold Parts.initialConf
      funext i
      rw [hid m k hm hk q]
      rfl
    | succ t ih =>
      intro ht
      have ht' : t < T := by omega
      rw [e₁.step_eq, e₀.step_eq, ih (Nat.le_of_lt ht')]
      symm
      exact portStep_eq p (portGraph m none) (portGraph m (some q)) _ _ _ _ _ _
        (root m hm) k hk (e₀.conf t) rfl rfl (by
          intro i j haj
          have hp := hq (⟨t, ht'⟩, Fin.cast ha i)
          change probeIndex X m k hm hk p ha t (Fin.cast ha.symm (Fin.cast ha i)) ≠ q at hp
          rw [Fin.cast_cast, Fin.cast_eq_self] at hp
          change action p (world m k hm hk none) (e₀.conf t) i = .leave j at haj
          have hj : edgeIndex (e₀.conf t i).1.1 j ≠ q := by
            unfold probeIndex at hp
            dsimp only at hp
            have haj' : action p (world m k hm hk none) ((syncRun X p (world m k hm hk none) ha).conf t) i =
                .leave j := haj
            rw [haj'] at hp
            exact hp
          exact (nbr_some_eq_none q _ j hj).symm)
  refine ⟨q, fun r hr he => ?_⟩
  obtain ⟨t, ht, i, hi⟩ := he (node m 1 0 ⟨0, hm⟩)
  change (e₁.conf t i).1.1 = node m 1 0 ⟨0, hm⟩ at hi
  rw [hconf t (ht.trans hr)] at hi
  have hcopy := run_stays_in_first X m k hm hk p ha t i
  change copy (e₀.conf t i).1.1 = 0 at hcopy
  rw [hi, copy_node] at hcopy
  exact (by decide : (1 : Fin 2) ≠ 0) hcopy

end MobilityMatters.Survey.CollaborativeExploration.NbrIdsRun
