module

public import MobilityMatters.Survey.DecidingAgents.Models.Base
public import MobilityMatters.Survey.DecidingAgents.Models.Single
public import MobilityMatters.Survey.DecidingAgents.Models.SingleMap
public import MobilityMatters.Survey.DecidingAgents.Models.SingleSize
public import MobilityMatters.Survey.DecidingAgents.Models.Assumptions.SingleSize
public import MobilityMatters.Survey.DecidingAgents.Models.Assumptions.Base
public import MobilityMatters.Survey.DecidingAgents.Models.Assumptions.Single

@[expose] public section

/-!
# Proofs of obligations of the family `deciding-agents`

The models are the generated `Models.model_<variant> := assemble axes_<variant> familyGoal`
(`Survey/DecidingAgents/Models.lean`, `Assemble/DecidingAgents.lean`).  The arguments are
stated over `assemble ax decidingGoal` for every axes value with the variant's `knowledge` and
`team` (the theorems `…_assembled`), and the last section applies them to the generated models
with `model_<variant>_assumptions`.

What is proved: **a lone agent that knows nothing cannot decide whether the graph has a node of
degree one** (`lone_agent_fails`), [Fraigniaud2017Decidability], §2.2.  The agent decides
after `T` rounds on the cycle of three nodes (ports `0` forward, `1` backward); started at the
centre of the path of `2T + 3` nodes with the same ports, it sees the same views for `T`
rounds, so it decides the same, and the path has a leaf while the cycle has none.  On graphs of
maximum degree two, "has a node of degree one" is "is a path", the survey's example; it is
decidable by a centralised algorithm.

This gives the plain `Question` (no algorithm decides every problem) of the variants `base`
(any number of agents: a configuration with one agent is one of them) and `single`
(`question_base`, `question_single`, over the generated models).  Since hub task 191 (18 Nov
2026) the generated impossibility rows of these two variants are restated over the concrete
problems `path`, `tree`, `#nodes` on simple graphs, and are not proved here.
For `single-size`, the six-node graphs of Figure 1(c),(d) have the same size and
matching local views forever; `lone_size_fails` separates them by the decidable property
`PortTriangle`. Non-vacuity: the agents decide the trivial problem in one round
(`trivial_decided`), so the model's goal is met on admitted instances.
-/

namespace MobilityMatters.Survey.DecidingAgents.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents

/-! ## The witness problem -/

/-- **Some node has degree one.** -/
def HasLeaf (c : Config) : Prop := ∃ v, c.g.deg v = 1

/-- The problem "some node has degree one": invariant under port-preserving isomorphisms. -/
def leafProblem : Problem :=
  ⟨HasLeaf, fun c c' ⟨iso⟩ => by
    constructor
    · rintro ⟨v, hv⟩; exact ⟨iso.e v, by rw [iso.deg]; exact hv⟩
    · rintro ⟨v, hv⟩
      refine ⟨iso.e.symm v, ?_⟩
      have := iso.deg (iso.e.symm v)
      rw [Equiv.apply_symm_apply] at this
      rw [← this]; exact hv⟩

/-- The trivial problem: every configuration is a yes-instance. -/
def trueProblem : Problem := ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩

/-! ## The cycle of three nodes -/

/-- The cycle of three nodes: port `0` forward, port `1` backward. -/
@[reducible] def cycleG : PGraph where
  n := 3
  deg _ := 2
  nbr v p := if p = 0 then v + 1 else v - 1
  back _ p := if p = 0 then 1 else 0

/-- The three-node cycle `cycleG` is a valid port graph: for every port `p` below the degree of a node `v`, the entry port `back v p` is below the degree of the neighbour, and it leads back to `v` with entry port `p`. -/
theorem cycleG_valid : cycleG.Valid := by
  unfold PGraph.Valid cycleG
  decide

/-- The three-node cycle `cycleG` is connected: it has a node (`0 < 3`), and every pair of nodes is joined by a reflexive-transitive chain of `Adj` steps, moving forward by port `0`. -/
theorem cycleG_connected : cycleG.Connected := by
  refine ⟨show 0 < 3 by decide, ?_⟩
  have step : ∀ v : Fin 3, Relation.ReflTransGen cycleG.Adj v (v + 1) := fun v =>
    Relation.ReflTransGen.single ⟨0, show (0 : ℕ) < 2 by decide,
      show (if (0 : ℕ) = 0 then v + 1 else v - 1) = v + 1 by simp⟩
  have hw : ∀ v w : Fin 3, w = v ∨ w = v + 1 ∨ w = v + 1 + 1 := by decide
  intro v w
  rcases hw v w with rfl | rfl | rfl
  · rfl
  · exact step v
  · exact (step v).trans (step (v + 1))

/-- The configuration of one agent on the cycle of three nodes. -/
@[reducible] def cycleCfg : Config := ⟨cycleG, 1, fun _ => 0, fun _ => []⟩

/-! ## The path of `L` nodes -/

/-- The degree of node `v` in the path of `L` nodes: `1` at the two ends (`v = 0` or `v + 1 = L`) and `2` otherwise. -/
def degN (L v : ℕ) : ℕ := if v = 0 then 1 else if v + 1 = L then 1 else 2
/-- The neighbour index of node `v` in the path of `L` nodes along port `p`: `L - 2` from the last node (`v + 1 = L`), `v + 1` for port `0`, and `v - 1` for any other port. -/
def nbrN (L v p : ℕ) : ℕ := if v + 1 = L then L - 2 else if p = 0 then v + 1 else v - 1
/-- The entry port at the neighbour of node `v` in the path of `L` nodes when leaving by port `p`: `0` from the last node, and for port `0` the port `0` at the last node (`v + 2 = L`) and `1` otherwise; `0` for any other port. -/
def backN (L v p : ℕ) : ℕ := if v + 1 = L then 0 else if p = 0 then (if v + 2 = L then 0 else 1) else 0

/-- For any port `p`, the neighbour index `nbrN L v p` stays below `L` whenever the starting node `v` satisfies `hv : v < L`. -/
theorem nbrN_lt {L v : ℕ} (p : ℕ) (hv : v < L) : nbrN L v p < L := by
  unfold nbrN; split_ifs <;> first | omega | (simp_all <;> omega) | simp_all

/-- The path of `L` nodes `0, …, L - 1`: port `0` forward and port `1` backward at the inner
nodes, the only port `0` at the two ends. -/
@[reducible] def pathG (L : ℕ) : PGraph where
  n := L
  deg v := degN L v.val
  nbr v p := ⟨nbrN L v.val p, nbrN_lt p v.isLt⟩
  back v p := backN L v.val p

/-- For `hL : 3 ≤ L`, the path of `L` nodes `pathG L` is a valid port graph: for every port `p` below the degree of a node `v`, the entry port `back v p` is below the degree of the neighbour, and it leads back to `v` with entry port `p`. -/
theorem pathG_valid {L : ℕ} (hL : 3 ≤ L) : (pathG L).Valid := by
  intro v p hp
  have hv : v.val < L := v.isLt
  have hp' : p < degN L v.val := hp
  show backN L v.val p < degN L (nbrN L v.val p) ∧
    (⟨nbrN L (nbrN L v.val p) (backN L v.val p), nbrN_lt _ (nbrN_lt p hv)⟩ : Fin L) = v ∧
    backN L (nbrN L v.val p) (backN L v.val p) = p
  refine ⟨?_, ?_, ?_⟩
  · unfold degN nbrN backN at *; split_ifs at * <;> first | omega | simp_all
  · apply Fin.ext; show nbrN L (nbrN L v.val p) (backN L v.val p) = v.val
    unfold degN nbrN backN at *; split_ifs at * <;> first | omega | simp_all
  · unfold degN nbrN backN at *; split_ifs at * <;> first | omega | simp_all

/-- In the path, `m` and `m + 1` are joined by the port `0` of `m`. -/
theorem pathG_adj_up {L : ℕ} (m : ℕ) (hm : m + 1 < L) :
    (pathG L).Adj (⟨m, by omega⟩ : Fin L) (⟨m + 1, hm⟩ : Fin L) := by
  refine ⟨0, ?_, ?_⟩
  · show 0 < degN L m
    unfold degN; split_ifs <;> first | omega | (simp_all <;> omega) | simp_all
  · apply Fin.ext; show nbrN L m 0 = m + 1
    unfold nbrN; split_ifs <;> first | omega | (simp_all <;> omega) | simp_all

/-- In the path, `m + 1` and `m` are joined. -/
theorem pathG_adj_down {L : ℕ} (m : ℕ) (hm : m + 1 < L) :
    (pathG L).Adj (⟨m + 1, hm⟩ : Fin L) (⟨m, by omega⟩ : Fin L) := by
  by_cases he : m + 2 = L
  · refine ⟨0, ?_, ?_⟩
    · show 0 < degN L (m + 1)
      unfold degN; split_ifs <;> first | omega | (simp_all <;> omega) | simp_all
    · apply Fin.ext; show nbrN L (m + 1) 0 = m
      unfold nbrN; split_ifs <;> first | omega | (simp_all <;> omega) | simp_all
  · refine ⟨1, ?_, ?_⟩
    · show 1 < degN L (m + 1)
      unfold degN; split_ifs <;> first | omega | (simp_all <;> omega) | simp_all
    · apply Fin.ext; show nbrN L (m + 1) 1 = m
      unfold nbrN; split_ifs <;> first | omega | (simp_all <;> omega) | simp_all

/-- For `hL : 3 ≤ L`, the path of `L` nodes `pathG L` is connected: it has a node (`0 < L`), and every pair of nodes is joined through node `0` by a reflexive-transitive chain of `Adj` steps. -/
theorem pathG_connected {L : ℕ} (hL : 3 ≤ L) : (pathG L).Connected := by
  refine ⟨show 0 < L by omega, ?_⟩
  have up : ∀ m (hm : m < L), Relation.ReflTransGen (pathG L).Adj
      (⟨0, by omega⟩ : Fin L) (⟨m, hm⟩ : Fin L) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro hm; exact (ih (by omega)).tail (pathG_adj_up m hm)
  have down : ∀ m (hm : m < L), Relation.ReflTransGen (pathG L).Adj
      (⟨m, hm⟩ : Fin L) (⟨0, by omega⟩ : Fin L) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro hm; exact Relation.ReflTransGen.head (pathG_adj_down m hm) (ih (by omega))
  intro v w
  have hv : v.val < L := v.isLt
  have hw : w.val < L := w.isLt
  exact (down v.val hv).trans (up w.val hw)

/-- The configuration of one agent at the centre of the path of `2T + 3` nodes. -/
@[reducible] def pathCfg (T : ℕ) : Config :=
  ⟨pathG (2 * T + 3), 1, fun _ => ⟨T + 1, show T + 1 < 2 * T + 3 by omega⟩, fun _ => []⟩

/-! ## The simulation -/

/-- With `hk : c.k = 1`, the view of agent `i` in state `s` is the degree of its node, its entry port, and `0` other agents at that node, since there is no other agent. -/
theorem view_single (c : Config) (hk : c.k = 1) (s : Fin c.k → AState c.g.n) (i : Fin c.k) :
    viewOf c s i = ⟨c.g.deg (s i).node, (s i).entry, 0⟩ := by
  classical
  have hsub : ∀ j : Fin c.k, j = i := fun j => Fin.ext (by have := j.isLt; have := i.isLt; omega)
  unfold viewOf
  congr 1
  have : (Finset.univ.filter fun j : Fin c.k => j ≠ i ∧ (s j).node = (s i).node) = ∅ := by
    ext j; simp [hsub j]
  rw [this]; rfl

/-- The decision after a round: the first output is kept. -/
def keepDec (d : Option Bool) (out : Option Bool) : Option Bool :=
  match d with
  | some b => some b
  | none => out

/-- With no move requested (`none`), `moveAgent` keeps the state `st` and the node of `a`, resets the entry port to `none`, and updates the decision with `keepDec a.dec out`. -/
theorem moveAgent_none (g : PGraph) (a : AState g.n) (st : ℕ) (out : Option Bool) :
    moveAgent g a st none out = ⟨st, a.node, none, keepDec a.dec out⟩ := rfl

/-- With `h : p < g.deg a.node`, `moveAgent` on port `some p` moves `a` to `g.nbr a.node p`, records entry port `g.back a.node p`, keeps the state `st`, and updates the decision with `keepDec a.dec out`. -/
theorem moveAgent_some_lt (g : PGraph) (a : AState g.n) (st p : ℕ) (out : Option Bool)
    (h : p < g.deg a.node) :
    moveAgent g a st (some p) out =
      ⟨st, g.nbr a.node p, some (g.back a.node p), keepDec a.dec out⟩ := by
  show (if p < g.deg a.node then _ else _) = _
  rw [if_pos h]; rfl

/-- With `h : ¬ p < g.deg a.node`, a port `some p` that is out of range leaves `a` at its node with entry port `none`; the state `st` is kept and the decision is updated with `keepDec a.dec out`. -/
theorem moveAgent_some_ge (g : PGraph) (a : AState g.n) (st p : ℕ) (out : Option Bool)
    (h : ¬ p < g.deg a.node) :
    moveAgent g a st (some p) out = ⟨st, a.node, none, keepDec a.dec out⟩ := by
  show (if p < g.deg a.node then _ else _) = _
  rw [if_neg h]; rfl

/-- **The lone agent sees the same on the cycle and at the centre of the long path** for `T`
rounds. -/
theorem simulation (prog : Program) (K : Know) (T : ℕ) :
    ∀ t, t ≤ T →
      (run prog K (pathCfg T) (fun _ => 0) t 0).st = (run prog K cycleCfg (fun _ => 0) t 0).st ∧
      (run prog K (pathCfg T) (fun _ => 0) t 0).entry =
        (run prog K cycleCfg (fun _ => 0) t 0).entry ∧
      (run prog K (pathCfg T) (fun _ => 0) t 0).dec = (run prog K cycleCfg (fun _ => 0) t 0).dec ∧
      T + 1 ≤ (run prog K (pathCfg T) (fun _ => 0) t 0).node.val + t ∧
      (run prog K (pathCfg T) (fun _ => 0) t 0).node.val ≤ T + 1 + t ∧
      (run prog K cycleCfg (fun _ => 0) t 0).node.val =
        ((run prog K (pathCfg T) (fun _ => 0) t 0).node.val + 2 * T + 2) % 3 := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · show T + 1 ≤ T + 1 + 0; omega
    · show T + 1 ≤ T + 1 + 0; omega
    · show 0 = (T + 1 + 2 * T + 2) % 3; omega
  | succ t ih =>
    intro ht
    obtain ⟨hst, hen, hdec, hlo, hhi, hcyc⟩ := ih (by omega)
    set a := run prog K (pathCfg T) (fun _ => 0) t 0 with ha
    set b := run prog K cycleCfg (fun _ => 0) t 0 with hb
    have hP : run prog K (pathCfg T) (fun _ => 0) (t + 1) 0 =
        moveAgent (pathCfg T).g a (prog.step a.st (viewOf (pathCfg T) _ 0)).1
          (prog.step a.st (viewOf (pathCfg T) _ 0)).2.1
          (prog.step a.st (viewOf (pathCfg T) _ 0)).2.2 := rfl
    have hC : run prog K cycleCfg (fun _ => 0) (t + 1) 0 =
        moveAgent cycleCfg.g b (prog.step b.st (viewOf cycleCfg _ 0)).1
          (prog.step b.st (viewOf cycleCfg _ 0)).2.1
          (prog.step b.st (viewOf cycleCfg _ 0)).2.2 := rfl
    have hdegP : (pathCfg T).g.deg a.node = 2 := by
      show degN (2 * T + 3) a.node.val = 2
      unfold degN; split_ifs <;> first | omega | (simp_all <;> omega) | simp_all
    have hdegC : cycleCfg.g.deg b.node = 2 := rfl
    rw [view_single _ rfl, ← ha, hdegP] at hP
    rw [view_single _ rfl, ← hb, hdegC] at hC
    rw [hst, hen] at hP
    rw [hP, hC]
    generalize prog.step b.st ⟨2, b.entry, 0⟩ = r
    obtain ⟨st', mv, out⟩ := r
    have hdegN : degN (2 * T + 3) a.node.val = 2 := hdegP
    rcases mv with _ | p
    · rw [moveAgent_none, moveAgent_none]
      exact ⟨rfl, rfl, by rw [hdec], by show T + 1 ≤ a.node.val + (t + 1); omega,
        by show a.node.val ≤ T + 1 + (t + 1); omega, hcyc⟩
    · by_cases hp : p < 2
      · rw [moveAgent_some_lt _ _ _ _ _ (show p < (pathCfg T).g.deg a.node by rw [hdegP]; exact hp),
          moveAgent_some_lt _ _ _ _ _ (show p < cycleCfg.g.deg b.node from hp)]
        have hpv : p = 0 ∨ p = 1 := by omega
        rcases hpv with rfl | rfl
        · refine ⟨rfl, ?_, by rw [hdec], ?_, ?_, ?_⟩
          · show some (backN (2 * T + 3) a.node.val 0) = some (if (0 : ℕ) = 0 then 1 else 0)
            unfold backN; split_ifs <;> first | rfl | omega | simp_all
          · show T + 1 ≤ nbrN (2 * T + 3) a.node.val 0 + (t + 1)
            unfold nbrN; split_ifs <;> first | omega | (simp_all <;> omega) | simp_all
          · show nbrN (2 * T + 3) a.node.val 0 ≤ T + 1 + (t + 1)
            unfold nbrN; split_ifs <;> first | omega | (simp_all <;> omega) | simp_all
          · show (b.node + 1).val = (nbrN (2 * T + 3) a.node.val 0 + 2 * T + 2) % 3
            rw [Fin.val_add]
            have h1 : ((1 : Fin 3) : ℕ) = 1 := rfl
            rw [h1]
            unfold nbrN; split_ifs <;> first | omega | (simp_all <;> omega) | simp_all
        · refine ⟨rfl, ?_, by rw [hdec], ?_, ?_, ?_⟩
          · show some (backN (2 * T + 3) a.node.val 1) = some (if (1 : ℕ) = 0 then 1 else 0)
            unfold backN; split_ifs <;> first | rfl | omega | simp_all
          · show T + 1 ≤ nbrN (2 * T + 3) a.node.val 1 + (t + 1)
            unfold nbrN; split_ifs <;> first | omega | (simp_all <;> omega) | simp_all
          · show nbrN (2 * T + 3) a.node.val 1 ≤ T + 1 + (t + 1)
            unfold nbrN; split_ifs <;> first | omega | (simp_all <;> omega) | simp_all
          · show (b.node - 1).val = (nbrN (2 * T + 3) a.node.val 1 + 2 * T + 2) % 3
            rw [Fin.sub_def]
            have h1 : ((1 : Fin 3) : ℕ) = 1 := rfl
            show (3 - 1 + b.node.val) % 3 = _
            unfold nbrN; split_ifs <;> first | omega | (simp_all <;> omega) | simp_all
      · rw [moveAgent_some_ge _ _ _ _ _ (show ¬ p < (pathCfg T).g.deg a.node by rw [hdegP]; exact hp),
          moveAgent_some_ge _ _ _ _ _ (show ¬ p < cycleCfg.g.deg b.node from hp)]
        exact ⟨rfl, rfl, by rw [hdec], by show T + 1 ≤ a.node.val + (t + 1); omega,
          by show a.node.val ≤ T + 1 + (t + 1); omega, hcyc⟩

/-! ## The impossibility -/

/-- **A lone agent that knows nothing cannot decide whether some node has degree one**: no
program decides the problem on every admitted instance, in a variant whose team admits one
agent and whose agents are told nothing about the graph or the team. -/
theorem lone_agent_fails (ax : DecideAxes) (hknow : ax.knowledge = .none)
    (hteam : ax.team = .unknown ∨ ax.team = .single) (alg : Problem → Program) :
    ¬ ∀ w, InstanceOk ax w → DSolves ax alg w := by
  intro hall
  have hok1 : ax.team.ok 1 := by rcases hteam with h | h <;> rw [h] <;> simp [Team.ok]
  have hK : ∀ c : Config, c.k = 1 → knowOf ax c = ⟨none, none, none⟩ := by
    intro c _
    have hnt : ax.team ≠ .known := by rcases hteam with h | h <;> rw [h] <;> decide
    simp [knowOf, hknow, hnt]
  set prog := alg leafProblem
  -- the cycle: a no-instance
  have hC := hall ⟨leafProblem, cycleCfg, fun _ => 0⟩
    ⟨cycleG_valid, cycleG_connected, hok1, fun i j _ => Subsingleton.elim i j⟩
  obtain ⟨-, -, -, hno⟩ := hC
  obtain ⟨i, T, hT⟩ := hno (by rintro ⟨v, hv⟩; have h2 : (2 : ℕ) = 1 := hv; omega)
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  -- the path: a yes-instance
  have hP := hall ⟨leafProblem, pathCfg T, fun _ => 0⟩
    ⟨pathG_valid (by omega), pathG_connected (by omega), hok1, fun i j _ => Subsingleton.elim i j⟩
  obtain ⟨-, -, hyes, -⟩ := hP
  have hleaf : HasLeaf (pathCfg T) := ⟨⟨0, by simp [pathCfg, pathG]⟩, by
    simp [pathCfg, pathG, degN]⟩
  have hsim := (simulation prog ⟨none, none, none⟩ T T le_rfl).2.2.1
  have hT' : (run prog ⟨none, none, none⟩ cycleCfg (fun _ => 0) T 0).dec = some false := by
    have := hT
    simp only [runOf, hK cycleCfg rfl] at this
    exact this
  have := hyes hleaf 0 T false (by
    simp only [runOf, hK (pathCfg T) rfl]
    rw [hsim, hT'])
  exact absurd this (by decide)

/-- **The model's goal is met**: one agent on the cycle decides the trivial problem (every
agent says yes in round `0`). -/
theorem trivial_decided (ax : DecideAxes) (hteam : ax.team.ok 1) :
    ∃ alg w, (assemble ax decidingGoal).admits alg w ∧ (assemble ax decidingGoal).Solves alg w := by
  let yes : Program := ⟨fun _ _ _ => 0, fun s _ => (s, none, some true)⟩
  refine ⟨fun _ => yes, ⟨trueProblem, cycleCfg, fun _ => 0⟩,
    ⟨cycleG_valid, cycleG_connected, hteam, fun i j _ => Subsingleton.elim i j⟩,
    ⟨cycleG_valid, cycleG_connected, hteam, fun i j _ => Subsingleton.elim i j⟩, ?_, ?_, ?_⟩
  · intro i; exact ⟨1, by simp [runOf, run, stepAll, moveAgent, yes]⟩
  · intro _ i t b h
    induction t with
    | zero => simp [runOf, run] at h
    | succ t ih =>
      simp only [runOf, run, stepAll, moveAgent, yes] at h ih
      revert h ih
      cases (run yes (knowOf ax cycleCfg) cycleCfg (fun _ => 0) t i).dec <;> simp
  · intro h; exact absurd trivial h

/-- The `Question` shape of the impossibility rows, from `lone_agent_fails`. -/
theorem question_of_lone (ax : DecideAxes) (hknow : ax.knowledge = .none)
    (hteam : ax.team = .unknown ∨ ax.team = .single) :
    Question (assemble ax decidingGoal) Bound.finite Bound.finite Bound.finite Bound.finite := by
  rintro ⟨alg, -, -, -, -, -, hall⟩
  exact lone_agent_fails ax hknow hteam alg hall

/-! ## The plain `Question` of the variants `base` and `single`

Until 18 Nov 2026 the generated rows `obligation_lb_Fraigniaud2017Decidability_{base,single}_0`
and `obligation_optimal_{memory,time}_{base,single}` were this plain `Question` (no algorithm
decides *every* problem), and this section proved them from `lone_agent_fails`.  Hub task 191
(APPROVAL #191 of 18 Nov 2026) restated those rows as `QuestionOnT` over the concrete model, on
the concrete problems `path` (and `tree`, `#nodes` for the time row) on simple graphs
(`Survey/DecidingAgents/Problems.lean`, table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`);
the restated rows are STATED ONLY.  The plain `Question` is kept here as a theorem over the
generated models: it is weaker than the paper, since its witness `leafProblem` ("some node has
degree one") is not the paper's `path`.

The generated `model_<variant>` is `assemble axes_<variant> familyGoal` with
`familyGoal = decidingGoal`; `axes_base` and `axes_single` have the knowledge `none` and the
team `unknown`, resp. `single`, by `rfl`. -/

open MobilityMatters.Survey.DecidingAgents.Models

/-- **[Fraigniaud2017Decidability], §2.2** (weak form): no algorithm, told nothing, decides every
problem (variant `base`). -/
theorem question_base :
    QuestionT model_base Bound.finite Bound.finite Bound.finite Bound.finite :=
  (QuestionT_finite_iff_Question _).2 (question_of_lone axes_base rfl (Or.inl rfl))

/-- **[Fraigniaud2017Decidability], §2.2** (weak form): no lone agent, told nothing, decides every
problem (variant `single`). -/
theorem question_single :
    QuestionT model_single Bound.finite Bound.finite Bound.finite Bound.finite :=
  (QuestionT_finite_iff_Question _).2 (question_of_lone axes_single rfl (Or.inr rfl))

/-- **Non-vacuity**: the goal of the generated models of `base` and `single` is met (one agent
decides the trivial problem). -/
theorem base_met : ∃ alg w, model_base.admits alg w ∧ model_base.Solves alg w :=
  trivial_decided axes_base (show 1 ≤ 1 from le_rfl)

/-- Non-vacuity for the variant `single`: the goal of `model_single` is met, since one agent on the cycle decides the trivial problem (via `trivial_decided` for `axes_single`, where `ax.team.ok 1` holds as `1 = 1`). -/
theorem single_met : ∃ alg w, model_single.admits alg w ∧ model_single.Solves alg w :=
  trivial_decided axes_single (show 1 = 1 from rfl)


/-! ## Equal-size graphs of Figure 1(c),(d)

Ports 0 and 1 follow an oriented six-cycle in the first graph, and two oriented
triangles in the second. Port 2 joins the two nodes numbered 0 and 3. -/

/-- The six-node graph of Figure 1(c): degree `3` at nodes `0` and `3` and `2` elsewhere; port `0` goes forward (`v + 1`), port `1` backward (`v - 1`), and any other port goes to `v + 3`, joining nodes `0` and `3`; the entry port is `1` for port `0`, `0` for port `1`, and `2` otherwise. -/
@[reducible] def hexG : PGraph where
  n := 6
  deg v := if v = 0 ∨ v = 3 then 3 else 2
  nbr v p := if p = 0 then v + 1 else if p = 1 then v - 1 else v + 3
  back _ p := if p = 0 then 1 else if p = 1 then 0 else 2

/-- The six-node graph of Figure 1(d): degree `3` at nodes `0` and `3` and `2` elsewhere; ports `0` and `1` follow the two oriented triangles `0 → 1 → 2 → 0` and `3 → 4 → 5 → 3`, and any other port goes to `v + 3`, joining nodes `0` and `3`; the entry port is `1` for port `0`, `0` for port `1`, and `2` otherwise. -/
@[reducible] def trianglesG : PGraph where
  n := 6
  deg v := if v = 0 ∨ v = 3 then 3 else 2
  nbr v p := if p = 0 then ![1, 2, 0, 4, 5, 3] v
    else if p = 1 then ![2, 0, 1, 5, 3, 4] v else v + 3
  back _ p := if p = 0 then 1 else if p = 1 then 0 else 2

/-- The graph `hexG` is a valid port graph: for every port `p` below the degree of a node `v`, the entry port `back v p` is below the degree of the neighbour, and it leads back to `v` with entry port `p`. -/
theorem hex_valid : hexG.Valid := by
  intro v p hp
  have hp3 : p < 3 := by dsimp [hexG] at hp; split_ifs at hp <;> omega
  fin_cases v <;> interval_cases p <;> first | decide | (simp_all [hexG])

/-- The graph `trianglesG` is a valid port graph: for every port `p` below the degree of a node `v`, the entry port `back v p` is below the degree of the neighbour, and it leads back to `v` with entry port `p`. -/
theorem triangles_valid : trianglesG.Valid := by
  intro v p hp
  have hp3 : p < 3 := by dsimp [trianglesG] at hp; split_ifs at hp <;> omega
  fin_cases v <;> interval_cases p <;> first | decide | (simp_all [trianglesG])

/-- The graph `hexG` is connected: it has a node (`0 < 6`), and every pair of nodes is joined by a reflexive-transitive chain of `Adj` steps, routed through node `0`. -/
theorem hex_connected : hexG.Connected := by
  refine ⟨by decide, ?_⟩
  intro v w
  have toZero : ∀ v : Fin 6, Relation.ReflTransGen hexG.Adj v 0 := by
    intro v
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact (Relation.ReflTransGen.single (show hexG.Adj (1 : Fin 6) (0 : Fin 6) from ⟨1, by decide, by decide⟩))
    · exact ((Relation.ReflTransGen.single (show hexG.Adj (2 : Fin 6) (3 : Fin 6) from ⟨0, by decide, by decide⟩)) |>.trans (Relation.ReflTransGen.single (show hexG.Adj (3 : Fin 6) (0 : Fin 6) from ⟨2, by decide, by decide⟩)))
    · exact (Relation.ReflTransGen.single (show hexG.Adj (3 : Fin 6) (0 : Fin 6) from ⟨2, by decide, by decide⟩))
    · exact ((Relation.ReflTransGen.single (show hexG.Adj (4 : Fin 6) (5 : Fin 6) from ⟨0, by decide, by decide⟩)) |>.trans (Relation.ReflTransGen.single (show hexG.Adj (5 : Fin 6) (0 : Fin 6) from ⟨0, by decide, by decide⟩)))
    · exact (Relation.ReflTransGen.single (show hexG.Adj (5 : Fin 6) (0 : Fin 6) from ⟨0, by decide, by decide⟩))
  have fromZero : ∀ w : Fin 6, Relation.ReflTransGen hexG.Adj 0 w := by
    intro w
    fin_cases w
    · exact Relation.ReflTransGen.refl
    · exact (Relation.ReflTransGen.single (show hexG.Adj (0 : Fin 6) (1 : Fin 6) from ⟨0, by decide, by decide⟩))
    · exact ((Relation.ReflTransGen.single (show hexG.Adj (0 : Fin 6) (1 : Fin 6) from ⟨0, by decide, by decide⟩)) |>.trans (Relation.ReflTransGen.single (show hexG.Adj (1 : Fin 6) (2 : Fin 6) from ⟨0, by decide, by decide⟩)))
    · exact (Relation.ReflTransGen.single (show hexG.Adj (0 : Fin 6) (3 : Fin 6) from ⟨2, by decide, by decide⟩))
    · exact ((Relation.ReflTransGen.single (show hexG.Adj (0 : Fin 6) (5 : Fin 6) from ⟨1, by decide, by decide⟩)) |>.trans (Relation.ReflTransGen.single (show hexG.Adj (5 : Fin 6) (4 : Fin 6) from ⟨1, by decide, by decide⟩)))
    · exact (Relation.ReflTransGen.single (show hexG.Adj (0 : Fin 6) (5 : Fin 6) from ⟨1, by decide, by decide⟩))
  exact (toZero v).trans (fromZero w)

/-- The graph `trianglesG` is connected: it has a node (`0 < 6`), and every pair of nodes is joined by a reflexive-transitive chain of `Adj` steps, routed through node `0`. -/
theorem triangles_connected : trianglesG.Connected := by
  refine ⟨by decide, ?_⟩
  intro v w
  have toZero : ∀ v : Fin 6, Relation.ReflTransGen trianglesG.Adj v 0 := by
    intro v
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact (Relation.ReflTransGen.single (show trianglesG.Adj (1 : Fin 6) (0 : Fin 6) from ⟨1, by decide, by decide⟩))
    · exact (Relation.ReflTransGen.single (show trianglesG.Adj (2 : Fin 6) (0 : Fin 6) from ⟨0, by decide, by decide⟩))
    · exact (Relation.ReflTransGen.single (show trianglesG.Adj (3 : Fin 6) (0 : Fin 6) from ⟨2, by decide, by decide⟩))
    · exact ((Relation.ReflTransGen.single (show trianglesG.Adj (4 : Fin 6) (3 : Fin 6) from ⟨1, by decide, by decide⟩)) |>.trans (Relation.ReflTransGen.single (show trianglesG.Adj (3 : Fin 6) (0 : Fin 6) from ⟨2, by decide, by decide⟩)))
    · exact ((Relation.ReflTransGen.single (show trianglesG.Adj (5 : Fin 6) (3 : Fin 6) from ⟨0, by decide, by decide⟩)) |>.trans (Relation.ReflTransGen.single (show trianglesG.Adj (3 : Fin 6) (0 : Fin 6) from ⟨2, by decide, by decide⟩)))
  have fromZero : ∀ w : Fin 6, Relation.ReflTransGen trianglesG.Adj 0 w := by
    intro w
    fin_cases w
    · exact Relation.ReflTransGen.refl
    · exact (Relation.ReflTransGen.single (show trianglesG.Adj (0 : Fin 6) (1 : Fin 6) from ⟨0, by decide, by decide⟩))
    · exact (Relation.ReflTransGen.single (show trianglesG.Adj (0 : Fin 6) (2 : Fin 6) from ⟨1, by decide, by decide⟩))
    · exact (Relation.ReflTransGen.single (show trianglesG.Adj (0 : Fin 6) (3 : Fin 6) from ⟨2, by decide, by decide⟩))
    · exact ((Relation.ReflTransGen.single (show trianglesG.Adj (0 : Fin 6) (3 : Fin 6) from ⟨2, by decide, by decide⟩)) |>.trans (Relation.ReflTransGen.single (show trianglesG.Adj (3 : Fin 6) (4 : Fin 6) from ⟨0, by decide, by decide⟩)))
    · exact ((Relation.ReflTransGen.single (show trianglesG.Adj (0 : Fin 6) (3 : Fin 6) from ⟨2, by decide, by decide⟩)) |>.trans (Relation.ReflTransGen.single (show trianglesG.Adj (3 : Fin 6) (5 : Fin 6) from ⟨1, by decide, by decide⟩)))
  exact (toZero v).trans (fromZero w)

/-- The configuration of one agent on `hexG`, starting at node `0`, with no input. -/
@[reducible] def hexCfg : Config := ⟨hexG, 1, fun _ => 0, fun _ => []⟩
@[reducible] def trianglesCfg : Config := ⟨trianglesG, 1, fun _ => 0, fun _ => []⟩

/-- Is there a closed three-step walk that always takes port 0? -/
def PortTriangle (c : Config) : Prop :=
  ∃ u v w, 0 < c.g.deg u ∧ 0 < c.g.deg v ∧ 0 < c.g.deg w ∧
    c.g.nbr u 0 = v ∧ c.g.nbr v 0 = w ∧ c.g.nbr w 0 = u

/-- The separating property is centrally decidable by finite search over triples. -/
instance portTriangleDecidable (c : Config) : Decidable (PortTriangle c) := by
  unfold PortTriangle
  infer_instance

/-- The problem whose predicate is `PortTriangle` (a closed three-step walk always taking port `0`): invariant under port-preserving isomorphisms, as shown by the `Problem` invariance proof. -/
def triangleProblem : Problem := ⟨PortTriangle, fun c c' ⟨iso⟩ => by
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, huv, hvw, hwu⟩
    refine ⟨iso.e u, iso.e v, iso.e w, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [iso.deg] using hu
    · simpa [iso.deg] using hv
    · simpa [iso.deg] using hw
    · rw [iso.nbr u 0 hu, huv]
    · rw [iso.nbr v 0 hv, hvw]
    · rw [iso.nbr w 0 hw, hwu]
  · rintro ⟨u, v, w, hu, hv, hw, huv, hvw, hwu⟩
    have du : 0 < c.g.deg (iso.e.symm u) := by rw [← iso.deg, Equiv.apply_symm_apply]; exact hu
    have dv : 0 < c.g.deg (iso.e.symm v) := by rw [← iso.deg, Equiv.apply_symm_apply]; exact hv
    have dw : 0 < c.g.deg (iso.e.symm w) := by rw [← iso.deg, Equiv.apply_symm_apply]; exact hw
    refine ⟨iso.e.symm u, iso.e.symm v, iso.e.symm w, du, dv, dw, ?_, ?_, ?_⟩
    · apply iso.e.injective; rw [← iso.nbr _ 0 du]; simpa using huv
    · apply iso.e.injective; rw [← iso.nbr _ 0 dv]; simpa using hvw
    · apply iso.e.injective; rw [← iso.nbr _ 0 dw]; simpa using hwu⟩

/-- `PortTriangle` holds for `trianglesCfg`, witnessed by `u = 0`, `v = 1`, `w = 2`: port `0` takes `0 → 1 → 2 → 0`, and all three degrees are positive. -/
theorem triangles_yes : PortTriangle trianglesCfg := by
  refine ⟨0, 1, 2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- `PortTriangle` does not hold for `hexCfg`: there is no closed three-step walk in `hexG` that always takes port `0`. -/
theorem hex_no : ¬ PortTriangle hexCfg := by
  rintro ⟨u, v, w, _, _, _, huv, hvw, hwu⟩
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    simp_all [hexCfg, hexG]

/-- Equal classes modulo three have the same view and their corresponding ports
lead to equal classes and report the same entry port. -/
theorem equal_size_local : ∀ u v : Fin 6, u.val % 3 = v.val % 3 →
    hexG.deg u = trianglesG.deg v ∧
    ∀ p, p < hexG.deg u → hexG.back u p = trianglesG.back v p ∧
      (hexG.nbr u p).val % 3 = (trianglesG.nbr v p).val % 3 := by
  have degrees : ∀ u v : Fin 6, u.val % 3 = v.val % 3 →
      hexG.deg u = trianglesG.deg v := by decide
  have steps : ∀ (u v : Fin 6) (p : Fin 3), u.val % 3 = v.val % 3 →
      p.val < hexG.deg u → hexG.back u p.val = trianglesG.back v p.val ∧
      (hexG.nbr u p.val).val % 3 = (trianglesG.nbr v p.val).val % 3 := by decide
  intro u v h
  refine ⟨degrees u v h, ?_⟩
  intro p hp
  have hp3 : p < 3 := by
    dsimp [hexG] at hp
    split_ifs at hp <;> omega
  exact steps u v ⟨p, hp3⟩ h hp

/-- A lone agent receives the same sequence of views and decisions for every round. -/
theorem equal_size_simulation (prog : Program) (K : Know) : ∀ t,
    (run prog K hexCfg (fun _ => 0) t 0).st =
      (run prog K trianglesCfg (fun _ => 0) t 0).st ∧
    (run prog K hexCfg (fun _ => 0) t 0).entry =
      (run prog K trianglesCfg (fun _ => 0) t 0).entry ∧
    (run prog K hexCfg (fun _ => 0) t 0).dec =
      (run prog K trianglesCfg (fun _ => 0) t 0).dec ∧
    (run prog K hexCfg (fun _ => 0) t 0).node.val % 3 =
      (run prog K trianglesCfg (fun _ => 0) t 0).node.val % 3 := by
  intro t
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨hst, hent, hdec, hnode⟩ := ih
    set a := run prog K hexCfg (fun _ => 0) t 0 with ha
    set b := run prog K trianglesCfg (fun _ => 0) t 0 with hb
    obtain ⟨hdeg, hnext⟩ := equal_size_local a.node b.node hnode
    have hA : run prog K hexCfg (fun _ => 0) (t + 1) 0 =
        moveAgent hexG a (prog.step a.st (viewOf hexCfg _ 0)).1
          (prog.step a.st (viewOf hexCfg _ 0)).2.1
          (prog.step a.st (viewOf hexCfg _ 0)).2.2 := rfl
    have hB : run prog K trianglesCfg (fun _ => 0) (t + 1) 0 =
        moveAgent trianglesG b (prog.step b.st (viewOf trianglesCfg _ 0)).1
          (prog.step b.st (viewOf trianglesCfg _ 0)).2.1
          (prog.step b.st (viewOf trianglesCfg _ 0)).2.2 := rfl
    rw [view_single _ rfl, ← ha, hdeg, hst, hent] at hA
    rw [view_single _ rfl, ← hb] at hB
    rw [hA, hB]
    generalize prog.step b.st ⟨trianglesG.deg b.node, b.entry, 0⟩ = r
    obtain ⟨st, mv, out⟩ := r
    rcases mv with _ | p
    · rw [moveAgent_none, moveAgent_none]
      exact ⟨rfl, rfl, by rw [hdec], hnode⟩
    · by_cases hp : p < hexG.deg a.node
      · have hp' : p < trianglesG.deg b.node := by rwa [← hdeg]
        obtain ⟨hback, hnbr⟩ := hnext p hp
        rw [moveAgent_some_lt _ _ _ _ _ hp, moveAgent_some_lt _ _ _ _ _ hp']
        exact ⟨rfl, by rw [hback], by rw [hdec], hnbr⟩
      · have hp' : ¬ p < trianglesG.deg b.node := by rwa [← hdeg]
        rw [moveAgent_some_ge _ _ _ _ _ hp, moveAgent_some_ge _ _ _ _ _ hp']
        exact ⟨rfl, rfl, by rw [hdec], hnode⟩

/-- A lone agent that knows only the number of nodes cannot decide every problem: with `hknow : ax.knowledge = .size` and `hteam : ax.team = .single`, no algorithm `alg` satisfies `DSolves ax alg w` for every instance `w` with `InstanceOk ax w`. The six-node graphs `hexG` and `trianglesG` both have size `6` and matching local views, but `triangleProblem` separates them (`hex_no` and `triangles_yes`). -/
theorem lone_size_fails (ax : DecideAxes) (hknow : ax.knowledge = .size)
    (hteam : ax.team = .single) (alg : Problem → Program) :
    ¬ ∀ w, InstanceOk ax w → DSolves ax alg w := by
  intro hall
  have hok : ax.team.ok 1 := by rw [hteam]; rfl
  have hK : ∀ c : Config, c.g.n = 6 → knowOf ax c = ⟨some 6, none, none⟩ := by
    intro c hc
    simp [knowOf, hknow, hteam, hc]
  set prog := alg triangleProblem
  have hC := hall ⟨triangleProblem, hexCfg, fun _ => 0⟩
    ⟨hex_valid, hex_connected, hok, fun i j _ => Subsingleton.elim i j⟩
  obtain ⟨-, -, -, hno⟩ := hC
  obtain ⟨i, T, hT⟩ := hno hex_no
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hP := hall ⟨triangleProblem, trianglesCfg, fun _ => 0⟩
    ⟨triangles_valid, triangles_connected, hok, fun i j _ => Subsingleton.elim i j⟩
  obtain ⟨-, -, hyes, -⟩ := hP
  have hsim := (equal_size_simulation prog ⟨some 6, none, none⟩ T).2.2.1
  have hT' : (run prog ⟨some 6, none, none⟩ hexCfg (fun _ => 0) T 0).dec = some false := by
    simpa only [runOf, hK hexCfg rfl] using hT
  have := hyes triangles_yes 0 T false (by
    simp only [runOf, hK trianglesCfg rfl]
    rw [← hsim, hT'])
  exact absurd this (by decide)

theorem question_of_lone_size (ax : DecideAxes) (hknow : ax.knowledge = .size)
    (hteam : ax.team = .single) :
    Question (assemble ax decidingGoal) Bound.finite Bound.finite Bound.finite Bound.finite := by
  rintro ⟨alg, -, -, -, -, -, hall⟩
  exact lone_size_fails ax hknow hteam alg hall

open MobilityMatters.Survey.DecidingAgents.Models

/-- **[Fraigniaud2017Decidability], Thm 4.3** (weak form): no lone agent that knows `n` decides
every problem (variant `single-size`).  The survey's rows of the variant are restated over
`isoProb H` on simple graphs (hub task 192, ruling of 18 Nov 2026, Q2) and are STATED ONLY; this
is the old plain-`Question` argument, with no claims row. -/
theorem question_single_size :
    QuestionT model_single_size Bound.finite Bound.finite Bound.finite Bound.finite :=
  (QuestionT_finite_iff_Question _).2 (question_of_lone_size axes_single_size rfl rfl)

theorem single_size_met : ∃ alg w, model_single_size.admits alg w ∧ model_single_size.Solves alg w :=
  trivial_decided axes_single_size (show 1 = 1 from rfl)


/-! ## A check of localisation with a map

An oriented eight-cycle has port 2 added as the matching 02, 14, 36, 57.
Every node has the same infinite port view, but a two-step port-0 walk from 0
reaches its port-2 neighbour, whereas the corresponding walk from 1 does not.
This graph is simple; the map provided in the two runs is literally the same.
-/

@[reducible] def mapCheckG : PGraph where
  n := 8
  deg _ := 3
  nbr v p := if p = 0 then v + 1 else if p = 1 then v - 1
    else ![2, 4, 0, 6, 1, 7, 3, 5] v
  back _ p := if p = 0 then 1 else if p = 1 then 0 else 2

theorem mapCheck_valid : mapCheckG.Valid := by
  intro v p hp
  have hp3 : p < 3 := hp
  fin_cases v <;> interval_cases p <;> decide

/-- No loops or parallel edges: distinct ports at a node have distinct neighbours. -/
theorem mapCheck_simple :
    (∀ (v : Fin 8) (p : Fin 3), mapCheckG.nbr v p.val ≠ v) ∧
    (∀ (v : Fin 8) (p q : Fin 3), p ≠ q →
      mapCheckG.nbr v p.val ≠ mapCheckG.nbr v q.val) := by
  decide

theorem mapCheck_connected : mapCheckG.Connected := by
  refine ⟨by decide, ?_⟩
  have step : ∀ v : Fin 8, Relation.ReflTransGen mapCheckG.Adj v (v + 1) := fun v =>
    Relation.ReflTransGen.single ⟨0, by simp [mapCheckG], by simp [mapCheckG]⟩
  have hw : ∀ v w : Fin 8, w = v ∨ w = v + 1 ∨ w = v + 1 + 1 ∨
      w = v + 1 + 1 + 1 ∨ w = v + 1 + 1 + 1 + 1 ∨
      w = v + 1 + 1 + 1 + 1 + 1 ∨ w = v + 1 + 1 + 1 + 1 + 1 + 1 ∨
      w = v + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by decide
  intro v w
  rcases hw v w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact step v
  · exact (step v).trans (step (v + 1))
  · exact ((step v).trans (step (v + 1))).trans (step (v + 1 + 1))
  · exact (((step v).trans (step (v + 1))).trans (step (v + 1 + 1))).trans (step (v + 1 + 1 + 1))
  · exact ((((step v).trans (step (v + 1))).trans (step (v + 1 + 1))).trans (step (v + 1 + 1 + 1))).trans (step (v + 1 + 1 + 1 + 1))
  · exact (((((step v).trans (step (v + 1))).trans (step (v + 1 + 1))).trans (step (v + 1 + 1 + 1))).trans (step (v + 1 + 1 + 1 + 1))).trans (step (v + 1 + 1 + 1 + 1 + 1))
  · exact ((((((step v).trans (step (v + 1))).trans (step (v + 1 + 1))).trans (step (v + 1 + 1 + 1))).trans (step (v + 1 + 1 + 1 + 1))).trans (step (v + 1 + 1 + 1 + 1 + 1))).trans (step (v + 1 + 1 + 1 + 1 + 1 + 1))

@[reducible] def mapCheckCfg (v : Fin 8) : Config := ⟨mapCheckG, 1, fun _ => v, fun _ => []⟩

/-- A decidable rooted property, preserved by port-preserving isomorphisms. -/
def RootPortChord (c : Config) : Prop := ∃ i : Fin c.k,
  2 < c.g.deg (c.start i) ∧ 0 < c.g.deg (c.g.nbr (c.start i) 0) ∧
  c.g.nbr (c.start i) 2 = c.g.nbr (c.g.nbr (c.start i) 0) 0

instance rootPortChordDecidable (c : Config) : Decidable (RootPortChord c) := by
  unfold RootPortChord
  infer_instance

theorem rootPortChord_iso (c c' : Config) (iso : Config.Iso c c') :
    RootPortChord c ↔ RootPortChord c' := by
  have transfer : ∀ (i : Fin c.k),
      (2 < c.g.deg (c.start i) ∧ 0 < c.g.deg (c.g.nbr (c.start i) 0) ∧
       c.g.nbr (c.start i) 2 = c.g.nbr (c.g.nbr (c.start i) 0) 0) ↔
      (2 < c'.g.deg (c'.start (iso.σ i)) ∧
       0 < c'.g.deg (c'.g.nbr (c'.start (iso.σ i)) 0) ∧
       c'.g.nbr (c'.start (iso.σ i)) 2 =
         c'.g.nbr (c'.g.nbr (c'.start (iso.σ i)) 0) 0) := by
    intro i
    rw [iso.start i, iso.deg]
    by_cases h : 2 < c.g.deg (c.start i)
    · have h0 : 0 < c.g.deg (c.start i) := by omega
      rw [iso.nbr _ 0 h0, iso.deg, iso.nbr _ 2 h]
      by_cases h1 : 0 < c.g.deg (c.g.nbr (c.start i) 0)
      · rw [iso.nbr _ 0 h1]
        simp only [h, h1, true_and]
        exact ⟨fun he => congrArg iso.e he, fun he => iso.e.injective he⟩
      · simp [h1]
    · simp [h]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨iso.σ i, (transfer i).mp hi⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := iso.σ.surjective i
    exact ⟨j, (transfer j).mpr hi⟩

def rootChordProblem : Problem := ⟨RootPortChord, fun c c' ⟨iso⟩ => rootPortChord_iso c c' iso⟩

theorem mapCheck_yes : RootPortChord (mapCheckCfg 0) := by
  exact ⟨0, by decide, by decide, by decide⟩

theorem mapCheck_no : ¬ RootPortChord (mapCheckCfg 1) := by
  rintro ⟨i, _, _, h⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst i
  revert h
  decide

/-- The starts cannot be related by a port-preserving automorphism. -/
theorem mapCheck_not_iso : ¬ Nonempty (Config.Iso (mapCheckCfg 0) (mapCheckCfg 1)) := by
  rintro ⟨iso⟩
  exact mapCheck_no ((rootPortChord_iso _ _ iso).mp mapCheck_yes)

/-- On this graph every port reports the same entry port at every node. -/
theorem mapCheck_back (u v : Fin 8) (p : ℕ) : mapCheckG.back u p = mapCheckG.back v p := rfl

/-- Identical knowledge and input give identical complete observations and decisions,
although the agents may occupy different nodes. -/
theorem mapCheck_simulation (prog : Program) (K : Know) : ∀ t,
    (run prog K (mapCheckCfg 0) (fun _ => 0) t 0).st =
      (run prog K (mapCheckCfg 1) (fun _ => 0) t 0).st ∧
    (run prog K (mapCheckCfg 0) (fun _ => 0) t 0).entry =
      (run prog K (mapCheckCfg 1) (fun _ => 0) t 0).entry ∧
    (run prog K (mapCheckCfg 0) (fun _ => 0) t 0).dec =
      (run prog K (mapCheckCfg 1) (fun _ => 0) t 0).dec := by
  intro t
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨hst, hent, hdec⟩ := ih
    set a := run prog K (mapCheckCfg 0) (fun _ => 0) t 0 with ha
    set b := run prog K (mapCheckCfg 1) (fun _ => 0) t 0 with hb
    have hA : run prog K (mapCheckCfg 0) (fun _ => 0) (t + 1) 0 =
        moveAgent mapCheckG a (prog.step a.st (viewOf (mapCheckCfg 0) _ 0)).1
          (prog.step a.st (viewOf (mapCheckCfg 0) _ 0)).2.1
          (prog.step a.st (viewOf (mapCheckCfg 0) _ 0)).2.2 := rfl
    have hB : run prog K (mapCheckCfg 1) (fun _ => 0) (t + 1) 0 =
        moveAgent mapCheckG b (prog.step b.st (viewOf (mapCheckCfg 1) _ 0)).1
          (prog.step b.st (viewOf (mapCheckCfg 1) _ 0)).2.1
          (prog.step b.st (viewOf (mapCheckCfg 1) _ 0)).2.2 := rfl
    rw [view_single _ rfl, ← ha, hst, hent] at hA
    rw [view_single _ rfl, ← hb] at hB
    rw [hA, hB]
    generalize prog.step b.st ⟨3, b.entry, 0⟩ = r
    obtain ⟨st, mv, out⟩ := r
    rcases mv with _ | p
    · rw [moveAgent_none, moveAgent_none]
      exact ⟨rfl, rfl, by rw [hdec]⟩
    · by_cases hp : p < 3
      · rw [moveAgent_some_lt _ _ _ _ _ hp, moveAgent_some_lt _ _ _ _ _ hp]
        exact ⟨rfl, rfl, by rw [hdec]⟩
      · rw [moveAgent_some_ge _ _ _ _ _ hp, moveAgent_some_ge _ _ _ _ _ hp]
        exact ⟨rfl, rfl, by rw [hdec]⟩

/-- Diagnostic: the generated model admits these two starts for every program. -/
theorem mapCheck_admitted (alg : Problem → Program) (v : Fin 8) :
    model_single_map.admits alg ⟨rootChordProblem, mapCheckCfg v, fun _ => 0⟩ := by
  exact ⟨mapCheck_valid, mapCheck_connected, rfl, fun i j _ => Subsingleton.elim i j⟩

/-- Diagnostic: the survey's localisation assertion fails for the admitted simple graph. -/
theorem mapCheck_no_uniform_decision (alg : Problem → Program) :
    ¬ ∀ w, model_single_map.admits alg w → model_single_map.Solves alg w := by
  intro hall
  have hn := hall ⟨rootChordProblem, mapCheckCfg 1, fun _ => 0⟩ (mapCheck_admitted alg 1)
  obtain ⟨_, _, _, hno⟩ := hn
  obtain ⟨i, T, hT⟩ := hno mapCheck_no
  have hi : i = 0 := Subsingleton.elim i 0
  subst i
  have hy := hall ⟨rootChordProblem, mapCheckCfg 0, fun _ => 0⟩ (mapCheck_admitted alg 0)
  obtain ⟨_, _, hyes, _⟩ := hy
  have hsim := (mapCheck_simulation (alg rootChordProblem) ⟨none, some mapCheckG, none⟩ T).2.2
  have hT' : (run (alg rootChordProblem) ⟨none, some mapCheckG, none⟩
      (mapCheckCfg 1) (fun _ => 0) T 0).dec = some false := by
    simpa [runOf, knowOf, axes_single_map] using hT
  have : false = true := hyes mapCheck_yes 0 T false (by
    change (run (alg rootChordProblem) ⟨none, some mapCheckG, none⟩
      (mapCheckCfg 0) (fun _ => 0) T 0).dec = some false
    rw [hsim, hT'])
  contradiction


end MobilityMatters.Survey.DecidingAgents.Proofs
