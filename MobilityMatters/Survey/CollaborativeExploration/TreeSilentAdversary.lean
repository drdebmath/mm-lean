module

public import MobilityMatters.Survey.CollaborativeExploration.TreeSilentIndistinguishability

@[expose] public section

/-! Isolated runs and the finite adversary for count-blind tree exploration. -/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeSilentAdversary

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition
open MobilityMatters.Survey.CollaborativeExploration.Models

/-- The local state of program `u` at degree bound `D` over node type `V`: a pair of the node together with its light memory and the program control state in `Fin u.states`. -/
abbrev Local (u : GraphUniformProgram) (D : ℕ) (V : Type) :=
  (V × u.Mem D) × Fin u.states

/-- Transport a local state `x` along a node map `f`, applying `f` to its node and leaving its
memory and control state unchanged. -/
def mapLocal {u : GraphUniformProgram} {D : ℕ} {V V' : Type}
    (f : V → V') (x : Local u D V) : Local u D V' :=
  ((f x.1.1, x.1.2), x.2)

/-- One step of an isolated run in port graph `G` with visible labels `lab`. The view built
from `x` uses its memory entry, the degree and reverse-port data of its node, zero values for
the remaining view fields, and `lab` at its node. The program's output updates the control
state and the light (preserving the previous light's label); `stay` and `terminate` keep the
agent at its node, while `leave p` moves it to `G.nbr` at port `p` when `p` is a valid port
of the node, and keeps it there otherwise (the engine's reading of an invalid port; it also
shows an invalid port as its own arrival port). -/
def soloStep {u : GraphUniformProgram} {D : ℕ} {V : Type}
    (G : PortGraph V D) (lab : V → Option ℕ) (x : Local u D V) : Local u D V :=
  let v : GraphUniformView (u.Mem D) (Fin D) ℕ ℕ :=
    ⟨x.1.2.mem.entry, G.degree x.1.1,
      fun p => if p.val < G.degree x.1.1 then G.rev x.1.1 p else p, x.1.2, 0, 0, 0, lab x.1.1⟩
  let out := u.compute D x.2 v
  let light := {out.2.1 with label := x.1.2.label}
  let pos := match out.2.2 with
    | .stay => x.1.1
    | .terminate => x.1.1
    | .leave p => if p.val < G.degree x.1.1 then G.nbr x.1.1 p else x.1.1
  ((pos, light), out.1)

/-- The isolated run in `G` with visible labels `lab`, starting at `root` with initial light
label `label`. Time `0` is the initial light (with that label) and the initial control state;
each later time applies one `soloStep`. -/
def soloRun {u : GraphUniformProgram} {D : ℕ} {V : Type}
    (G : PortGraph V D) (lab : V → Option ℕ) (root : V) (label : ℕ) : ℕ → Local u D V
  | 0 => ((root, {u.initLight D with label := some label}), u.init)
  | t+1 => soloStep G lab (soloRun G lab root label t)

/-- `soloStep` commutes with `mapLocal f` when, at the node `x.1.1`, `f` preserves degree
(`hd`), reverse-port data (`hr`), neighbours at every port (`hn`), and visible labels (`hl`).
The conclusion is that stepping before transporting equals transporting before stepping. -/
theorem soloStep_transport {u : GraphUniformProgram} {D : ℕ}
    {V V' : Type} (G : PortGraph V D) (G' : PortGraph V' D)
    (lab : V → Option ℕ) (lab' : V' → Option ℕ)
    (f : V → V') (x : Local u D V)
    (hd : G.degree x.1.1 = G'.degree (f x.1.1))
    (hr : G.rev x.1.1 = G'.rev (f x.1.1))
    (hn : ∀ p, f (G.nbr x.1.1 p) = G'.nbr (f x.1.1) p)
    (hl : lab' (f x.1.1) = lab x.1.1) :
    mapLocal f (soloStep G lab x) = soloStep G' lab' (mapLocal f x) := by
  have hv : (⟨x.1.2.mem.entry, G.degree x.1.1,
      fun p => if p.val < G.degree x.1.1 then G.rev x.1.1 p else p, x.1.2, 0, 0, 0, lab x.1.1⟩ :
        GraphUniformView (u.Mem D) (Fin D) ℕ ℕ) =
      ⟨x.1.2.mem.entry, G'.degree (f x.1.1),
      fun p => if p.val < G'.degree (f x.1.1) then G'.rev (f x.1.1) p else p, x.1.2, 0, 0, 0,
        lab' (f x.1.1)⟩ := by
    rw [hd, hr, hl]
  unfold soloStep mapLocal
  dsimp only
  rw [hv]
  generalize u.compute D x.2 ⟨x.1.2.mem.entry, G'.degree (f x.1.1),
      fun p => if p.val < G'.degree (f x.1.1) then G'.rev (f x.1.1) p else p, x.1.2, 0, 0, 0,
        lab' (f x.1.1)⟩ = out
  obtain ⟨s, l, a⟩ := out
  cases a with
  | stay => rfl
  | terminate => rfl
  | leave p =>
    show ((f (if p.val < G.degree x.1.1 then G.nbr x.1.1 p else x.1.1), _), _) =
      ((if p.val < G'.degree (f x.1.1) then G'.nbr (f x.1.1) p else f x.1.1, _), _)
    by_cases hp : p.val < G.degree x.1.1
    · rw [ite_eq_left hp, ite_eq_left (hd ▸ hp), hn]
    · rw [ite_eq_right hp, ite_eq_right (hd ▸ hp)]

/-- The isolated runs in `G` and `G'` correspond under the embedding `f` up to time `t`, provided
`f` preserves degree (`hd`), reverse-port data (`hr`), neighbours (`hn`), and visible labels
(`hl`) at every node other than the distinguished node `z`, and the run in `G'` starting at
`f root` has not reached `f z` at any earlier time `r < t` (`havoid`). Then transporting the
`G`-run at time `t` gives the `G'`-run at time `t`. -/
theorem soloRun_eq_until {u : GraphUniformProgram} {D : ℕ}
    {V V' : Type} (G : PortGraph V D) (G' : PortGraph V' D)
    (lab : V → Option ℕ) (lab' : V' → Option ℕ)
    (f : V ↪ V') (root z : V) (label t : ℕ)
    (hd : ∀ v, v ≠ z → G.degree v = G'.degree (f v))
    (hr : ∀ v, v ≠ z → G.rev v = G'.rev (f v))
    (hn : ∀ v, v ≠ z → ∀ p, f (G.nbr v p) = G'.nbr (f v) p)
    (hl : ∀ v, v ≠ z → lab' (f v) = lab v)
    (havoid : ∀ r < t, (soloRun (u := u) G' lab' (f root) label r).1.1 ≠ f z) :
    mapLocal f (soloRun (u := u) G lab root label t) =
      soloRun G' lab' (f root) label t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := ih (fun r h => havoid r (Nat.lt_succ_of_lt h))
    have hz : (soloRun (u := u) G lab root label t).1.1 ≠ z := by
      intro h
      apply havoid t (Nat.lt_succ_self t)
      have hp := congrArg (fun x : Local u D V' => x.1.1) he
      simpa [mapLocal, h] using hp.symm
    change mapLocal f (soloStep G lab (soloRun G lab root label t)) =
      soloStep G' lab' (soloRun G' lab' (f root) label t)
    rw [← he]
    exact soloStep_transport G G' lab lab' f _ (hd _ hz) (hr _ hz) (hn _ hz) (hl _ hz)

/-- The graph-agent axes of the tree-silent variant, abbreviated as `axes_tree_silent`. -/
abbrev ax : GraphAgentAxes := axes_tree_silent

/-- The canonical execution of program `u` on instance `w`: the graph-agent execution from the
goal's initial configuration for `u.runProgram w.team` (using `Nat.max_eq_right w.hteam` for the
team size), relaxed to the execution type for `u.runAlgorithm w.team`. -/
noncomputable def canonical (u : GraphUniformProgram) (w : GraphAgentInstance) :
    GraphAgentExecution (u.runAlgorithm w.team) w :=
  (graphAgentExecution w (u.runProgram w.team)
    ((partsOf ax collaborativeExplorationGoal).initialConf w (u.runProgram w.team)
      (Nat.max_eq_right w.hteam))).toRelaxed

/-- The canonical execution satisfies the tree-silent goal's timing predicate, starts at the
goal's initial configuration for `u.runProgram w.team`, is an admissible execution (`execOk`),
and has delay `0`. -/
theorem canonical_admitted (u : GraphUniformProgram) (w : GraphAgentInstance) :
    (partsOf ax collaborativeExplorationGoal).timing.predicate (canonical u w).sched ∧
    (canonical u w).conf 0 =
      (partsOf ax collaborativeExplorationGoal).initialConf w (u.runProgram w.team)
      (Nat.max_eq_right w.hteam) ∧
    (partsOf ax collaborativeExplorationGoal).execOk ax w (Nat.max_eq_right w.hteam)
      (canonical u w) ∧
    execDelay (canonical u w) = 0 := by
  have hf : IsFSync (canonical u w).sched := by intro t; rfl
  refine ⟨hf, rfl, ?_, execDelay_of_FSync _ hf⟩
  refine ⟨Common.Execution.noFaults _, ?_, ?_, ?_⟩
  · intro _ t v; rfl
  · intro _; rfl
  · intro h
    exact ((by decide : ¬ (goalOf collaborativeExplorationGoal).isBlackHole) h).elim

/-- For a count-blind program `u`, agent `i` of the canonical execution is in the isolated run
`soloRun` at time `t`: starting at `w.start` for that agent with its label `w.labels`, and
seeing a node's label exactly when `w.labelsVisible` holds. The hypothesis `hu` says the
program's computation depends only on the local view, as used in the proof. -/
theorem canonical_eq_solo {u : GraphUniformProgram} (hu : CountBlind u)
    (w : GraphAgentInstance) (t : ℕ)
    (i : Fin (u.runProgram w.team).agents) :
    let h : (u.runProgram w.team).agents = w.team := Nat.max_eq_right w.hteam
    (canonical u w).conf t i =
      soloRun w.G (fun v => if w.labelsVisible then some (w.nodeLabel v) else none)
        (w.start (Fin.cast h i)) (w.labels (Fin.cast h i)) t := by
  dsimp only
  induction t with
  | zero => rfl
  | succ t ih =>
    change graphAgentRound w (u.runProgram w.team)
      (graphAgentRun w (u.runProgram w.team)
        ((partsOf ax collaborativeExplorationGoal).initialConf w (u.runProgram w.team)
      (Nat.max_eq_right w.hteam)) t) i = _
    let c := graphAgentRun w (u.runProgram w.team)
      ((partsOf ax collaborativeExplorationGoal).initialConf w (u.runProgram w.team)
      (Nat.max_eq_right w.hteam)) t
    let v := collapseView ((graphAgentSystem w (u.runProgram w.team)).look
      ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i)
    let sv : GraphUniformView (u.Mem w.D) (Fin w.D) ℕ ℕ :=
      ⟨(c i).1.2.mem.entry, w.G.degree (c i).1.1,
        fun p => if p.val < w.G.degree (c i).1.1 then w.G.rev (c i).1.1 p else p,
       (c i).1.2, 0, 0, 0,
       (fun v => if w.labelsVisible then some (w.nodeLabel v) else none) (c i).1.1⟩
    have hc : u.compute w.D (c i).2 v = u.compute w.D (c i).2 sv := by
      apply TreeSilentIndistinguishability.compute_eq_of_localView hu
      all_goals rfl
    change graphAgentRound w (u.runProgram w.team) c i = _
    change graphAgentRound w (u.runProgram w.team) c i = soloStep w.G _ (soloRun w.G _ _ _ t)
    rw [← ih]
    change graphAgentRound w (u.runProgram w.team) c i =
      soloStep w.G (fun v => if w.labelsVisible then some (w.nodeLabel v) else none) (c i)
    have hfixed : ((u.runProgram w.team).toAlgorithm w).compute (c i).2
        ((graphAgentSystem w (u.runProgram w.team)).look
          ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i) =
        (let out := u.compute w.D (c i).2 sv;
         (out.1, {out.2.1 with label := (c i).1.2.label}, out.2.2)) := by
      change (let out := u.compute w.D (c i).2 v;
         (out.1, {out.2.1 with label := v.own.label}, out.2.2)) = _
      rw [hc]
      rfl
    change Common.step (graphAgentSystem w (u.runProgram w.team))
      ((u.runProgram w.team).toAlgorithm w) Set.univ ⟨fun _ => 0, ()⟩ c i = _
    simp only [Common.step, Set.mem_univ, ↓reduceIte]
    rw [hfixed]
    simp only [soloStep, graphAgentSystem, labelledAgentSystem]
    dsimp [sv]
    split <;> simp_all <;> rfl

/-! The finite carrier of the hard instance. -/

/-- The parameter `k` of the hard instance of size `s`: `4 * s + 1`. -/
def k (s : ℕ) : ℕ := 4 * s + 1
/-- The parameter `m` of the hard instance of size `s`: `4 * s`, the length of a word. -/
def m (s : ℕ) : ℕ := 4 * s
/-- The parameter `b` of the hard instance of size `s`: one more than `k s`, the number of
choices at each word position. -/
def b (s : ℕ) : ℕ := k s + 1
/-- The parameter `q` of the hard instance of size `s`: `2 * s + 1`. -/
def q (s : ℕ) : ℕ := 2 * s + 1
/-- The deadline for the hard instance of size `s`: `k s * s - 1`, where `k s = 4 * s + 1` is the branching parameter of the instance. -/
def deadline (s : ℕ) : ℕ := k s * s - 1

/-- A choice at one word position of the hard instance of size `s`: an element of `Fin (b s)`. -/
abbrev Choice (s : ℕ) := Fin (b s)
/-- A word of the hard instance of size `s`: a function assigning a `Choice s` to each of the `m s` word positions. -/
abbrev Word (s : ℕ) := Fin (m s) → Choice s
/-- A node of the hard instance of size `s`: the root (`Unit`), a word node pairing a position in `Fin (m s)` with a `Choice s`, or a final node in `Fin (k s)`. -/
abbrev Node (s : ℕ) := Unit ⊕ ((Fin (m s) × Choice s) ⊕ Fin (k s))

/-- The root of the hard instance of size `s`: the `Unit` summand of `Node s`. -/
def root (s : ℕ) : Node s := Sum.inl ()

/-- The node preceding position `j` on the main path determined by the word `σ`: the root when `j = 0`, and otherwise the word node at position `j - 1` with choice `σ (j - 1)`. -/
def mainBefore (s : ℕ) (σ : Word s) (j : Fin (m s)) : Node s :=
  if h : j.val = 0 then root s
  else Sum.inr (Sum.inl (⟨j.val - 1, by omega⟩, σ ⟨j.val - 1, by omega⟩))

/-- The node at position `j` on the main path determined by the word `σ`: the word node `(j, σ j)`. -/
def mainAfter (s : ℕ) (σ : Word s) (j : Fin (m s)) : Node s :=
  Sum.inr (Sum.inl (j, σ j))

/-- The last node on the main path determined by the word `σ`, at word position `m s - 1`. The hypothesis `1 ≤ s` ensures this position is a valid index of `Fin (m s)`. -/
def lastMain (s : ℕ) (σ : Word s) (hs : 1 ≤ s) : Node s :=
  mainAfter s σ ⟨m s - 1, by simp [m]; omega⟩

/-- The number of nodes of the hard instance of size `s` is `k s ^ 2 + k s`: one root, `m s * b s` word nodes, and `k s` final nodes, with `m s = 4 * s`, `b s = k s + 1` and `k s = 4 * s + 1`. -/
theorem node_card (s : ℕ) : Fintype.card (Node s) = k s ^ 2 + k s := by
  change Fintype.card (Unit ⊕ ((Fin (m s) × Fin (b s)) ⊕ Fin (k s))) = _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]
  simp only [Fintype.card_unit, Fintype.card_fin]
  simp only [k, m, b]
  ring

/-- The unique candidate parent of each non-root node. -/
def parent (s : ℕ) (σ : Word s) (hs : 1 ≤ s) : Node s → Node s
  | .inl _ => root s
  | .inr (.inl (j, _)) => mainBefore s σ j
  | .inr (.inr _) => lastMain s σ hs

/-- The depth of a node in the hard instance: `0` for the root, `j + 1` for a word node at position `j`, and `m s + 1` for a final node. -/
def level (s : ℕ) : Node s → ℕ
  | .inl _ => 0
  | .inr (.inl (j, _)) => j.val + 1
  | .inr (.inr _) => m s + 1

/-- The node preceding position `j` on the main path determined by `σ` has level `j`: the root has level `0`, and the word node at position `j - 1` has level `(j - 1) + 1`. -/
theorem level_mainBefore (s : ℕ) (σ : Word s) (j : Fin (m s)) :
    level s (mainBefore s σ j) = j.val := by
  unfold mainBefore
  split
  · simp_all [level, root]
  · simp only [level]
    omega

/-- For `1 ≤ s` and a non-root node `v`, the candidate parent of `v` under the word `σ` lies at a strictly smaller level than `v`: a word node moves to its predecessor on the main path, and a final node moves to the last main-path node. -/
theorem level_parent_lt (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (v : Node s) (hv : v ≠ root s) : level s (parent s σ hs v) < level s v := by
  rcases v with a | (⟨j, c⟩ | l)
  · cases a; exact (hv rfl).elim
  · change level s (mainBefore s σ j) < j.val + 1
    rw [level_mainBefore]
    omega
  · simp only [parent, lastMain, mainAfter, level]
    have hm : 0 < m s := by simp [m]; omega
    omega

/-- The intended undirected parent graph of the hard instance. -/
def parentGraph (s : ℕ) (σ : Word s) (hs : 1 ≤ s) : SimpleGraph (Node s) where
  Adj v w := (v ≠ root s ∧ parent s σ hs v = w) ∨
    (w ≠ root s ∧ parent s σ hs w = v)
  symm := ⟨by intro v w h; exact h.symm⟩
  loopless := ⟨by
    intro v h
    rcases h with h | h
    all_goals have hl := level_parent_lt s σ hs v h.1
    all_goals rw [h.2] at hl
    all_goals omega⟩

/-- Every node `v` of the hard instance reaches the root in the parent graph for the word `σ` (with `1 ≤ s`), by repeatedly moving to the candidate parent, which strictly decreases the level. -/
theorem reaches_root (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (v : Node s) :
    (parentGraph s σ hs).Reachable v (root s) := by
  induction hv : level s v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hroot : v = root s
    · subst v; exact SimpleGraph.Reachable.rfl
    · have hadj : (parentGraph s σ hs).Adj v (parent s σ hs v) :=
        Or.inl ⟨hroot, rfl⟩
      exact hadj.reachable.trans (ih _ (by simpa [hv] using level_parent_lt s σ hs v hroot) _ rfl)

/-- The parent graph for the word `σ` (with `1 ≤ s`) is connected: every node reaches the root, so `root s` witnesses connectedness. -/
theorem parentGraph_connected (s : ℕ) (σ : Word s) (hs : 1 ≤ s) :
    (parentGraph s σ hs).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  exact ⟨root s, fun w => (reaches_root s σ hs w).symm⟩

/-- The edge of the parent graph joining a non-root node `v` to its candidate parent under the word `σ` (with `1 ≤ s`), packaged as an element of the edge set. -/
noncomputable def parentEdge (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (v : {v : Node s // v ≠ root s}) : (parentGraph s σ hs).edgeSet :=
  ⟨s(v.1, parent s σ hs v.1), (SimpleGraph.mem_edgeSet _).2 (Or.inl ⟨v.2, rfl⟩)⟩

/-- The edge map `parentEdge s σ hs`, sending each non-root node `v` to the undirected edge joining `v` to its candidate parent `parent s σ hs v`, is a bijection onto the edge set of `parentGraph s σ hs` (for `1 ≤ s`). Injectivity uses that a parent has strictly smaller `level`, so an edge cannot be read in both directions; surjectivity uses that every parent-graph edge joins some non-root node to its candidate parent. -/
theorem parentEdge_bijective (s : ℕ) (σ : Word s) (hs : 1 ≤ s) :
    Function.Bijective (parentEdge s σ hs) := by
  constructor
  · intro v w h
    have he : s(v.1, parent s σ hs v.1) = s(w.1, parent s σ hs w.1) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp he with ⟨hvw, _⟩ | ⟨hvp, hpw⟩
    · exact Subtype.ext hvw
    · have hv := level_parent_lt s σ hs v.1 v.2
      have hw := level_parent_lt s σ hs w.1 w.2
      rw [hpw, hvp] at hv
      omega
  · intro e
    rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ v w =>
      have ha : (parentGraph s σ hs).Adj v w := (SimpleGraph.mem_edgeSet _).1 he
      rcases ha with ⟨hv, hp⟩ | ⟨hw, hp⟩
      · refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
        change s(v, parent s σ hs v) = s(v, w)
        rw [hp]
      · refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
        change s(w, parent s σ hs w) = s(v, w)
        rw [hp, Sym2.eq_swap]

/-- For `1 ≤ s`, `parentGraph s σ hs` is a tree: it is connected (`parentGraph_connected`), and its number of edges equals the number of non-root nodes, which is one less than the number of nodes, by the bijection `parentEdge_bijective`. -/
theorem parentGraph_isTree (s : ℕ) (σ : Word s) (hs : 1 ≤ s) :
    (parentGraph s σ hs).IsTree := by
  classical
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨parentGraph_connected s σ hs, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let E := Equiv.ofBijective (parentEdge s σ hs) (parentEdge_bijective s σ hs)
  rw [← Fintype.card_congr E]
  have hc := Fintype.card_subtype_compl (fun v : Node s => v = root s)
  have hone : Fintype.card {v : Node s // v = root s} = 1 := by
    letI : Unique {v : Node s // v = root s} := ⟨⟨root s, rfl⟩, fun ⟨v, hv⟩ => Subtype.ext hv⟩
    exact Fintype.card_unique
  rw [hone] at hc
  rw [hc]
  have hpos : 0 < Fintype.card (Node s) := Fintype.card_pos
  omega

/-- Degree of the intended port graph. -/
def hardDegree (s : ℕ) (σ : Word s) : Node s → ℕ
  | .inl _ => b s
  | .inr (.inl (j, c)) =>
      if c = σ j then if j.val + 1 < m s then b s + 1 else k s + 1 else 1
  | .inr (.inr _) => 1

/-- The neighbour reached from node `v` through port `p` in the intended port graph of the hard instance (for `1 ≤ s`). For a valid port, `p.val < hardDegree s σ v`: from the root, port `p` goes to the word node `(0, p.val)`; from a word node `(j, c)`, port `0` goes to its parent, and a nonzero port goes to the next main-path node `(j + 1, p.val - 1)` when `c = σ j` and `j + 1 < m s`, or to the final node `⟨p.val - 1⟩` when `c = σ j` but `j + 1 = m s`; from a final node it goes to `lastMain s σ hs`. For an invalid port (`p.val ≥ hardDegree s σ v`) the node is returned unchanged. -/
def hardNbr (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (v : Node s)
    (p : Fin (k s + 2)) : Node s :=
  if hp : p.val < hardDegree s σ v then
    match v with
    | .inl _ =>
        Sum.inr (Sum.inl (⟨0, by simp [m]; omega⟩,
          ⟨p.val, by simpa [hardDegree] using hp⟩))
    | .inr (.inl (j, c)) =>
        if hzero : p.val = 0 then parent s σ hs v
        else if hc : c = σ j then
          if hj : j.val + 1 < m s then
            Sum.inr (Sum.inl (⟨j.val + 1, hj⟩,
              ⟨p.val - 1, by simp [hardDegree, hc, hj] at hp; omega⟩))
          else
            Sum.inr (Sum.inr ⟨p.val - 1, by simp [hardDegree, hc, hj] at hp; omega⟩)
        else v
    | .inr (.inr _) => parent s σ hs v
  else v

/-- The reverse port at `v` for the neighbour reached through port `p`, i.e. the port at that neighbour that leads back to `v` (for `1 ≤ s`). For a valid port, `p.val < hardDegree s σ v`: from the root every port reverses to port `0`; from a word node `(j, c)`, port `0` reverses to `c.val` at the root when `j = 0` and to `c.val + 1` at `mainBefore s σ j` otherwise, while a nonzero port reverses to port `0`; from a final node `⟨l⟩`, port `0` reverses to `l.val + 1` at `lastMain s σ hs`. For an invalid port it returns `0`. -/
def hardRev (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (v : Node s)
    (p : Fin (k s + 2)) : Fin (k s + 2) :=
  if hp : p.val < hardDegree s σ v then
    match v with
    | .inl _ => ⟨0, by simp [k]⟩
    | .inr (.inl (j, c)) =>
        if p.val = 0 then
          if j.val = 0 then ⟨c.val, by have := c.isLt; simp [b] at this; omega⟩
          else ⟨c.val + 1, by have := c.isLt; simp [b] at this; omega⟩
        else ⟨0, by simp [k]⟩
    | .inr (.inr l) => ⟨l.val + 1, by have := l.isLt; omega⟩
  else ⟨0, by simp [k]⟩

/-- Every node has degree at most `k s + 2` in the intended port graph: the root has degree `b s = k s + 1`, a word node has degree `b s + 1 = k s + 2` or `k s + 1` on the main path (when `c = σ j`) and `1` off it, and a final node has degree `1`. No hypothesis on `s` is needed. -/
theorem hardDegree_le (s : ℕ) (σ : Word s) (v : Node s) :
    hardDegree s σ v ≤ k s + 2 := by
  rcases v with a | (⟨j, c⟩ | l)
  · simp [hardDegree, b]
  · simp only [hardDegree]
    split_ifs <;> simp [b, k] <;> omega
  · simp [hardDegree, k]

/-- For an invalid port, `p.val ≥ hardDegree s σ v`, `hardNbr` returns the node `v` itself instead of a neighbour. -/
theorem hardNbr_invalid (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (v : Node s)
    (p : Fin (k s + 2)) (hp : ¬ p.val < hardDegree s σ v) :
    hardNbr s σ hs v p = v := by simp [hardNbr, hp]

/-- For an invalid port, `p.val ≥ hardDegree s σ v`, `hardRev` returns port `0`. -/
theorem hardRev_invalid (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (v : Node s)
    (p : Fin (k s + 2)) (hp : ¬ p.val < hardDegree s σ v) :
    (hardRev s σ hs v p).val = 0 := by simp [hardRev, hp]

/-- For a valid port, `p.val < hardDegree s σ v`, the node reached by `hardNbr s σ hs v p` is adjacent to `v` in `parentGraph s σ hs`: each case is either `v`'s candidate parent or a node whose candidate parent is `v`. -/
theorem hardNbr_adj (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (v : Node s)
    (p : Fin (k s + 2)) (hp : p.val < hardDegree s σ v) :
    (parentGraph s σ hs).Adj v (hardNbr s σ hs v p) := by
  unfold hardNbr
  rw [dif_pos hp]
  rcases v with a | (⟨j, c⟩ | l)
  · cases a
    change _ ∨ _
    right
    constructor
    · simp [root]
    · simp [parent, mainBefore, root]
  · by_cases hz : p.val = 0
    · simp only [hz, ↓reduceDIte]
      left
      exact ⟨by simp [root], rfl⟩
    · by_cases hc : c = σ j
      · by_cases hj : j.val + 1 < m s
        · simp only [hz, ↓reduceDIte, hc, hj]
          right
          constructor
          · simp [root]
          · simp only [parent, mainBefore, Nat.add_eq_zero_iff, Nat.one_ne_zero,
              and_false, ↓reduceDIte]
            congr 2 <;> apply Fin.ext <;> simp [hc]
        · simp only [hz, ↓reduceDIte, hc, hj]
          right
          constructor
          · simp [root]
          · simp only [parent, lastMain, mainAfter]
            have hj' : j.val = m s - 1 := by have := j.isLt; omega
            have je : (⟨m s - 1, by simp [m]; omega⟩ : Fin (m s)) = j := Fin.ext hj'.symm
            rw [je]
      · have : p.val < 1 := by simpa [hardDegree, hc] using hp
        omega
  · left
    exact ⟨by simp [root], rfl⟩

/-- Every node has positive degree in the intended port graph: `b s`, `b s + 1`, `k s + 1` and `1` are all at least `1`. No hypothesis on `s` is needed. -/
theorem hardDegree_pos (s : ℕ) (σ : Word s) (v : Node s) :
    0 < hardDegree s σ v := by
  rcases v with a | (⟨j, c⟩ | l)
  · simp [hardDegree, b, k]
  · simp only [hardDegree]
    split_ifs <;> simp [b, k]
  · simp [hardDegree]

/-- For a valid port, `p.val < hardDegree s σ v`, the reverse port `hardRev s σ hs v p` is itself a valid port at the neighbour `hardNbr s σ hs v p`, i.e. its value is below `hardDegree` at that neighbour. -/
theorem hardRev_valid (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (v : Node s)
    (p : Fin (k s + 2)) (hp : p.val < hardDegree s σ v) :
    (hardRev s σ hs v p).val < hardDegree s σ (hardNbr s σ hs v p) := by
  unfold hardRev hardNbr
  rw [dif_pos hp, dif_pos hp]
  rcases v with a | (⟨j, c⟩ | l)
  · cases a
    exact hardDegree_pos s σ _
  · by_cases hz : p.val = 0
    · simp only [hz, ↓reduceDIte]
      by_cases hj : j.val = 0
      · simpa [hj, parent, mainBefore, hardDegree, root] using c.isLt
      · have hpred : j.val - 1 + 1 < m s := by have := j.isLt; omega
        have hc := c.isLt
        simp [hj, parent, mainBefore, hardDegree, hpred, b] at *
        omega
    · simp only [hz, ↓reduceDIte, Fin.val_zero]
      exact hardDegree_pos s σ _
  · simp only [Fin.val_mk, parent, lastMain, mainAfter, hardDegree, ↓reduceIte]
    have hl := l.isLt
    have hj : ¬m s - 1 + 1 < m s := by
      have hm : 0 < m s := by simp [m]; omega
      omega
    simp only [hj, ↓reduceIte]
    omega


/-- Port `0` of a word node `(j, c)` leads to its candidate parent, which is `mainBefore s σ j`: the root when `j = 0` and the word node `(j - 1, σ (j - 1))` otherwise. The hypothesis `hp` says `p` is port `0`, and `hs` is needed for `parent`. -/
theorem hardNbr_slot_zero (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (j : Fin (m s)) (c : Choice s) (p : Fin (k s + 2)) (hp : p.val = 0) :
    hardNbr s σ hs (Sum.inr (Sum.inl (j, c))) p = mainBefore s σ j := by
  have hv : p.val < hardDegree s σ (Sum.inr (Sum.inl (j, c))) := by
    rw [hp]; exact hardDegree_pos s σ _
  unfold hardNbr
  rw [dif_pos hv]
  simp [hp, parent]

/-- Port `0` of a final node `⟨l⟩` leads to its candidate parent, `lastMain s σ hs`, the last node on the main path. The hypothesis `hp` says `p` is port `0`, and `hs` is needed for `lastMain`. -/
theorem hardNbr_bottom_zero (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (l : Fin (k s)) (p : Fin (k s + 2)) (hp : p.val = 0) :
    hardNbr s σ hs (Sum.inr (Sum.inr l)) p = lastMain s σ hs := by
  have hv : p.val < hardDegree s σ (Sum.inr (Sum.inr l)) := by
    rw [hp]; exact hardDegree_pos s σ _
  unfold hardNbr
  rw [dif_pos hv]
  rfl

/-- From the root, port `p` leads to the word node at position `0` with choice `p.val`. The hypothesis `hp` says `p.val < b s`, the degree of the root, and `hs` is the hypothesis `1 ≤ s` carried by the signature. -/
theorem hardNbr_root (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (p : Fin (k s + 2)) (hp : p.val < b s) :
    hardNbr s σ hs (root s) p =
      Sum.inr (Sum.inl (⟨0, by simp [m]; omega⟩, ⟨p.val, hp⟩)) := by
  unfold hardNbr
  rw [dif_pos (show p.val < hardDegree s σ (root s) from hp)]
  rfl

/-- From the main-path node `mainAfter s σ j`, a nonzero port `p` leads to the next main-path node at position `j.val + 1` with choice `p.val - 1`. The hypotheses are `hz` (`p.val ≠ 0`), `hj` (`j.val + 1 < m s`, so the next position exists), and `hp` (`p.val < b s + 1`, the degree of a non-final main-path node). -/
theorem hardNbr_slot_child (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (j : Fin (m s)) (p : Fin (k s + 2)) (hz : p.val ≠ 0)
    (hj : j.val + 1 < m s) (hp : p.val < b s + 1) :
    hardNbr s σ hs (mainAfter s σ j) p =
      Sum.inr (Sum.inl (⟨j.val+1, hj⟩, ⟨p.val-1, by omega⟩)) := by
  unfold hardNbr
  have hv : p.val < hardDegree s σ (mainAfter s σ j) := by
    simpa [hardDegree, mainAfter, hj] using hp
  rw [dif_pos hv]
  simp [mainAfter, hz, hj]

/-- From `lastMain s σ hs`, a nonzero port `p` leads to the final node `⟨p.val - 1⟩`. The hypotheses are `hz` (`p.val ≠ 0`) and `hp` (`p.val < k s + 1`, the degree of the last main-path node). -/
theorem hardNbr_bottom_child (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (p : Fin (k s + 2)) (hz : p.val ≠ 0) (hp : p.val < k s + 1) :
    hardNbr s σ hs (lastMain s σ hs) p =
      Sum.inr (Sum.inr ⟨p.val-1, by omega⟩) := by
  have hm : 0 < m s := by simp [m]; omega
  have hj : ¬ m s - 1 + 1 < m s := by omega
  unfold hardNbr
  have hv : p.val < hardDegree s σ (lastMain s σ hs) := by
    simpa [hardDegree, lastMain, mainAfter, hj] using hp
  rw [dif_pos hv]
  simp [lastMain, mainAfter, hz, hj]

/-- For a valid port `hp` (`p.val < hardDegree s σ v`), travelling from `v` through port `p` to `hardNbr s σ hs v p` and back through the reverse port `hardRev s σ hs v p` returns to `v`. -/
theorem hardRev_spec (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (v : Node s)
    (p : Fin (k s + 2)) (hp : p.val < hardDegree s σ v) :
    hardNbr s σ hs (hardNbr s σ hs v p) (hardRev s σ hs v p) = v := by
  rcases v with a | (⟨j, c⟩ | l)
  · cases a
    have hp' : p.val < b s := hp
    change hardNbr s σ hs (hardNbr s σ hs (root s) p) (hardRev s σ hs (root s) p) = root s
    rw [hardNbr_root s σ hs p hp']
    have hr : (hardRev s σ hs (root s) p).val = 0 := by
      unfold hardRev
      rw [dif_pos (show p.val < hardDegree s σ (root s) from hp')]
      rfl
    rw [hardNbr_slot_zero s σ hs _ _ _ hr]
    simp [mainBefore, root]
  · by_cases hz : p.val = 0
    · rw [hardNbr_slot_zero s σ hs j c p hz]
      have hr : (hardRev s σ hs (Sum.inr (Sum.inl (j, c))) p).val =
          if j.val = 0 then c.val else c.val + 1 := by
        unfold hardRev
        rw [dif_pos hp]
        simp only [hz, ↓reduceIte]
        split <;> rfl
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, by simp [m]; omega⟩ := Fin.ext hj
        have hr' : (hardRev s σ hs (Sum.inr (Sum.inl (j, c))) p).val = c.val := by simpa [hj] using hr
        rw [show mainBefore s σ j = root s by simp [mainBefore, hj]]
        have hc : (hardRev s σ hs (Sum.inr (Sum.inl (j, c))) p).val < b s := by rw [hr']; exact c.isLt
        rw [hardNbr_root s σ hs _ hc]
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
        simp [hj, hr']
      · have hpred : j.val - 1 + 1 < m s := by have := j.isLt; omega
        let j' : Fin (m s) := ⟨j.val - 1, by omega⟩
        have hbefore : mainBefore s σ j = mainAfter s σ j' := by simp [mainBefore, mainAfter, hj, j']
        rw [hbefore]
        have hr' : (hardRev s σ hs (Sum.inr (Sum.inl (j, c))) p).val = c.val + 1 := by simpa [hj] using hr
        have hn : (hardRev s σ hs (Sum.inr (Sum.inl (j, c))) p).val ≠ 0 := by rw [hr']; omega
        have hc : (hardRev s σ hs (Sum.inr (Sum.inl (j, c))) p).val < b s + 1 := by rw [hr']; have := c.isLt; omega
        rw [hardNbr_slot_child s σ hs j' _ hn hpred hc]
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
        simp [j', hr']; omega
    · have hr : (hardRev s σ hs (Sum.inr (Sum.inl (j, c))) p).val = 0 := by
        unfold hardRev
        rw [dif_pos hp]
        simp [hz]
      by_cases hc : c = σ j
      · by_cases hj : j.val + 1 < m s
        · have hbound : p.val < b s + 1 := by simpa [hardDegree, hc, hj] using hp
          have hpos : Sum.inr (Sum.inl (j, c)) = mainAfter s σ j := by simp [mainAfter, hc]
          rw [hpos] at hp hr ⊢
          rw [hardNbr_slot_child s σ hs j p hz hj hbound]
          rw [hardNbr_slot_zero s σ hs _ _ _ hr]
          simp [mainBefore, mainAfter]
        · have hj' : j.val = m s - 1 := by have := j.isLt; omega
          have he : Sum.inr (Sum.inl (j, c)) = lastMain s σ hs := by
            simp only [lastMain, mainAfter, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
            have heq : j = ⟨m s - 1, by simp [m]; omega⟩ := Fin.ext hj'
            simp [hc, heq]
          have hbound : p.val < k s + 1 := by simpa [hardDegree, hc, hj] using hp
          rw [he] at hr ⊢
          rw [hardNbr_bottom_child s σ hs p hz hbound]
          rw [hardNbr_bottom_zero s σ hs _ _ hr]
      · have : p.val < 1 := by simpa [hardDegree, hc] using hp
        omega
  · have hp0 : p.val < 1 := hp
    have hz : p.val = 0 := by omega
    rw [hardNbr_bottom_zero s σ hs l p hz]
    have hr : (hardRev s σ hs (Sum.inr (Sum.inr l)) p).val = l.val + 1 := by
      unfold hardRev
      rw [dif_pos hp]
    have hn : (hardRev s σ hs (Sum.inr (Sum.inr l)) p).val ≠ 0 := by rw [hr]; omega
    have hc : (hardRev s σ hs (Sum.inr (Sum.inr l)) p).val < k s + 1 := by rw [hr]; have := l.isLt; omega
    rw [hardNbr_bottom_child s σ hs _ hn hc]
    congr 2 <;> apply Fin.ext <;> simp [hr]

/-- For a word node `(j, c)` and a nonzero port `p` that is valid at that node (`hp`), the neighbour reached by `hardNbr s σ hs` lies at a strictly greater `level` than the word node itself. -/
theorem hardNbr_level_child (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (j : Fin (m s)) (c : Choice s) (p : Fin (k s + 2))
    (hp : p.val < hardDegree s σ (Sum.inr (Sum.inl (j,c)))) (hz : p.val ≠ 0) :
    level s (Sum.inr (Sum.inl (j,c))) < level s (hardNbr s σ hs (Sum.inr (Sum.inl (j,c))) p) := by
  by_cases hc : c = σ j
  · by_cases hj : j.val + 1 < m s
    · have hb : p.val < b s + 1 := by simpa [hardDegree, hc, hj] using hp
      have he : Sum.inr (Sum.inl (j,c)) = mainAfter s σ j := by simp [mainAfter, hc]
      rw [he, hardNbr_slot_child s σ hs j p hz hj hb]
      simp [mainAfter, level]
    · have hb : p.val < k s + 1 := by simpa [hardDegree, hc, hj] using hp
      have hlast : j.val = m s - 1 := by have := j.isLt; omega
      have he : Sum.inr (Sum.inl (j,c)) = lastMain s σ hs := by
        simp only [lastMain, mainAfter, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
        have heq : j = ⟨m s - 1, by simp [m]; omega⟩ := Fin.ext hlast
        simp [hc, heq]
      rw [he, hardNbr_bottom_child s σ hs p hz hb]
      simp [lastMain, mainAfter, level]
      have := j.isLt
      omega
  · have h : p.val < 1 := by simpa [hardDegree, hc] using hp
    omega

/-- Distinct valid ports at `v` lead to distinct neighbours: if `hp` and `hr` say `p` and `r` are both below `hardDegree s σ v` and `hpr` says `p ≠ r`, then `hardNbr s σ hs v p ≠ hardNbr s σ hs v r`. -/
theorem hardNbr_inj (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (v : Node s)
    (p r : Fin (k s + 2)) (hp : p.val < hardDegree s σ v)
    (hr : r.val < hardDegree s σ v) (hpr : p ≠ r) :
    hardNbr s σ hs v p ≠ hardNbr s σ hs v r := by
  intro he
  have heval : p.val = r.val := by
    rcases v with a | (⟨j,c⟩ | l)
    · cases a
      have hp' : p.val < b s := hp
      have hr' : r.val < b s := hr
      change hardNbr s σ hs (root s) p = hardNbr s σ hs (root s) r at he
      rw [hardNbr_root s σ hs p hp', hardNbr_root s σ hs r hr'] at he
      simpa using congrArg (fun x : Node s => x) he
    · by_cases hpz : p.val = 0
      · by_cases hrz : r.val = 0
        · omega
        · have hc := hardNbr_level_child s σ hs j c r hr hrz
          have hl := level_parent_lt s σ hs (Sum.inr (Sum.inl (j,c))) (by simp [root])
          rw [hardNbr_slot_zero s σ hs j c p hpz] at he
          change level s (mainBefore s σ j) < _ at hl
          rw [← he] at hc
          omega
      · by_cases hrz : r.val = 0
        · have hc := hardNbr_level_child s σ hs j c p hp hpz
          have hl := level_parent_lt s σ hs (Sum.inr (Sum.inl (j,c))) (by simp [root])
          rw [hardNbr_slot_zero s σ hs j c r hrz] at he
          change level s (mainBefore s σ j) < _ at hl
          rw [he] at hc
          omega
        · by_cases hc : c = σ j
          · by_cases hj : j.val + 1 < m s
            · have hp' : p.val < b s + 1 := by simpa [hardDegree, hc, hj] using hp
              have hr' : r.val < b s + 1 := by simpa [hardDegree, hc, hj] using hr
              have heq : Sum.inr (Sum.inl (j,c)) = mainAfter s σ j := by simp [mainAfter, hc]
              rw [heq, hardNbr_slot_child s σ hs j p hpz hj hp', hardNbr_slot_child s σ hs j r hrz hj hr'] at he
              simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at he
              omega
            · have hp' : p.val < k s + 1 := by simpa [hardDegree, hc, hj] using hp
              have hr' : r.val < k s + 1 := by simpa [hardDegree, hc, hj] using hr
              have hj' : j.val = m s - 1 := by have := j.isLt; omega
              have heq : Sum.inr (Sum.inl (j,c)) = lastMain s σ hs := by
                simp only [lastMain, mainAfter, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
                have hj'' : j = ⟨m s - 1, by simp [m]; omega⟩ := Fin.ext hj'
                simp [hc, hj'']
              rw [heq, hardNbr_bottom_child s σ hs p hpz hp', hardNbr_bottom_child s σ hs r hrz hr'] at he
              simp only [Sum.inr.injEq, Fin.ext_iff] at he
              omega
          · have h : p.val < 1 := by simpa [hardDegree, hc] using hp
            omega
    · have hp' : p.val < 1 := hp
      have hr' : r.val < 1 := hr
      omega
  exact hpr (Fin.ext heval)

/-- The intended port graph of the hard instance for word `σ` (with `1 ≤ s`), on node type `Node s` with degree bound `k s + 2`: its degree is `hardDegree s σ`, its neighbour map is `hardNbr s σ hs`, and its reverse-port map is `hardRev s σ hs`, with validity and injectivity supplied by `hardDegree_le`, `hardNbr_inj`, `hardRev_valid` and `hardRev_spec`. -/
def hardGraph (s : ℕ) (σ : Word s) (hs : 1 ≤ s) : PortGraph (Node s) (k s + 2) where
  degree := hardDegree s σ
  degree_le := hardDegree_le s σ
  nbr := hardNbr s σ hs
  nbr_inj := hardNbr_inj s σ hs
  rev := hardRev s σ hs
  rev_valid := hardRev_valid s σ hs
  rev_spec := hardRev_spec s σ hs

theorem hardNbr_parent (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (v : Node s) (hv : v ≠ root s) :
    hardNbr s σ hs v ⟨0, by simp [k]⟩ = parent s σ hs v := by
  rcases v with a | (⟨j,c⟩ | l)
  · cases a; exact (hv rfl).elim
  · exact hardNbr_slot_zero s σ hs j c _ rfl
  · exact hardNbr_bottom_zero s σ hs l _ rfl

theorem hardGraph_compat (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (v w : Node s) :
    (parentGraph s σ hs).Adj v w ↔
      ∃ p : Fin (k s + 2), p.val < (hardGraph s σ hs).degree v ∧
        (hardGraph s σ hs).nbr v p = w := by
  constructor
  · intro h
    rcases h with ⟨hv, hvp⟩ | ⟨hw, hwp⟩
    · refine ⟨⟨0, by simp [k]⟩, hardDegree_pos s σ v, ?_⟩
      exact (hardNbr_parent s σ hs v hv).trans hvp
    · let p : Fin (k s + 2) := ⟨0, by simp [k]⟩
      have hp : p.val < hardDegree s σ w := hardDegree_pos s σ w
      have hn : hardNbr s σ hs w p = v := (hardNbr_parent s σ hs w hw).trans hwp
      refine ⟨hardRev s σ hs w p, ?_, ?_⟩
      · change (hardRev s σ hs w p).val < hardDegree s σ v
        rw [← hn]
        exact hardRev_valid s σ hs w p hp
      · change hardNbr s σ hs v (hardRev s σ hs w p) = w
        rw [← hn]
        exact hardRev_spec s σ hs w p hp
  · rintro ⟨p, hp, rfl⟩
    exact hardNbr_adj s σ hs v p hp

noncomputable def nodeEquiv (s : ℕ) : Node s ≃ Fin (k s ^ 2 + k s) :=
  (Fintype.equivFin (Node s)).trans (Equiv.cast (congrArg Fin (node_card s)))

/-- **The labels of the nodes of the hard tree**: the code of the node, fixed before the tree
is completed (it does not depend on the word `σ`), so the dummy of a prefix and the completed
tree show the same labels. -/
noncomputable def hardLab (s : ℕ) (v : Node s) : Option ℕ := some (nodeEquiv s v).val

noncomputable def codedGraph (s : ℕ) (σ : Word s) (hs : 1 ≤ s) :
    PortGraph (Fin (k s ^ 2 + k s)) (k s + 2) where
  degree v := (hardGraph s σ hs).degree ((nodeEquiv s).symm v)
  degree_le v := (hardGraph s σ hs).degree_le _
  nbr v p := nodeEquiv s ((hardGraph s σ hs).nbr ((nodeEquiv s).symm v) p)
  nbr_inj := by
    intro v p r hp hr hpr he
    have he' := (nodeEquiv s).injective he
    exact (hardGraph s σ hs).nbr_inj _ p r hp hr hpr he'
  rev v p := (hardGraph s σ hs).rev ((nodeEquiv s).symm v) p
  rev_valid := by
    intro v p hp
    simpa using (hardGraph s σ hs).rev_valid ((nodeEquiv s).symm v) p hp
  rev_spec := by
    intro v p hp
    simp only [Equiv.symm_apply_apply]
    rw [(hardGraph s σ hs).rev_spec _ p hp, Equiv.apply_symm_apply]

noncomputable def codedSimpleGraph (s : ℕ) (σ : Word s) (hs : 1 ≤ s) :
    SimpleGraph (Fin (k s ^ 2 + k s)) :=
  (parentGraph s σ hs).comap (nodeEquiv s).symm

theorem codedGraph_compat (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (v w : Fin (k s ^ 2 + k s)) :
    (codedSimpleGraph s σ hs).Adj v w ↔
      ∃ p : Fin (k s + 2), p.val < (codedGraph s σ hs).degree v ∧
        (codedGraph s σ hs).nbr v p = w := by
  change (parentGraph s σ hs).Adj ((nodeEquiv s).symm v) ((nodeEquiv s).symm w) ↔ _
  rw [hardGraph_compat]
  constructor
  · rintro ⟨p, hp, he⟩
    refine ⟨p, hp, ?_⟩
    change nodeEquiv s ((hardGraph s σ hs).nbr ((nodeEquiv s).symm v) p) = w
    rw [he, Equiv.apply_symm_apply]
  · rintro ⟨p, hp, he⟩
    refine ⟨p, hp, ?_⟩
    apply (nodeEquiv s).injective
    simpa [codedGraph] using he

noncomputable def hardWorld (s : ℕ) (σ : Word s) (hs : 1 ≤ s) : GraphAgentInstance where
  n := k s ^ 2 + k s
  D := k s + 2
  G := codedGraph s σ hs
  H := codedSimpleGraph s σ hs
  hAdj := Classical.decRel _
  compat := codedGraph_compat s σ hs
  team := k s
  hteam := by simp [k]
  start := fun _ => nodeEquiv s (root s)
  labels := Fin.val
  blackHole := nodeEquiv s (root s)
  goodCount := k s
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := nodeEquiv s (root s)
  labelsVisible := true

theorem hardWorld_parameters (s : ℕ) (σ : Word s) (hs : 1 ≤ s) :
    (hardWorld s σ hs).team = k s ∧
    (hardWorld s σ hs).n = k s ^ 2 + k s ∧
    (hardWorld s σ hs).D = k s + 2 := ⟨rfl, rfl, rfl⟩

theorem hardWorld_ok (s : ℕ) (σ : Word s) (hs : 1 ≤ s) :
    (partsOf ax collaborativeExplorationGoal).instanceOk ax (hardWorld s σ hs) := by
  have ht : (codedSimpleGraph s σ hs).IsTree :=
    ((SimpleGraph.Iso.comap (nodeEquiv s).symm (parentGraph s σ hs)).isTree_iff).2
      (parentGraph_isTree s σ hs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _, by first | rfl | decide,
    LabelSpaceOk.of_zero _ _ rfl⟩
  · show 1 ≤ (hardWorld s σ hs).team
    simp [hardWorld, k]
  · intro i j hij; exact Fin.ext hij
  · intro i; exact i.isLt
  · refine ⟨?_, le_rfl, fun _ => rfl⟩
    simp [hardWorld, k]
  · intro i j; rfl
  · exact ht
  · intro _; exact ht.connected
  · intro _ a b hab; exact hab.symm
  · show 1 ≤ _
    simp [hardWorld, k]

end MobilityMatters.Survey.CollaborativeExploration.TreeSilentAdversary
