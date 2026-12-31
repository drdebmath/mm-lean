module

public import MobilityMatters.Formalization.Previews.GatheringGraphs.FaultBudget
public import MobilityMatters.Survey.GatheringGraphs.Lemmas.LoneAgentRing

@[expose] public section

/-!
# `f` good agents cannot gather against `f` strongly Byzantine agents, even when `n` is known

Hub task #7123.  The lower bound of the tight team row of `gathering-graphs/byzantine` (known size),
over the family `FsK` of `Survey/GatheringGraphs/FaultBudgetModels.lean`: for every `f ≥ 2`, no
program (one for each `f` and each told size) gathers every admitted instance with exactly `f` good
agents and at most `f` other agents.

| source | Lean name | status |
|---|---|---|
| [Dieudonne2014Mischief], Theorem 4.7, pp. 1:25-1:26, for `f ≥ 2` | `goodQuestionOnFrom_FsK`, `obligation_lb_Dieudonne2014Mischief_byzantine_0_at_model` | PROVED over `FsK`; the only hypothesis is `2 ≤ f` |
| the same proof, p. 1:26: the agents `k` and `k̂` stay on opposite nodes in `EX1` | `opposite` | PROVED |
| the same proof, p. 1:26: `EX2` is `EX1` with the starts of `0` and `0̂` exchanged | `run_swap` | PROVED |
| the case `f = 1` | -- | NOT STATED: false in the model, as a lone good agent that stops at once gathers |

**The network.**  The oriented ring of `2f` nodes with port bound `2`.  The team has `2f` agents, one
on each node; the good agents are the agents `0, …, f - 1`, and the program is told `N = 2f`.  Below,
`f = g + 2` and the ring is `ringPG (2g + 1)`, which has `(2g + 1) + 3 = 2f` nodes.

**The two executions** (`ex`).  In both, all `2f` agents run the program and agent `j` shows the label
`j mod f`, so the faulty agent `f + k` copies the good agent `k` (the paper's `k̂`).  In `EX1` agent `j`
starts on node `j`; in `EX2` the starts of the agents `0` and `f` are exchanged.

* A round of this run commutes with a renaming of the agents together with a rotation of the ring
  (`nxt_equiv`): the program has no index, and the degree, the arrival ports, the port bound and the
  told size are the same everywhere and in both executions.
* So in `EX1` the agents `j` and `j + f` are on opposite nodes in every round (`opposite`), and `EX2`
  is `EX1` with the agents `0` and `f` exchanged (`run_swap`).
* If the good agents `0` and `1` are together in a late round of both, then in `EX1` agent `1` is with
  agent `0` and with agent `f`, which are on opposite nodes (`no_gathering`).

**Round 0.**  The labels of an instance are distinct, so in round `0` the faulty agent `f + k` carries
its own label `f + k`; it shows `k` from round `1` on.  Nobody sees the difference: the starts are
distinct, so every agent is alone in round `0` (`nxt_alone`).

**The model.**  Every agent is awake from round `0`, as in the paper's executions.  The faulty agents
walk along edges (`run_walk`).  No survey row is booked here.
-/

set_option linter.unusedVariables false

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudget.StrongLower

open Classical
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.Models
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.GatheringGraphs.HiroseImpossibility
open MobilityMatters.Survey.Dispersion.RingTimeLower (ringPG ringInst)
open Fin.CommRing

/-! ## A. The run of a team on the oriented ring, without the engine -/

section plain

variable (u : GraphUniformProgram) {m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The node, the light and the state of one agent on the ring of `m + 3` nodes. -/
abbrev Cell (m : ℕ) : Type := (Fin (m + 3) × L2 u) × Fin u.states

/-- What agent `j` sees on the oriented ring: the lights of the agents on its node, and their number. -/
noncomputable def view (c : ι → Fin (m + 3) × L2 u) (j : ι) :
    GraphUniformView (L2 u) (Fin 2) ℕ ℕ where
  entry := (c j).2.mem.entry
  degree := 2
  arrival := ringArrival
  own := (c j).2
  others := (Finset.univ.filter fun a => a ≠ j ∧ (c a).1 = (c j).1).val.map fun a => (c a).2
  board := 0
  extra := (Finset.univ.filter fun a => (c a).1 = (c j).1).card

/-- What agent `j` computes in a round. -/
noncomputable def out (c : ι → Cell u m) (j : ι) : Fin u.states × L2 u × AgentAct (Fin 2) :=
  u.compute 2 (c j).2 (view u (fun a => (c a).1) j)

/-- One round of agent `j` when it runs the program. -/
noncomputable def nxt (c : ι → Cell u m) (j : ι) : Cell u m :=
  (((c j).1.1 + ((actDisp (out u c j).2.2 : ℤ) : Fin (m + 3)),
    { (out u c j).2.1 with label := (c j).1.2.label }), (out u c j).1)

/-- The run in which every agent runs the program, from the configuration `c`. -/
noncomputable def run (c : ι → Cell u m) : ℕ → ι → Cell u m
  | 0 => c
  | t + 1 => nxt u (run c t)

/-- The rotation of the ring by `r` nodes. -/
def rot (r : Fin (m + 3)) (x : Cell u m) : Cell u m := ((x.1.1 + r, x.1.2), x.2)

/-- **A round commutes with a renaming of the agents and a rotation of the ring.** -/
theorem nxt_equiv (σ : κ ≃ ι) (r : Fin (m + 3)) {c : ι → Cell u m} {c' : κ → Cell u m}
    (h : ∀ j, c' j = rot u r (c (σ j))) (j : κ) : nxt u c' j = rot u r (nxt u c (σ j)) := by
  have hv : view u (fun a => (c' a).1) j = view u (fun a => (c a).1) (σ j) := by
    unfold view
    simp only [h, rot, add_left_inj]
    congr 1
    · have : (Finset.univ.filter fun a : ι => a ≠ σ j ∧ (c a).1.1 = (c (σ j)).1.1) =
          (Finset.univ.filter fun a : κ => a ≠ j ∧ (c (σ a)).1.1 = (c (σ j)).1.1).map
            σ.toEmbedding := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
          Equiv.apply_symm_apply, ne_eq, Equiv.symm_apply_eq]
      rw [this, Finset.map_val, Multiset.map_map]
      rfl
    · refine Finset.card_bij (fun a _ => σ a) ?_ ?_ ?_
      · intro a ha
        simpa using ha
      · intro a _ b _ hab
        exact σ.injective hab
      · intro b hb
        exact ⟨σ.symm b, by simpa using hb, by simp⟩
  have ho : out u c' j = out u c (σ j) := by
    unfold out
    rw [hv, h j]
    rfl
  unfold nxt
  rw [ho, h j]
  simp only [rot, add_right_comm]

/-- The whole run commutes with a renaming of the agents and a rotation of the ring. -/
theorem run_equiv (σ : κ ≃ ι) (r : Fin (m + 3)) {c : ι → Cell u m} {c' : κ → Cell u m}
    (h : ∀ j, c' j = rot u r (c (σ j))) (t : ℕ) : ∀ j, run u c' t j = rot u r (run u c t (σ j)) := by
  induction t with
  | zero => exact h
  | succ t ih => exact nxt_equiv u σ r ih

/-- **An agent alone on its node does not see the lights of the others**: its round is the same in two
configurations with the same nodes and the same light and state of this agent. -/
theorem nxt_alone {c c' : ι → Cell u m} {j : ι} (hj : c j = c' j)
    (hp : ∀ a, (c a).1.1 = (c' a).1.1) (ha : ∀ a, a ≠ j → (c a).1.1 ≠ (c j).1.1) :
    nxt u c j = nxt u c' j := by
  have hv : view u (fun a => (c a).1) j = view u (fun a => (c' a).1) j := by
    have e2 : (Finset.univ.filter fun a => a ≠ j ∧ (c' a).1.1 = (c' j).1.1) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun a _ h => ha a h.1 (by rw [hp, hp]; exact h.2)
    unfold view
    simp only [e2, hj, hp]
    rfl
  have ho : out u c j = out u c' j := by
    unfold out
    rw [hv, hj]
  unfold nxt
  rw [ho, hj]

/-- In a round an agent stays on its node or moves to a neighbour. -/
theorem run_walk (c : ι → Cell u m) (t : ℕ) (j : ι) :
    (run u c (t + 1) j).1.1 = (run u c t j).1.1 ∨
      (SimpleGraph.cycleGraph (m + 3)).Adj (run u c t j).1.1 (run u c (t + 1) j).1.1 := by
  show (run u c t j).1.1 + ((actDisp (out u (run u c t) j).2.2 : ℤ) : Fin (m + 3)) = _ ∨
    (SimpleGraph.cycleGraph (m + 3)).Adj _
      ((run u c t j).1.1 + ((actDisp (out u (run u c t) j).2.2 : ℤ) : Fin (m + 3)))
  generalize (out u (run u c t) j).2.2 = a
  rw [SimpleGraph.cycleGraph_adj]
  cases a with
  | stay => left; simp [actDisp]
  | terminate => left; simp [actDisp]
  | leave p =>
    right
    simp only [actDisp]
    split_ifs
    · right; simp
    · left; simp

end plain

/-! ## B. The instances and the engine -/

section engine

variable (u : GraphUniformProgram) {g : ℕ}

/-- The instance: the oriented ring of `2f` nodes, `f = g + 2`, with `2f` agents on the nodes `s`,
the labels `0, …, 2f - 1`, and the first `f` agents good. -/
def ringF (g : ℕ) (s : Fin (2 * g + 1 + 3) → Fin (2 * g + 1 + 3)) : GraphAgentInstance where
  n := 2 * g + 1 + 3
  D := 2
  G := ringPG (2 * g + 1)
  H := SimpleGraph.cycleGraph (2 * g + 1 + 3)
  hAdj := inferInstance
  compat := (ringInst (2 * g + 1) 1 le_rfl).compat
  team := 2 * g + 1 + 3
  hteam := by omega
  start := s
  labels := fun i => i.val
  blackHole := 0
  goodCount := g + 2
  hgoodCount := by omega
  weights := fun _ => 0
  treasure := 0

/-- The instance is admitted when the starts are distinct. -/
theorem ringF_ok (f g : ℕ) {s : Fin (2 * g + 1 + 3) → Fin (2 * g + 1 + 3)}
    (hs : Function.Injective s) : parts_strongU.instanceOk (axes_strongU f) (ringF g s) := by
  have hconn : (SimpleGraph.cycleGraph (2 * g + 1 + 3)).Connected :=
    SimpleGraph.cycleGraph_connected (n := 2 * g + 1 + 2)
  have hk : 1 ≤ 2 * g + 1 + 3 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ComposeFacts.countable_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩
  · exact hk
  · intro a b hab; exact Fin.val_injective hab
  · intro i; exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  · exact ⟨Nat.le_add_left 1 (g + 1), (ringF g s).hgoodCount, fun h => by cases h⟩
  · exact hs
  · exact hconn
  · intro _; exact hconn
  · intro _ u v huv; exact huv.symm
  · exact hk

/-- The program run by the team. -/
noncomputable abbrev Q (g : ℕ) : GraphAgentProgram := u.runProgram (2 * g + 1 + 3)

/-- The team has `2f` agents. -/
theorem Q_agents (g : ℕ) : (Q u g).agents = 2 * g + 1 + 3 := rfl

/-- The present entries of a family of optional values. -/
theorem filterMap_present {ι M : Type*} (o : ι → Option M) (sh : ι → M) (P : ι → Prop)
    (_ : DecidablePred P) (h0 : ∀ a, ¬ P a → o a = none) (h1 : ∀ a, P a → o a = some (sh a)) (s : Multiset ι) :
    (s.map o).filterMap id = (s.filter P).map sh := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    by_cases ha : P a
    · rw [Multiset.map_cons, h1 a ha, Multiset.filterMap_cons_some id (some (sh a)) _ rfl, ih,
        Multiset.filter_cons_of_pos _ ha, Multiset.map_cons]
    · rw [Multiset.map_cons, h0 a ha, Multiset.filterMap_cons_none (f := id) none _ rfl, ih,
        Multiset.filter_cons_of_neg _ ha]

/-- **The engine's view is `view`.** -/
theorem look_eq (s : Fin (2 * g + 1 + 3) → Fin (2 * g + 1 + 3))
    (c : Fin (Q u g).agents → Fin (2 * g + 1 + 3) × L2 u) (i : Fin (Q u g).agents) :
    collapseView ((graphAgentSystem (ringF g s) (Q u g)).look ⟨fun _ => 0, ()⟩ c i) =
      view u c i := by
  unfold collapseView view
  congr 1
  · funext q
    exact (ite_eq_left (show q.val < 2 from q.isLt)).trans rfl
  · rw [Finset.filter_val]
    refine filterMap_present _ (fun a => (c a).2) (fun a => a ≠ i ∧ (c a).1 = (c i).1) _
      (fun a ha => ?_) (fun a ha => ?_) _
    · by_cases h1 : a = i
      · exact ite_eq_left h1
      · exact (ite_eq_right h1).trans (ite_eq_right fun h2 => ha ⟨h1, h2⟩)
    · exact (ite_eq_right ha.1).trans (ite_eq_left ha.2)

/-- **One synchronous round of the engine is `nxt`.** -/
theorem step_eq_nxt (s : Fin (2 * g + 1 + 3) → Fin (2 * g + 1 + 3))
    (c : Fin (Q u g).agents → Cell u (2 * g + 1)) (i : Fin (Q u g).agents) :
    Common.step (graphAgentSystem (ringF g s) (Q u g)) ((Q u g).toAlgorithm (ringF g s))
      Set.univ ⟨fun _ => 0, ()⟩ c i = nxt u c i := by
  have hmove : ∀ a : AgentAct (Fin 2),
      (graphAgentSystem (ringF g s) (Q u g)).move ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i a =
        (c i).1.1 + ((actDisp a : ℤ) : Fin (2 * g + 1 + 3)) := by
    intro a
    rw [← ring_move]
    cases a with
    | leave p => exact ite_eq_left (show p.val < 2 from p.isLt)
    | _ => rfl
  have hstep : ∀ V : GraphUniformView (L2 u) (Fin 2) ℕ ℕ,
      collapseView ((graphAgentSystem (ringF g s) (Q u g)).look ⟨fun _ => 0, ()⟩
        (fun j => (c j).1) i) = V →
      Common.step (graphAgentSystem (ringF g s) (Q u g)) ((Q u g).toAlgorithm (ringF g s))
        Set.univ ⟨fun _ => 0, ()⟩ c i =
        (((graphAgentSystem (ringF g s) (Q u g)).move ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i
            (u.compute 2 (c i).2 V).2.2,
          ({ (u.compute 2 (c i).2 V).2.1 with label := (c i).1.2.label } : L2 u)),
          (u.compute 2 (c i).2 V).1) := by
    rintro V rfl
    simp only [Common.step, Set.mem_univ]
    rfl
  rw [hstep _ (look_eq u s (fun j => (c j).1) i), hmove]
  rfl

/-! ## C. The execution in which the faulty agents copy the good ones -/

/-- The start of the copying run: agent `j` on node `s j`, with the label `j mod f`. -/
def start (g : ℕ) (s : Fin (2 * g + 1 + 3) → Fin (2 * g + 1 + 3)) (j : Fin (2 * g + 1 + 3)) :
    Cell u (2 * g + 1) := ((s j, light0 u (j.val % (g + 2))), u.init)

/-- The configurations of the execution: the true start in round `0`, the copying run from round `1`. -/
noncomputable def conf (g : ℕ) (s : Fin (2 * g + 1 + 3) → Fin (2 * g + 1 + 3)) :
    ℕ → Fin (2 * g + 1 + 3) → Cell u (2 * g + 1)
  | 0 => fun j => ((s j, light0 u j.val), u.init)
  | t + 1 => run u (start u g s) (t + 1)

/-- The execution of the engine. -/
noncomputable def ex (g : ℕ) (s : Fin (2 * g + 1 + 3) → Fin (2 * g + 1 + 3)) :
    GraphAgentExecution (u.runAlgorithm (2 * g + 1 + 3)) (ringF g s) where
  conf := conf u g s
  sched := fun _ => Set.univ
  adv := fun _ => ⟨fun _ => 0, ()⟩

/-- The nodes of the execution are those of the copying run, in every round. -/
theorem conf_pos (s : Fin (2 * g + 1 + 3) → Fin (2 * g + 1 + 3)) (t : ℕ)
    (j : Fin (2 * g + 1 + 3)) : (conf u g s t j).1.1 = (run u (start u g s) t j).1.1 := by
  cases t <;> rfl

/-- Every agent of the execution walks along edges. -/
theorem conf_walk (s : Fin (2 * g + 1 + 3) → Fin (2 * g + 1 + 3)) (t : ℕ)
    (j : Fin (2 * g + 1 + 3)) : (conf u g s (t + 1) j).1.1 = (conf u g s t j).1.1 ∨
      (SimpleGraph.cycleGraph (2 * g + 1 + 3)).Adj (conf u g s t j).1.1
        (conf u g s (t + 1) j).1.1 := by
  rw [conf_pos, conf_pos]
  exact run_walk u _ t j

/-- **A good agent follows the program**, in round `0` because it is alone on its node. -/
theorem ex_follows {s : Fin (2 * g + 1 + 3) → Fin (2 * g + 1 + 3)} (hs : Function.Injective s)
    (t : ℕ) (i : Fin (2 * g + 1 + 3)) (hi : i.val < g + 2) : (ex u g s).FollowsStep t i := by
  refine Eq.trans ?_ (step_eq_nxt u s (conf u g s t) i).symm
  cases t with
  | zero =>
    refine (nxt_alone u (c := conf u g s 0) (c' := start u g s) ?_ (fun _ => rfl) ?_).symm
    · simp only [conf, start, Nat.mod_eq_of_lt hi]
    · intro a ha h
      exact ha (hs h)
  | succ t => rfl

/-- **The execution is admitted by the model with budget `f`**: the faulty agents are the last `f`. -/
theorem ex_ok {s : Fin (2 * g + 1 + 3) → Fin (2 * g + 1 + 3)} (hs : Function.Injective s)
    (h : (u.runAlgorithm (2 * g + 1 + 3)).program.agents = (ringF g s).team) :
    parts_strongK.execOk (axes_strongK (g + 2)) (ringF g s) h (ex u g s) := by
  refine ⟨⟨{i : Fin (2 * g + 1 + 3) | g + 2 ≤ i.val}, ⟨Set.toFinite _, ?_⟩, ?_, ?_, ?_⟩,
    fun _ _ _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · show Set.ncard _ ≤ g + 2
    have hsub : {i : Fin (2 * g + 1 + 3) | g + 2 ≤ i.val} ⊆
        (fun k : Fin (g + 2) => (⟨k.val + (g + 2), by omega⟩ : Fin (2 * g + 1 + 3))) '' Set.univ := by
      intro i hi
      have hi' : g + 2 ≤ i.val := hi
      exact ⟨⟨i.val - (g + 2), by omega⟩, trivial, Fin.ext (Nat.sub_add_cancel hi')⟩
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_image_le).trans ?_)
    rw [Set.ncard_univ, Nat.card_fin]
  · intro t i hi
    exact ex_follows u hs t i (not_le.1 hi)
  · intro i hi hgood
    exact absurd (Finset.mem_filter.1 hgood).2 (not_lt.2 hi)
  · intro t i _
    exact conf_walk u s t i

/-- **What a gathering program does on the execution**: from some round on, the agents `0` and `1`,
which are good as `f ≥ 2`, are on one node. -/
theorem together {s : Fin (2 * g + 1 + 3) → Fin (2 * g + 1 + 3)} (hs : Function.Injective s)
    (hsolve : parts_strongK.graphTask (axes_strongK (g + 2)) (u.runAlgorithm (2 * g + 1 + 3))
      (ringF g s) (fun e => parts_strongK.read (u.runAlgorithm (2 * g + 1 + 3)) (ringF g s) e)) :
    ∃ T, ∀ t ≥ T, (run u (start u g s) t ⟨0, by omega⟩).1.1 =
      (run u (start u g s) t ⟨1, by omega⟩).1.1 := by
  obtain ⟨T, v, hstay, -⟩ := hsolve.2.2.2.2 rfl (ex u g s) (fun _ => rfl) rfl (ex_ok u hs rfl)
  have hgood : ∀ i : Fin (2 * g + 1 + 3), i.val < g + 2 →
      i ∈ goodTeamOf (p := (u.runAlgorithm (2 * g + 1 + 3)).program) (w := ringF g s) :=
    fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
  refine ⟨T, fun t ht => ?_⟩
  rw [← conf_pos, ← conf_pos]
  exact (hstay t ht _ (hgood ⟨0, by omega⟩ (by simp))).trans
    (hstay t ht _ (hgood ⟨1, by omega⟩ (by simp))).symm

end engine

/-! ## D. The two executions -/

section two

variable (u : GraphUniformProgram) (g : ℕ)

/-- Half of the ring: the node `f`, and the faulty agent `f` that copies agent `0`. -/
def half : Fin (2 * g + 1 + 3) := ⟨g + 2, by omega⟩

/-- **In `EX1` the agents `j` and `j + f` are on opposite nodes in every round.** -/
theorem opposite (t : ℕ) (j : Fin (2 * g + 1 + 3)) :
    (run u (start u g id) t j).1.1 = (run u (start u g id) t (j + half g)).1.1 + half g := by
  have h2 : half g + half g = 0 := by
    apply Fin.ext
    rw [Fin.val_add]
    show (g + 2 + (g + 2)) % (2 * g + 1 + 3) = 0
    rw [show g + 2 + (g + 2) = 2 * g + 1 + 3 by omega, Nat.mod_self]
  have hl : ∀ j : Fin (2 * g + 1 + 3), (j + half g).val % (g + 2) = j.val % (g + 2) := by
    intro j
    rw [Fin.val_add]
    show (j.val + (g + 2)) % (2 * g + 1 + 3) % (g + 2) = _
    rw [Nat.mod_mod_of_dvd _ ⟨2, by omega⟩, Nat.add_mod_right]
  have := run_equiv u (Equiv.addRight (half g)) (half g) (c := start u g id) (c' := start u g id)
    (fun j => by
      simp only [start, rot, Equiv.coe_addRight, hl, id, add_assoc, h2, add_zero]) t j
  exact congrArg (fun x : Cell u (2 * g + 1) => x.1.1) this

/-- The starts of `EX2`: those of `EX1` with the agents `0` and `f` exchanged. -/
def swp : Equiv.Perm (Fin (2 * g + 1 + 3)) := Equiv.swap 0 (half g)

/-- **`EX2` is `EX1` with the agents `0` and `f` exchanged**: they show the same label. -/
theorem run_swap (t : ℕ) (j : Fin (2 * g + 1 + 3)) :
    (run u (start u g (swp g)) t j).1.1 = (run u (start u g id) t (swp g j)).1.1 := by
  have hl : ∀ j : Fin (2 * g + 1 + 3), (swp g j).val % (g + 2) = j.val % (g + 2) := by
    intro j
    unfold swp
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; simp [half]
    · subst h2; simp [half]
    · rfl
  have := run_equiv u (swp g) 0 (c := start u g id) (c' := start u g (swp g))
    (fun j => by simp only [start, rot, hl, id, add_zero]) t j
  rw [this]
  simp only [rot, add_zero]

/-- **The agents `0` and `1` cannot be together in a late round of both executions.** -/
theorem no_gathering
    (h1 : ∃ T, ∀ t ≥ T, (run u (start u g id) t ⟨0, by omega⟩).1.1 =
      (run u (start u g id) t ⟨1, by omega⟩).1.1)
    (h2 : ∃ T, ∀ t ≥ T, (run u (start u g (swp g)) t ⟨0, by omega⟩).1.1 =
      (run u (start u g (swp g)) t ⟨1, by omega⟩).1.1) : False := by
  obtain ⟨T₁, h1⟩ := h1
  obtain ⟨T₂, h2⟩ := h2
  have e1 := h1 (max T₁ T₂) (le_max_left _ _)
  have e2 := h2 (max T₁ T₂) (le_max_right _ _)
  have s0 : swp g ⟨0, by omega⟩ = half g := Equiv.swap_apply_left _ _
  have s1 : swp g ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) (fun h => ?_)
    · exact absurd (congrArg Fin.val h) (by simp)
    · have : 1 = g + 2 := congrArg Fin.val h
      omega
  rw [run_swap, run_swap, s0, s1, ← e1, opposite u g _ ⟨0, by omega⟩] at e2
  have h0 : (⟨0, by omega⟩ : Fin (2 * g + 1 + 3)) + half g = half g := zero_add _
  rw [h0] at e2
  have h3 : half g = 0 := (left_eq_add.1 e2)
  have : g + 2 = 0 := congrArg Fin.val h3
  omega

end two

/-! ## E. The lower bound -/

/-- **`f` good agents cannot gather against `f` strongly Byzantine agents, even when the size of the
graph is known**, for every `f ≥ 2` ([Dieudonne2014Mischief], Theorem 4.7, pp. 1:25-1:26). -/
theorem goodQuestionOnFrom_FsK : GoodQuestionOnFrom FsK 2 (fun f => f) := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  rintro ⟨alg, C, -, -, -, -, hall⟩
  have key : ∀ s : Fin (2 * g + 1 + 3) → Fin (2 * g + 1 + 3), Function.Injective s →
      ∃ T, ∀ t ≥ T, (run (alg.1 (2 * g + 1 + 3)).1 (start (alg.1 (2 * g + 1 + 3)).1 g s) t
        ⟨0, by omega⟩).1.1 = (run (alg.1 (2 * g + 1 + 3)).1
          (start (alg.1 (2 * g + 1 + 3)).1 g s) t ⟨1, by omega⟩).1.1 := by
    intro s hs
    refine together _ hs (hall (ringF g s, 2 * g + 1 + 3) ⟨(Covers_finite _ _ _ _).2
      ⟨le_rfl, rfl, ringF_ok (g + 2) g hs⟩, rfl, ?_, rfl⟩)
    show 2 * g + 1 + 3 ≤ g + 2 + (g + 2)
    omega
  exact no_gathering _ g (key id Function.injective_id) (key (swp g) (swp g).injective)

/-- **The reviewed lower bound E3 at the model**: [Dieudonne2014Mischief], Theorem 4.7. -/
theorem obligation_lb_Dieudonne2014Mischief_byzantine_0_at_model :
    Previews.gathering_graphs.obligation_lb_Dieudonne2014Mischief_byzantine_0_at_model :=
  goodQuestionOnFrom_FsK

end MobilityMatters.Survey.GatheringGraphs.FaultBudget.StrongLower
