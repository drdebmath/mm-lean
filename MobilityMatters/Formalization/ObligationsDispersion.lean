module

public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Theorems.DispersionRingInvisible
public import MobilityMatters.Theorems.DispersionRingVisible
public import MobilityMatters.Theorems.DispersionMoreAgentsLowerBound
public import MobilityMatters.Formalization.Claims.Dispersion.Base
public import MobilityMatters.Formalization.Claims.Dispersion.MoreAgents
public import MobilityMatters.Formalization.Claims.Dispersion.Ring

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# The obligations of the survey's family `dispersion`

`MobilityMatters.Formalization.Claims` states, for every variant of the survey's problem
*Dispersion*, the results, the lower bounds, the optimality claims and the open questions as
propositions over a model of the family.  This file discharges some of them: the ones that the
theorems of the library settle, for the variants of the family that those theorems model.

Three models are built here, one per part of the file.

## Part 1: the ring, in the invisible-termination model `M_inv`

This is the variant **"Rings and paths"** of the family `dispersion`, in the model `M_inv` of
the report `proof/dispersion-ring.md` (§1 and §3), that is, the model of Molla–Moses (TAMC
2019) and Das–Bose–Sau (CALDAM 2021), in which a **terminated agent is invisible**: an agent
cannot tell a node that holds a terminated agent from an empty node.  The model is the one of
`MobilityMatters.Theorems.DispersionRingInvisible`.

* the graph is an anonymous ring `C_n` with `n ≥ 3` nodes (`ZMod n`), the two ports of a node
  being labelled `0` and `1` in the *oriented* labelling, which the adversary is free to choose;
* the `k ≤ n` agents are **anonymous** and identical; an agent carries a state of a finite type
  `Q`, the port it entered through, and a flag saying whether it has terminated;
* the rounds are **synchronous**; in a round the next state and the action of an active agent
  are a function of its own state, its own coin for the round, the port it entered through, and
  the multiset of the `(state, coin)` of the **other active agents at its node**;
* **a terminated agent never moves and is invisible**;
* the transition rule mentions neither `n` nor `k`: this is the **uniformity** hypothesis;
* **success** on an instance means that all the agents have terminated by some round and that
  the final positions are pairwise distinct.

The measures of the model are the ones of the survey: the **memory** of an algorithm is the
number of bits its agents need, that is `⌈log₂|Q|⌉` for a state type `Q`; the **time** of an
algorithm on an instance is the round at which it reaches the goal there.

The proof, in outline:

1. **Relabelling the agents.**  A run does not depend on how the agents are labelled: the view
   of an agent is a multiset, and a bijection of the indices carries the run to the run of the
   relabelled configuration (`view_relabel`, `run_relabel`, `Succeeds.relabel`).
2. **From per-instance success to `SolvesDet`.**  Success on every instance of the model (a
   ring, and an initial configuration with `1 ≤ k ≤ n` agents) gives success on every instance
   of the report (`solvestDet_of_solves`), by the relabelling lemma and the equivalence
   `Fintype.equivFin`.
3. **The impossibility.**  The report's Theorem 1 says that no uniform deterministic algorithm
   terminates a dispersion on a ring, in the model `M_inv` (`no_deterministic_dispersion'`).
4. **The obligations.**  The survey's open question of the variant "Rings and paths" is
   *whether `O(1)`-bit dispersion with termination is possible on rings*
   (`Claims.dispersion.open_ring_dispersion_0`), and the open question of the variant "Arbitrary
   graph, arbitrary initial configuration" is *whether all the agents can terminate explicitly
   in `O(k)` rounds* (`Claims.dispersion.open_base_dispersion_1`).  The generated obligations
   for these two questions are `True`, because the generator could not state them; this file
   states them in the shape of the Framework -- the `Question` shape, the negation of a `Claim`
   -- and proves them (`no_terminating_dispersion_invisible`,
   `no_terminating_dispersion_at_all`).

**The deviations from the survey's assumptions.**  The model above is **not** the whole variant
"Rings and paths" of the survey: the survey records the axis `ids = unique` for that variant,
while the model of the report (and of the papers of Molla–Moses and Das–Bose–Sau) is the
**anonymous** one, and the open question of the variant is itself about *anonymous* agents.  The
model is therefore a **restriction** of the variant to the anonymous algorithms: an
impossibility proved in it is *stronger* than the survey's question requires, since it rules
out the anonymous algorithms as well.  Two further deviations are recorded here and are
harmless:

* the algorithm is **deterministic** in this formalisation: the probabilistic part of the
  report's Theorem 1 (`σ(A) ≤ 1/(1+p)`) is not formalised, so what is proved here is the
  deterministic content of the theorem;
* the port labelling is the **oriented** one, which the adversary is free to choose.

## Part 2: the ring, in the visible-termination model `M_vis`

The model `M_vis` of the report `proof/dispersion-ring.md` (§3) is the model of Molla–Moses and
Das–Bose–Sau with **one extra bit of sensing**: an active agent can tell whether a terminated
agent sits at its current node.  The model is the one of
`MobilityMatters.Theorems.DispersionRingVisible`, and the algorithm is **Straight-Settle**,
with the Local Leader Election abstracted as an arbitrary choice function (the report's
abstraction, which makes the theorem hold for every outcome of the election, and hence for the
randomized election of the papers).

## Part 3: more agents than nodes

This is the model of `MobilityMatters.Theorems.DispersionMoreAgentsLowerBound`, the model of
Theorem A of the report `proof/dispersion-more-agents.md`: the path with `n ≥ 3` nodes, `k`
agents all at the root, and the agents as **strong as possible** -- a strategy is an arbitrary
function of the whole history, and may use randomness, identifiers, unlimited memory, knowledge
of `n` and `k`, and global communication.  The lower bound therefore holds for every model of
the report, and a fortiori for the survey's variant "More agents than nodes" of the family
`dispersion` (anonymous, randomized, local communication, synchronous rounds, `k` arbitrary).

## What is discharged, exactly

Each model below is stated with the assumptions of the variant it is for; the assumption is
checked in `ringInvisibleRingModel_assumptions`, `ringInvisibleBaseModel_assumptions`,
`ringVisibleRingModel_assumptions` and `moreAgentsModel_assumptions`.

| survey obligation | Lean declaration | status |
|---|---|---|
| `Claims.dispersion.open_ring_dispersion_0` ("is `O(1)`-bit dispersion with termination possible on rings?") -- stated in the `Question` shape (`openRingTermination`) | `Invisible.no_terminating_dispersion_invisible`, `Invisible.no_terminating_dispersion_invisible_ring` | **proved, in the negative** (in the model `M_inv`) |
| `Claims.dispersion.open_base_dispersion_1` ("can all agents terminate explicitly in `O(k)` rounds?") -- stated in the `Question` shape, for the ring instances of the variant | `Invisible.no_terminating_dispersion_invisible_base`, `Invisible.no_terminating_dispersion_at_all`, `Invisible.no_terminating_dispersion_at_all_base` | **proved, in the negative** (for the ring instances) |
| `Claims.dispersion.open_ring_dispersion_0`, in the model `M_vis` (one extra bit of sensing) | `Visible.straight_settle_terminates`, `Visible.straight_settle_terminates_ring` | **proved, in the positive** (with the extra bit) |
| the results of the variant "Rings and paths" (`O(log n)` bits in `O(n)` rounds, `O(log k)` bits in `O(k)` rounds) | — | **not discharged**: the model of the report has no algorithm at all, and the report's model is the anonymous one |
| the lower bounds of the variant "Rings and paths" (`Ω(k)` rounds, `Ω(log k)` bits) | — | **not discharged**: the model measures the memory in states, and the survey's lower bound is over the deterministic algorithms with identifiers |
| the time lower bound of the variant "More agents than nodes" (not recorded by the survey) | `More.more_agents_needsOmega`, `More.more_agents_needs_half` | **proved**, in the `Ω`-shape of the Framework |
| the memory lower bound of the variant "More agents than nodes" (`Ω(log Δ)`, [Molla2019Randomness]) | — | **not discharged**: it rests on the port-visibility assumption of [Molla2019Randomness] |

The generated obligations `Claims.dispersion.open_ring_dispersion_0`,
`Claims.dispersion.open_base_dispersion_1` and `Claims.dispersion.open_more_agents_dispersion_1`
are `True`, because the generator could not state them in terms of a measure of the model; the
substantive statements proved here are the `Question`-shaped ones above.
-/

namespace MobilityMatters.Formalization.ObligationsDispersion

open MobilityMatters.Formalization

/-! ## Part 1: the ring, in the invisible-termination model `M_inv` -/

namespace Invisible

open MobilityMatters.Theorems.DispersionRingInvisible

/-! ### Relabelling the agents

The view of an agent is the **multiset** of the `(state, coin)` of the other active agents at
its node, and the run of an algorithm does not depend on how the agents are labelled.  This is
what lets us pass from the instances of the model -- which are indexed by `Fin k` -- to the
instances of the report, which are indexed by an arbitrary finite type. -/

section Relabel

variable {Q R G : Type} [CommRing G] [DecidableEq G]

variable {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]

omit [CommRing G] in
/-- **Relabelling the agents does not change the view.**  Let `e : I₁ ≃ I₂` be a bijection of
the indices of the agents, let the coins be transported by `e`, and let the two configurations
agree under `e`.  Then the view of the agent `e j` in the second configuration is the view of
the agent `j` in the first one: the view is a multiset of the `(state, coin)` of the other
active agents at the node, and a relabelling does not change a multiset. -/
lemma view_relabel (e : I₁ ≃ I₂) (ω₁ : I₁ → ℕ → R) (ω₂ : I₂ → ℕ → R)
    (hω : ∀ j t, ω₂ (e j) t = ω₁ j t)
    (cfg₁ : Cfg I₁ G Q) (cfg₂ : Cfg I₂ G Q)
    (hcfg : ∀ j, cfg₂ (e j) = cfg₁ j) (t : ℕ) (j : I₁) :
    view cfg₂ ω₂ t (e j) = view cfg₁ ω₁ t j := by
  unfold view
  -- the two filtered sets of agents correspond
  have hset : (Finset.univ.filter fun j' : I₂ =>
        j' ≠ e j ∧ ¬ ((cfg₂ j').2.dead = true) ∧ (cfg₂ j').1 = (cfg₂ (e j)).1)
      = Finset.image e (Finset.univ.filter fun j' : I₁ =>
        j' ≠ j ∧ ¬ ((cfg₁ j').2.dead = true) ∧ (cfg₁ j').1 = (cfg₁ j).1) := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_image]
      refine ⟨e.symm x, ?_, Equiv.apply_symm_apply e x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        apply hx.1
        calc x = e (e.symm x) := (Equiv.apply_symm_apply e x).symm
          _ = e j := congrArg e heq
      · rw [← hcfg (e.symm x)]
        rw [Equiv.apply_symm_apply e x]
        exact hx.2.1
      · rw [← hcfg (e.symm x), ← hcfg j]
        rw [Equiv.apply_symm_apply e x]
        exact hx.2.2
    · intro hx
      rw [Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨fun heq => hy.1 (e.injective heq), by rw [hcfg y]; exact hy.2.1,
        by rw [hcfg y, hcfg j]; exact hy.2.2⟩
  rw [hset, Finset.image_val_of_injOn (Set.injOn_of_injective e.injective), Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro x hx
  simp only [Function.comp_apply]
  rw [congrArg Prod.snd (hcfg x), hω x t]

/-- **Relabelling the agents does not change the run.**  With the hypotheses of `view_relabel`,
the two runs agree under `e`, at every round. -/
lemma run_relabel (A : Algo Q R) (e : I₁ ≃ I₂) (ω₁ : I₁ → ℕ → R) (ω₂ : I₂ → ℕ → R)
    (hω : ∀ j t, ω₂ (e j) t = ω₁ j t)
    (cfg₁ : Cfg I₁ G Q) (cfg₂ : Cfg I₂ G Q)
    (hcfg : ∀ j, cfg₂ (e j) = cfg₁ j) (t : ℕ) (j : I₁) :
    run A ω₂ cfg₂ t (e j) = run A ω₁ cfg₁ t j := by
  revert j
  induction t with
  | zero =>
    intro j
    simp only [run]
    exact hcfg j
  | succ t ih =>
    intro j
    -- the configurations of the round `t` agree under `e`
    have hcfg_t : ∀ j', (run A ω₂ cfg₂ t) (e j') = run A ω₁ cfg₁ t j' := ih
    -- and so do the views
    have hview : view (run A ω₂ cfg₂ t) ω₂ t (e j) = view (run A ω₁ cfg₁ t) ω₁ t j :=
      view_relabel e ω₁ ω₂ hω (run A ω₁ cfg₁ t) (run A ω₂ cfg₂ t) hcfg_t t j
    -- and so do the steps
    have hstep : step A (run A ω₂ cfg₂ t) ω₂ t (e j) = step A (run A ω₁ cfg₁ t) ω₁ t j := by
      by_cases hd : ((run A ω₂ cfg₂ t) (e j)).2.dead = true
      · have hd' : ((run A ω₁ cfg₁ t) j).2.dead = true := by rw [← hcfg_t j]; exact hd
        simp only [step, hd, hd', ite_true]
        rw [hcfg_t j]
      · have hd' : ((run A ω₁ cfg₁ t) j).2.dead = false := by
          have h := hcfg_t j
          rw [h] at hd
          exact Bool.eq_false_of_not_eq_true hd
        have hd1 : ((run A ω₂ cfg₂ t) (e j)).2.dead = false := by
          rw [hcfg_t j]
          exact hd'
        simp only [step, hd1, hd', Bool.false_eq_true, ite_false]
        rw [hcfg_t j, hω j t, hview]
    rw [show run A ω₂ cfg₂ (t + 1) (e j) = step A (run A ω₂ cfg₂ t) ω₂ t (e j) from rfl]
    rw [show run A ω₁ cfg₁ (t + 1) j = step A (run A ω₁ cfg₁ t) ω₁ t j from rfl]
    exact hstep

/-- **Relabelling the agents does not change success.**  With the hypotheses of `view_relabel`,
the algorithm succeeds on the second configuration if and only if it succeeds on the first
one. -/
lemma Succeeds.relabel (A : Algo Q R) (e : I₁ ≃ I₂) (ω₁ : I₁ → ℕ → R) (ω₂ : I₂ → ℕ → R)
    (hω : ∀ j t, ω₂ (e j) t = ω₁ j t)
    (cfg₁ : Cfg I₁ G Q) (cfg₂ : Cfg I₂ G Q)
    (hcfg : ∀ j, cfg₂ (e j) = cfg₁ j) :
    Succeeds A cfg₁ ω₁ → Succeeds A cfg₂ ω₂ := by
  intro h
  obtain ⟨T, hT⟩ := h
  refine ⟨T, ?_⟩
  intro i
  constructor
  · have hrel := run_relabel A e ω₁ ω₂ hω cfg₁ cfg₂ hcfg T (e.symm i)
    rw [Equiv.apply_symm_apply e i] at hrel
    rw [hrel]
    exact (hT (e.symm i)).1
  · intro i' j hne
    have h1 := run_relabel A e ω₁ ω₂ hω cfg₁ cfg₂ hcfg T (e.symm i')
    have h2 := run_relabel A e ω₁ ω₂ hω cfg₁ cfg₂ hcfg T (e.symm j)
    rw [Equiv.apply_symm_apply e i'] at h1
    rw [Equiv.apply_symm_apply e j] at h2
    intro heq
    -- the two agents are on the same node in the first world as well
    have hpos : (run A ω₁ cfg₁ T (e.symm i')).1 = (run A ω₁ cfg₁ T (e.symm j)).1 := by
      rw [← h1, ← h2]
      exact heq
    exact (hT (e.symm i')).2 (e.symm i') (e.symm j)
      (fun h => hne (Equiv.injective e.symm h))
      hpos

end Relabel

/-! ### The model of the ring family in the invisible-termination model `M_inv` -/

section Model

variable {Q R : Type} [CommRing G] [DecidableEq G]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- An **instance** of the ring family: a ring of `n ≥ 3` nodes, `k` agents with `1 ≤ k ≤ n`,
and the node of each of the agents.  Several agents may share a node: the survey's `base`
variant allows an arbitrary initial configuration. -/
structure RingInst where
  /-- The number of nodes of the ring. -/
  n : ℕ
  /-- The ring has at least three nodes, so that it is a simple cycle. -/
  hn : 3 ≤ n
  /-- The number of agents. -/
  k : ℕ
  /-- There is at least one agent. -/
  hk : 1 ≤ k
  /-- There are at most as many agents as nodes: the count axis `k-le-n` of the variant. -/
  hkn : k ≤ n
  /-- The node of each agent. -/
  x : Fin k → ZMod n

/-- The algorithm has **reached the goal** on the configuration `cfg` by the round `T`: every
agent has terminated, and the final positions are pairwise distinct.  This is the second
conjunct of the report's `Succeeds`, with the round made explicit. -/
def Reaches (A : Algo Q R) (cfg : Cfg I G Q) (ω : I → ℕ → R) (T : ℕ) : Prop :=
  (∀ i, (run A ω cfg T i).2.dead = true) ∧
    (∀ i j, i ≠ j → (run A ω cfg T i).1 ≠ (run A ω cfg T j).1)

/-- **The round at which the algorithm reaches the goal** on the instance `w`, if it ever does;
`0` if it never does.  This is the measure `time` of the model. -/
noncomputable def timeOf (A : Algo Q Unit) (w : RingInst) : ℕ := by
  classical
  exact if h : ∃ T, Reaches A (startCfg A w.x) (fun _ _ => ()) T then Nat.find h else 0

/-- **The model of the ring family in the invisible-termination model `M_inv`**, for the given
state type `Q` of the agents and the given assumptions of a variant.

The assumptions are the ones of the variant the model is used for; they are a *parameter* of the
model, so that the same model serves the variant "Rings and paths" and the variant "Arbitrary
graph, arbitrary initial configuration" (restricted to the ring instances).

The algorithms are the uniform, deterministic ones of the report: an algorithm is a pair of an
initial state and a transition rule, neither of which mentions the size of the ring or the
number of agents.

The success condition is the survey's: every agent has terminated by some round, and the final
positions of the agents are pairwise distinct, that is, the configuration is dispersed.  The
measures are the survey's: the memory is the number of bits the state of an agent needs, that
is `⌈log₂|Q|⌉`, and the time is the round at which the goal is reached.

The number of agents and the number of colours are properties of the *instance* in the
dispersion problem, and the Framework's measures `agents` and `colours` are per algorithm; they
are therefore left at `0`, and the survey's own obligations for this family leave them
unconstrained (`Bound.finite`).

**Why this model, and not the generated one.**  The generated model of the variants of this
family is `MobilityMatters.Survey.Dispersion.Models.model_ring` (and `model_base`); it has the
axes the survey records, and its goal is the one of the Look-Compute-Move engine of
`Common/Round.lean`.  It lacks the **axis value** of the *visibility of a terminated agent*:
the model `M_inv` of the report, in which a terminated agent stays on its node for ever,
never moves, never communicates, and **cannot be told apart from an empty node**, is not a value
of any axis of the survey, so no generated model has it.  The model above is the model of the
report, in which the impossibility holds. -/
noncomputable def ringInvisibleModelWith (Q : Type) [Fintype Q] (assumptions : Assumptions) : Model where
  assumptions := assumptions
  World := RingInst
  Algo := Algo Q Unit
  goal A w := Succeeds A (startCfg A w.x) (fun _ _ => ())
  Solves A w := Succeeds A (startCfg A w.x) (fun _ _ => ())
  team w := w.k
  size w := w.n
  edges w := w.n
  degree _ := 2
  agents _ := 0
  colours _ := 0
  bits _ _ := Nat.log2 (Fintype.card Q)
  time A w := timeOf A w

/-- **The model of the ring family in the invisible-termination model `M_inv`, for the variant
"Rings and paths" of the survey.**  The assumptions are the survey's, for that variant. -/
noncomputable def ringInvisibleRingModel (Q : Type) [Fintype Q] : Model :=
  ringInvisibleModelWith Q Claims.dispersion.assumptions_ring

/-- **The model of the ring family in the invisible-termination model `M_inv`, for the variant
"Arbitrary graph, arbitrary initial configuration" of the survey**, restricted to the ring
instances.  The assumptions are the survey's, for that variant. -/
noncomputable def ringInvisibleBaseModel (Q : Type) [Fintype Q] : Model :=
  ringInvisibleModelWith Q Claims.dispersion.assumptions_base

/-- **The model `ringInvisibleRingModel` has the assumptions of the variant "Rings and paths"
of the survey.** -/
theorem ringInvisibleRingModel_assumptions (Q : Type) [Fintype Q] :
    (ringInvisibleRingModel Q).assumptions = Claims.dispersion.assumptions_ring := rfl

/-- **The model `ringInvisibleBaseModel` has the assumptions of the variant "Arbitrary graph,
arbitrary initial configuration" of the survey.** -/
theorem ringInvisibleBaseModel_assumptions (Q : Type) [Fintype Q] :
    (ringInvisibleBaseModel Q).assumptions = Claims.dispersion.assumptions_base := rfl

/-- **Success on every instance of the model gives success on every instance of the report.**
The instances of the model are indexed by `Fin k`, and those of the report by an arbitrary
finite type; the relabelling lemma carries the success from one to the other. -/
lemma solvestDet_of_solves {Q : Type} (A : Algo Q Unit)
    (hsol : ∀ w : RingInst, Succeeds A (startCfg A w.x) (fun _ _ => ())) : SolvesDet A := by
  intro I instF instD n x hn hk1 hk2
  letI : Fintype I := instF
  letI : DecidableEq I := instD
  -- the instance, transported to the index type `Fin (card I)`
  set k : ℕ := Fintype.card I with hkdef
  have hk1' : 1 ≤ k := by rw [hkdef]; exact hk1
  have hk2' : k ≤ n := by rw [hkdef]; exact hk2
  have he : I ≃ Fin k := Fintype.equivFin I
  set x' : Fin k → ZMod n := fun i => x (he.symm i) with hx'def
  have hs : Succeeds A (startCfg A x') (fun _ _ => ()) :=
    hsol ⟨n, hn, k, hk1', hk2', x'⟩
  have hcfg : ∀ j : Fin k, startCfg A x (he.symm j) = startCfg A x' j := by
    intro j
    apply Prod.ext
    · show x (he.symm j) = x' j
      rw [hx'def]
    · rfl
  -- the success is transported back
  obtain ⟨T, hT⟩ := hs
  refine ⟨T, ?_⟩
  intro i
  constructor
  · have hrel := run_relabel A he.symm (fun _ _ => ()) (fun _ _ => ()) (by intro j t; rfl)
      (startCfg A x') (startCfg A x) hcfg T (he i)
    rw [Equiv.symm_apply_apply he i] at hrel
    rw [hrel]
    exact (hT (he i)).1
  · intro i' j hne
    have h1 := run_relabel A he.symm (fun _ _ => ()) (fun _ _ => ()) (by intro j t; rfl)
      (startCfg A x') (startCfg A x) hcfg T (he i')
    have h2 := run_relabel A he.symm (fun _ _ => ()) (fun _ _ => ()) (by intro j t; rfl)
      (startCfg A x') (startCfg A x) hcfg T (he j)
    rw [Equiv.symm_apply_apply he i'] at h1
    rw [Equiv.symm_apply_apply he j] at h2
    intro heq
    have hpos : (run A (fun _ _ => ()) (startCfg A x') T (he i')).1
        = (run A (fun _ _ => ()) (startCfg A x') T (he j)).1 := by
      rw [← h1, ← h2]
      exact heq
    exact (hT (he i')).2 (he i') (he j) (fun h => hne (he.injective h)) hpos

/-- **The survey's open question of the variant "Rings and paths", in the shape of the
Framework.**  The question is *whether an algorithm with `O(1)` bits of memory disperses the
agents on a ring from an arbitrary initial configuration and terminates explicitly in `O(k)`
rounds*; the `Question` shape is the negation of a `Claim`, that is, the statement that no such
algorithm exists.

The generated obligation `Claims.dispersion.open_ring_dispersion_0` is `True`, because the
generator could not state the question in terms of a measure of the model; this is the
statement that is proved below. -/
def openRingTermination (M : Model) : Prop :=
  Question M (Bound.finite) (Bound.finite) (Bound.bigO (fun _ => 1))
    (Bound.bigO (fun w => M.team w))

/-- **No uniform deterministic algorithm terminates a dispersion on a ring**, in the model
`M_inv` in which a terminated agent is invisible.

This is the answer, in the negative, to the survey's open question of the variant "Rings and
paths" (*"is `O(1)`-bit dispersion with termination possible on rings?"*,
`Claims.dispersion.open_ring_dispersion_0`), stated in the `Question` shape of the Framework:
no algorithm with `O(1)` bits of memory disperses the agents on a ring from an arbitrary
initial configuration and terminates explicitly in `O(k)` rounds.

The proof is the report's (`proof/dispersion-ring.md`, §3, Theorem 1): the impossibility of a
uniform deterministic algorithm in the model `M_inv` (`no_deterministic_dispersion'`), applied to
the algorithms of the model through the relabelling lemma.

The state type `Q` is a parameter, and the impossibility holds for **every** `Q`: there is no
uniform deterministic algorithm, of any number of states, that terminates a dispersion on a
ring.  The assumptions are the ones of the variant the model is used for; note that the model is
the *anonymous* one (the survey records `ids = unique` for the variant), which makes the
impossibility stronger than the survey's question requires. -/
theorem no_terminating_dispersion_invisible (Q : Type) [Fintype Q] (assumptions : Assumptions) :
    openRingTermination (ringInvisibleModelWith Q assumptions) := by
  intro h
  obtain ⟨A, _, _, _, _, _, hsol⟩ := h
  have hsol' : ∀ w : RingInst, Succeeds A (startCfg A w.x) (fun _ _ => ()) := by
    intro w
    exact hsol w trivial
  exact no_deterministic_dispersion' Q A (solvestDet_of_solves A hsol')

/-- **No algorithm at all terminates a dispersion on a ring**, in the model `M_inv` in which a
terminated agent is invisible.

This is the strongest form of the answer to the survey's open question of the variant "Arbitrary
graph, arbitrary initial configuration" (*"can all agents terminate explicitly in `O(k)` rounds
without any knowledge of `k`, `m` or `Δ`?"*, `Claims.dispersion.open_base_dispersion_1`): not
only is there no algorithm that terminates in `O(k)` rounds with `O(1)` bits, there is **no
algorithm at all**, of any memory and of any time, that terminates a dispersion on a ring from
an arbitrary initial configuration.

The instances of the model are the ring instances of the variant, so this discharges the
question for those instances only; the question for arbitrary graphs is not settled by this
file. -/
theorem no_terminating_dispersion_at_all (Q : Type) [Fintype Q] (assumptions : Assumptions) :
    ¬ Claim (ringInvisibleModelWith Q assumptions) (Bound.finite) (Bound.finite)
      (Bound.finite) (Bound.finite) := by
  intro h
  obtain ⟨A, _, _, _, _, _, hsol⟩ := h
  have hsol' : ∀ w : RingInst, Succeeds A (startCfg A w.x) (fun _ _ => ()) := by
    intro w
    exact hsol w trivial
  exact no_deterministic_dispersion' Q A (solvestDet_of_solves A hsol')

/-- **The answer, in the negative, to the open question of the variant "Rings and paths"**,
in the model `M_inv`: no uniform deterministic algorithm terminates a dispersion on a ring.

This is `no_terminating_dispersion_invisible`, stated for the model of that variant, whose
assumptions are the survey's (`ringInvisibleRingModel_assumptions`). -/
theorem no_terminating_dispersion_invisible_ring (Q : Type) [Fintype Q] :
    openRingTermination (ringInvisibleRingModel Q) :=
  no_terminating_dispersion_invisible Q Claims.dispersion.assumptions_ring

/-- **The answer, in the negative, to the open question of the variant "Arbitrary graph,
arbitrary initial configuration"** (restricted to the ring instances), in the model `M_inv`:
no uniform deterministic algorithm terminates a dispersion on a ring.

This is `no_terminating_dispersion_invisible`, stated for the model of that variant, whose
assumptions are the survey's (`ringInvisibleBaseModel_assumptions`). -/
theorem no_terminating_dispersion_invisible_base (Q : Type) [Fintype Q] :
    openRingTermination (ringInvisibleBaseModel Q) :=
  no_terminating_dispersion_invisible Q Claims.dispersion.assumptions_base

/-- **No algorithm at all terminates a dispersion on a ring**, in the model `M_inv`, for the
model of the variant "Rings and paths". -/
theorem no_terminating_dispersion_at_all_ring (Q : Type) [Fintype Q] :
    ¬ Claim (ringInvisibleRingModel Q) (Bound.finite) (Bound.finite)
      (Bound.finite) (Bound.finite) :=
  no_terminating_dispersion_at_all Q Claims.dispersion.assumptions_ring

/-- **No algorithm at all terminates a dispersion on a ring**, in the model `M_inv`, for the
model of the variant "Arbitrary graph, arbitrary initial configuration" (restricted to the
ring instances). -/
theorem no_terminating_dispersion_at_all_base (Q : Type) [Fintype Q] :
    ¬ Claim (ringInvisibleBaseModel Q) (Bound.finite) (Bound.finite)
      (Bound.finite) (Bound.finite) :=
  no_terminating_dispersion_at_all Q Claims.dispersion.assumptions_base

end Model

end Invisible

/-! ## Part 2: the ring, in the visible-termination model `M_vis` -/

namespace Visible

open MobilityMatters.Theorems.DispersionRingVisible

/-- An **instance** of the model `M_vis`: a ring of `n ≥ 3` nodes with a port labelling, `k`
agents with `1 ≤ k ≤ n`, the initial configuration of the agents, and a sequence of Local
Leader Elections that is well-formed on that configuration.  Several agents may share a node. -/
structure VisInst where
  /-- The number of nodes of the ring. -/
  n : ℕ
  /-- The ring has at least three nodes. -/
  hn : 3 ≤ n
  /-- The number of agents. -/
  k : ℕ
  /-- There is at least one agent. -/
  hk : 1 ≤ k
  /-- There are at most as many agents as nodes. -/
  hkn : k ≤ n
  /-- The port labelling of the ring. -/
  lab : Lab n
  /-- The Local Leader Elections, one per round. -/
  el : Election n k
  /-- The initial configuration of the agents. -/
  c₀ : Config n k
  /-- Every agent starts active, and has not moved yet. -/
  hc0 : ∀ i, (c₀ i).2 = ⟨.active, none⟩
  /-- The elections are well-formed: at every node that holds an active agent and no
  terminated agent, the election names one of the active agents of the node. -/
  hwf : ElectionOK lab el c₀

/-- **Straight-Settle**, the algorithm of the model `M_vis`: every agent keeps the same
direction around the ring, and at every node at which no agent has settled yet the Local
Leader Election names one agent, which settles there. -/
structure StraightSettle where
  /-- The run of the algorithm on an instance. -/
  run : ∀ (n k : ℕ) (lab : Lab n) (el : Election n k) (c₀ : Config n k), ℕ → Config n k

/-- **The canonical Straight-Settle**: the algorithm of the report, with the Local Leader
Election supplied by the instance. -/
def straightSettleAlgo : StraightSettle :=
  ⟨fun _ _ lab el c₀ => MobilityMatters.Theorems.DispersionRingVisible.run lab el c₀⟩

/-- **The memory of Straight-Settle, in bits.**  The state of an agent is its status (two
values) and the port through which it entered its node (three values), that is six states,
which is three bits (`card_agentState = 6`).  Nothing else is stored, because the Local Leader
Election is abstracted. -/
def straightSettleBits : ℕ := 3

/-- **The model of the ring family in the visible-termination model `M_vis`**, for the given
assumptions of a variant.

The success condition is the survey's: every agent has terminated by some round, and the final
positions of the agents are pairwise distinct, that is, the configuration is dispersed.  The
measures are the survey's: the memory is the number of bits of the state of an agent (three
for Straight-Settle), and the time is the number of rounds the algorithm needs, which is `k`
for Straight-Settle: every agent has terminated by the end of round `k - 1`.

**Why this model, and not the generated one.**  The generated model of the variants of this
family is `MobilityMatters.Survey.Dispersion.Models.model_ring` (and `model_base`); it lacks
the **axis value** of the *sensing of a terminated agent*: the model `M_vis` of the report, in
which an agent can tell a node holding a terminated agent from an empty node, is not a value of
any axis of the survey (the survey's `memory` axis records `nodeMemory = none` for this
variant), so no generated model has it.  The model above is the model of the report, in which
the positive answer holds. -/
def ringVisibleModelWith (assumptions : Assumptions) : Model where
  assumptions := assumptions
  World := VisInst
  Algo := StraightSettle
  goal A w := AllTerminated (A.run w.n w.k w.lab w.el w.c₀ w.k) ∧
    Dispersed (A.run w.n w.k w.lab w.el w.c₀ w.k)
  Solves A w := AllTerminated (A.run w.n w.k w.lab w.el w.c₀ w.k) ∧
    Dispersed (A.run w.n w.k w.lab w.el w.c₀ w.k)
  team w := w.k
  size w := w.n
  edges w := w.n
  degree _ := 2
  agents _ := 0
  colours _ := 0
  bits _ _ := straightSettleBits
  time _ w := w.k

/-- **The model of the ring family in the visible-termination model `M_vis`, for the variant
"Rings and paths" of the survey.**  The assumptions are the survey's, for that variant. -/
def ringVisibleRingModel : Model := ringVisibleModelWith Claims.dispersion.assumptions_ring

/-- **The model `ringVisibleRingModel` has the assumptions of the variant "Rings and paths"
of the survey.** -/
theorem ringVisibleRingModel_assumptions :
    (ringVisibleRingModel).assumptions = Claims.dispersion.assumptions_ring := rfl

/-- **An instance of `M_vis`** (the inhabitation witness of the claim below): the ring of
three nodes, one agent at node `0`, every election naming it. -/
def visInstOne : VisInst where
  n := 3
  hn := le_rfl
  k := 1
  hk := le_rfl
  hkn := by norm_num
  lab := fun _ => true
  el := fun _ _ => some 0
  c₀ := fun _ => (0, ⟨.active, none⟩)
  hc0 := fun _ => rfl
  hwf := by
    intro t x ⟨i, hx, ha⟩ _
    exact ⟨i, hx, ha, by rw [Subsingleton.elim i 0]⟩

/-- **Theorem 2 of the report: in the model `M_vis`, `O(1)`-bit dispersion on a ring with
termination in `O(k)` rounds is possible.**

This is the positive answer to the survey's open question of the variant "Rings and paths"
(*"is `O(1)`-bit dispersion with termination possible on rings?"*,
`Claims.dispersion.open_ring_dispersion_0`), stated in the shape of the Framework: some
algorithm with `O(1)` bits of memory meets the goal (every agent terminated, the configuration
dispersed) in `O(k)` rounds, in every instance.

**The deviation from the survey's variant must be read.**  The model `M_vis` gives the agents
**one extra bit of sensing**: they can tell a node that holds a terminated agent from an empty
node.  The survey's variant "Rings and paths" does not record this axis, and the model of the
papers of Molla–Moses and Das–Bose–Sau does not grant it: in that model the answer to the
survey's question is **no** (`no_terminating_dispersion_invisible`).  So this theorem answers
the survey's question *with* the extra bit, and not without it; the survey's own recorded
results for the variant (the `O(log n)` bits in `O(n)` rounds of [Augustine2018Tradeoffs] and
the `O(log k)` bits in `O(k)` rounds of [Kshemkalyani2025Almost]) are **not** discharged
here, because those results are stated for the algorithms with identifiers of the variant. -/
theorem straight_settle_terminates (assumptions : Assumptions) :
    Claim (ringVisibleModelWith assumptions) (Bound.finite) (Bound.finite)
      (Bound.bigO (fun _ => 1)) (Bound.bigO (fun w => (ringVisibleModelWith assumptions).team w)) := by
  refine ⟨straightSettleAlgo, ?_, ?_, ?_, ?_, ⟨visInstOne, trivial⟩, ?_⟩
  · -- the number of agents is not constrained by the claim
    trivial
  · -- the number of colours is not constrained by the claim
    trivial
  · -- the memory: three bits per agent
    refine ⟨2, fun w => ?_⟩
    show (3 : ℕ) ≤ 2 * 1 + 2
    omega
  · -- the time: `k` rounds
    refine TimeHolds.of_holds ⟨1, fun w => ?_⟩ (fun _ => trivial)
    show w.k ≤ 1 * w.k + 1
    omega
  · -- the goal, in every instance
    intro w _
    have h := straightSettle (n := w.n) (k := w.k) (lab := w.lab) (el := w.el) (c₀ := w.c₀)
      w.hn w.hk w.hkn w.hc0 w.hwf
    exact h

/-- **The positive answer to the open question of the variant "Rings and paths"**, in the model
`M_vis`: some algorithm with `O(1)` bits of memory disperses the agents on a ring from any
initial configuration and terminates explicitly in `O(k)` rounds.

This is `straight_settle_terminates`, stated for the model of that variant, whose assumptions
are the survey's (`ringVisibleRingModel_assumptions`). -/
theorem straight_settle_terminates_ring :
    Claim ringVisibleRingModel (Bound.finite) (Bound.finite)
      (Bound.bigO (fun _ => 1)) (Bound.bigO (fun w => ringVisibleRingModel.team w)) :=
  straight_settle_terminates Claims.dispersion.assumptions_ring

end Visible

/-! ## Part 3: more agents than nodes -/

namespace More

open MobilityMatters.Theorems.DispersionMoreAgentsLowerBound

/-- An **instance** of the model: the path with `n ≥ 3` nodes, with `k` agents, all of them
at the root `v₀`. -/
structure PathInst where
  /-- The number of nodes of the path. -/
  n : ℕ
  /-- The path has at least three nodes. -/
  hn : 3 ≤ n
  /-- The number of nodes is not zero, so that the path has a root. -/
  hnz : NeZero n

/-- **The goal is reached at the round `T`**: every node of the path holds at most `⌈k/n⌉`
agents.  This is the balanced configuration of the report (§1), that is, the goal of the
variant "More agents than nodes". -/
def Reached {n k : ℕ} (hnz : NeZero n) (strat : Strategy n k) (T : ℕ) : Prop := by
  letI := hnz
  exact Balanced (capacity n k) (run strat T (Fin.last T))

/-- **The model of the family `dispersion` for the variant "More agents than nodes"**: the
path with `n ≥ 3` nodes, `k` agents at the root, and the agents as strong as possible.

An algorithm is a strategy together with the round at which it claims to have reached the
goal; the success condition is that the claim is true, that is, that the strategy is legal
and that the goal is indeed reached at the claimed round.  This is the usual way of measuring
a time bound: the algorithm's time is the round at which it announces the goal, and the goal
condition checks the announcement.

The goal is the survey's: every node holds at most `⌈k/n⌉` agents, the *balanced*
configuration of the variant "More agents than nodes".  The measures are the survey's: the
time is the claimed round, and the memory is not measured (the model allows unlimited memory,
which is what makes the lower bound hold for every model).

**Why this model, and not the generated one.**  The generated model of this variant is
`MobilityMatters.Survey.Dispersion.Models.model_more_agents`; it lacks the **axis value** of the
*topology*: the survey records `topology = arbitrary` for this variant, and the theorem of the
report (and of the library, `Theorems/DispersionMoreAgentsLowerBound.lean`) is about the
**path**, the tree of maximum degree two, on which the bound holds.  The model above is the
model of the report. -/
noncomputable def moreAgentsModel (k : ℕ) : Model where
  assumptions := Claims.dispersion.assumptions_more_agents
  World := PathInst
  Algo := ∀ n : ℕ, Strategy n k × ℕ
  goal A w := Reached w.hnz (A w.n).1 (A w.n).2
  Solves A w := Legal (A w.n).1 ∧ Reached w.hnz (A w.n).1 (A w.n).2
  team _ := k
  size w := w.n
  edges w := w.n - 1
  degree _ := 2
  agents _ := k
  colours _ := 0
  bits _ _ := 0
  time A w := (A w.n).2

/-- **The model `moreAgentsModel` has the assumptions of the variant "More agents than nodes"
of the survey.** -/
theorem moreAgentsModel_assumptions (k : ℕ) :
    (moreAgentsModel k).assumptions = Claims.dispersion.assumptions_more_agents := rfl

/-- **Theorem A of the report, in the `Ω`-shape of the Framework**: on the path with `n`
nodes, with `k` agents at the root, every strategy that reaches the balanced configuration
(at most `⌈k/n⌉` agents on every node) needs at least `⌈k/⌈k/n⌉⌉ - 1` rounds.
The survey does not record this bound: for the variant "More agents than nodes" it records the
`Ω(k)` path argument as *stated for `k ≤ n`*, and no time lower bound for `k > n` is published
(so the generated file has no proposition for it).  The bound is stated here in the shape of
the Framework, and it answers part of the survey's open question `open_more_agents_dispersion_1`
(*"is `O(k)` time possible for rooted configurations when `k > n`, matching the `k ≤ n` case?"*):
for large `n` the bound is `k - 1` rounds, so `O(k)` time is possible only if `k = Ω(n)`. -/
theorem more_agents_needsOmega (k : ℕ) (hk : 1 ≤ k) :
    NeedsOmega (moreAgentsModel k) (fun alg w => (moreAgentsModel k).time alg w)
      (fun w => Nat.ceil ((k : ℚ) / capacity w.n k) - 1) := by
  intro alg hsol
  refine ⟨1, Nat.zero_lt_one, fun N => ?_⟩
  -- on every instance, the goal is reached no earlier than the bound
  have htime : ∀ w : PathInst,
      Nat.ceil ((k : ℚ) / capacity w.n k) - 1 ≤ (alg w.n).2 := by
    intro w
    letI : NeZero w.n := w.hnz
    have h3n : 3 ≤ w.n := w.hn
    have h2n : 2 ≤ w.n := by omega
    obtain ⟨hlegal, hT⟩ := hsol w trivial
    exact theoremA_rounds (n := w.n) (k := k) h2n hk (alg w.n).1 hlegal (alg w.n).2 hT
  set w : PathInst := ⟨max N 3, by omega, ⟨by omega⟩⟩ with hw
  refine ⟨w, trivial, ?_, ?_⟩
  · -- the instance is large enough
    simp only [hw]
    show (max N 3 : ℕ) ≥ N
    omega
  · -- the bound on the round at which the goal is reached
    show Nat.ceil ((k : ℚ) / capacity w.n k) - 1 ≤ 1 * (alg w.n).2 + 1
    have h := htime w
    rw [Nat.one_mul]
    exact Nat.le_add_right_of_le h

/-- **Theorem A of the report, in the `⌈n/2⌉` form.**  On the path with `n` nodes, with `k ≥ n-1`
agents at the root, every strategy that reaches the balanced configuration needs at least
`⌈n/2⌉ - 1` rounds.

This is the form of the report (Theorem A), which is stated for `k ≥ n - 1`; the `Ω`-shape of
the Framework does not express it, because the hypothesis `k ≥ n - 1` restricts the family of
instances to the paths with at most `k + 1` nodes, and the `Ω`-shape asks for instances of
arbitrarily large size. -/
theorem more_agents_needs_half (k : ℕ) (hk : 1 ≤ k) (w : PathInst) (hkn : w.n - 1 ≤ k)
    (A : (moreAgentsModel k).Algo) (hlegal : Legal (A w.n).1)
    (T : ℕ) (hT : Reached w.hnz (A w.n).1 T) :
    Nat.ceil ((w.n : ℚ) / 2) - 1 ≤ T := by
  letI : NeZero w.n := w.hnz
  have h3n : 3 ≤ w.n := w.hn
  exact theoremA_half (n := w.n) (k := k) (by omega) hk hkn (A w.n).1 hlegal T hT

end More

end MobilityMatters.Formalization.ObligationsDispersion
