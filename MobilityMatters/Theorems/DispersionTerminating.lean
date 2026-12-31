module

public import MobilityMatters.Theorems.DispersionRingInvisible

@[expose] public section

/-!
# Explicit termination of dispersion in the base variant: the negative answer of
# `proof/dispersion-terminating.md`

This file formalises the **negative** answer of the report `proof/dispersion-terminating.md`
(*Explicit termination of dispersion on arbitrary graphs: a negative answer in the
invisible-terminated-agent model, and the obstruction is exactly the `k = 1` instance*), namely
its **Theorem A**, its **Theorem B** (the dichotomy) and its **Corollary B.1**:

> **Theorem A.** Let `A` be an algorithm for the base variant that satisfies (K1) and that is
> meant to solve dispersion **with explicit termination** (T1, hence also T2) from **arbitrary**
> initial configurations, in `M_inv`.  Then `A` fails on some instance.  More precisely, there is
> a failing instance of one of the following two shapes, on a ring `C_n`:
>
> * **(a) a rooted instance:** `n-1` agents, all starting at node `0` of `C_n`; or
> * **(b) an instance with `k = n` agents:** `n-1` agents starting together at node `0` of `C_n`,
>   and one agent, alone, starting at a node `u` at ring distance `≥ 2t+2` from node `0`, where
>   `t` is the round in which the lone agent terminates.
>
> In case (b) the failure is *caused* by the lone agent: the `n-1` other agents behave exactly
> as they would if the lone agent were not there, and the final configuration has two agents on
> one node.

> **Corollary B.1.** For every algorithm in the base variant with explicit termination, the set
> of instances on which it succeeds is a proper subset of the legal instances.  Explicit
> termination is therefore impossible "on all instances", and in particular impossible in `O(k)`
> rounds without any knowledge of `k`, `m` or `Delta`.

The report's proof is the classical "a small instance's run embeds in a larger one" argument
(Angluin 1980, Itai & Rodeh 1990), with an *invisible* terminated agent playing the role of the
undetectable intruder.  The same argument in the **anonymous** model is formalised in
`MobilityMatters.Theorems.DispersionRingInvisible`; this file redoes it for the **base** variant
of the survey (agents with unique identifiers, local communication, synchronous rounds) and adds
the `O(k)` time requirement of the survey's question.

## Linkage (audit task 327)

Class (c): a result in its own model (the anonymous `M_inv` model of `DispersionRingInvisible`
with the coin carrying an identifier), not a proof of a generated row. Work-registry id
`dispersion-unique-id-invisible-stop-obstruction`, canonical theorems
`no_base_terminating_dispersion` and `no_base_terminating_dispersion_within`. No file imports it
except the umbrella `MobilityMatters.lean`, and no record of `data/statement-catalogue.json` is
proved from it. A bridge to the generated base model is missing. What differs: the instances
are rings only; terminated agents are invisible (`M_inv`), which is not an axis of the survey;
the rule is uniform (K1: no dependence on `n`, `m`, `k`, `Delta`, `D`); and the executions are
this file's own, not those of the generated model. The statement over the Framework model with
the base assumptions, `no_terminating_dispersion_invisible_base`
(`Formalization/ObligationsDispersion.lean`), is derived from `DispersionRingInvisible.lean`
(anonymous agents), not from this file.

## The model

The report's model of the **base** variant of the survey (report, §1.1–§1.4):

* a connected graph; the instances used by the proof are rings `C_n` (`n ≥ 3`), written `ZMod n`
  with the *oriented* port labelling (port `0` leads clockwise at every node), which the
  adversary is free to choose;
* `k ≤ n` agents with **pairwise distinct identifiers**; the identifiers are data of the
  instance, and the transition rule may **not** depend on `n`, `m`, `k`, `Delta` or `D`
  (the **uniformity** hypothesis (K1) of the report);
* **synchronous rounds** and **local communication**: an agent sees the agents co-located with
  it, and reads their memory;
* **no faults**;
* the model `M_inv`: a **terminated agent stays on its node for ever, never moves, never
  communicates, and cannot be told apart from an empty node** (Molla & Moses 2019, Das, Bose &
  Sau 2021);
* the **goal**: a *dispersed* configuration (at most one agent per node) **and** every agent
  explicitly terminated, within `C·k` rounds for an absolute constant `C` (hypothesis (K2) of the
  report: the time bound is a promise on *all* instances, including the instance with a single
  agent).

The model of the anonymous file `DispersionRingInvisible` is reused as it stands: the "coin" of
the anonymous model is used here to carry the **identifier** of the agent, so that the rule of
the base variant sees

* its own identifier (through its own coin), and
* the identifiers of the co-located **active** agents (through the view, which is the multiset
  of the `(state, coin)` of the other active agents at the agent's node).

Nothing else changes: the rule is still a fixed function of the local data, so an agent knows
neither `n`, nor `m`, nor `k`, nor `Delta`; the identifiers are the only instance-dependent
input, exactly as the report requires.

**What is *not* modelled.** The report distinguishes two notions of explicit termination, (T1)
a local *reservation* and (T2) a *global certificate*; T2 implies T1.  The model of this file
records the *run-level* property — "at some round `T`, every agent has stopped and the final
configuration is dispersed" — which is what the negative result needs.  The epistemic part of T2
(an agent stops only when it *knows* that the configuration is dispersed) is not modelled; the
impossibility therefore holds a fortiori, since the requirement imposed on the algorithm here is
weaker than the one of the report.

The **probabilistic** part of the report (Theorem A', the bound `σ(A) ≤ 1/(1+p)`) is *not*
formalised: the base variant of the survey is deterministic, and the measure-theoretic
machinery of the anonymous file's counterpart is not needed for the deterministic statement.

## The proof, in outline

The proof follows report, §3 and §4.1, step by step.

1. **Step 1 (the lone agent).**  The lone agent of the `k = 1` instance never meets anybody, so
   its run on the universal cover `ℤ` depends only on its identifier, and *not* on `n`
   (`step1_lone_terminates`, `step1_displacement`); this is the report's Lemma 1.
2. **Step 2 (a big group).**  The `n-1` agents at node `0` disperse on `n-1` distinct nodes, so
   one of them ends far from `0` (`step2_pigeonhole`); this is the report's Lemma 4 and the
   counting of a ball in a cycle.
3. **Step 3 (the combined instance).**  The lone agent is placed at `u := z* - x`, at ring
   distance `≥ 2t+1` from the group (`step3_placement`), and the **coupling lemma**
   (`step3_coupling`) says that the group behaves in the combined instance exactly as it
   behaves in the instance without the lone agent (`group_as_in_G`), while the lone agent
   terminates at `z*`.
4. **Step 4 (the conclusion).**  The lone agent has terminated *invisibly* on a node that the
   group occupies, so the final configuration of the combined instance is not dispersed: the
   instance fails (`step4_combined_fails`).  This is the report's Lemma 3 and the end of the
   proof of Theorem A.
5. **Theorem A and Corollary B.1.**  `failing_instance` and `no_base_terminating_dispersion`.
6. **The `O(k)` version.**  `failing_instance_within` and
   `no_base_terminating_dispersion_within`: the failing instance has at most `6C+5` nodes and
   exactly `k = n` agents, and the lone agent stops by round `C` (report, Remark 4.1.1).
7. **Theorem B (the dichotomy).**  `base_dichotomy`: either the lone agent of the `k = 1`
   instance never terminates — and then the algorithm already fails on that instance — or it
   terminates at some round `t`, and then the algorithm fails on a rooted instance or on a
   ring with `k = n` agents.  In other words, **the obstruction is exactly the `k = 1`
   instance**.

## Correspondence with the human proof

| human proof (report `proof/dispersion-terminating.md`) | Lean declaration | status |
|---|---|---|
| §1.1–§1.4: the model of the base variant (identifiers, local communication, synchronous rounds, uniform rule, `M_inv`) | `BaseAlgo`, `baseCoins`, `startCfg`, `groupInstance`, `combInstance`, `groupCoins`, `combCoins` | proved |
| §1.1 (K1): the rule does not depend on `n`, `m`, `k`, `Delta` | the type of `BaseAlgo` (the rule is a fixed function of the local data) | proved |
| §1.4: the goal (dispersed configuration + every agent stopped) and the `O(k)` bound (K2) | `Succeeds`, `SucceedsWithin`, `SolvesBase`, `SolvesBaseWithin` | proved |
| §3, Lemma 1: the lone agent's run does not depend on `n` | `lone_dead_of_run`, `step1_lone_terminates`, `step1_lone_terminates_at`, `step1_displacement` | proved |
| §3, Lemma 4 and §4.1: a final position of the group far from `0` | `step2_pigeonhole` | proved |
| §3, Lemma 2: the coupling lemma (a distant lone agent is invisible to a group) | `step3_coupling` (the imported `coupling` / `coupling_aux`), `group_as_in_G` | proved |
| §4.1: the placement `u := z* - x` and the separation `dist(u, 0) ≥ 2t+2` | `step3_placement` | proved |
| §3, Lemma 3: a terminated agent wastes a node | `step4_combined_fails` (the imported `combined_run_fails`) | proved |
| §4.1, Theorem A: the algorithm fails on a ring with `k = n` agents | `failing_instance` | proved |
| §4.3, Theorem B: the dichotomy; the obstruction is the `k = 1` instance | `base_dichotomy` | proved |
| §4.3, Corollary B.1: the algorithm succeeds on a proper subset of the instances | `no_base_terminating_dispersion` | proved |
| §4.1, Remark 4.1.1: the `O(k)` bound makes the failing instance local (`n ≤ 6C+5`) | `failing_instance_within`, `no_base_terminating_dispersion_within` | proved |
| §4.2, Theorem A': the quantitative bound `σ(A) ≤ 1/(1+p)` | — | **not formalised** (measure theory) |
| §4.4, Theorem C: knowing `k` gives a positive answer | — | **not formalised** (it is a positive statement, not an obstruction) |
| §4.5: the model `M_det`, in which a terminated agent is detectable | — | **not formalised** (the report's own caveat: the negative answer does not transfer) |

Two constants differ from the report, harmlessly.  The report asks for the separation
`dist(u, 0) ≥ 2t+2`, where `t` is the lone agent's termination round; the separation `2t+1`
used here (the one of the anonymous formalisation) is enough, because the two balls of radius
`t` around `0` and around `u` are then still disjoint.  The report's failing instance needs
`n ≥ 6t+5` nodes; the one built here has `n = 6(t+1)+5` nodes, i.e. the same number up to the
shift of the index of the termination round.
-/

namespace MobilityMatters.Theorems.DispersionTerminating

open MobilityMatters.Theorems.DispersionRingInvisible

/-! ## The model: the base variant of the dispersion problem -/

variable {S : Type}

/-- **An algorithm for the base variant of the dispersion problem.**

The base variant of the survey gives every agent a **unique identifier** and lets the agents
**communicate locally** (agents on the same node read each other's memory).  Both are obtained
from the model of the anonymous file `DispersionRingInvisible` by using the "coin" of that model
to carry the **identifier** of the agent: the coin of agent `i` is the constant stream
`fun _ => ids i`, so

* the rule of the algorithm sees **its own identifier** through its own coin, and
* the rule sees the **identifiers of the co-located active agents** through the view, which is
  the multiset of the `(state, coin)` of the other active agents at the agent's node.

Nothing else changes, and in particular the rule is a *fixed* function of the local data: it
mentions neither the number of nodes `n`, nor the number of edges `m`, nor the number of agents
`k`, nor `Delta`.  This is the **uniformity** hypothesis (K1) of the report, and it is what makes
the lone agent's behaviour independent of the size of the ring.

The identifiers are natural numbers, pairwise distinct within an instance; the *range* of the
identifiers is irrelevant for the argument (report, Remark 4.1.3), because the rule is the same
for every instance. -/
abbrev BaseAlgo (S : Type) := Algo S ℕ

variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G] [CommRing G]

/-- The coins of an instance of the base variant: the "coin" of agent `i` is its identifier,
which is constant in time. -/
def baseCoins (ids : I → ℕ) : I → ℕ → ℕ := fun i _ => ids i

/-- **The algorithm succeeds on the instance.**  Every agent has stopped by some round, and the
final configuration is dispersed (the final positions are pairwise distinct).  This is the
run-level form of the goal of the report (§1.4): a terminated agent stays on its node for ever,
so it is part of the final configuration. -/
def BaseSucceeds (A : BaseAlgo S) (ids : I → ℕ) (x : I → G) : Prop :=
  Succeeds A (startCfg A x) (baseCoins ids)

/-- **The algorithm solves the base variant with explicit termination.**  The hypothesis of
Theorem A: on every ring `C_n` with `n ≥ 3`, from every initial configuration with `k` agents,
`1 ≤ k ≤ n`, carrying pairwise distinct identifiers, the algorithm reaches a dispersed
configuration in which every agent has stopped.

The quantifier over the identifiers is what makes this the *base* variant: the same rule must
work for every assignment of pairwise distinct identifiers to the agents. -/
def SolvesBase (A : BaseAlgo S) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) (ids : I → ℕ) (x : I → ZMod n),
    3 ≤ n → 1 ≤ Fintype.card I → Fintype.card I ≤ n → Function.Injective ids →
    BaseSucceeds A ids x

/-- **The algorithm succeeds within `C·k` rounds.**  The same goal, with the time bound of the
survey's question: the dispersed configuration is reached *and* every agent has stopped by
round `C · k`, where `k` is the number of agents of the instance.

This is hypothesis (K2) of the report: the time complexity of an algorithm is the maximum
number of steps until the execution reaches a legitimate configuration, the maximum being taken
over all initial configurations; in particular the bound is a promise on the instance with a
single agent, whose `k` is `1`. -/
def SucceedsWithin (A : BaseAlgo S) (ids : I → ℕ) (x : I → G) (C : ℕ) : Prop :=
  ∃ T, T ≤ C * Fintype.card I ∧
    (∀ i, (run A (baseCoins ids) (startCfg A x) T i).2.dead = true) ∧
    (∀ i j, i ≠ j → (run A (baseCoins ids) (startCfg A x) T i).1
        ≠ (run A (baseCoins ids) (startCfg A x) T j).1)

/-- **The algorithm solves the base variant with explicit termination in `O(k)` rounds.**  The
hypothesis of the main theorem of this file: as `SolvesBase`, and with the additional promise
that every agent has stopped by round `C · k`. -/
def SolvesBaseWithin (A : BaseAlgo S) (C : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) (ids : I → ℕ) (x : I → ZMod n),
    3 ≤ n → 1 ≤ Fintype.card I → Fintype.card I ≤ n → Function.Injective ids →
    SucceedsWithin A ids x C

/-- Success within `C·k` rounds implies success. -/
theorem SucceedsWithin.succeeds {A : BaseAlgo S} {ids : I → ℕ} {x : I → G} {C : ℕ}
    (h : SucceedsWithin A ids x C) : Succeeds A (startCfg A x) (baseCoins ids) := by
  obtain ⟨T, _, hdead, hpos⟩ := h
  exact ⟨T, fun i => ⟨hdead i, hpos⟩⟩

/-! ## The instances of the report -/

/-- The **`k = 1` instance** (the report's instance `(L)`): a single agent, with identifier `0`,
alone on the ring `C_n`. -/
def loneInstance (A : BaseAlgo S) (n : ℕ) : Cfg (Fin 1) (ZMod n) S :=
  startCfg A (fun _ => 0)

/-- The **instance `(G)`** of the report: `m` agents, with identifiers `1, …, m`, all starting
together at node `0` of the ring `C_n`. -/
def groupInstance (A : BaseAlgo S) (m n : ℕ) : Cfg (Fin m) (ZMod n) S :=
  startCfg A (fun _ => 0)

/-- The **instance `(I)`** of the report: the `m` agents of the group at node `0`, and the lone
agent, with identifier `0`, alone at node `u`.  It has `k = m + 1` agents on `m + 1` nodes, so
`k = n`. -/
def combInstance (A : BaseAlgo S) (m n : ℕ) (u : ZMod n) : Cfg (Option (Fin m)) (ZMod n) S :=
  startCfg A (fun i => match i with
    | none => u
    | some _ => 0)

/-- The identifier of the lone agent: `0`. -/
def loneIds : Fin 1 → ℕ := fun _ => 0

/-- The identifiers of the group: `1, …, m`.  They are pairwise distinct, and none of them is
the identifier `0` of the lone agent. -/
def groupIds (m : ℕ) : Fin m → ℕ := fun j => (j : ℕ) + 1

/-- The identifiers of the combined instance: `0` for the lone agent, `1, …, m` for the group. -/
def combIds (m : ℕ) : Option (Fin m) → ℕ := fun i => match i with
  | none => 0
  | some j => (j : ℕ) + 1

/-- The coins of the group: the identifier of the agent, constant in time. -/
def groupCoins (m : ℕ) : Fin m → ℕ → ℕ := fun j _ => groupIds m j

/-- The coins of the combined instance. -/
def combCoins (m : ℕ) : Option (Fin m) → ℕ → ℕ := fun i _ => combIds m i

/-- The identifiers of the group are pairwise distinct. -/
theorem groupIds_injective (m : ℕ) : Function.Injective (groupIds m) := by
  intro a b hab
  have h : (a : ℕ) + 1 = (b : ℕ) + 1 := by simpa [groupIds] using hab
  apply Fin.ext
  have hv : a.val = b.val := by omega
  exact hv

/-- The identifiers of the combined instance are pairwise distinct. -/
theorem combIds_injective (m : ℕ) : Function.Injective (combIds m) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => simp [combIds] at hab
  | some a =>
    cases b with
    | none => simp [combIds] at hab
    | some b =>
      have h : (a : ℕ) + 1 = (b : ℕ) + 1 := by simpa [combIds] using hab
      have hv : a.val = b.val := by omega
      exact congrArg some (Fin.ext hv)

/-- The coins of the combined instance are the coins of the group and of the lone agent, as
the coupling lemma of the anonymous file expects. -/
theorem combCoins_eq_instCoins (m : ℕ) :
    combCoins m = instCoins (groupCoins m) (fun _ => 0) := by
  funext i t
  cases i with
  | none => rfl
  | some j => rfl

/-- The group instance is the genuine instance of the report: `m` agents, with the identifiers
`1, …, m`, all at node `0`. -/
theorem groupInstance_eq (A : BaseAlgo S) (m n : ℕ) :
    groupInstance A m n = startCfg A (fun _ => 0) := rfl

/-- The coins of the group instance are the coins of the identifiers `1, …, m`. -/
theorem groupCoins_eq (m : ℕ) : groupCoins m = baseCoins (groupIds m) := rfl

/-- The combined instance is the genuine instance of the report: the `m` agents of the group at
node `0` and the lone agent, with the identifier `0`, at node `u`. -/
theorem combInstance_eq (A : BaseAlgo S) (m n : ℕ) (u : ZMod n) :
    combInstance A m n u = startCfg A (fun i => match i with
      | none => u
      | some _ => 0) := rfl

/-- The coins of the combined instance are the coins of the identifiers `0, 1, …, m`. -/
theorem combCoins_eq (m : ℕ) : combCoins m = baseCoins (combIds m) := rfl

/-! ## Step 1: the lone agent of the `k = 1` instance -/

/-- **Step 1 of the report (the run on the ring is the run on the universal cover).**  The
local information of a lone agent standing at node `a` of `C_n` after `r` rounds is the one of
its run on the universal cover `ℤ`; in particular its termination flag is the same, and this
does not depend on `n`.

This is `lone_ring_run` of the anonymous file, read in the direction that is needed here. -/
theorem lone_dead_of_run (A : BaseAlgo S) (n : ℕ) (a : ZMod n) (r : ℕ) :
    (run A (loneCoins (fun _ => 0)) (loneCfg A a) r 0).2.dead = (loneLine A (fun _ => 0) r).2.dead := by
  have h := lone_ring_run A (fun _ => 0) n a r
  have h2 : (run A (loneCoins (fun _ => 0)) (loneCfg A a) r 0).2 = (loneLine A (fun _ => 0) r).2 := by
    rw [h]
  rw [h2]

/-- **Step 1 of the report (Lemma 1: homogeneity; the universal cover).**  If the algorithm
solves the base variant, then the lone agent of the `k = 1` instance terminates, and the round
in which it terminates and its displacement do not depend on the size of the ring.

The lone agent never meets anybody, so its view is always empty and its behaviour depends only
on its own identifier; this is the "the trajectory of `c` is a function of its identifier and
its own coins only, and *not* of `n`" of the report.  The run on the universal cover `ℤ` is
`loneLine`, and `lone_ring_run` (of the anonymous file) says that the run on `C_n` is its image
modulo `n`. -/
theorem step1_lone_terminates (A : BaseAlgo S) (hsucc : SolvesBase A) :
    ∃ T, (loneLine A (fun _ => 0) T).2.dead = true := by
  obtain ⟨T, hT⟩ := hsucc (Fin 1) 3 (loneIds) (fun _ => (0 : ZMod 3))
    (by omega) (by simp) (by simp) (by decide)
  have h0 : (run A (loneCoins (fun _ => 0)) (loneCfg A (0 : ZMod 3)) T 0).2.dead = true := by
    exact (hT 0).1
  rw [lone_dead_of_run A 3 (0 : ZMod 3) T] at h0
  exact ⟨T, h0⟩

/-- **Step 1 of the report.**  The lone agent of the `k = 1` instance is alive at round `0` and
terminates at some round `T ≥ 1`; this is the `t` of the report, with `t + 1 = T`. -/
theorem step1_lone_terminates_at (A : BaseAlgo S) (hsucc : SolvesBase A) :
    ∃ t, (loneLine A (fun _ => 0) (t + 1)).2.dead = true ∧
      (loneLine A (fun _ => 0) 0).2.dead = false := by
  obtain ⟨T, hT⟩ := step1_lone_terminates A hsucc
  have hT1 : 1 ≤ T := by
    have h0 : (loneLine A (fun _ => 0) 0).2.dead = false := rfl
    by_contra hcon
    have hT0 : T = 0 := by omega
    subst hT0
    exact absurd hT (by rw [h0]; simp)
  have hteq : (T - 1 + 1 : ℕ) = T := by omega
  have hdead : (loneLine A (fun _ => 0) (T - 1 + 1)).2.dead = true := by
    rw [hteq]
    exact hT
  exact ⟨T - 1, hdead, rfl⟩

/-- **Step 1 of the report (the displacement).**  In `t` rounds the lone agent moves at most `t`
edges, so the displacement `d` of the report satisfies `|d| ≤ t`; this is what bounds the
distance between the node on which the lone agent stops and its starting node. -/
theorem step1_displacement (A : BaseAlgo S) (t : ℕ) :
    Int.natAbs (loneLine A (fun _ => 0) (t + 1)).1 ≤ t + 1 :=
  loneLine_speed A (fun _ => 0) (t + 1)

/-- **Step 1 of the report, first case of Theorem B.**  If the lone agent of the `k = 1`
instance never terminates, then the algorithm fails on that very instance: success requires
every agent to terminate, and there is nobody to tell the lone agent that it may stop. -/
theorem step1_lone_never_terminates_fails (A : BaseAlgo S)
    (h : ∀ T, (loneLine A (fun _ => 0) T).2.dead = false) :
    ¬ Succeeds A (loneInstance A 3) (baseCoins loneIds) := by
  rintro ⟨T, hT⟩
  have h0 : (run A (loneCoins (fun _ => 0)) (loneCfg A (0 : ZMod 3)) T 0).2.dead = true := by
    exact (hT 0).1
  rw [lone_dead_of_run A 3 (0 : ZMod 3) T] at h0
  have hnot : ¬ ((loneLine A (fun _ => 0) T).2.dead = true) := by
    intro hh
    have hff : (loneLine A (fun _ => 0) T).2.dead = false := h T
    rw [hff] at hh
    exact Bool.false_ne_true hh
  exact hnot h0

/-! ## Step 2: a big group at node `0` -/

/-- **Step 2 of the report (the group `(G)` succeeds).**  If the algorithm solves the base
variant, then the `m` agents of the group disperse on `m` distinct nodes and all of them stop. -/
theorem step2_group_succeeds (A : BaseAlgo S) (m n : ℕ) (hsucc : SolvesBase A)
    (hm : 1 ≤ m) (hn3 : 3 ≤ n) (hn : m + 1 ≤ n) :
    Succeeds A (groupInstance A m n) (groupCoins m) := by
  have h := hsucc (Fin m) n (groupIds m) (fun _ => (0 : ZMod n))
    (by omega) (by simp only [Fintype.card_fin]; omega)
    (by simp only [Fintype.card_fin]; omega) (groupIds_injective m)
  unfold BaseSucceeds at h
  rw [groupInstance_eq, groupCoins_eq]
  exact h

/-- **Step 2 of the report (Lemma 4 and the pigeonhole).**  If the `m` agents of the group
disperse on the ring `C_n` with `n = m + 1`, then one of them ends on a node at ring distance
at least `3t+2` from node `0`.

The proof is the counting of the report: the closed ball of radius `3t+1` around `0` has
`6t+3` nodes, the group occupies `m` distinct nodes, and `m` is larger than that. -/
theorem step2_pigeonhole (A : BaseAlgo S) (m n : ℕ) (hn : n = m + 1) (t : ℕ)
    (hbig : 6 * (t + 1) + 4 ≤ m)
    (hG : Succeeds A (groupInstance A m n) (groupCoins m)) :
    ∃ (T2 : ℕ) (zstar : ZMod n) (j : Fin m),
      rdist n zstar 0 ≥ 3 * (t + 1) + 2 ∧
        (run A (groupCoins m) (groupInstance A m n) T2 j).1 = zstar ∧
        (∀ j' : Fin m, (run A (groupCoins m) (groupInstance A m n) T2 j').2.dead = true) := by
  obtain ⟨T2, hT2⟩ := hG
  let S : Finset (ZMod n) :=
    (Finset.univ : Finset (Fin m)).image
      fun j => (run A (groupCoins m) (groupInstance A m n) T2 j).1
  have hinj : Function.Injective
      (fun j : Fin m => (run A (groupCoins m) (groupInstance A m n) T2 j).1) := by
    intro j1 j2 heq
    by_contra hne
    have h1 := (hT2 j1).2 j1 j2 hne
    have heq' : (run A (groupCoins m) (groupInstance A m n) T2 j1).1
        = (run A (groupCoins m) (groupInstance A m n) T2 j2).1 := heq
    rw [heq'] at h1
    exact h1 rfl
  have hcardS : S.card = m := by
    show ((Finset.univ : Finset (Fin m)).image
        (fun j => (run A (groupCoins m) (groupInstance A m n) T2 j).1)).card = m
    rw [Finset.card_image_of_injOn (Set.injOn_of_injective hinj)]
    simp
  letI : NeZero n := ⟨by omega⟩
  have hbound : 2 * (3 * (t + 1) + 1) + 1 ≤ n := by omega
  have hnear := card_near_zero (n := n) (3 * (t + 1) + 1) hbound
  have hex : ∃ zstar ∈ S, rdist n zstar 0 ≥ 3 * (t + 1) + 2 := by
    by_contra hcon
    have hsub : S ⊆ Finset.univ.filter fun y : ZMod n => rdist n y 0 ≤ 3 * (t + 1) + 1 := by
      intro y hy
      have hlt : rdist n y 0 < 3 * (t + 1) + 2 := by
        by_contra hcon2
        exact hcon ⟨y, hy, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Nat.le_of_lt_succ hlt
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨zstar, hzstarS, hzfar⟩ := hex
  obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp (show zstar ∈ (Finset.univ : Finset (Fin m)).image
      (fun j => (run A (groupCoins m) (groupInstance A m n) T2 j).1) from hzstarS)
  exact ⟨T2, zstar, j, hzfar, hjeq, fun j' => (hT2 j').1⟩

/-! ## Step 3: the combined instance and the coupling lemma -/

/-- **Step 3 of the report (the placement of the lone agent).**  Let `zstar` be a final position
of the group at ring distance `≥ 3t+2` from node `0`, and let `x` be the displacement of the
lone agent of the `k = 1` instance.  Placing the lone agent at `u := zstar - x` puts it at ring
distance `≥ 2t+1` from the group, and it stops on `zstar`.

The separation `2t+1` is the one of the anonymous formalisation; the report asks for `2t+2`,
which is stronger and is used for the same reason (the two balls of radius `t` around `0` and
around `u` are disjoint). -/
theorem step3_placement (A : BaseAlgo S) (m n : ℕ) (hn : n = m + 1) (t : ℕ) (zstar : ZMod n)
    (hzfar : rdist n zstar 0 ≥ 3 * (t + 1) + 2) :
    ∃ (ū : ℤ) (u : ZMod n), u = (ū : ZMod n) ∧ 2 * t + 1 ≤ ū ∧ ū + (2 * t + 1) ≤ n ∧
      rdist n u 0 ≥ 2 * t + 1 ∧
      u + ((loneLine A (fun _ => 0) (t + 1)).1 : ZMod n) = zstar := by
  letI : NeZero n := ⟨by omega⟩
  set x : ℤ := (loneLine A (fun _ => 0) (t + 1)).1 with hxdef
  have hx1 : -(t + 1 : ℤ) ≤ x ∧ x ≤ (t + 1 : ℤ) := natAbs_bounds x (t + 1) (by
    rw [hxdef]
    exact loneLine_speed A (fun _ => 0) (t + 1))
  have hzfar' : 3 * (t + 1) + 2 ≤ zstar.val ∧ zstar.val + (3 * (t + 1) + 2) ≤ n := by
    have h := rdist_zero (n := n) zstar
    rw [h] at hzfar
    have hmin := le_min_iff.mp (show 3 * (t + 1) + 2 ≤ min zstar.val (n - zstar.val) from hzfar)
    constructor
    · exact hmin.1
    · have hle2 := ZMod.val_le zstar
      omega
  have hz1 : (3 * (t + 1) + 2 : ℤ) ≤ (zstar.val : ℤ) := by exact_mod_cast hzfar'.1
  have hz2 : (zstar.val : ℤ) + (3 * (t + 1) + 2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hzfar'.2
  set ū : ℤ := (zstar.val : ℤ) - x with hūdef
  set u : ZMod n := (ū : ZMod n) with hudef
  have hfar1 : 2 * (t : ℤ) + 1 ≤ ū := by
    rw [hūdef]
    omega
  have hfar2 : ū + (2 * (t : ℤ) + 1) ≤ n := by
    rw [hūdef]
    omega
  -- the representative of `u` is `ū`
  have hval : (u.val : ℤ) = ū := by
    rw [hudef]
    exact val_intCast_of_bounds n ū (by omega) (by omega)
  have hdist : rdist n u 0 ≥ 2 * t + 1 := by
    have h1' : (2 : ℤ) * (t : ℤ) + 1 ≤ (u.val : ℤ) := by rw [hval]; omega
    have h2' : (u.val : ℤ) + (2 : ℤ) * (t : ℤ) + 1 ≤ (n : ℤ) := by rw [hval]; omega
    have h1'' : 2 * t + 1 ≤ u.val := by exact_mod_cast h1'
    have h2'' : u.val + (2 * t + 1) ≤ n := by exact_mod_cast h2'
    exact (rdist_zero_ge u t).mpr ⟨h1'', h2''⟩
  have hadd : u + ((loneLine A (fun _ => 0) (t + 1)).1 : ZMod n) = zstar := by
    have hu : (u : ZMod n)
        = (((zstar.val : ℤ) - (loneLine A (fun _ => 0) (t + 1)).1 : ℤ) : ZMod n) := by
      simp only [hudef, hūdef, hxdef]
    rw [hu]
    rw [Int.cast_sub]
    have hcast : ((zstar.val : ℤ) : ZMod n) = zstar := by
      rw [Int.cast_natCast (R := ZMod n) zstar.val]
      exact (ZMod.natCast_zmod_val zstar)
    rw [hcast]
    ring
  exact ⟨ū, u, rfl, hfar1, hfar2, hdist, hadd⟩

/-- **The coupling lemma of the report (Lemma 2).**  If the lone agent has terminated by round
`t` in the `k = 1` instance, and it is placed at ring distance `≥ 2t+1` from the group, then
every agent of the group behaves in the combined instance exactly as it behaves in the instance
without the lone agent, and the lone agent follows its own trajectory: at round `r` it is on
the node `u` plus the displacement it has on the universal cover.

This is the `coupling` lemma of the anonymous file, applied to the base variant: the group
carries the identifiers `1, …, m` and the lone agent the identifier `0`, and the coins of the
combined instance are exactly those of the two separate runs. -/
theorem step3_coupling (A : BaseAlgo S) (m n : ℕ) (hn : n = m + 1) (t : ℕ) (u : ZMod n)
    (hfar : rdist n u 0 ≥ 2 * t + 1)
    (hdead : (loneLine A (fun _ => 0) (t + 1)).2.dead = true) :
    ∀ r : ℕ,
      (∀ j : Fin m, (run A (instCoins (groupCoins m) (fun _ => 0)) (combCfg A n u) r (some j)).1
          = (run A (instCoins (groupCoins m) (fun _ => 0)) (groupCfg A n) r (some j)).1 ∧
        (run A (instCoins (groupCoins m) (fun _ => 0)) (combCfg A n u) r (some j)).2
          = (run A (instCoins (groupCoins m) (fun _ => 0)) (groupCfg A n) r (some j)).2) ∧
      ((run A (instCoins (groupCoins m) (fun _ => 0)) (combCfg A n u) r none).1
          = u + ((loneLine A (fun _ => 0) r).1 : ZMod n)) ∧
      ((run A (instCoins (groupCoins m) (fun _ => 0)) (combCfg A n u) r none).2
          = (loneLine A (fun _ => 0) r).2) :=
  coupling A m n hn (groupCoins m) (fun _ => 0) u t hfar hdead

/-- **The group of the combined instance behaves exactly as the group of the instance `(G)`.**
At every round, every agent of the group is on the same node and has the same local
information in the combined instance `(I)` as in the instance `(G)` of `n-1` agents at node `0`.

This is the sentence of the report that the failure of case (b) "is *caused* by the lone
agent: the `n-1` other agents behave exactly as they would if the lone agent were not there".
It is the coupling lemma, together with the dummy lemma of the anonymous file (the isolated run
of the group carries a terminated, invisible dummy agent, and is therefore the genuine
instance). -/
theorem group_as_in_G (A : BaseAlgo S) (m n : ℕ) (hn : n = m + 1) (t : ℕ) (u : ZMod n)
    (hfar : rdist n u 0 ≥ 2 * t + 1)
    (hdead : (loneLine A (fun _ => 0) (t + 1)).2.dead = true) :
    ∀ (r : ℕ) (j : Fin m),
      (run A (instCoins (groupCoins m) (fun _ => 0)) (combCfg A n u) r (some j)).1
        = (run A (groupCoins m) (groupInstance A m n) r j).1 ∧
      (run A (instCoins (groupCoins m) (fun _ => 0)) (combCfg A n u) r (some j)).2
        = (run A (groupCoins m) (groupInstance A m n) r j).2 := by
  intro r j
  have hcouple := step3_coupling A m n hn t u hfar hdead r
  have hd := groupCfg_eq_genuine A m n (groupCoins m) (fun _ => 0) (groupCoins m)
    (fun _ _ => rfl) r j
  exact ⟨(hcouple.1 j).1.trans hd.1, (hcouple.1 j).2.trans hd.2⟩

/-! ## Step 4: the conclusion -/

/-- **Step 4 of the report (Lemma 3: a terminated agent wastes a node).**  The combined
instance fails: the lone agent has terminated *invisibly* on the node `zstar`, which the group
also occupies, so the final configuration is not dispersed.

The two ingredients are the coupling lemma (the group ends on `zstar` in the combined instance
as it does in the instance without the lone agent) and the fact that a terminated agent stays
on its node for ever and is invisible, so it cannot be told apart from an empty node. -/
theorem step4_combined_fails (A : BaseAlgo S) (m n : ℕ) (hn : n = m + 1) (t : ℕ) (ū : ℤ)
    (u : ZMod n) (zstar : ZMod n) (T2 : ℕ)
    (hū : u = (ū : ZMod n)) (h1 : 2 * t + 1 ≤ ū) (h2 : ū + (2 * t + 1) ≤ n)
    (hdead : (loneLine A (fun _ => 0) (t + 1)).2.dead = true)
    (hGdead : ∀ j : Fin m,
      (run A (instCoins (groupCoins m) (fun _ => 0)) (groupCfg A n) T2 (some j)).2.dead = true)
    (hzstar : ∃ j : Fin m,
      (run A (instCoins (groupCoins m) (fun _ => 0)) (groupCfg A n) T2 (some j)).1 = zstar)
    (hzc : (run A (instCoins (groupCoins m) (fun _ => 0)) (combCfg A n u) (t + 1) none).1 = zstar) :
    ¬ Succeeds A (combInstance A m n u) (combCoins m) := by
  have h := combined_run_fails A m n hn (groupCoins m) (fun _ => 0) u ū t hū h1 h2 hdead
    zstar T2 hGdead hzstar hzc
  intro hs
  have hcfg : combInstance A m n u = combCfg (m := m) A n u := by
    funext i
    cases i with
    | none => rfl
    | some j => rfl
  have hcoins : combCoins m = instCoins (groupCoins m) (fun _ => 0) := combCoins_eq_instCoins m
  rw [hcfg, hcoins] at hs
  exact h hs

/-! ## Theorem A: the algorithm fails on a ring with `k = n` agents -/

/-- **Theorem A of the report.**  If the algorithm solves the base variant with explicit
termination on every instance, then it fails on an instance of shape (b) of the report: a ring
`C_n` with `k = n` agents, `n-1` of them starting together at node `0`, and one starting
alone, far away, at the node `u`.

The instance built here has `n = 6(t+1)+5` nodes, where `t + 1` is the round in which the lone
agent of the `k = 1` instance stops. -/
theorem failing_instance (A : BaseAlgo S) (hsucc : SolvesBase A) :
    ∃ (t m n : ℕ) (u : ZMod n), m = 6 * (t + 1) + 4 ∧ n = m + 1 ∧ 3 ≤ n ∧
      ¬ Succeeds A (combInstance A m n u) (combCoins m) := by
  -- Step 1: the lone agent of the `k = 1` instance terminates.
  obtain ⟨t, hdead0, halive⟩ := step1_lone_terminates_at A hsucc
  -- Step 2: the group of `n - 1` agents at node `0` disperses, and one of its agents ends
  -- far from node `0`.
  set m := 6 * (t + 1) + 4 with hm
  set n := m + 1 with hn
  have hG : Succeeds A (groupInstance A m n) (groupCoins m) :=
    step2_group_succeeds A m n hsucc (by omega) (by omega) (by omega)
  obtain ⟨T2, zstar, j, hzfar, hjgen, hGdeadgen⟩ :=
    step2_pigeonhole A m n (by omega) t (by omega) hG
  -- Step 3: the placement of the lone agent, and the coupling.
  obtain ⟨ū, u, hū, hfar1, hfar2, hufar, hadd⟩ := step3_placement A m n (by omega) t zstar hzfar
  -- The group agent on `zstar` in the isolated run of the group (which carries a dummy
  -- agent): the dummy lemma transfers the genuine run to it.
  have hdummy := groupCfg_eq_genuine A m n (groupCoins m) (fun _ => 0) (groupCoins m)
    (fun _ _ => rfl)
  have hj' : (run A (instCoins (groupCoins m) (fun _ => 0)) (groupCfg A n) T2 (some j)).1
      = zstar := by
    rw [(hdummy T2 j).1]
    exact hjgen
  have hGdead : ∀ j : Fin m,
      (run A (instCoins (groupCoins m) (fun _ => 0)) (groupCfg A n) T2 (some j)).2.dead = true := by
    intro j'
    have h := (hdummy T2 j').2
    rw [h]
    exact hGdeadgen j'
  -- The lone agent stops on `zstar` in the combined instance.
  have hzc : (run A (instCoins (groupCoins m) (fun _ => 0)) (combCfg A n u) (t + 1) none).1
      = zstar := by
    have hcouple := step3_coupling A m n (by omega) t u hufar hdead0 (t + 1)
    have hpos := (hcouple.2).1
    rw [hpos, hadd]
  -- Step 4: the combined instance fails.
  refine ⟨t, m, n, u, by omega, by omega, by omega, ?_⟩
  exact step4_combined_fails A m n (by omega) t ū u zstar T2 hū hfar1 hfar2 hdead0 hGdead
    ⟨j, hj'⟩ hzc

/-- **Corollary B.1 of the report.**  No uniform algorithm for the base variant solves
dispersion with explicit termination on all legal instances.

The hypothesis is `SolvesBase`: the algorithm succeeds on every ring `C_n` with `n ≥ 3`, from
every initial configuration with `k` agents, `1 ≤ k ≤ n`, carrying pairwise distinct
identifiers, the rule being uniform (it mentions neither `n`, nor `m`, nor `k`, nor `Delta`).
The conclusion is that the algorithm fails on a ring with `k = n` agents, `n-1` of them
starting together at node `0` and one starting alone, far away.

This is the negative answer of the survey's question "Can all agents terminate explicitly in
`O(k)` rounds without any knowledge of `k`, `m` or `Delta`?": it is negative already without
any time bound. -/
theorem no_base_terminating_dispersion (A : BaseAlgo S) : ¬ SolvesBase A := by
  intro hsucc
  obtain ⟨t, m, n, u, hm, hn, hn3, hfails⟩ := failing_instance A hsucc
  have h : Succeeds A (combInstance A m n u) (combCoins m) := by
    have h' := hsucc (Option (Fin m)) n (combIds m)
      (fun i => match i with
        | none => u
        | some _ => 0)
      (by omega) (by simp only [Fintype.card_option, Fintype.card_fin]; omega)
      (by simp only [Fintype.card_option, Fintype.card_fin]; omega)
      (combIds_injective m)
    unfold BaseSucceeds at h'
    rw [combInstance_eq, combCoins_eq]
    exact h'
  exact hfails h

/-! ## The `O(k)` version -/

/-- **The `O(k)` version of Theorem A (report, Remark 4.1.1).**  If the algorithm solves the base
variant with explicit termination *in `C·k` rounds* on every instance, then it fails on an
instance of shape (b) with at most `6C+5` nodes and exactly `k = n` agents.

The reason is that the time bound is a promise on *all* instances (hypothesis (K2) of the
report), in particular on the instance with a single agent: the lone agent must stop by round
`C`, so the node it wastes is wasted within the first `C` rounds and the group only has to be
`2C+2` away. -/
theorem failing_instance_within (A : BaseAlgo S) (C : ℕ) (hsucc : SolvesBaseWithin A C) :
    ∃ (t m n : ℕ) (u : ZMod n), m = 6 * (t + 1) + 4 ∧ n = m + 1 ∧ 3 ≤ n ∧
      t + 1 ≤ C ∧ n ≤ 6 * C + 5 ∧
      ¬ Succeeds A (combInstance A m n u) (combCoins m) := by
  -- Step 1: the lone agent of the `k = 1` instance terminates, and it terminates by round `C`.
  obtain ⟨T, hT⟩ := hsucc (Fin 1) 3 (loneIds) (fun _ => (0 : ZMod 3))
    (by omega) (by simp) (by simp) (by decide)
  have hTdead : (run A (baseCoins (loneIds)) (startCfg A (fun _ => (0 : ZMod 3))) T 0).2.dead = true :=
    hT.2.1 0
  have h0 : (run A (loneCoins (fun _ => 0)) (loneCfg A (0 : ZMod 3)) T 0).2.dead = true := by
    exact hTdead
  rw [lone_dead_of_run A 3 (0 : ZMod 3) T] at h0
  have hdeadT : (loneLine A (fun _ => 0) T).2.dead = true := h0
  have hT1 : 1 ≤ T := by
    have halive : (loneLine A (fun _ => 0) 0).2.dead = false := rfl
    by_contra hcon
    have hT0 : T = 0 := by omega
    subst hT0
    have hnot : ¬ ((loneLine A (fun _ => 0) 0).2.dead = true) := by
      intro hh
      have hff : (loneLine A (fun _ => 0) 0).2.dead = false := halive
      rw [hff] at hh
      exact Bool.false_ne_true hh
    exact hnot hdeadT
  have hTbound : T ≤ C * Fintype.card (Fin 1) := hT.1
  have hTbound' : T ≤ C := by simpa using hTbound
  set t := T - 1 with ht
  have hteq : (t + 1 : ℕ) = T := by omega
  have hdead0 : (loneLine A (fun _ => 0) (t + 1)).2.dead = true := by
    rw [hteq]
    exact hdeadT
  -- Step 2: the group of `n - 1` agents at node `0` disperses.
  set m := 6 * (t + 1) + 4 with hm
  set n := m + 1 with hn
  have hG : Succeeds A (groupInstance A m n) (groupCoins m) := by
    have h' := hsucc (Fin m) n (groupIds m) (fun _ => (0 : ZMod n))
      (by omega) (by simp only [Fintype.card_fin]; omega)
      (by simp only [Fintype.card_fin]; omega) (groupIds_injective m)
    rw [groupInstance_eq, groupCoins_eq]
    exact h'.succeeds
  obtain ⟨T2, zstar, j, hzfar, hjgen, hGdeadgen⟩ :=
    step2_pigeonhole A m n (by omega) t (by omega) hG
  -- Step 3: the placement of the lone agent, and the coupling.
  obtain ⟨ū, u, hū, hfar1, hfar2, hufar, hadd⟩ := step3_placement A m n (by omega) t zstar hzfar
  have hdummy := groupCfg_eq_genuine A m n (groupCoins m) (fun _ => 0) (groupCoins m)
    (fun _ _ => rfl)
  have hj' : (run A (instCoins (groupCoins m) (fun _ => 0)) (groupCfg A n) T2 (some j)).1
      = zstar := by
    rw [(hdummy T2 j).1]
    exact hjgen
  have hGdead : ∀ j : Fin m,
      (run A (instCoins (groupCoins m) (fun _ => 0)) (groupCfg A n) T2 (some j)).2.dead = true := by
    intro j'
    have h := (hdummy T2 j').2
    rw [h]
    exact hGdeadgen j'
  have hzc : (run A (instCoins (groupCoins m) (fun _ => 0)) (combCfg A n u) (t + 1) none).1
      = zstar := by
    have hcouple := step3_coupling A m n (by omega) t u hufar hdead0 (t + 1)
    have hpos := (hcouple.2).1
    rw [hpos, hadd]
  -- Step 4: the combined instance fails.
  refine ⟨t, m, n, u, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have hTb : t + 1 ≤ C := by omega
    omega
  · have hTb : t + 1 ≤ C := by omega
    omega
  · exact step4_combined_fails A m n (by omega) t ū u zstar T2 hū hfar1 hfar2 hdead0 hGdead
      ⟨j, hj'⟩ hzc

/-- **The main theorem: the survey's question has a negative answer in the model `M_inv`.**
No uniform algorithm for the base variant (unique identifiers, local communication, synchronous
rounds) reaches a dispersed configuration *and* has every agent explicitly terminate, in `O(k)`
rounds, with no agent knowing `k`, `m` or `Delta`.

The hypothesis `SolvesBaseWithin A C` says: on every ring `C_n` with `n ≥ 3`, from every
initial configuration with `k` agents, `1 ≤ k ≤ n`, carrying pairwise distinct identifiers,
the algorithm reaches a dispersed configuration in which every agent has stopped, by round
`C · k`; the rule is uniform, so no agent knows `n`, `m`, `k` or `Delta`; and a terminated
agent is invisible and silent, so it cannot be told apart from an empty node (the model
`M_inv`).

The conclusion is that the algorithm fails on a legal instance: a ring with `k = n` agents,
`n-1` of them starting together at node `0` and one starting alone, far away.  The lone agent
must stop (it is alone, nobody can tell it that it may), and its early, invisible stop wastes
the node that the group later occupies. -/
theorem no_base_terminating_dispersion_within (A : BaseAlgo S) (C : ℕ) : ¬ SolvesBaseWithin A C := by
  intro hsucc
  obtain ⟨t, m, n, u, hm, hn, hn3, htC, hnC, hfails⟩ := failing_instance_within A C hsucc
  have h : Succeeds A (combInstance A m n u) (combCoins m) := by
    have h' := hsucc (Option (Fin m)) n (combIds m)
      (fun i => match i with
        | none => u
        | some _ => 0)
      (by omega) (by simp only [Fintype.card_option, Fintype.card_fin]; omega)
      (by simp only [Fintype.card_option, Fintype.card_fin]; omega)
      (combIds_injective m)
    rw [combInstance_eq, combCoins_eq]
    exact h'.succeeds
  exact hfails h

/-! ## Theorem B: the dichotomy; the obstruction is exactly the `k = 1` instance -/

/-- **Theorem B of the report (the dichotomy).**  Exactly one of the following holds.

* **(1)** The lone agent of the `k = 1` instance never terminates.  Then the algorithm already
  fails on that instance, because success requires every agent to terminate and there is nobody
  to tell the lone agent that it may stop (`step1_lone_never_terminates_fails`).
* **(2)** The lone agent of the `k = 1` instance terminates, at some round `t`.  Then the
  algorithm fails on an instance of shape (a) of the report (a rooted instance: the group of
  `n-1` agents at node `0`) or on an instance of shape (b) (a ring with `k = n` agents, `n-1`
  of them together at node `0` and one alone at distance `≥ 2t+1`).

In particular the obstruction is **exactly** the `k = 1` instance: the lone agent must stop,
and stopping it breaks another instance. -/
theorem base_dichotomy (A : BaseAlgo S) :
    (∀ T, (loneLine A (fun _ => 0) T).2.dead = false) ∨
    (∃ (t : ℕ) (m n : ℕ) (u : ZMod n), n = m + 1 ∧
      (loneLine A (fun _ => 0) (t + 1)).2.dead = true ∧
      (¬ Succeeds A (groupInstance A m n) (groupCoins m) ∨
        ¬ Succeeds A (combInstance A m n u) (combCoins m))) := by
  by_cases hnever : ∃ T, (loneLine A (fun _ => 0) T).2.dead = true
  · right
    obtain ⟨T, hT⟩ := hnever
    have hT1 : 1 ≤ T := by
      have halive : (loneLine A (fun _ => 0) 0).2.dead = false := rfl
      by_contra hcon
      have hT0 : T = 0 := by omega
      subst hT0
      have hnot : ¬ ((loneLine A (fun _ => 0) 0).2.dead = true) := by
        intro hh
        have hff : (loneLine A (fun _ => 0) 0).2.dead = false := halive
        rw [hff] at hh
        exact Bool.false_ne_true hh
      exact hnot hT
    set t := T - 1 with ht
    have hteq : (t + 1 : ℕ) = T := by omega
    have hdead0 : (loneLine A (fun _ => 0) (t + 1)).2.dead = true := by
      rw [hteq]
      exact hT
    set m := 6 * (t + 1) + 4 with hm
    set n := m + 1 with hn
    by_cases hG : Succeeds A (groupInstance A m n) (groupCoins m)
    · obtain ⟨T2, zstar, j, hzfar, hjgen, hGdeadgen⟩ :=
        step2_pigeonhole A m n (by omega) t (by omega) hG
      obtain ⟨ū, u, hū, hfar1, hfar2, hufar, hadd⟩ :=
        step3_placement A m n (by omega) t zstar hzfar
      have hdummy := groupCfg_eq_genuine A m n (groupCoins m) (fun _ => 0) (groupCoins m)
        (fun _ _ => rfl)
      have hj' : (run A (instCoins (groupCoins m) (fun _ => 0)) (groupCfg A n) T2 (some j)).1
          = zstar := by
        rw [(hdummy T2 j).1]
        exact hjgen
      have hGdead : ∀ j : Fin m,
          (run A (instCoins (groupCoins m) (fun _ => 0)) (groupCfg A n) T2 (some j)).2.dead = true := by
        intro j'
        have h := (hdummy T2 j').2
        rw [h]
        exact hGdeadgen j'
      have hzc : (run A (instCoins (groupCoins m) (fun _ => 0)) (combCfg A n u) (t + 1) none).1
          = zstar := by
        have hcouple := step3_coupling A m n (by omega) t u hufar hdead0 (t + 1)
        have hpos := (hcouple.2).1
        rw [hpos, hadd]
      refine ⟨t, m, n, u, by omega, hdead0, Or.inr ?_⟩
      exact step4_combined_fails A m n (by omega) t ū u zstar T2 hū hfar1 hfar2 hdead0 hGdead
        ⟨j, hj'⟩ hzc
    · exact ⟨t, m, n, 0, by omega, hdead0, Or.inl hG⟩
  · left
    intro T
    have hne : (loneLine A (fun _ => 0) T).2.dead ≠ true := by
      intro hh
      exact hnever ⟨T, hh⟩
    exact Bool.eq_false_of_not_eq_true hne

/-! ## Correspondence with the human proof

| human proof (report `proof/dispersion-terminating.md`) | Lean declaration | status |
|---|---|---|
| §1.1–§1.4: the model of the base variant | `BaseAlgo`, `baseCoins`, `startCfg`, `groupInstance`, `combInstance`, `groupCoins`, `combCoins` | proved |
| §1.1 (K1): the rule does not depend on `n`, `m`, `k`, `Delta` | the type of `BaseAlgo` | proved |
| §1.4: the goal, and the `O(k)` bound (K2) | `Succeeds`, `SucceedsWithin`, `SolvesBase`, `SolvesBaseWithin` | proved |
| §3, Lemma 1: the lone agent's run does not depend on `n` | `lone_dead_of_run`, `step1_lone_terminates`, `step1_lone_terminates_at`, `step1_displacement` | proved |
| §3, Lemma 4: a final position of the group far from `0` | `step2_pigeonhole` | proved |
| §3, Lemma 2: the coupling lemma | `step3_coupling`, `group_as_in_G` | proved |
| §4.1: the placement `u := z* - x` | `step3_placement` | proved |
| §3, Lemma 3: a terminated agent wastes a node | `step4_combined_fails` | proved |
| §4.1, Theorem A | `failing_instance` | proved |
| §4.3, Theorem B (the dichotomy) | `base_dichotomy` | proved |
| §4.3, Corollary B.1 | `no_base_terminating_dispersion` | proved |
| §4.1, Remark 4.1.1 (the `O(k)` bound) | `failing_instance_within`, `no_base_terminating_dispersion_within` | proved |
| §4.2, Theorem A' (the quantitative bound) | — | not formalised (measure theory) |
| §4.4, Theorem C (knowing `k` is enough) | — | not formalised (a positive statement) |
| §4.5 (the model `M_det`) | — | not formalised (the negative answer does not transfer) |
-/

end MobilityMatters.Theorems.DispersionTerminating
