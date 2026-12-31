module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
# Theorem A of `proof/dispersion-more-agents.md`: the lower bound for rooted dispersion when
# there are more agents than nodes

This file formalises **Theorem A** of the report `proof/dispersion-more-agents.md` (*Dispersion
with more agents than nodes, rooted: is `O(k)` time possible?*), the lower bound of its
Section 4.1:

> **Theorem A.** Let `n ≥ 2` and `k ≥ n - 1`. On the path `v₀ v₁ ⋯ v_{n-1}` with all `k` agents
> at `v₀`, every execution of every algorithm that reaches a configuration with at most
> `⌈k/n⌉` agents per node needs at least `⌈k/⌈k/n⌉⌉ - 1 ≥ ⌈n/2⌉ - 1` rounds.

The referee report `proof/dispersion-more-agents-review.md` (§2, *Theorem A*) confirms the
argument: "Step 1 is right. With all agents at the end `v₀`, after `t` rounds every agent is
at some `v_j` with `j ≤ t`. So at most `t + 1` nodes are occupied. This holds whatever the
agents can do, including global communication."  The referee also re-derives Steps 2–4:
"`k/c ≥ kn/(k+n-1) ≥ n/2` exactly when `k ≥ n-1`, so `⌈k/c⌉ ≥ ⌈n/2⌉`".  The arithmetic of the
report is therefore correct, and it is proved here as stated (`ceil_capacity_le`).

## Linkage (audit task 327)

Class (c): a result in its own model (the path, strategies that are arbitrary functions of the
history), not a proof of a generated row. Work-registry id
`dispersion-rooted-path-balanced-time-obstruction`, canonical theorem `theoremA`. Its users:
`ObligationsDispersion.More.more_agents_needsOmega` (by `theoremA_rounds`) and
`more_agents_needs_half` (by `theoremA_half`) in `Formalization/ObligationsDispersion.lean`,
restated under the same names in `Survey/Dispersion/Proofs.lean`. They are stated over
`moreAgentsModel k`, the model of the report, and prove no generated declaration: the survey
records no time lower bound for `dispersion/more-agents` with `k > n` (catalogue record
`dispersion/more-agents/optimality/time` has no generated declaration), so there is no row to
bridge to; the rows of that variant stay STATED ONLY.

## The model

Theorem A is a statement about *any* model, so this file models the **strongest possible
agents**, as the brief asks: the `k` agents are on the path with `n` nodes, and in each
synchronous round every agent either stays at its node or moves to an adjacent node, the
choice being made by an **arbitrary function of the whole history**.  Such a function may use
randomness, identifiers, unlimited memory, knowledge of `n` and `k`, and global
communication; the lower bound therefore holds for every model of the report, and a fortiori
for the survey's variant `more-agents` of the family `dispersion` (anonymous, randomized,
local communication, synchronous rounds, `k` arbitrary).

* the path: the nodes are `0, 1, …, n - 1`, and two nodes are adjacent when they differ by
  one (`Node`, `Adjacent`);
* a **configuration** gives, for every agent, the node it is on (`Cfg`); several agents may
  share a node;
* the **history** of a run up to the round `t` is the family of the configurations of the
  rounds `0, …, t` (`History`); it is all the information the agents may use in that round;
* a **strategy** is an arbitrary function of the whole history that decides, for every
  agent, the node it moves to (`Strategy`, `run`);
* a strategy is **legal** when, in every round, every agent stays at its node or moves to an
  adjacent node (`Legal`); this is the only restriction of the model;
* the **goal** is that, at some time `T`, every node holds at most `q = ⌈k/n⌉` agents
  (`Load`, `Balanced`, `capacity`).

The path has `n ≥ 2` nodes, so the model is used with an instance `NeZero n`; this is what
makes the root `v₀` a node of the path.

The file does not implement an axis value of the survey (the path is not one of the
topologies of the family `dispersion`, and the model is deliberately stronger than the
variant `more-agents`), so it carries no `-- atlas:` tag.

## The proof, in outline

1. **Speed one.** After `t` rounds every agent is at a node of index at most `t`
   (`run_speed_one`), because it starts at `0` and moves at most one step per round.
2. **Few occupied nodes.** Hence at most `t + 1` nodes are occupied (`occupied_card_le`).
3. **The pigeonhole.** A configuration in which every node holds at most `q` agents has at
   least `⌈k/q⌉` occupied nodes (`balanced_occupied_card`).
4. **Theorem A.** Therefore `⌈k/⌈k/n⌉⌉ ≤ T + 1` (`theoremA`), that is, `T ≥ ⌈k/⌈k/n⌉⌉ - 1`
   rounds (`theoremA_rounds`).
5. **The arithmetic.** For `k ≥ n - 1` one has `⌈k/⌈k/n⌉⌉ ≥ ⌈n/2⌉` (`ceil_capacity_le`),
   which is the report's Steps 3 and 4; hence `T ≥ ⌈n/2⌉ - 1` (`theoremA_half`).
6. **The bound is not vacuous.** The **spread strategy** (`spread`) sends the agents to the
   nodes `0, 1, …` in groups of `q`: the agent `i` goes to the node `⌊i/q⌋`.  It is legal
   (`spread_legal`), and at the time `T = ⌈k/q⌉ - 1` every node holds at most `q` agents
   (`spread_goal`, `spread_tight`): the bound of Theorem A is attained, so it is exact.
7. **No algorithm does better.** The contrapositive, `not_goal_early`: before the bound, no
   legal strategy reaches the goal.  The concrete instance `n = 3`, `k = 5` is spelled out
   (`capacity_three_five`, `bound_three_five`, `spread_tight_three_five`,
   `not_reachable_at_one`): the capacity is `2`, the bound is `2` rounds, the spread strategy
   reaches the goal at round `2`, and no strategy reaches it at round `1`.

## Correspondence

| human proof (report `proof/dispersion-more-agents.md`) | Lean declaration | status |
|---|---|---|
| §4.1, the model: the path `v₀ … v_{n-1}` rooted at the end | `Node`, `Adjacent`, `startCfg` | proved |
| §4.1, the model: synchronous rounds, an arbitrary function of the whole history | `History`, `Strategy`, `run`, `Legal` | proved |
| §1, the goal: at most `⌈k/n⌉` agents on every node | `Load`, `Balanced`, `capacity` | proved |
| §4.1, Step 1: after `t` rounds every agent is at a node of index at most `t` | `run_speed_one` | proved |
| §4.1, Step 1: so at most `t + 1` nodes are occupied | `occupied_card_le` | proved |
| §4.1, Step 2: a goal configuration occupies at least `⌈k/⌈k/n⌉⌉` nodes | `balanced_occupied_card` | proved |
| §4.1, Step 2: hence `t ≥ ⌈k/⌈k/n⌉⌉ - 1` | `theoremA`, `theoremA_rounds` | proved |
| §4.1, Step 3: `⌈k/n⌉ ≤ (k+n-1)/n` | `ceil_mul_le`, `capacity_mul_le`, `knm1`, `knm1_eq` | proved |
| §4.1, Step 3: `k/⌈k/n⌉ ≥ kn/(k+n-1)` | `div_capacity_le` | proved |
| §4.1, Step 4: `kn/(k+n-1) ≥ n/2` iff `k ≥ n-1` | `half_le` | proved |
| §4.1: `⌈k/⌈k/n⌉⌉ ≥ ⌈n/2⌉` for `k ≥ n-1` | `ceil_capacity_le`, `theoremA_half` | proved |
| §4.1: the argument uses nothing about the agents, so it holds for every model | the model of this file is the strongest one | proved |
| §1: the lower bound holds for the weaker goal (at most `⌈k/n⌉` per node) | `Balanced` is exactly that weaker goal | proved |
| §4.1: the bound is attained (the bound is not vacuous) | `spread`, `spread_legal`, `spread_pos`, `spread_goal`, `spread_tight`, `target_le_spreadTime`, `filter_div_card_le` | proved |
| §4.1: no algorithm can do better than the bound | `not_goal_early` | proved |
| §4.1, the concrete instance `n = 3`, `k = 5` | `capacity_three_five`, `bound_three_five`, `spread_tight_three_five`, `not_reachable_at_one` | proved |
| §4.2–§4.4: the upper bounds `O(n)` and `O(k)` of Theorems B and C | — | not formalised |
-/

namespace MobilityMatters.Theorems.DispersionMoreAgentsLowerBound

/-! ## The model -/

variable {n k : ℕ}

/-- The nodes of the **path** with `n` nodes.  The report's path is `v₀ v₁ ⋯ v_{n-1}`, rooted
at the end `v₀` (report §4.1). -/
abbrev Node (n : ℕ) := Fin n

/-- Two nodes of the path are **adjacent** when they differ by one.  The path is undirected,
so the relation is symmetric. -/
def Adjacent (n : ℕ) (i j : Node n) : Prop := j.val = i.val + 1 ∨ i.val = j.val + 1

/-- A **configuration**: the node of every one of the `k` agents.  Several agents may share
a node. -/
abbrev Cfg (n k : ℕ) := Fin k → Node n

/-- The **history** of a run up to and including the round `t`: the configurations of the
rounds `0, …, t`.  This is all the information the agents may use in the round `t`. -/
abbrev History (n k : ℕ) (t : ℕ) := Fin (t + 1) → Cfg n k

/-- A **strategy**: in the round `t`, an arbitrary function of the whole history that decides
at which node every agent is in the round `t + 1`.

The function is arbitrary, and that is what makes the agents as strong as possible: it may
use randomness, identifiers, unlimited memory, knowledge of `n` and `k`, and global
communication.  The lower bound of Theorem A holds for every such function, hence for every
model of the report. -/
def Strategy (n k : ℕ) := ∀ t, History n k t → Cfg n k

/-- The number of agents at the node `x` of the configuration `c`. -/
def Load (c : Cfg n k) (x : Node n) : ℕ := (Finset.univ.filter fun i => c i = x).card

/-- The configuration `c` is **`q`-balanced** when every node holds at most `q` agents.  The
goal of the report is the `⌈k/n⌉`-balanced configuration (report §1). -/
def Balanced (q : ℕ) (c : Cfg n k) : Prop := ∀ x, Load c x ≤ q

/-- The capacity of the goal of the report: `q = ⌈k/n⌉` (report §1). -/
def capacity (n k : ℕ) : ℕ := Nat.ceil ((k : ℚ) / n)

/-- The denominator `k + n - 1` of the report's Step 3, as a rational number. -/
def knm1 (k n : ℕ) : ℚ := ((k + n - 1 : ℕ) : ℚ)

/-- The denominator `k + n - 1` of the report's Step 3, as a rational number, is `k + n - 1`. -/
lemma knm1_eq (k n : ℕ) (h : 1 ≤ k + n) : knm1 k n = (k : ℚ) + (n : ℚ) - 1 := by
  simp only [knm1]
  rw [Nat.cast_sub h]
  push_cast
  ring

/-- A strategy is **legal** when, in every round, every agent either stays at its node or
moves to an adjacent node.  This is the only restriction of the model, and it holds for
every algorithm of every model of the report. -/
def Legal (strat : Strategy n k) : Prop :=
  ∀ t h i, strat t h i = h (Fin.last t) i ∨ Adjacent n (h (Fin.last t) i) (strat t h i)

section Model

variable [NeZero n]

/-- The initial configuration of the report: **all** `k` agents start at the root `v₀`. -/
def startCfg (k : ℕ) : Cfg n k := fun _ => 0

/-- Extending a history by one round: the configuration of the new round is the last entry
of the extended history. -/
def extend {t : ℕ} (h : History n k t) (c : Cfg n k) : History n k (t + 1) :=
  Fin.lastCases c h

/-- The run of a strategy: the history of the run at the round `t`.  The configuration of
the round `t` is the last entry of that history. -/
def run (strat : Strategy n k) : (t : ℕ) → History n k t
  | 0 => fun _ => startCfg k
  | t + 1 => extend (run strat t) (strat t (run strat t))

/-- The new configuration of the round `t + 1` is what the strategy decides in the round
`t`. -/
lemma run_succ_last (strat : Strategy n k) (t : ℕ) :
    run strat (t + 1) (Fin.last (t + 1)) = strat t (run strat t) := by
  simp only [run, extend]
  exact Fin.lastCases_last

/-- **Step 1 (speed one).** After `t` rounds, every agent is at a node of index at most `t`.

This is Step 1 of the proof of Theorem A: the agent starts at the root `v₀` and, being
legal, moves at most one step per round. -/
lemma run_speed_one (strat : Strategy n k) (hlegal : Legal strat) :
    ∀ t (i : Fin k), (run strat t (Fin.last t) i).val ≤ t := by
  intro t
  induction t with
  | zero =>
    intro i
    simp [run, startCfg]
  | succ t ih =>
    intro i
    rw [run_succ_last]
    rcases hlegal t (run strat t) i with hstay | hadj
    · rw [hstay]
      have hx := ih i
      omega
    · rcases hadj with hadj | hadj
      · have hx := ih i
        omega
      · have hx := ih i
        omega

/-- The nodes that hold at least one agent. -/
def occupied (c : Cfg n k) : Finset (Node n) :=
  Finset.univ.filter fun x => ∃ i, c i = x

/-- **Step 1 (few occupied nodes).** After `t` rounds, at most `t + 1` nodes are occupied.

Indeed every occupied node is the node of some agent, and by `run_speed_one` such a node has
index at most `t`. -/
lemma occupied_card_le (strat : Strategy n k) (hlegal : Legal strat) (t : ℕ) :
    (occupied (run strat t (Fin.last t))).card ≤ t + 1 := by
  have hsub : (occupied (run strat t (Fin.last t)))
      ⊆ (Finset.univ.filter fun x : Node n => x.val ≤ t) := by
    intro x hx
    simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨i, hi⟩ := hx
    have hx := run_speed_one strat hlegal t i
    have hval : (run strat t (Fin.last t) i).val = x.val := congrArg Fin.val hi
    omega
  have hcard : ((Finset.univ : Finset (Node n)).filter fun x => x.val ≤ t).card
      ≤ (Finset.univ : Finset (Fin (t + 1))).card :=
    Finset.card_le_card_of_injOn
      (fun x : Node n => ⟨min x.val t, by omega⟩) (fun _ _ => Finset.mem_univ _) (by
        intro x hx y hy hxy
        have hxv : x.val ≤ t := (Finset.mem_filter.mp hx).2
        have hyv : y.val ≤ t := (Finset.mem_filter.mp hy).2
        have hxmin : min x.val t = x.val := Nat.min_eq_left hxv
        have hymin : min y.val t = y.val := Nat.min_eq_left hyv
        have hval : min x.val t = min y.val t := by
          have h := congrArg Fin.val hxy
          simpa only [Fin.val_mk] using h
        rw [hxmin, hymin] at hval
        exact Fin.ext hval)
  calc (occupied (run strat t (Fin.last t))).card
      ≤ ((Finset.univ : Finset (Node n)).filter fun x => x.val ≤ t).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (t + 1))).card := hcard
    _ = t + 1 := by simp

end Model

/-! ## The pigeonhole -/

/-- **Step 2 (the pigeonhole).** A configuration in which every node holds at most `q` agents
holds its `k` agents on at least `⌈k/q⌉` nodes.

Indeed, the `k` agents are spread over the occupied nodes, and each of them holds at most
`q` agents. -/
lemma balanced_occupied_card (q : ℕ) (hq : 0 < q) (c : Cfg n k) (hbal : Balanced q c) :
    Nat.ceil ((k : ℚ) / q) ≤ (occupied c).card := by
  have hsum : k = ∑ x : Node n, Load c x := by
    calc k = ∑ i : Fin k, 1 := by simp
      _ = ∑ i : Fin k, ∑ x : Node n, (if c i = x then (1 : ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        have h1 : ∑ x : Node n, (if c i = x then (1 : ℕ) else 0) = 1 := by
          simp only [eq_comm]
          rw [Finset.sum_ite_eq']
          simp
        rw [h1]
      _ = ∑ x : Node n, ∑ i : Fin k, (if c i = x then (1 : ℕ) else 0) := by rw [Finset.sum_comm]
      _ = ∑ x : Node n, Load c x := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Load, Finset.card_eq_sum_ones]
        exact (Finset.sum_filter (s := (Finset.univ : Finset (Fin k)))
          (fun i => c i = x) (fun _ => (1 : ℕ))).symm
  have hle : ∑ x : Node n, Load c x ≤ (occupied c).card * q := by
    have h1 : ∑ x : Node n, Load c x = ∑ x ∈ occupied c, Load c x := by
      exact (Finset.sum_subset (Finset.filter_subset _ _) (by
        intro x hx hnot
        rw [Load, Finset.card_eq_zero]
        ext i
        constructor
        · intro h
          have hi : c i = x := (Finset.mem_filter.mp h).2
          exact absurd (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨i, hi⟩⟩)) (by simp)
        · intro h
          exact absurd h (by simp))).symm
    have h2 : ∑ x ∈ occupied c, Load c x ≤ ∑ x ∈ occupied c, q :=
      Finset.sum_le_sum fun x _ => hbal x
    have h3 : ∑ x ∈ occupied c, q = (occupied c).card * q := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul]
    calc ∑ x : Node n, Load c x = ∑ x ∈ occupied c, Load c x := h1
      _ ≤ ∑ x ∈ occupied c, q := h2
      _ = (occupied c).card * q := h3
  have hdiv : (k : ℚ) / (q : ℚ) ≤ ((occupied c).card : ℚ) := by
    have h1 : (k : ℚ) ≤ ((occupied c).card : ℚ) * (q : ℚ) := by
      have h2 : k ≤ (occupied c).card * q := by omega
      exact_mod_cast h2
    rw [div_le_iff₀ (by exact_mod_cast hq)]
    simpa using h1
  exact Nat.ceil_le.mpr hdiv

/-! ## Theorem A -/

/-- **Theorem A.** On the path with `n` nodes, with all `k` agents at the root, every
execution that reaches a configuration with at most `⌈k/n⌉` agents on every node needs at
least `⌈k/⌈k/n⌉⌉ - 1` rounds.

The statement is in the form `⌈k/⌈k/n⌉⌉ ≤ T + 1`, where `T` is the round at which the goal
is reached; `theoremA_rounds` is the same statement in the form of the report. -/
theorem theoremA {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 1 ≤ k) (strat : Strategy n k)
    (hlegal : Legal strat) (T : ℕ)
    (hgoal : Balanced (capacity n k) (run strat T (Fin.last T))) :
    Nat.ceil ((k : ℚ) / capacity n k) ≤ T + 1 := by
  have hq : 0 < capacity n k := by
    rw [capacity]
    refine Nat.one_le_ceil_iff.mpr ?_
    positivity
  calc Nat.ceil ((k : ℚ) / capacity n k)
      ≤ (occupied (run strat T (Fin.last T))).card :=
        balanced_occupied_card (capacity n k) hq _ hgoal
    _ ≤ T + 1 := occupied_card_le strat hlegal T

/-- **Theorem A, in the form of the report.** Every execution that reaches a configuration
with at most `⌈k/n⌉` agents on every node needs at least `⌈k/⌈k/n⌉⌉ - 1` rounds. -/
theorem theoremA_rounds {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 1 ≤ k)
    (strat : Strategy n k) (hlegal : Legal strat) (T : ℕ)
    (hgoal : Balanced (capacity n k) (run strat T (Fin.last T))) :
    Nat.ceil ((k : ℚ) / capacity n k) - 1 ≤ T := by
  have h1 := theoremA hn hk strat hlegal T hgoal
  omega

/-- **No algorithm does better.** If `T` is before the bound of Theorem A, then no legal
strategy reaches the goal at the round `T`.

This is the contrapositive of `theoremA_rounds`, spelled out: the lower bound is a statement
about *every* algorithm of *every* model, since the model of this file is the strongest
one. -/
theorem not_goal_early {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 1 ≤ k)
    (strat : Strategy n k) (hlegal : Legal strat) (T : ℕ)
    (hbound : T < Nat.ceil ((k : ℚ) / capacity n k) - 1) :
    ¬ Balanced (capacity n k) (run strat T (Fin.last T)) := by
  intro hgoal
  have h1 := theoremA_rounds hn hk strat hlegal T hgoal
  omega

/-! ## The arithmetic of the report (Steps 3 and 4) -/

/-- **Step 3.** `⌈k/n⌉ · n ≤ k + n - 1`, that is, `⌈k/n⌉ ≤ (k + n - 1) / n`.

This is the first half of Step 3 of the report: "Since `⌈k/n⌉ ≤ (k+n-1)/n`, we get
`k/⌈k/n⌉ ≥ kn/(k+n-1)`". -/
lemma ceil_mul_le {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    capacity n k * n ≤ k + n - 1 := by
  have hc0 : 0 < capacity n k := by
    rw [capacity]
    refine Nat.one_le_ceil_iff.mpr ?_
    positivity
  have hceil : Nat.ceil ((k : ℚ) / n) ≠ 0 := Nat.ne_of_gt hc0
  obtain ⟨hlo, _hhi⟩ := (Nat.ceil_eq_iff hceil).mp rfl
  -- `hlo : ((capacity n k - 1 : ℕ) : ℚ) < (k : ℚ) / n`
  have hmul : (capacity n k - 1) * n < k := by
    have h1 : ((capacity n k - 1 : ℕ) : ℚ) * (n : ℚ) < (k : ℚ) := by
      exact (lt_div_iff₀ (c := (n : ℚ)) (by exact_mod_cast hn)).mp hlo
    exact_mod_cast h1
  have hstep : capacity n k - 1 + 1 = capacity n k := Nat.sub_add_cancel (by omega)
  calc capacity n k * n = (capacity n k - 1 + 1) * n := by rw [hstep]
    _ = (capacity n k - 1) * n + n := Nat.succ_mul _ _
    _ ≤ (k - 1) + n := by omega
    _ = k + n - 1 := by omega

/-- **Step 3.** `⌈k/n⌉ ≤ (k + n - 1) / n`, as an inequality of rationals. -/
lemma capacity_mul_le {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    (capacity n k : ℚ) * n ≤ knm1 k n := by
  have h1 := ceil_mul_le hn hk
  simp only [knm1]
  exact_mod_cast h1

/-- **Step 3.** `k / ⌈k/n⌉ ≥ kn/(k+n-1)`. -/
lemma div_capacity_le {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    (k : ℚ) / capacity n k ≥ (k : ℚ) * n / knm1 k n := by
  have hden : 0 < knm1 k n := by
    simp only [knm1]
    exact_mod_cast (by omega : 1 ≤ k + n - 1)
  have hcap : 0 < (capacity n k : ℚ) := by
    have h1 : 1 ≤ capacity n k := by
      rw [capacity]
      exact Nat.one_le_ceil_iff.mpr (by positivity)
    exact_mod_cast h1
  have hmul := capacity_mul_le hn hk
  rw [ge_iff_le, div_le_div_iff₀ (b := knm1 k n) (d := capacity n k) hden hcap]
  have hk0 : (0 : ℚ) ≤ k := by exact_mod_cast (Nat.zero_le k)
  have h2 := mul_le_mul_of_nonneg_left hmul hk0
  calc (k : ℚ) * n * capacity n k = (k : ℚ) * ((capacity n k : ℚ) * n) := by ring
    _ ≤ (k : ℚ) * knm1 k n := h2

/-- **Step 4.** `kn/(k+n-1) ≥ n/2` holds exactly when `k ≥ n-1`. -/
lemma half_le {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hkn : n - 1 ≤ k) :
    (k : ℚ) * n / knm1 k n ≥ (n : ℚ) / 2 := by
  have hden : 0 < knm1 k n := by
    simp only [knm1]
    exact_mod_cast (by omega : 1 ≤ k + n - 1)
  have hk1 : (n : ℚ) ≤ (k : ℚ) + 1 := by
    have h2 : n ≤ k + 1 := by omega
    exact_mod_cast h2
  rw [ge_iff_le, div_le_div_iff₀ (b := 2) (d := knm1 k n) (by norm_num) hden]
  rw [knm1_eq k n (by omega)]
  nlinarith

/-- **Steps 3 and 4.** For `k ≥ n - 1`, `⌈k/⌈k/n⌉⌉ ≥ ⌈n/2⌉`.

This is the arithmetic of the report, §4.1, Steps 3 and 4. -/
lemma ceil_capacity_le {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hkn : n - 1 ≤ k) :
    Nat.ceil ((n : ℚ) / 2) ≤ Nat.ceil ((k : ℚ) / capacity n k) := by
  refine Nat.ceil_mono ?_
  calc (k : ℚ) / capacity n k ≥ (k : ℚ) * n / knm1 k n := div_capacity_le hn hk
    _ ≥ (n : ℚ) / 2 := half_le hn hk hkn

/-- **Theorem A, the `⌈n/2⌉` form.** On the path with `n` nodes, with `k ≥ n - 1` agents at
the root, every execution that reaches a configuration with at most `⌈k/n⌉` agents on every
node needs at least `⌈n/2⌉ - 1` rounds. -/
theorem theoremA_half {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : n - 1 ≤ k)
    (strat : Strategy n k) (hlegal : Legal strat) (T : ℕ)
    (hgoal : Balanced (capacity n k) (run strat T (Fin.last T))) :
    Nat.ceil ((n : ℚ) / 2) - 1 ≤ T := by
  have h1 := theoremA hn hk strat hlegal T hgoal
  have h2 := ceil_capacity_le (by omega) hk hkn
  omega

/-! ## The bound is attained: the spread strategy -/

/-- The node that the agent `i` is heading for: the agents are split into groups of `q`, and
the agent `i` belongs to the group `⌊i/q⌋`. -/
def target (q : ℕ) (i : Fin k) : ℕ := i.val / q

/-- One step of the **spread strategy**: the agent at the node `x` moves one step to the
right, that is, towards the larger indices, if it has not yet reached its target `tg`;
otherwise it stays at its node. -/
def stepTo (n : ℕ) (tg : ℕ) (x : Fin n) : Fin n :=
  dite (x.val + 1 ≤ tg ∧ x.val + 1 < n) (fun _ => ⟨x.val + 1, by omega⟩) (fun _ => x)

/-- The **spread strategy**: in every round, every agent moves one step to the right until it
has reached its target node, and then it stays there.

The agents are thus spread over the nodes `0, 1, …` in groups of `q`, and the goal of the
report is reached as soon as every agent has arrived. -/
def spread (n k : ℕ) (q : ℕ) : Strategy n k :=
  fun t h i => stepTo n (target q i) (h (Fin.last t) i)

/-- One step of the spread strategy that has not yet reached its target: the agent moves one
step to the right. -/
lemma stepTo_eq_step (n : ℕ) (tg : ℕ) (x : Fin n)
    (h : x.val + 1 ≤ tg ∧ x.val + 1 < n) : stepTo n tg x = ⟨x.val + 1, by omega⟩ := by
  rw [stepTo, dite_eq_left h]

/-- One step of the spread strategy that has already reached its target: the agent stays. -/
lemma stepTo_eq_self (n : ℕ) (tg : ℕ) (x : Fin n)
    (h : ¬ (x.val + 1 ≤ tg ∧ x.val + 1 < n)) : stepTo n tg x = x := by
  rw [stepTo, dite_eq_right h]

/-- One step of the spread strategy either leaves the agent where it is, or moves it to the
next node. -/
lemma stepTo_stay_or_adjacent (n : ℕ) (tg : ℕ) (x : Fin n) :
    stepTo n tg x = x ∨ Adjacent n x (stepTo n tg x) := by
  by_cases h : x.val + 1 ≤ tg ∧ x.val + 1 < n
  · refine Or.inr (Or.inl ?_)
    rw [stepTo_eq_step n tg x h]
  · refine Or.inl ?_
    rw [stepTo_eq_self n tg x h]

/-- The value of the node reached by one step of the spread strategy. -/
lemma stepTo_val (n : ℕ) (tg : ℕ) (x : Fin n) :
    (stepTo n tg x).val = if x.val + 1 ≤ tg ∧ x.val + 1 < n then x.val + 1 else x.val := by
  by_cases h : x.val + 1 ≤ tg ∧ x.val + 1 < n
  · rw [stepTo_eq_step n tg x h]
    simp [h]
  · rw [stepTo_eq_self n tg x h]
    simp [h]

/-- **The spread strategy is legal.** -/
lemma spread_legal (n k q : ℕ) : Legal (spread n k q) := by
  intro t h i
  exact stepTo_stay_or_adjacent n (target q i) (h (Fin.last t) i)

/-- **The spread strategy reaches its targets.** After `t` rounds the agent `i` is at the
node `min t ⌊i/q⌋`, that is, at its target as soon as the target is at distance at most
`t`. -/
lemma spread_pos {n k q : ℕ} [NeZero n] (htarget : ∀ i : Fin k, target q i < n) :
    ∀ t (i : Fin k), (run (spread n k q) t (Fin.last t) i).val = min t (target q i) := by
  intro t
  induction t with
  | zero =>
    intro i
    simp [run, startCfg, target]
  | succ t ih =>
    intro i
    rw [run_succ_last]
    simp only [spread]
    have hpos := ih i
    have hval := stepTo_val n (target q i) (run (spread n k q) t (Fin.last t) i)
    rw [hval, hpos]
    by_cases hlt : t < target q i
    · -- the agent takes one step to the right
      have hmin : min t (target q i) = t := Nat.min_eq_left (le_of_lt hlt)
      have hcond : t + 1 ≤ target q i ∧ t + 1 < n := by
        constructor
        · omega
        · have h2 := htarget i
          omega
      simp only [hmin, ite_eq_left hcond]
      have hmin2 : min (t + 1) (target q i) = t + 1 := Nat.min_eq_left (by omega)
      rw [hmin2]
    · -- the agent has arrived, and stays
      have hmin : min t (target q i) = target q i := Nat.min_eq_right (le_of_not_gt hlt)
      have hcond : ¬ (target q i + 1 ≤ target q i ∧ target q i + 1 < n) := by
        omega
      simp only [hmin, ite_eq_right hcond]
      have hmin2 : min (t + 1) (target q i) = target q i := Nat.min_eq_right (by omega)
      rw [hmin2]

/-- The time at which the spread strategy has finished: `T = ⌈k/q⌉ - 1`. -/
def spreadTime (k q : ℕ) : ℕ := Nat.ceil ((k : ℚ) / q) - 1

/-- **The targets are within reach.** The target of the agent `i`, namely `⌊i/q⌋`, is at
distance at most `⌈k/q⌉ - 1` from the root, which is the time the spread strategy needs. -/
lemma target_le_spreadTime {k q : ℕ} (hq : 0 < q) (hk : 1 ≤ k) (i : Fin k) :
    target q i ≤ spreadTime k q := by
  have hceil : (k : ℚ) ≤ (Nat.ceil ((k : ℚ) / (q : ℚ)) : ℚ) * (q : ℚ) := by
    have h2 := Nat.le_ceil ((k : ℚ) / (q : ℚ))
    rw [div_le_iff₀ (by exact_mod_cast hq)] at h2
    exact h2
  have hlt : (k - 1 : ℕ) / q < Nat.ceil ((k : ℚ) / q) := by
    rw [Nat.div_lt_iff_lt_mul (by exact_mod_cast hq)]
    have h2 : (k : ℕ) ≤ Nat.ceil ((k : ℚ) / q) * q := by exact_mod_cast hceil
    omega
  have h2 : (k - 1 : ℕ) / q + 1 ≤ Nat.ceil ((k : ℚ) / q) := by omega
  have h3 : target q i ≤ (k - 1 : ℕ) / q := by
    unfold target
    exact Nat.div_le_div_right (c := q) (by omega)
  unfold spreadTime
  omega

/-- At most `q` agents have the same value of `⌊i/q⌋`, for `i` running over `0, …, k - 1`. -/
lemma filter_div_card_le (q : ℕ) (hq : 0 < q) (k : ℕ) (j : ℕ) :
    ((Finset.univ : Finset (Fin k)).filter fun i => i.val / q = j).card ≤ q := by
  have hcard : ((Finset.univ : Finset (Fin k)).filter fun i => i.val / q = j).card
      ≤ (Finset.univ : Finset (Fin q)).card := by
    refine Finset.card_le_card_of_injOn
      (fun i : Fin k => ⟨i.val % q, Nat.mod_lt _ hq⟩) (fun _ _ => Finset.mem_univ _) ?_
    intro i hi j' hj' heq
    have h1 : i.val % q = j'.val % q := congrArg Fin.val heq
    have h2 : i.val / q = j'.val / q := by
      rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj').2]
    have h3 := Nat.div_add_mod i.val q
    have h4 := Nat.div_add_mod j'.val q
    rw [← h2, ← h1] at h4
    have hval : i.val = j'.val := by omega
    exact Fin.ext hval
  simpa using hcard

/-- **The spread strategy meets the goal.** At the time `⌈k/q⌉ - 1` every node holds at most
`q` agents. -/
theorem spread_goal {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (q : ℕ) (hq : 0 < q)
    (hT : spreadTime k q < n) :
    Balanced q (run (spread n k q) (spreadTime k q) (Fin.last (spreadTime k q))) := by
  have htarget : ∀ i : Fin k, target q i < n := by
    intro i
    have h1 := target_le_spreadTime hq hk i
    exact lt_of_le_of_lt h1 hT
  have hpos : ∀ i : Fin k,
      (run (spread n k q) (spreadTime k q) (Fin.last (spreadTime k q)) i).val = target q i := by
    intro i
    have h1 := spread_pos htarget (spreadTime k q) i
    have h2 : target q i ≤ spreadTime k q := target_le_spreadTime hq hk i
    rw [h1, Nat.min_eq_right h2]
  have hcfg : run (spread n k q) (spreadTime k q) (Fin.last (spreadTime k q))
      = fun i => ⟨target q i, by exact htarget i⟩ := by
    funext i
    apply Fin.ext
    exact hpos i
  intro j
  rw [Load, hcfg]
  have hfilter : (Finset.univ.filter fun i : Fin k => (⟨target q i, by exact htarget i⟩ : Fin n) = j)
      = (Finset.univ.filter fun i : Fin k => i.val / q = j.val) := by
    apply Finset.filter_congr
    intro i _
    constructor
    · intro h
      exact congrArg Fin.val h
    · intro h
      apply Fin.ext
      exact h
  rw [hfilter]
  exact filter_div_card_le q hq k j.val

/-- **The bound of Theorem A is attained.** With `q = ⌈k/n⌉`, the spread strategy reaches
the goal at the time `⌈k/q⌉ - 1`, which is exactly the lower bound of Theorem A.  So the
lower bound is not vacuous, and it is exact. -/
theorem spread_tight {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 1 ≤ k) :
    Balanced (capacity n k)
      (run (spread n k (capacity n k)) (spreadTime k (capacity n k))
        (Fin.last (spreadTime k (capacity n k)))) := by
  have hq : 0 < capacity n k := by
    rw [capacity]
    refine Nat.one_le_ceil_iff.mpr ?_
    positivity
  have hT : spreadTime k (capacity n k) < n := by
    have h1 : (k : ℚ) ≤ (capacity n k : ℚ) * (n : ℚ) := by
      have h2 : (k : ℚ) / n ≤ (capacity n k : ℚ) := Nat.le_ceil ((k : ℚ) / n)
      have h3 : (0 : ℚ) < n := by positivity
      rw [div_le_iff₀ h3] at h2
      exact h2
    have h2 : Nat.ceil ((k : ℚ) / capacity n k) ≤ n := by
      rw [Nat.ceil_le]
      have h3 : (0 : ℚ) < capacity n k := by exact_mod_cast hq
      rw [div_le_iff₀ h3]
      have h1n : k ≤ capacity n k * n := by exact_mod_cast h1
      have h4 : (k : ℚ) ≤ (n : ℚ) * (capacity n k : ℚ) := by
        exact_mod_cast (show k ≤ n * capacity n k by rw [Nat.mul_comm]; exact h1n)
      exact h4
    unfold spreadTime
    omega
  exact spread_goal hk (capacity n k) hq hT

/-- **The bound is attained, in a concrete instance.** On the path with three nodes and five
agents, the capacity is `⌈5/3⌉ = 2` and the bound of Theorem A is `⌈5/2⌉ - 1 = 2` rounds: the
spread strategy reaches the goal (at most two agents on every node) at round `2`. -/
theorem spread_tight_three_five :
    Balanced (capacity 3 5)
      (run (spread 3 5 (capacity 3 5)) (spreadTime 5 (capacity 3 5))
        (Fin.last (spreadTime 5 (capacity 3 5)))) :=
  spread_tight (by norm_num) (by norm_num)

/-- **The capacity, in a concrete instance.** `⌈5/3⌉ = 2`. -/
theorem capacity_three_five : capacity 3 5 = 2 := by
  rw [capacity]
  refine (Nat.ceil_eq_iff (by norm_num)).mpr ⟨?_, ?_⟩
  · norm_num
  · norm_num

/-- **The bound, in a concrete instance.** On the path with three nodes and five agents, the
lower bound of Theorem A is `⌈5/⌈5/3⌉⌉ - 1 = 2` rounds. -/
theorem bound_three_five : Nat.ceil (((5 : ℕ) : ℚ) / capacity 3 5) - 1 = 2 := by
  have h : Nat.ceil (((5 : ℕ) : ℚ) / (2 : ℕ)) = 3 := by
    refine (Nat.ceil_eq_iff (by norm_num)).mpr ⟨?_, ?_⟩
    · norm_num
    · norm_num
  rw [capacity_three_five, h]

/-- **The lower bound, in a concrete instance.** On the path with three nodes and five
agents, the goal (at most `⌈5/3⌉ = 2` agents on every node) cannot be reached at round `1`,
which is before the bound `⌈5/2⌉ - 1 = 2` of Theorem A. -/
theorem not_reachable_at_one {strat : Strategy 3 5} (hlegal : Legal strat) :
    ¬ Balanced (capacity 3 5) (run strat 1 (Fin.last 1)) :=
  not_goal_early (by norm_num) (by norm_num) strat hlegal 1 (by
    rw [bound_three_five]
    norm_num)

end MobilityMatters.Theorems.DispersionMoreAgentsLowerBound
