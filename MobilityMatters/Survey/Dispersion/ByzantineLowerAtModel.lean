module

public import MobilityMatters.Formalization.Bound.Dispersion.Byzantine
public import MobilityMatters.Formalization.Bound.Dispersion.ByzantineGrid
public import MobilityMatters.Formalization.Bound.Dispersion.ByzantineRing
public import MobilityMatters.Formalization.Bound.Dispersion.StrongByzantine
public import MobilityMatters.Survey.Dispersion.AsyncTimeLower
public import MobilityMatters.Survey.Dispersion.GridTimeLower
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.ByzantineGrid
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.ByzantineRing
public import MobilityMatters.Survey.Dispersion.Models.Byzantine
public import MobilityMatters.Survey.Dispersion.Models.ByzantineGrid
public import MobilityMatters.Survey.Dispersion.Models.ByzantineRing
public import MobilityMatters.Survey.Dispersion.Shared.GridinstOk
public import MobilityMatters.Survey.Dispersion.Shared.Helpers17
public import MobilityMatters.Survey.Dispersion.StrongByzTokenSolver
public import MobilityMatters.Survey.Dispersion.UniformRotorSolver
public import MobilityMatters.Survey.Dispersion.UniformTime
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Logic.Equiv.List
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Dispersion with Byzantine agents: the lower bounds at their bound statements (hub task 7291)

| row | source | Lean | status |
|---|---|---|---|
| `lb_Kshemkalyani2019Efficient_byzantine_0`, time `Ω(k)` | [Kshemkalyani2019Efficient] Thm 2.1 pp. 5-6, fault-free bound on a path; here on rings | `obligation_lb_Kshemkalyani2019Efficient_byzantine_0_at_model` | PROVED, as generated; the model has a solver |
| `lb_Augustine2018Tradeoffs_byzantine_2`, memory `Ω(log k)` | [Augustine2018Tradeoffs] Thm 2 p. 6 | `obligation_lb_Augustine2018Tradeoffs_byzantine_2_at_model` | PROVED, as generated, by the identifier charge; the model has a solver |
| `lb_Molla2020WeakRing_byzantine_ring_0`, time `Ω(n)`, `k = n` | [Molla2020WeakRing] p. 5 | `obligation_lb_Molla2020WeakRing_byzantine_ring_0_at_model` | PROVED, as generated; the model has a solver |
| `lb_Augustine2018Tradeoffs_byzantine_ring_1`, memory `Ω(log n)`, `k = n` | [Augustine2018Tradeoffs] Thm 2 p. 6 | `obligation_lb_Augustine2018Tradeoffs_byzantine_ring_1_at_model` | PROVED, as generated, by the identifier charge; the model has a solver |
| `lb_Kshemkalyani2020Grids_byzantine_grid_0`, time `Ω(√n)`, `k = n` | [Kshemkalyani2020Grids] pp. 4, 26 | `obligation_lb_Kshemkalyani2020Grids_byzantine_grid_0_at_model` | PROVED, as generated; the model has a solver |
| `lb_Kshemkalyani2019Efficient_strong_byzantine_0`, time `Ω(k)` | [Kshemkalyani2019Efficient] Thm 2.1 pp. 5-6 | `obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0_at_model` | PROVED, as generated; whether a program solves **every** admitted instance is OPEN |
| the same bound on rooted starts with `k = n ≥ 8` | ours | `strong_byzantine_time_rooted` | PROVED, with a solver of this class |
| solvers of `model_byzantine`, `model_byzantine_ring`, `model_byzantine_grid` | ours | `WeakByzSolver.solver_byzantine`, `.solver_byzantine_ring`, `.solver_byzantine_grid` | PROVED (all admitted instances, bounded time) |

`Formalization/Bindings.json` lists no witness for these rows.

**Time rows.** All agents start on one node of a ring, or on a corner of a square grid, and no
agent is faulty. This run is admitted (`AsyncTimeLower.fullExecution_admitted`). After `r` rounds
the agents are on at most `2 r + 1` nodes of the ring, or `(r + 1)²` nodes of the grid. `ring_time`
and `grid_time` hold for every program with a time bound on the one instance; they do not use that
the program solves other instances. They are fault-free bounds, as in the sources.

**Memory rows.** The counted model charges a program that reads labels `⌈log₂ k⌉` bits
(`labelCharge`), and a label-blind program never separates two agents that start on one node. The
stored identifier is the bound; the counting argument of the source over arbitrary encodings is NOT
FORMALISED here.

**The solver** (`WeakByzCore`, `WeakByzSolver`) is ours, not an algorithm of the sources. It
tolerates one weakly Byzantine agent (the budget `f = 1` of the models), for all teams `k ≤ n`, all
connected graphs and all starts, without `n` or `k`. An unsettled agent asks in round `t` for the
port `ports t`, a fixed sequence in which every finite word occurs again and again. A settled agent
never moves. An unsettled agent settles if every other agent at its node is unsettled and has a
larger label, or is a proven liar. For the proof of a lie (`Evidence`) it records in every round the
labels that claim its node, and the arrival port of the port `0`.
* *Safety* (`Run.Ok.ev_sound`, `Run.Ok.settled_distinct`): there is never evidence against an honest
  agent, so two honest agents do not settle on one node.
* *Progress* (`Run.Ok.progress`): with a faulty agent and an unsettled honest one at least two nodes
  `w₁ ≠ w₂` have no settled honest agent, because `k ≤ n`. The unsettled agent with the smallest
  label visits `w₁, w₂, w₁, w₁` in four sweeps of the graph, each time leaving through the port `0`.
  The faulty agent must claim each of these nodes, and the nodes behind the ports `0` tell `w₁` from
  `w₂`. So by the last visit there is evidence, and an agent has settled.

The solver is a witness of non-vacuity only. Its history is kept in the register, so its memory and
its time are bounded on every instance but far from the bounds of the literature, and the port
sequence and the evidence test are defined by classical logic. It says nothing on the open questions
about bounded memory or fast algorithms.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.WeakByzCore

open Classical

/-! ## A port sequence in which every finite word occurs again and again -/

/-- The word that is read from round `2 ^ m` on, `m = Nat.log 2 t`. -/
def wordAt (t : ℕ) : List ℕ :=
  ((Encodable.decode (α := List ℕ) (Nat.unpair (Nat.log 2 t)).1).getD [])

/-- **The port sequence**: the port an unsettled agent asks for in round `t`. -/
def ports (t : ℕ) : ℕ := (wordAt t).getD (t - 2 ^ Nat.log 2 t) 0

/-- Every word is read again after every round. -/
theorem ports_rich (l : List ℕ) (t₀ : ℕ) :
    ∃ t ≥ t₀, ∀ i < l.length, ports (t + i) = l.getD i 0 := by
  set m := Nat.pair (Encodable.encode l) (t₀ + l.length) with hm
  have h1 : t₀ + l.length ≤ m := Nat.right_le_pair _ _
  have h2 : m < 2 ^ m := Nat.lt_two_pow_self
  refine ⟨2 ^ m, by omega, fun i hi => ?_⟩
  have hlog : Nat.log 2 (2 ^ m + i) = m :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  unfold ports wordAt
  rw [hlog, hm, Nat.unpair_pair, Encodable.encodek]
  simp

/-- The letter behind a prefix. -/
theorem getD_mid (l1 l2 : List ℕ) (a : ℕ) : (l1 ++ a :: l2).getD l1.length 0 = a := by
  simp [List.getD]

section walk

variable {V : Type*} [Fintype V] (nb : V → ℕ → V)

/-- **One word leads from every node over the port `0` of `v`.** -/
theorem exists_word (hconn : ∀ u v : V, ∃ q : List ℕ, q.foldl nb u = v) (v : V) :
    ∃ l : List ℕ, ∀ u, ∃ l1 l2, l = l1 ++ 0 :: l2 ∧ l1.foldl nb u = v := by
  have key : ∀ S : Finset V, ∃ l : List ℕ, ∀ u ∈ S, ∃ l1 l2, l = l1 ++ 0 :: l2 ∧
      l1.foldl nb u = v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨[], by simp⟩
    | insert a S _ ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨q, hq⟩ := hconn (l.foldl nb a) v
      refine ⟨l ++ q ++ [0], fun u hu => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact ⟨l ++ q, [], rfl, by rw [List.foldl_append, hq]⟩
      · obtain ⟨l1, l2, h, h'⟩ := hl u hu
        exact ⟨l1, l2 ++ q ++ [0], by rw [h]; simp, h'⟩
  obtain ⟨l, hl⟩ := key Finset.univ
  exact ⟨l, fun u => hl u (Finset.mem_univ u)⟩

omit [Fintype V] in
/-- A walk that follows a word is at the end of every prefix of it. -/
theorem walk_word (pos : ℕ → V) (t : ℕ) (l : List ℕ)
    (hx : ∀ i < l.length, ports (t + i) = l.getD i 0)
    (hs : ∀ s, t ≤ s → s < t + l.length → pos (s + 1) = nb (pos s) (ports s)) :
    ∀ l1 l2, l = l1 ++ l2 → pos (t + l1.length) = l1.foldl nb (pos t) := by
  intro l1
  induction l1 using List.reverseRecOn with
  | nil => intro _ _; rfl
  | append_singleton l1 a ih =>
    intro l2 h
    have h' : l = l1 ++ (a :: l2) := by rw [h]; simp
    have hlen : l.length = l1.length + (l2.length + 1) := by rw [h']; simp
    have hp := hx l1.length (by omega)
    rw [h', getD_mid] at hp
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc, hs _ (by omega) (by omega),
      ih _ h', hp, List.foldl_append]
    rfl

/-- **A sweep**: after every round `T` there is a round `T'` such that every walk along the port
sequence leaves every node through the port `0` between `T` and `T'`. -/
theorem exists_sweep (hconn : ∀ u v : V, ∃ q : List ℕ, q.foldl nb u = v) (T : ℕ) :
    ∃ T' > T, ∀ pos : ℕ → V,
      (∀ s, T ≤ s → s < T' → pos (s + 1) = nb (pos s) (ports s)) →
      ∀ v, ∃ s, T ≤ s ∧ s < T' ∧ pos s = v ∧ ports s = 0 := by
  have h1 : ∀ v : V, ∃ T' : ℕ, ∀ pos : ℕ → V,
      (∀ s, T ≤ s → s < T' → pos (s + 1) = nb (pos s) (ports s)) →
      ∃ s, T ≤ s ∧ s < T' ∧ pos s = v ∧ ports s = 0 := by
    intro v
    obtain ⟨l, hl⟩ := exists_word nb hconn v
    obtain ⟨t, ht, hx⟩ := ports_rich l T
    refine ⟨t + l.length, fun pos hs => ?_⟩
    obtain ⟨l1, l2, h, hv⟩ := hl (pos t)
    have hlen : l.length = l1.length + (l2.length + 1) := by rw [h]; simp
    refine ⟨t + l1.length, by omega, by omega, ?_, ?_⟩
    · rw [walk_word nb pos t l hx (fun s h1 h2 => hs s (by omega) h2) l1 _ h, hv]
    · rw [hx _ (by omega), h, getD_mid]
  choose f hf using h1
  refine ⟨Finset.univ.sup f + T + 1, by omega, fun pos hs v => ?_⟩
  have hle : f v ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ v)
  obtain ⟨s, h1, h2, h3⟩ := hf v pos (fun s h1 h2 => hs s h1 (by omega))
  exact ⟨s, h1, by omega, h3⟩

end walk

/-! ## The evidence against a claimant -/

/-- **The evidence that the label `b` is a liar**, in a history of `n` rounds. In round `s` the
agent saw the label `x` claim its node iff `c s x`, and `q s` is the arrival port of the port `0`
of its node.
1. `b` claimed both ends of an edge the agent walked along.
2. `b` claimed two nodes whose ports `0` have different arrival ports.
3. The port `0` of the node claimed by `b` led to a node claimed by `x` and not by `y`, then to
   one claimed by `y` and not by `x`, then to one not claimed by `y`. -/
def Evidence (c : ℕ → ℕ → Prop) (q : ℕ → ℕ) (n b : ℕ) : Prop :=
  (∃ s, s + 1 < n ∧ ports s = 0 ∧ c s b ∧ c (s + 1) b) ∨
  (∃ s s', s < s' ∧ s' < n ∧ c s b ∧ c s' b ∧ q s ≠ q s') ∨
  (∃ s₁ s₂ s₃, s₁ < s₂ ∧ s₂ < s₃ ∧ s₃ + 1 < n ∧ ports s₁ = 0 ∧ ports s₂ = 0 ∧ ports s₃ = 0 ∧
    c s₁ b ∧ c s₂ b ∧ c s₃ b ∧ ∃ x y, x ≠ y ∧ c (s₁ + 1) x ∧ ¬ c (s₂ + 1) x ∧
      c (s₂ + 1) y ∧ ¬ c (s₃ + 1) y)

/-- The evidence reads the first `n` rounds only. -/
theorem Evidence.congr {c c' : ℕ → ℕ → Prop} {q q' : ℕ → ℕ} {n b : ℕ}
    (hc : ∀ s < n, c s = c' s) (hq : ∀ s < n, q s = q' s) (h : Evidence c q n b) :
    Evidence c' q' n b := by
  rcases h with ⟨s, h1, h2, h3, h4⟩ | ⟨s, s', h0, h1, h2, h3, h4⟩ |
    ⟨s₁, s₂, s₃, h1, h2, h3, h4, h5, h6, h7, h8, h9, x, y, hxy, h10, h11, h12, h13⟩
  · exact Or.inl ⟨s, h1, h2, by rwa [← hc s (by omega)], by rwa [← hc _ h1]⟩
  · exact Or.inr (Or.inl ⟨s, s', h0, h1, by rwa [← hc s (by omega)], by rwa [← hc _ h1],
      by rwa [← hq s (by omega), ← hq _ h1]⟩)
  · exact Or.inr (Or.inr ⟨s₁, s₂, s₃, h1, h2, h3, h4, h5, h6, by rwa [← hc _ (by omega)],
      by rwa [← hc _ (by omega)], by rwa [← hc _ (by omega)], x, y, hxy,
      by rwa [← hc _ (by omega)], by rwa [← hc _ (by omega)], by rwa [← hc _ (by omega)],
      by rwa [← hc _ (by omega)]⟩)

/-! ## The abstract run -/

/-- **A synchronous run of the rule on the first `Z` rounds**, with at most one agent outside the
set `H` of the agents that follow it. `nb v p` is the node reached from `v` by asking for the port
`p` (`v` itself if there is no such port), and `ar v` is the arrival port of the port `0`. -/
structure Run (V ι : Type*) where
  nb : V → ℕ → V
  ar : V → ℕ
  pos : ℕ → ι → V
  /-- the agent says that it has settled -/
  st : ℕ → ι → Prop
  name : ι → ℕ
  hname : Function.Injective name
  H : Set ι
  hH : ∀ i j, i ∉ H → j ∉ H → i = j
  Z : ℕ

namespace Run

variable {V ι : Type*} (R : Run V ι)

/-- **The label `x` claims the node of agent `i`**: an agent with this label has settled there, or
nobody there has settled and it has the smallest label. -/
def Claim (i : ι) (t x : ℕ) : Prop :=
  ∃ a, a ≠ i ∧ R.pos t a = R.pos t i ∧ R.name a = x ∧ (R.st t a ∨
    ((∀ a', a' ≠ i → R.pos t a' = R.pos t i → ¬ R.st t a' ∧ R.name a ≤ R.name a') ∧
      R.name a < R.name i))

/-- The evidence agent `i` has in round `t` against the label `b`. -/
def Ev (t : ℕ) (i : ι) (b : ℕ) : Prop :=
  Evidence (R.Claim i) (fun s => R.ar (R.pos s i)) (t + 1) b

/-- **Agent `i` settles in round `t`**: every other agent at its node is a proven liar, or has not
settled and has a larger label. -/
def Settles (t : ℕ) (i : ι) : Prop :=
  ∀ a, a ≠ i → R.pos t a = R.pos t i → R.Ev t i (R.name a) ∨ (¬ R.st t a ∧ R.name i < R.name a)

/-- The agents of `H` follow the rule from unsettled states, on a graph with the facts the proof
uses. -/
structure Ok : Prop where
  init : ∀ i ∈ R.H, ¬ R.st 0 i
  stay : ∀ t < R.Z, ∀ i ∈ R.H, R.st t i → R.st (t + 1) i ∧ R.pos (t + 1) i = R.pos t i
  settle : ∀ t < R.Z, ∀ i ∈ R.H, ¬ R.st t i → R.Settles t i →
    R.st (t + 1) i ∧ R.pos (t + 1) i = R.pos t i
  walk : ∀ t < R.Z, ∀ i ∈ R.H, ¬ R.st t i → ¬ R.Settles t i →
    ¬ R.st (t + 1) i ∧ R.pos (t + 1) i = R.nb (R.pos t i) (ports t)
  /-- if there are two agents, the port `0` leads to another node -/
  loopless : ∀ i j : ι, i ≠ j → ∀ v, R.nb v 0 ≠ v
  /-- the port `0` and its arrival port determine the node -/
  back : ∀ i j : ι, i ≠ j → ∀ u v, R.nb u 0 = R.nb v 0 → R.ar u = R.ar v → u = v

variable {R}

namespace Ok

variable (h : R.Ok)
include h

/-- Settled agents stay. -/
theorem st_mono {i : ι} (hi : i ∈ R.H) {t t' : ℕ} (htt : t ≤ t') (ht : t' ≤ R.Z)
    (hs : R.st t i) : R.st t' i ∧ R.pos t' i = R.pos t i := by
  induction t', htt using Nat.le_induction with
  | base => exact ⟨hs, rfl⟩
  | succ t' _ ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := h.stay t' (by omega) i hi h1
    exact ⟨h3, h4.trans h2⟩

theorem not_st_of_le {i : ι} (hi : i ∈ R.H) {t t' : ℕ} (htt : t ≤ t') (ht : t' ≤ R.Z)
    (hs : ¬ R.st t' i) : ¬ R.st t i :=
  fun h' => hs (h.st_mono hi htt ht h').1

/-- An agent that is unsettled in round `t + 1` walked in round `t`. -/
theorem walked {i : ι} (hi : i ∈ R.H) {t : ℕ} (ht : t < R.Z) (hs : ¬ R.st (t + 1) i) :
    ¬ R.Settles t i ∧ R.pos (t + 1) i = R.nb (R.pos t i) (ports t) := by
  have h0 := h.not_st_of_le hi (Nat.le_succ t) ht hs
  have h1 : ¬ R.Settles t i := fun hS => hs (h.settle t ht i hi h0 hS).1
  exact ⟨h1, (h.walk t ht i hi h0 h1).2⟩

/-- **An honest claimant keeps its node.** -/
theorem claim_honest {i j : ι} (hj : j ∈ R.H) {t : ℕ} (ht : t < R.Z)
    (hs : ¬ R.st t i) (hc : R.Claim i t (R.name j)) :
    j ≠ i ∧ ∀ t', t < t' → t' ≤ R.Z → R.st t' j ∧ R.pos t' j = R.pos t i := by
  obtain ⟨a, hai, hpos, hn, hcl⟩ := hc
  obtain rfl := R.hname hn
  have key : R.st (t + 1) a ∧ R.pos (t + 1) a = R.pos t a := by
    by_cases hsa : R.st t a
    · exact h.stay t ht a hj hsa
    · refine h.settle t ht a hj hsa fun b hba hpb => Or.inr ?_
      obtain ⟨hmin, hlt⟩ := hcl.resolve_left hsa
      by_cases hbi : b = i
      · rw [hbi]; exact ⟨hs, hlt⟩
      · obtain ⟨h1, h2⟩ := hmin b hbi (hpb.trans hpos)
        exact ⟨h1, lt_of_le_of_ne h2 fun h' => hba (R.hname h').symm⟩
  refine ⟨hai, fun t' h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := h.st_mono hj (show t + 1 ≤ t' from h1) h2 key.1
  exact ⟨h3, h4.trans (key.2.trans hpos)⟩

omit h in
/-- A settled agent claims its node. -/
theorem claim_of_st {i j : ι} (hji : j ≠ i) {t : ℕ} (hp : R.pos t j = R.pos t i)
    (hs : R.st t j) : R.Claim i t (R.name j) :=
  ⟨j, hji, hp, rfl, Or.inl hs⟩

/-- **The evidence is sound**: no unsettled honest agent has evidence against an honest one. -/
theorem ev_sound {i j : ι} (hi : i ∈ R.H) (hj : j ∈ R.H) {t : ℕ} (ht : t ≤ R.Z)
    (hs : ¬ R.st t i) : ¬ R.Ev t i (R.name j) := by
  have hun : ∀ s ≤ t, ¬ R.st s i := fun s hst => h.not_st_of_le hi hst ht hs
  rintro (⟨s, h1, h2, h3, h4⟩ | ⟨s, s', h0, h1, h2, h3, h4⟩ |
    ⟨s₁, s₂, s₃, h1, h2, h3, h4, h5, h6, h7, h8, h9, x, y, hxy, h10, h11, h12, h13⟩)
  · obtain ⟨hji, hc⟩ := h.claim_honest hj (by omega) (hun s (by omega)) h3
    obtain ⟨a, -, hpa, hna, -⟩ := h4
    obtain rfl := R.hname hna
    have h5 := (hc (s + 1) (by omega) (by omega)).2
    have h6 := (h.walked hi (by omega) (hun (s + 1) (by omega))).2
    rw [h2] at h6
    exact h.loopless a i hji (R.pos s i) (by rw [← h6, ← hpa, h5])
  · obtain ⟨-, hc⟩ := h.claim_honest hj (by omega) (hun s (by omega)) h2
    obtain ⟨a, -, hpa, hna, -⟩ := h3
    obtain rfl := R.hname hna
    apply h4
    change R.ar (R.pos s i) = R.ar (R.pos s' i)
    rw [← hpa, (hc s' h0 (by omega)).2]
  · obtain ⟨-, hc1⟩ := h.claim_honest hj (by omega) (hun s₁ (by omega)) h7
    have hsame : ∀ s, s₁ < s → s ≤ t → R.Claim i s (R.name j) → R.pos s i = R.pos s₁ i := by
      intro s hs1 hs2 hcs
      obtain ⟨a, -, hpa, hna, -⟩ := hcs
      obtain rfl := R.hname hna
      rw [← hpa, (hc1 s hs1 (by omega)).2]
    have hnext : ∀ s, s + 1 ≤ t → ports s = 0 → R.pos s i = R.pos s₁ i →
        R.pos (s + 1) i = R.nb (R.pos s₁ i) 0 := by
      intro s hs1 hx hp
      rw [(h.walked hi (by omega) (hun (s + 1) hs1)).2, hx, hp]
    have p1 := hnext s₁ (by omega) h4 rfl
    have p2 := hnext s₂ (by omega) h5 (hsame s₂ h1 (by omega) h8)
    have p3 := hnext s₃ (by omega) h6 (hsame s₃ (by omega) (by omega) h9)
    obtain ⟨a, -, -, hna, -⟩ := id h10
    obtain ⟨a', -, -, hna', -⟩ := id h12
    subst hna hna'
    by_cases ha : a ∈ R.H
    · obtain ⟨hai, hca⟩ := h.claim_honest ha (by omega) (hun (s₁ + 1) (by omega)) h10
      obtain ⟨hst, hp⟩ := hca (s₂ + 1) (by omega) (by omega)
      exact h11 (claim_of_st hai (by rw [hp, p1, p2]) hst)
    · have ha' : a' ∈ R.H := by
        by_contra hb
        exact hxy (congrArg R.name (R.hH a a' ha hb))
      obtain ⟨hai, hca⟩ := h.claim_honest ha' (by omega) (hun (s₂ + 1) (by omega)) h12
      obtain ⟨hst, hp⟩ := hca (s₃ + 1) (by omega) (by omega)
      exact h13 (claim_of_st hai (by rw [hp, p2, p3]) hst)

/-- **Settled honest agents are on distinct nodes.** -/
theorem settled_distinct {i j : ι} (hi : i ∈ R.H) (hj : j ∈ R.H) (hij : i ≠ j) :
    ∀ t ≤ R.Z, R.st t i → R.st t j → R.pos t i ≠ R.pos t j := by
  -- an agent that settles is not at the node of a settled honest one
  have one : ∀ i j : ι, i ∈ R.H → j ∈ R.H → i ≠ j → ∀ t < R.Z, R.st t i → ¬ R.st t j →
      R.st (t + 1) j → R.pos (t + 1) i ≠ R.pos (t + 1) j := by
    intro i j hi hj hij t ht hsi hsj hsj' hp
    have hS : R.Settles t j := by
      by_contra hS
      exact (h.walk t ht j hj hsj hS).1 hsj'
    rw [(h.stay t ht i hi hsi).2, (h.settle t ht j hj hsj hS).2] at hp
    rcases hS i hij hp with hE | hE
    · exact h.ev_sound hj hi ht.le hsj hE
    · exact hE.1 hsi
  intro t
  induction t with
  | zero => intro _ hsi _; exact absurd hsi (h.init i hi)
  | succ t ih =>
    intro ht hsi hsj
    by_cases h1 : R.st t i <;> by_cases h2 : R.st t j
    · rw [(h.stay t ht i hi h1).2, (h.stay t ht j hj h2).2]
      exact ih (by omega) h1 h2
    · exact one i j hi hj hij t ht h1 h2 hsj
    · exact (one j i hj hi hij.symm t ht h2 h1 hsi).symm
    · have hSi : R.Settles t i := by
        by_contra hS
        exact (h.walk t ht i hi h1 hS).1 hsi
      have hSj : R.Settles t j := by
        by_contra hS
        exact (h.walk t ht j hj h2 hS).1 hsj
      rw [(h.settle t ht i hi h1 hSi).2, (h.settle t ht j hj h2 hSj).2]
      intro hp
      have h3 := (hSi j hij.symm hp.symm).resolve_left (h.ev_sound hi hj (by omega) h1)
      have h4 := (hSj i hij hp).resolve_left (h.ev_sound hj hi (by omega) h2)
      exact absurd h3.2 (not_lt.2 h4.2.le)

end Ok

/-! ## Progress -/

/-- Every walk leaves every node through the port `0` between `T` and `T'`. -/
def Sweep (nb : V → ℕ → V) (T T' : ℕ) : Prop :=
  T < T' ∧ ∀ pos : ℕ → V, (∀ s, T ≤ s → s < T' → pos (s + 1) = nb (pos s) (ports s)) →
    ∀ v, ∃ s, T ≤ s ∧ s < T' ∧ pos s = v ∧ ports s = 0

/-- **In four sweeps an honest agent settles**, if there is an unsettled one. -/
theorem Ok.progress [Fintype V] [Fintype ι] (h : R.Ok)
    (hcard : Fintype.card ι ≤ Fintype.card V) {T T₁ T₂ T₃ T₄ : ℕ}
    (hw1 : Sweep R.nb T T₁) (hw2 : Sweep R.nb T₁ T₂) (hw3 : Sweep R.nb T₂ T₃)
    (hw4 : Sweep R.nb T₃ T₄) (hZ : T₄ ≤ R.Z) (hun : ∃ i ∈ R.H, ¬ R.st T₄ i) :
    ∃ i ∈ R.H, ¬ R.st T i ∧ R.st T₄ i := by
  by_contra hcon
  push Not at hcon
  have l1 := hw1.1
  have l2 := hw2.1
  have l3 := hw3.1
  have l4 := hw4.1
  -- nothing changes for the settled agents between `T` and `T₄`
  have hfix : ∀ j ∈ R.H, R.st T₄ j → ∀ s, T ≤ s → s ≤ T₄ → R.st s j ∧ R.pos s j = R.pos T₄ j := by
    intro j hj hs s h1 h2
    have h0 : R.st T j := by
      by_contra h0
      exact hcon j hj h0 hs
    have h3 := h.st_mono hj h1 (by omega) h0
    exact ⟨h3.1, (h.st_mono hj h2 hZ h3.1).2.symm⟩
  -- the unsettled honest agent with the smallest label
  obtain ⟨a, ⟨haH, haU⟩, hamin⟩ : ∃ a, (a ∈ R.H ∧ ¬ R.st T₄ a) ∧
      ∀ j, j ∈ R.H → ¬ R.st T₄ j → R.name a ≤ R.name j := by
    obtain ⟨i, hi, hsi⟩ := hun
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i => i ∈ R.H ∧ ¬ R.st T₄ i) R.name ⟨i, by simp [hi, hsi]⟩
    exact ⟨a, by simpa using ha, fun j hj hs => hmin j (by simp [hj, hs])⟩
  have hau : ∀ s ≤ T₄, ¬ R.st s a := fun s hs => h.not_st_of_le haH hs hZ haU
  have hstep : ∀ s < T₄, R.pos (s + 1) a = R.nb (R.pos s a) (ports s) := fun s hs =>
    (h.walked haH (by omega) (hau _ hs)).2
  -- at a free node only the faulty agent keeps `a` from settling
  have hvisit : ∀ s, T ≤ s → s < T₄ → (∀ j ∈ R.H, R.st T₄ j → R.pos T₄ j ≠ R.pos s a) →
      ∃ b, b ∉ R.H ∧ R.Claim a s (R.name b) ∧ ¬ R.Ev s a (R.name b) := by
    intro s h1 h2 hfree
    have hS := (h.walked haH (by omega) (hau (s + 1) h2)).1
    unfold Settles at hS
    push Not at hS
    obtain ⟨b, hba, hpb, hnE, hcl⟩ := hS
    -- the honest agents at this node are unsettled and have larger labels
    have hon : ∀ j ∈ R.H, j ≠ a → R.pos s j = R.pos s a →
        ¬ R.st s j ∧ R.name a < R.name j := by
      intro j hj hja hpj
      have hu : ¬ R.st T₄ j := fun hs => hfree j hj hs (by
        rw [← (hfix j hj hs s h1 h2.le).2, hpj])
      exact ⟨h.not_st_of_le hj h2.le hZ hu,
        lt_of_le_of_ne (hamin j hj hu) fun h' => hja (R.hname h').symm⟩
    have hbH : b ∉ R.H := fun hb => by
      obtain ⟨h3, h4⟩ := hon b hb hba hpb
      exact absurd h4 (not_lt.2 (hcl h3))
    refine ⟨b, hbH, ⟨b, hba, hpb, rfl, ?_⟩, hnE⟩
    by_cases hsb : R.st s b
    · exact Or.inl hsb
    · have hlt : R.name b < R.name a :=
        lt_of_le_of_ne (hcl hsb) fun h' => hba (R.hname h')
      refine Or.inr ⟨fun a' ha' hpa' => ?_, hlt⟩
      by_cases haH' : a' ∈ R.H
      · obtain ⟨h3, h4⟩ := hon a' haH' ha' hpa'
        exact ⟨h3, (hlt.trans h4).le⟩
      · rw [R.hH a' b haH' hbH]
        exact ⟨hsb, le_rfl⟩
  -- two free nodes, or no faulty agent
  let F : Finset ι := Finset.univ.filter fun j => j ∈ R.H ∧ R.st T₄ j
  let P : Finset V := F.image (R.pos T₄)
  have hfreeP : ∀ v, v ∉ P → ∀ j ∈ R.H, R.st T₄ j → R.pos T₄ j ≠ v := by
    intro v hv j hj hs hp
    exact hv (Finset.mem_image.2 ⟨j, by simp [F, hj, hs], hp⟩)
  have hPF : P.card ≤ F.card := Finset.card_image_le
  have haF : a ∉ F := by simp [F, haU]
  have hFlt : F.card < Fintype.card ι := Finset.card_lt_univ_of_notMem haF
  obtain ⟨v₀, hv₀⟩ : ∃ v, v ∉ P := by
    by_contra hall
    push Not at hall
    have : P = Finset.univ := Finset.eq_univ_iff_forall.2 hall
    rw [this, Finset.card_univ] at hPF
    omega
  -- so there is a faulty agent
  obtain ⟨b, hbH⟩ : ∃ b, b ∉ R.H := by
    obtain ⟨s, h1, h2, h3, -⟩ := hw1.2 (fun s => R.pos s a) (fun s _ h2 => hstep s (by omega)) v₀
    obtain ⟨b, hb, -⟩ := hvisit s h1 (by omega) (by
      intro j hj hs; rw [show R.pos s a = v₀ from h3]; exact hfreeP v₀ hv₀ j hj hs)
    exact ⟨b, hb⟩
  have hab : b ≠ a := fun h' => hbH (h' ▸ haH)
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ : ∃ w₁ ∈ Pᶜ, ∃ w₂ ∈ Pᶜ, w₁ ≠ w₂ := by
    refine Finset.one_lt_card.1 ?_
    have hbF : b ∉ insert a F := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hab, by simp [F, hbH]⟩
    have h2 := Finset.card_lt_univ_of_notMem hbF
    rw [Finset.card_insert_of_notMem haF] at h2
    rw [Finset.card_compl]
    omega
  have hvis : ∀ s, T ≤ s → s < T₄ → R.pos s a ∉ P →
      R.Claim a s (R.name b) ∧ ¬ R.Ev s a (R.name b) := by
    intro s h1 h2 h3
    obtain ⟨b', hb', h4⟩ := hvisit s h1 h2 (hfreeP _ h3)
    rwa [R.hH b' b hb' hbH] at h4
  rw [Finset.mem_compl] at hw₁ hw₂
  obtain ⟨s₁, a1, b1, c1, d1⟩ := hw1.2 (fun s => R.pos s a) (fun s _ h2 => hstep s (by omega)) w₁
  obtain ⟨s₂, a2, b2, c2, d2⟩ := hw2.2 (fun s => R.pos s a) (fun s _ h2 => hstep s (by omega)) w₂
  obtain ⟨s₃, a3, b3, c3, d3⟩ := hw3.2 (fun s => R.pos s a) (fun s _ h2 => hstep s (by omega)) w₁
  obtain ⟨s₄, a4, b4, c4, -⟩ := hw4.2 (fun s => R.pos s a) (fun s _ h2 => hstep s (by omega)) w₁
  have k1 := (hvis s₁ (by omega) (by omega) (by rwa [c1])).1
  have k2 := (hvis s₂ (by omega) (by omega) (by rwa [c2])).1
  have k3 := (hvis s₃ (by omega) (by omega) (by rwa [c3])).1
  have k4 := (hvis s₄ (by omega) (by omega) (by rwa [c4])).2
  have n1 : R.pos (s₁ + 1) a = R.nb w₁ 0 := by rw [hstep s₁ (by omega), c1, d1]
  have n2 : R.pos (s₂ + 1) a = R.nb w₂ 0 := by rw [hstep s₂ (by omega), c2, d2]
  have n3 : R.pos (s₃ + 1) a = R.nb w₁ 0 := by rw [hstep s₃ (by omega), c3, d3]
  -- the next node is not free: otherwise `b` claims both ends of an edge
  have hocc : ∀ s, T ≤ s → s < s₄ → ports s = 0 → R.Claim a s (R.name b) →
      ∃ c ∈ R.H, R.st T₄ c ∧ R.pos T₄ c = R.pos (s + 1) a := by
    intro s h1 h2 h3 h4
    by_contra hno
    push Not at hno
    have hP : R.pos (s + 1) a ∉ P := by
      intro hm
      obtain ⟨c, hc, hpc⟩ := Finset.mem_image.1 hm
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact hno c hc.1 hc.2 hpc
    exact k4 (Or.inl ⟨s, by omega, h3, h4, (hvis (s + 1) (by omega) (by omega) hP).1⟩)
  obtain ⟨c, hcH, hcs, hcp⟩ := hocc s₁ (by omega) (by omega) d1 k1
  obtain ⟨c', hcH', hcs', hcp'⟩ := hocc s₂ (by omega) (by omega) d2 k2
  -- the two arrival ports agree, so the two next nodes differ
  have har : R.ar w₁ = R.ar w₂ := by
    by_contra har
    exact k4 (Or.inr (Or.inl ⟨s₁, s₂, by omega, by omega, k1, k2, by
      change R.ar (R.pos s₁ a) ≠ R.ar (R.pos s₂ a)
      rwa [c1, c2]⟩))
  have hnn : R.nb w₁ 0 ≠ R.nb w₂ 0 := fun h' => hne (h.back b a hab w₁ w₂ h' har)
  have claims : ∀ d ∈ R.H, R.st T₄ d → ∀ s, T ≤ s → s < T₄ →
      (R.Claim a s (R.name d) ↔ R.pos T₄ d = R.pos s a) := by
    intro d hd hds s h1 h2
    have hda : d ≠ a := fun h' => haU (h' ▸ hds)
    obtain ⟨e1, e2⟩ := hfix d hd hds s h1 h2.le
    constructor
    · rintro ⟨x, -, hpx, hnx, -⟩
      obtain rfl := R.hname hnx
      rw [← e2, hpx]
    · intro hp
      exact claim_of_st hda (e2.trans hp) e1
  refine k4 (Or.inr (Or.inr ⟨s₁, s₂, s₃, by omega, by omega, by omega, d1, d2, d3, k1, k2, k3,
    R.name c, R.name c', ?_, ?_, ?_, ?_, ?_⟩))
  · intro hn
    rw [R.hname hn, hcp', n1, n2] at hcp
    exact hnn hcp.symm
  · exact (claims c hcH hcs _ (by omega) (by omega)).2 hcp
  · rw [claims c hcH hcs _ (by omega) (by omega), hcp, n1, n2]
    exact hnn
  · exact (claims c' hcH' hcs' _ (by omega) (by omega)).2 hcp'
  · rw [claims c' hcH' hcs' _ (by omega) (by omega), hcp', n2, n3]
    exact hnn.symm

/-- **A bound for the graph alone**: on a connected graph there is a round `B`, the same for every
run with `k ≤ n` agents, by which every honest agent has settled. -/
theorem exists_bound [Fintype V] [Fintype ι] (nb : V → ℕ → V)
    (hconn : ∀ u v : V, ∃ q : List ℕ, q.foldl nb u = v)
    (hcard : Fintype.card ι ≤ Fintype.card V) :
    ∃ B : ℕ, 0 < B ∧ ∀ R : Run V ι, R.nb = nb → R.Ok → B ≤ R.Z → ∀ i ∈ R.H, R.st B i := by
  choose f hf using fun T => exists_sweep nb hconn T
  have hsw : ∀ T, Sweep nb T (f T) := fun T => hf T
  let g : ℕ → ℕ := fun T => f (f (f (f T)))
  have hg : ∀ T, T < g T := fun T =>
    (((hsw T).1.trans (hsw _).1).trans (hsw _).1).trans (hsw _).1
  let TT : ℕ → ℕ := fun j => g^[j] 0
  have hTT : ∀ j, TT (j + 1) = g (TT j) := fun j => Function.iterate_succ_apply' g j 0
  refine ⟨TT (Fintype.card ι + 1), by rw [hTT]; exact Nat.zero_lt_of_lt (hg _), ?_⟩
  rintro R rfl h hZ
  have key : ∀ j, TT j ≤ R.Z → (∀ i ∈ R.H, R.st (TT j) i) ∨
      j ≤ (Finset.univ.filter fun i => i ∈ R.H ∧ R.st (TT j) i).card := by
    intro j
    induction j with
    | zero => intro _; exact Or.inr (Nat.zero_le _)
    | succ j ih =>
      intro hj
      have hlt : TT j < TT (j + 1) := by rw [hTT]; exact hg _
      by_cases hall : ∀ i ∈ R.H, R.st (TT (j + 1)) i
      · exact Or.inl hall
      right
      push Not at hall
      obtain ⟨i, hi, hi1, hi2⟩ := h.progress hcard (hsw (TT j)) (hsw _) (hsw _) (hsw _)
        (by rw [hTT] at hj; exact hj) (by rw [hTT] at hall; exact hall)
      have hi2' : R.st (TT (j + 1)) i := by rw [hTT]; exact hi2
      rcases ih (by omega) with h1 | h1
      · exact absurd (h1 i hi) hi1
      refine lt_of_le_of_lt h1 (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩))
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, (h.st_mono hx.1 hlt.le hj hx.2).1⟩
      · intro heq
        have : i ∈ Finset.univ.filter fun i => i ∈ R.H ∧ R.st (TT j) i := by
          rw [heq]; simp [hi, hi2']
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact hi1 this.2
  rcases key _ hZ with h1 | h1
  · exact h1
  · have := Finset.card_le_univ (Finset.univ.filter fun i => i ∈ R.H ∧
      R.st (TT (Fintype.card ι + 1)) i)
    omega

end Run

end MobilityMatters.Survey.Dispersion.WeakByzCore

namespace MobilityMatters.Survey.Dispersion.WeakByzSolver

open Classical
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.WeakByzCore
open MobilityMatters.Survey.Dispersion.UniformRotor (moveTo PAdj noOutput)
open MobilityMatters.Survey.Dispersion.EngineMask

/-! ## The program -/

/-- The light of an agent: a flag (settled or not), its label, and a register. -/
abbrev Mem (D : ℕ) : Type := GraphAgentMem 2 D (RegType true)

/-- What an agent records of a round: the labels that claim its node, and the arrival port of the
port `0`. -/
abbrev Rec : Type := Finset ℕ × ℕ

/-- The register that holds a history. -/
def enc (l : List Rec) : ℕ := Encodable.encode l

/-- The history a register holds. -/
def dec (r : ℕ) : List Rec := (Encodable.decode r).getD []

@[simp] theorem dec_enc (l : List Rec) : dec (enc l) = l := by simp [dec, enc]

/-- The label shown by a light. -/
def lab {D : ℕ} (m : Mem D) : ℕ := m.label.getD 0

/-- The light says that the agent has settled. -/
def IsSet {D : ℕ} (m : Mem D) : Prop := m.mem.data = 1

/-- **The labels that claim the node**, read off the co-located lights. -/
noncomputable def claims {D : ℕ} (own : ℕ) (O : Multiset (Mem D)) : Finset ℕ :=
  (O.toFinset.filter fun m =>
    IsSet m ∨ ((∀ m' ∈ O, ¬ IsSet m' ∧ lab m ≤ lab m') ∧ lab m < own)).image lab

theorem mem_claims {D : ℕ} {own : ℕ} {O : Multiset (Mem D)} {x : ℕ} :
    x ∈ claims own O ↔ ∃ m ∈ O, lab m = x ∧
      (IsSet m ∨ ((∀ m' ∈ O, ¬ IsSet m' ∧ lab m ≤ lab m') ∧ lab m < own)) := by
  simp only [claims, Finset.mem_image, Finset.mem_filter, Multiset.mem_toFinset]
  constructor
  · rintro ⟨m, ⟨h1, h2⟩, h3⟩; exact ⟨m, h1, h3, h2⟩
  · rintro ⟨m, h1, h3, h2⟩; exact ⟨m, ⟨h1, h2⟩, h3⟩

/-- The evidence of a history against the label `b`. -/
def Evid (l : List Rec) (b : ℕ) : Prop :=
  Evidence (fun s x => x ∈ (l.getD s (∅, 0)).1) (fun s => (l.getD s (∅, 0)).2) l.length b

/-- An unsettled agent settles: every other agent at its node is a proven liar, or has not settled
and has a larger label. -/
def Wins {D : ℕ} (l : List Rec) (own : ℕ) (O : Multiset (Mem D)) : Prop :=
  ∀ m ∈ O, Evid l (lab m) ∨ (¬ IsSet m ∧ own < lab m)

/-- The history with the present round. -/
noncomputable def hist {D : ℕ} (ar : ℕ) (own : Mem D) (O : Multiset (Mem D)) : List Rec :=
  dec own.reg ++ [(claims (lab own) O, ar)]

/-- **The rule of an agent.** -/
noncomputable def rule (D ar : ℕ) (own : Mem D) (O : Multiset (Mem D)) :
    Mem D × AgentAct (Fin D) :=
  if IsSet own then (own, .stay)
  else if Wins (hist ar own O) (lab own) O then
    (⟨⟨own.mem.entry, 1⟩, own.label, own.reg⟩, .stay)
  else (⟨own.mem, own.label, enc (hist ar own O)⟩,
    if hp : ports (dec own.reg).length < D then .leave ⟨_, hp⟩ else .stay)

theorem rule_label (D ar : ℕ) (own : Mem D) (O : Multiset (Mem D)) :
    (rule D ar own O).1.label = own.label := by
  unfold rule
  split_ifs <;> rfl

/-- The arrival port of the port `0`, as a number. -/
def arCode {D : ℕ} (arrival : Fin D → Fin D) : ℕ :=
  if h : 0 < D then (arrival ⟨0, h⟩).val else 0

/-- **The program**: one for every graph and every team. Its history is kept in the register. -/
noncomputable def program : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 2
  hdata := by norm_num
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, enc []⟩
  compute := fun D s v => (s, rule D (arCode v.arrival) v.own v.others)
  output := fun _ => ⟨fun _ _ => noOutput⟩

/-! ## The engine run is a run of the rule -/

section bridge

variable {w : GraphAgentInstance} {k : ℕ}

/-- The program the engine runs for the team `k`. -/
noncomputable abbrev P (k : ℕ) : GraphAgentProgram := program.runProgram k

/-- An engine run of the program. -/
abbrev Exec (w : GraphAgentInstance) (k : ℕ) : Type :=
  Common.RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w)

/-- The position of an agent in an engine run. -/
def ePos (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) : Fin w.n := (e.conf t i).1.1

/-- The light of an agent in an engine run. -/
def eLt (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) : Mem w.D := (e.conf t i).1.2

/-- The lights of the co-located agents, as the uniform view shows them. -/
noncomputable def eO (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) : Multiset (Mem w.D) :=
  (collapseView ((graphAgentSystem w (P k)).look (e.adv t) (fun j => (e.conf t j).1) i)).others

theorem mem_eO (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) (m : Mem w.D) :
    m ∈ eO e t i ↔ ∃ a, a ≠ i ∧ ePos e t a = ePos e t i ∧ eLt e t a = m := by
  let c := fun j => (e.conf t j).1
  have hO : eO e t i = Multiset.filterMap id (Multiset.map
      ((graphAgentSystem w (P k)).look (e.adv t) c i).others Finset.univ.val) := rfl
  have hl := fun a => GraphFacts.look_others_some (P k) (e.adv t) c i a m
  rw [hO]
  constructor
  · intro hm
    obtain ⟨x, hx, hxm⟩ := (Multiset.mem_filterMap id _).1 hm
    obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 hx
    exact ⟨a, (hl a).1 (ha.trans hxm)⟩
  · rintro ⟨a, h⟩
    exact (Multiset.mem_filterMap id _).2 ⟨_, Multiset.mem_map.2 ⟨a, Finset.mem_univ a, rfl⟩,
      (hl a).2 h⟩

/-- The arrival port of the port `0` of a node. -/
def ar (w : GraphAgentInstance) (v : Fin w.n) : ℕ := arCode ((maskG w.G).rev v)

/-- The node reached from `v` by asking for the port `p`. -/
def nb (w : GraphAgentInstance) (v : Fin w.n) (p : ℕ) : Fin w.n :=
  if h : p < w.D then (maskG w.G).nbr v ⟨p, h⟩ else v

/-- **One engine round of an agent that follows the program.** -/
theorem engine_step (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) (hf : e.FollowsStep t i)
    (ha : i ∈ e.sched t) :
    ePos e (t + 1) i = moveTo (maskG w.G) (ePos e t i)
        (rule w.D (ar w (ePos e t i)) (eLt e t i) (eO e t i)).2 ∧
      eLt e (t + 1) i = (rule w.D (ar w (ePos e t i)) (eLt e t i) (eO e t i)).1 := by
  unfold RelaxedExecution.FollowsStep at hf
  have hs : e.conf (t + 1) i =
      (((graphAgentSystem w (P k)).move (e.adv t) (fun j => (e.conf t j).1) i
        (rule w.D (ar w (ePos e t i)) (eLt e t i) (eO e t i)).2,
        ({ (rule w.D (ar w (ePos e t i)) (eLt e t i) (eO e t i)).1 with
          label := (eLt e t i).label } : Mem w.D)), (e.conf t i).2) := by
    rw [hf, Common.step]
    simp only [ha, ↓reduceIte]
    rfl
  constructor
  · change (e.conf (t + 1) i).1.1 = _
    rw [hs, UniformRotorSolver.sys_move]
    rfl
  · change (e.conf (t + 1) i).1.2 = _
    rw [hs, ← rule_label w.D (ar w (ePos e t i)) (eLt e t i) (eO e t i)]

/-- On two nodes or more every node of a connected graph has the port `0`. -/
theorem deg_pos (hconn : w.H.Connected) (hn : 2 ≤ w.n) (v : Fin w.n) : 0 < w.G.degree v := by
  have : Nontrivial (Fin w.n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨u, hu⟩ := exists_ne v
  rcases Relation.ReflTransGen.cases_head (UniformRotorSolver.padj_of_connected_mask w hconn v u) with
    h | ⟨c, ⟨q, hq, -⟩, -⟩
  · exact absurd h.symm hu
  · exact Nat.zero_lt_of_lt hq

theorem nb_ne (v : Fin w.n) (hv : 0 < w.G.degree v) : nb w v 0 ≠ v := by
  have hD : 0 < w.D := lt_of_lt_of_le hv (w.G.degree_le v)
  have h : nb w v 0 = w.G.nbr v ⟨0, hD⟩ := by
    unfold nb
    rw [dite_eq_left hD]
    exact maskG_nbr w.G v ⟨0, hD⟩ hv
  rw [h]
  exact ((w.compat v _).2 ⟨⟨0, hD⟩, hv, rfl⟩).ne'

theorem nb_back (u v : Fin w.n) (hu : 0 < w.G.degree u) (hv : 0 < w.G.degree v)
    (h : nb w u 0 = nb w v 0) (ha : ar w u = ar w v) : u = v := by
  have hD : 0 < w.D := lt_of_lt_of_le hv (w.G.degree_le v)
  unfold nb at h
  rw [dite_eq_left hD, dite_eq_left hD] at h
  unfold ar arCode at ha
  rw [dite_eq_left hD, dite_eq_left hD] at ha
  rw [← (maskG w.G).rev_spec u ⟨0, hD⟩ hu, ← (maskG w.G).rev_spec v ⟨0, hD⟩ hv, h, Fin.ext ha]

/-- On a connected graph a word of ports leads from every node to every node. -/
theorem nb_conn (hconn : w.H.Connected) (u v : Fin w.n) :
    ∃ q : List ℕ, q.foldl (nb w) u = v := by
  induction UniformRotorSolver.padj_of_connected_mask w hconn u v using
    Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl⟩
  | head h _ ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨p, -, hp⟩ := h
    refine ⟨p.val :: q, ?_⟩
    rw [List.foldl_cons, show nb w _ p.val = _ from (dite_eq_left p.isLt).trans hp, hq]

/-- **An engine run, read as a run of the rule** on its first `Z` rounds. -/
noncomputable def toRun (e : Exec w k) (hk : (P k).agents = w.team) (hlabels : Function.Injective w.labels)
    (Z : ℕ) (hH : ∀ i j, ¬ (∀ s < Z, e.FollowsStep s i) → ¬ (∀ s < Z, e.FollowsStep s j) → i = j) :
    Run (Fin w.n) (Fin (P k).agents) where
  nb := nb w
  ar := ar w
  pos := ePos e
  st := fun t i => IsSet (eLt e t i)
  name := fun i => w.labels (Fin.cast hk i)
  hname := fun _ _ h => Fin.cast_injective hk (hlabels h)
  H := {i | ∀ s < Z, e.FollowsStep s i}
  hH := hH
  Z := Z

variable {e : Exec w k} {hk : (P k).agents = w.team} {hlabels : Function.Injective w.labels}
  {Z : ℕ} {hH : ∀ i j, ¬ (∀ s < Z, e.FollowsStep s i) → ¬ (∀ s < Z, e.FollowsStep s j) → i = j}

/-- What agent `i` records in round `s`. -/
noncomputable def recAt (e : Exec w k) (hk : (P k).agents = w.team) (i : Fin (P k).agents)
    (s : ℕ) : Rec :=
  (claims (w.labels (Fin.cast hk i)) (eO e s i), ar w (ePos e s i))

section facts

variable (hsync : ∀ t, e.sched t = Set.univ)
  (hlab : ∀ t i, (eLt e t i).label = some (w.labels (Fin.cast hk i)))

include hlab in
theorem lab_eLt (t : ℕ) (i : Fin (P k).agents) :
    lab (eLt e t i) = w.labels (Fin.cast hk i) := by simp [lab, hlab]

include hlab in
/-- The claims the program reads are the claims of the abstract run. -/
theorem mem_recAt (i : Fin (P k).agents) (s x : ℕ) :
    x ∈ (recAt e hk i s).1 ↔ (toRun e hk hlabels Z hH).Claim i s x := by
  unfold recAt Run.Claim
  rw [mem_claims]
  constructor
  · rintro ⟨m, hm, hx, h⟩
    obtain ⟨a, hai, hpa, rfl⟩ := (mem_eO e s i m).1 hm
    rw [lab_eLt hlab] at hx h
    refine ⟨a, hai, hpa, hx, h.imp id fun h => ⟨fun a' h1 h2 => ?_, h.2⟩⟩
    have := h.1 _ ((mem_eO e s i _).2 ⟨a', h1, h2, rfl⟩)
    rwa [lab_eLt hlab] at this
  · rintro ⟨a, hai, hpa, hx, h⟩
    refine ⟨eLt e s a, (mem_eO e s i _).2 ⟨a, hai, hpa, rfl⟩, by rw [lab_eLt hlab]; exact hx, ?_⟩
    rw [lab_eLt hlab]
    refine h.imp id fun h => ⟨fun m' hm' => ?_, h.2⟩
    obtain ⟨a', h1, h2, rfl⟩ := (mem_eO e s i m').1 hm'
    rw [lab_eLt hlab]
    exact h.1 a' h1 h2

theorem getD_recs (f : ℕ → Rec) (n s : ℕ) (h : s < n) :
    ((List.range n).map f).getD s (∅, 0) = f s := by
  simp [List.getD, List.getElem?_map, List.getElem?_range h]

include hlab in
/-- The evidence the program finds is the evidence of the abstract run. -/
theorem evid_iff (i : Fin (P k).agents) (t b : ℕ) :
    Evid ((List.range (t + 1)).map (recAt e hk i)) b ↔ (toRun e hk hlabels Z hH).Ev t i b := by
  unfold Evid Run.Ev
  rw [List.length_map, List.length_range]
  have hc : ∀ s < t + 1, (fun x => x ∈ (((List.range (t + 1)).map (recAt e hk i)).getD s (∅, 0)).1) =
      (toRun e hk hlabels Z hH).Claim i s := by
    intro s hs
    funext x
    rw [getD_recs _ _ _ hs]
    exact propext (mem_recAt hlab i s x)
  have hq : ∀ s < t + 1, (((List.range (t + 1)).map (recAt e hk i)).getD s (∅, 0)).2 =
      (toRun e hk hlabels Z hH).ar ((toRun e hk hlabels Z hH).pos s i) := by
    intro s hs
    rw [getD_recs _ _ _ hs]
    rfl
  exact ⟨Evidence.congr hc hq, Evidence.congr (fun s hs => (hc s hs).symm)
    (fun s hs => (hq s hs).symm)⟩

include hlab in
/-- With the right register, the program settles exactly when the abstract run says so. -/
theorem wins_iff (i : Fin (P k).agents) (t : ℕ)
    (hreg : dec (eLt e t i).reg = (List.range t).map (recAt e hk i)) :
    Wins (hist (ar w (ePos e t i)) (eLt e t i) (eO e t i)) (lab (eLt e t i)) (eO e t i) ↔
      (toRun e hk hlabels Z hH).Settles t i := by
  have hh : hist (ar w (ePos e t i)) (eLt e t i) (eO e t i) =
      (List.range (t + 1)).map (recAt e hk i) := by
    unfold hist
    rw [hreg, List.range_succ, List.map_append, lab_eLt hlab]
    rfl
  unfold Wins Run.Settles
  rw [hh, lab_eLt hlab]
  constructor
  · intro h a hai hpa
    have := h _ ((mem_eO e t i _).2 ⟨a, hai, hpa, rfl⟩)
    rw [lab_eLt hlab, evid_iff hlab] at this
    exact this
  · intro h m hm
    obtain ⟨a, hai, hpa, rfl⟩ := (mem_eO e t i m).1 hm
    rw [lab_eLt hlab, evid_iff hlab]
    exact h a hai hpa

variable (h0 : ∀ i, ¬ IsSet (eLt e 0 i) ∧ (eLt e 0 i).reg = enc [])

include hsync in
/-- The three cases of one round. -/
theorem round_cases (t : ℕ) (i : Fin (P k).agents) (hf : e.FollowsStep t i) :
    (IsSet (eLt e t i) → eLt e (t + 1) i = eLt e t i ∧ ePos e (t + 1) i = ePos e t i) ∧
    (¬ IsSet (eLt e t i) →
      Wins (hist (ar w (ePos e t i)) (eLt e t i) (eO e t i)) (lab (eLt e t i)) (eO e t i) →
      IsSet (eLt e (t + 1) i) ∧ (eLt e (t + 1) i).reg = (eLt e t i).reg ∧
        ePos e (t + 1) i = ePos e t i) ∧
    (¬ IsSet (eLt e t i) →
      ¬ Wins (hist (ar w (ePos e t i)) (eLt e t i) (eO e t i)) (lab (eLt e t i)) (eO e t i) →
      ¬ IsSet (eLt e (t + 1) i) ∧
        (eLt e (t + 1) i).reg = enc (hist (ar w (ePos e t i)) (eLt e t i) (eO e t i)) ∧
        ePos e (t + 1) i = nb w (ePos e t i) (ports (dec (eLt e t i).reg).length)) := by
  obtain ⟨hp, hl⟩ := engine_step e t i hf (by rw [hsync t]; trivial)
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [rule, ite_eq_left h1] at hp hl
    exact ⟨hl, hp⟩
  · rw [rule, ite_eq_right h1, ite_eq_left h2] at hp hl
    rw [hl]
    exact ⟨rfl, rfl, hp⟩
  · rw [rule, ite_eq_right h1, ite_eq_right h2] at hp hl
    rw [hl]
    refine ⟨h1, rfl, hp.trans ?_⟩
    unfold nb
    split_ifs <;> rfl

include hsync hlab h0 in
/-- **The register of an unsettled agent holds its history.** -/
theorem reg_unsettled {i : Fin (P k).agents} (hi : ∀ s < Z, e.FollowsStep s i) :
    ∀ t ≤ Z, ¬ IsSet (eLt e t i) → (eLt e t i).reg = enc ((List.range t).map (recAt e hk i)) := by
  intro t
  induction t with
  | zero => intro _ _; exact (h0 i).2
  | succ t ih =>
    intro ht hs
    obtain ⟨c1, c2, c3⟩ := round_cases hsync t i (hi t ht)
    have hst : ¬ IsSet (eLt e t i) := fun h => hs (by rw [(c1 h).1]; exact h)
    have hW := fun h => hs (c2 hst h).1
    rw [(c3 hst hW).2.1]
    unfold hist
    rw [ih (by omega) hst, dec_enc, List.range_succ, List.map_append, lab_eLt hlab]
    rfl

include hsync hlab h0 in
/-- **The engine run obeys the rule of the abstract run.** -/
theorem toRun_ok (hconn : w.H.Connected) (hkn : (P k).agents ≤ w.n) : (toRun e hk hlabels Z hH).Ok where
  init := fun i _ => (h0 i).1
  stay := fun t ht i hi hs => by
    obtain ⟨h1, h2⟩ := (round_cases hsync t i (hi t ht)).1 hs
    exact ⟨show IsSet (eLt e (t + 1) i) by rw [h1]; exact hs, h2⟩
  settle := fun t ht i hi hs hS => by
    have hreg := reg_unsettled hsync hlab h0 hi t ht.le hs
    obtain ⟨h1, -, h2⟩ := (round_cases hsync t i (hi t ht)).2.1 hs
      ((wins_iff hlab i t (by rw [hreg, dec_enc])).2 hS)
    exact ⟨h1, h2⟩
  walk := fun t ht i hi hs hS => by
    have hreg := reg_unsettled hsync hlab h0 hi t ht.le hs
    obtain ⟨h1, -, h2⟩ := (round_cases hsync t i (hi t ht)).2.2 hs
      (fun hW => hS ((wins_iff hlab i t (by rw [hreg, dec_enc])).1 hW))
    rw [hreg, dec_enc, List.length_map, List.length_range] at h2
    exact ⟨h1, h2⟩
  loopless := fun i j hij v => nb_ne v (deg_pos hconn (by
    have := i.isLt; have := j.isLt; have := fun h => hij (Fin.ext h); omega) v)
  back := fun i j hij u v => by
    have hn : 2 ≤ w.n := by
      have := i.isLt; have := j.isLt; have := fun h => hij (Fin.ext h); omega
    exact nb_back u v (deg_pos hconn hn u) (deg_pos hconn hn v)

include hsync hlab h0 in
/-- **The registers stay in a finite set**: every register is the code of a history of at most `B`
rounds, if all agents that follow the rule have settled by round `B`. -/
theorem reg_short {B : ℕ} {i : Fin (P k).agents} (hi : ∀ s < Z, e.FollowsStep s i)
    (hB : B ≤ Z → IsSet (eLt e B i)) :
    ∀ t ≤ Z, ∃ s ≤ B, (eLt e t i).reg = enc ((List.range s).map (recAt e hk i)) := by
  have hmono : ∀ t t', t ≤ t' → t' ≤ Z → IsSet (eLt e t i) → IsSet (eLt e t' i) := by
    intro t t' htt
    induction t', htt using Nat.le_induction with
    | base => exact fun _ h => h
    | succ t' _ ih =>
      intro h1 h2
      rw [((round_cases hsync t' i (hi t' h1)).1 (ih (by omega) h2)).1]
      exact ih (by omega) h2
  intro t
  induction t with
  | zero => intro _; exact ⟨0, Nat.zero_le _, (h0 i).2⟩
  | succ t ih =>
    intro ht
    by_cases hs : IsSet (eLt e (t + 1) i)
    · obtain ⟨s, hs1, hs2⟩ := ih (by omega)
      refine ⟨s, hs1, ?_⟩
      obtain ⟨c1, c2, c3⟩ := round_cases hsync t i (hi t ht)
      by_cases hst : IsSet (eLt e t i)
      · rw [(c1 hst).1, hs2]
      · by_cases hW : Wins (hist (ar w (ePos e t i)) (eLt e t i) (eO e t i)) (lab (eLt e t i))
            (eO e t i)
        · rw [(c2 hst hW).2.1, hs2]
        · exact absurd hs (c3 hst hW).1
    · refine ⟨t + 1, ?_, reg_unsettled hsync hlab h0 hi _ ht hs⟩
      by_contra hlt
      exact hs (hmono B (t + 1) (by omega) ht (hB (by omega)))

end facts

/-- The records an agent can make on the instance `w`: finitely many. -/
def recSet (w : GraphAgentInstance) : Set Rec :=
  ((Finset.univ.image w.labels).powerset ×ˢ Finset.range (w.D + 1) : Finset (Finset ℕ × ℕ))

theorem recAt_mem {e : Exec w k} {hk : (P k).agents = w.team}
    (hlab : ∀ t i, (eLt e t i).label = some (w.labels (Fin.cast hk i)))
    (i : Fin (P k).agents) (s : ℕ) : recAt e hk i s ∈ recSet w := by
  unfold recSet recAt
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_range]
  constructor
  · intro x hx
    obtain ⟨m, hm, hx, -⟩ := mem_claims.1 hx
    obtain ⟨a, -, -, rfl⟩ := (mem_eO e s i m).1 hm
    rw [lab_eLt hlab] at hx
    exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, hx⟩
  · change ar w (ePos e s i) < w.D + 1
    unfold ar arCode
    split_ifs with h
    · exact Nat.lt_succ_of_lt (Fin.isLt _)
    · exact Nat.succ_pos _

/-- The registers that hold a history of at most `B` possible records are finitely many. -/
theorem finite_regs (w : GraphAgentInstance) (B : ℕ) :
    {r : ℕ | ∃ l : List Rec, l.length ≤ B ∧ (∀ x ∈ l, x ∈ recSet w) ∧ r = enc l}.Finite := by
  have : Finite (recSet w) := Finset.finite_toSet _
  refine ((List.finite_length_le (recSet w) B).image
    fun l => enc (l.map Subtype.val)).subset ?_
  rintro r ⟨l, hl, hx, rfl⟩
  lift l to List (recSet w) using hx
  exact ⟨l, by simpa using hl, rfl⟩

end bridge

/-! ## The solver -/

/-- What an admitted run of a weak-Byzantine synchronous variant gives: every round is
synchronous, all agents show their labels, start unsettled with an empty history, and at most one
agent, not a good one, leaves the program. -/
theorem run_facts (axes : GraphAgentAxes) (hf : axes.faults = .weakByzantine)
    (hbud : axes.crashes ≤ 1) (hsyn : axes.timing = .sync) (hids : axes.ids = .unique)
    (hglob : (communicationOf axes.communication).glob = false)
    {w : GraphAgentInstance} {k : ℕ} (h : (P k).agents = w.team) (e : Exec w k)
    (htime : (partsOf axes familyGoal).timing.predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes familyGoal).initialConf w (P k) h)
    (hok : (partsOf axes familyGoal).execOk axes w h e) :
    (∀ t, e.sched t = Set.univ) ∧
    (∀ t i, (eLt e t i).label = some (w.labels (Fin.cast h i))) ∧
    (∀ i, ¬ IsSet (eLt e 0 i) ∧ (eLt e 0 i).reg = enc []) ∧
    ∃ F : Set (Fin (P k).agents), F.Subsingleton ∧ (∀ t i, i ∉ F → e.FollowsStep t i) ∧
      ∀ i ∈ F, i ∉ goodTeamOf (p := P k) (w := w) := by
  have hs : ∀ t, e.sched t = Set.univ := by
    have htime' : (timingOf axes.timing).predicate e.sched := htime
    rw [hsyn] at htime'; exact htime'
  have hok1 : (faultsOf axes.faults).execOk axes.crashes (idsOf axes.ids).visible h e :=
    ((Parts.execOk_of_glob_false _ axes hglob).1 hok).1
  rw [hf, hids] at hok1
  obtain ⟨F, ⟨hfin, hcard⟩, hfol, hlabel, hgood, -⟩ := hok1
  refine ⟨hs, fun t i => hlabel t i, fun i => ?_, F, ?_, hfol, hgood⟩
  · unfold eLt IsSet
    rw [h0]
    exact ⟨show ¬ ((0 : Fin 2) = 1) by decide, rfl⟩
  · intro a ha b hb
    exact (Set.ncard_le_one hfin).1 (le_trans hcard hbud) a ha b hb

/-- **The program disperses the good agents of every admitted instance, in bounded time**, for
the generated model of a variant with unique labels, `k ≤ n`, a connected topology, readable co-located agents, the
synchronous scheduler, and at most one weakly Byzantine agent. -/
theorem weakByz_solver (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none)
    (hf : axes.faults = .weakByzantine) (hbud : axes.crashes ≤ 1) (hsyn : axes.timing = .sync)
    (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (htop : (topologyOf axes.topology).connected)
    (hglob : (communicationOf axes.communication).glob = false) :
    ∃ u : (composeTCounted axes familyGoal false (partsOf axes familyGoal)).Algo,
      ∀ w, (composeTCounted axes familyGoal false (partsOf axes familyGoal)).admits u w →
        (composeTCounted axes familyGoal false (partsOf axes familyGoal)).Solves u w ∧
        (composeTCounted axes familyGoal false (partsOf axes familyGoal)).timeBounded u w := by
  have hadm : (partsOf axes familyGoal).uniformAdmissible program :=
    fun hc => absurd (cast (communicationOf_isNone _) hc) hcomm
  refine ⟨⟨program, hadm⟩, fun w hw => ?_⟩
  have hw' : (partsOf axes familyGoal).instanceOk axes w := (composeU_admits _ _ _ _ _ _).1 hw
  have hconn : w.H.Connected := hw'.2.2.2.2.2.2.1 htop
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hinj : Function.Injective w.labels := by
    have : (idsOf axes.ids).admits w.labels := hw'.2.1
    rw [hids] at this; exact this
  have hkn : (P w.team).agents ≤ w.n := by
    have : (countOf axes.count).ok w.team w.n := hw'.1
    rw [hcount] at this
    rw [hag]; exact this.2
  -- the bound of the graph
  obtain ⟨B, -, hB⟩ := Run.exists_bound (ι := Fin (P w.team).agents) (nb w) (nb_conn hconn)
    (by simpa using hkn)
  have hsub : ∀ (e : Exec w w.team) (Z : ℕ) (F : Set (Fin (P w.team).agents)), F.Subsingleton →
      (∀ s < Z, ∀ i, i ∉ F → e.FollowsStep s i) →
      ∀ i j, ¬ (∀ s < Z, e.FollowsStep s i) → ¬ (∀ s < Z, e.FollowsStep s j) → i = j := by
    intro e Z F hF hfol i j hi hj
    exact hF (by_contra fun h => hi fun s hs => hfol s hs i h)
      (by_contra fun h => hj fun s hs => hfol s hs j h)
  have key : ∀ (h : (P w.team).agents = w.team) (e : Exec w w.team),
      (partsOf axes familyGoal).timing.predicate e.sched →
      e.conf 0 = (partsOf axes familyGoal).initialConf w (P w.team) h →
      (partsOf axes familyGoal).execOk axes w h e →
      (∀ a b, a ∈ goodTeamOf (p := P w.team) (w := w) → b ∈ goodTeamOf (p := P w.team) (w := w) →
        a ≠ b → ePos e B a ≠ ePos e B b) ∧
      ∀ t ≥ B, ∀ a ∈ goodTeamOf (p := P w.team) (w := w), ePos e t a = ePos e B a := by
    intro h e htime h0 hok
    obtain ⟨hs, hlab, hinit, F, hF, hF', hgood⟩ :=
      run_facts axes hf hbud hsyn hids hglob h e htime h0 hok
    have hH := fun Z => hsub e Z F hF fun s _ i hi => hF' s i hi
    have hOk : ∀ Z, (toRun e h hinj Z (hH Z)).Ok := fun Z => toRun_ok hs hlab hinit hconn hkn
    have hHm : ∀ Z i, i ∈ goodTeamOf (p := P w.team) (w := w) →
        i ∈ (toRun e h hinj Z (hH Z)).H := fun Z i hi s _ => hF' s i fun hiF => hgood i hiF hi
    have hset : ∀ i, i ∈ goodTeamOf (p := P w.team) (w := w) → IsSet (eLt e B i) := fun i hi =>
      hB (toRun e h hinj B (hH B)) rfl (hOk B) le_rfl i (hHm B i hi)
    refine ⟨fun a b ha hb hab => ?_, fun t ht a ha => ?_⟩
    · exact (hOk B).settled_distinct (hHm B a ha) (hHm B b hb) hab B le_rfl (hset a ha) (hset b hb)
    · exact ((hOk t).st_mono (hHm t a ha) ht le_rfl (hset a ha)).2
  refine ⟨?_, hag, B, fun e h1 h2 h3 => ⟨B, Nat.le_add_left _ _, key hag e h1 h2 h3⟩⟩
  change (partsOf axes familyGoal).graphTask axes
    ((partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false)
      ⟨program, hadm⟩ () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent program hadm w.team, ?_⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  · -- the registers
    refine (((finite_regs w B).image (P w.team).regBits).subset ?_).bddAbove
    rintro _ ⟨r, ⟨h, e, t, i, htime, h0, hok, hfol, -, hr⟩, rfl⟩
    refine ⟨r, ?_, rfl⟩
    obtain ⟨hs, hlab, hinit, F, hF, hF', -⟩ :=
      run_facts axes hf hbud hsyn hids hglob h e htime h0 hok
    have hfol' : ∀ s < t, e.FollowsStep s i := by
      intro s hst
      have := hfol s hst
      rw [show (partsOf axes familyGoal).communication.glob = false from hglob] at this
      exact this
    have hH := hsub e t F hF fun s _ i hi => hF' s i hi
    obtain ⟨s, hsB, hreg⟩ := reg_short (Z := t) hs hlab hinit (B := B) hfol' (fun hBt =>
      hB (toRun e h hinj t hH) rfl (toRun_ok hs hlab hinit hconn hkn) hBt i hfol') t le_rfl
    refine ⟨(List.range s).map (recAt e h i), by simpa using hsB, ?_, hr.symm.trans hreg⟩
    intro x hx
    obtain ⟨s', -, rfl⟩ := List.mem_map.1 hx
    exact recAt_mem hlab i s'
  · -- the goal
    exact fun h e h1 h2 h3 => ⟨B, key h e h1 h2 h3⟩

/-- **`model_byzantine` has a solver**: one program disperses the good agents of every admitted
instance. -/
theorem solver_byzantine :
    ∃ u : model_byzantine.Algo, ∀ w, model_byzantine.admits u w → model_byzantine.Solves u w ∧
        model_byzantine.timeBounded u w :=
  weakByz_solver axes_byzantine (by decide) rfl le_rfl rfl rfl rfl trivial (by decide)

/-- **`model_byzantine_ring` has a solver.** -/
theorem solver_byzantine_ring :
    ∃ u : model_byzantine_ring.Algo,
      ∀ w, model_byzantine_ring.admits u w → model_byzantine_ring.Solves u w ∧
        model_byzantine_ring.timeBounded u w :=
  weakByz_solver axes_byzantine_ring (by decide) rfl le_rfl rfl rfl rfl trivial (by decide)

/-- **`model_byzantine_grid` has a solver.** -/
theorem solver_byzantine_grid :
    ∃ u : model_byzantine_grid.Algo,
      ∀ w, model_byzantine_grid.admits u w → model_byzantine_grid.Solves u w ∧
        model_byzantine_grid.timeBounded u w :=
  weakByz_solver axes_byzantine_grid (by decide) rfl le_rfl rfl rfl rfl trivial (by decide)

end MobilityMatters.Survey.Dispersion.WeakByzSolver

namespace MobilityMatters.Survey.Dispersion.ByzantineLowerAtModel

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.AsyncTimeLower
open MobilityMatters.Survey.Dispersion.RingTimeLower (ringInst)
open MobilityMatters.Survey.Dispersion.GridTimeLower (gridInst)

/-! ## The fault-free run of one instance -/

/-- The fault-free synchronous run of an algorithm on an instance. -/
noncomputable abbrev fullRun (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (h : a.program.agents = w.team) : GraphAgentExecution a w :=
  (graphAgentExecution w a.program ((partsOf axes familyGoal).initialConf w a.program h)).toRelaxed

/-- **A time bound on one instance covers the fault-free run**: if all agents are good, the
algorithm has a time bound on `w`, and in every round before `t₀` of the fault-free run two agents
share a node, then the time on `w` is at least `t₀`. -/
theorem le_time_of_late (axes : GraphAgentAxes)
    (hglob : (communicationOf axes.communication).glob = false)
    (a : (compose axes familyGoal false (partsOf axes familyGoal)).Algo) (w : GraphAgentInstance)
    (h : a.1.program.agents = w.team) (hall : w.goodCount = w.team)
    (hbd : (compose axes familyGoal false (partsOf axes familyGoal)).timeBounded a w) (t₀ : ℕ)
    (hlate : ∀ r < t₀, ¬ ∀ i j : Fin a.1.program.agents, i ≠ j →
      agentPosition (fullRun axes a.1 w h) r i ≠ agentPosition (fullRun axes a.1 w h) r j) :
    t₀ ≤ (compose axes familyGoal false (partsOf axes familyGoal)).time a w := by
  have hgood : ∀ i : Fin a.1.program.agents, i ∈ goodTeamOf (p := a.1.program) (w := w) := by
    intro i
    have := i.isLt
    simp only [goodTeamOf, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hex : ∃ t, (partsOf axes familyGoal).TimeBound axes a.1 w h t := by
    obtain ⟨_, t, ht⟩ := hbd
    exact ⟨t, ht⟩
  refine instanceTime_ge_of_full axes familyGoal a.1 w h hex
    (fullExecution_admitted axes familyGoal (a := a.1) h (by decide) hglob) t₀ fun r hr hhold => ?_
  exact hlate r hr fun i j hij => hhold.1 i j (hgood i) (hgood j) hij

/-! ## Time -/

/-- **`k` agents on one node of a ring need `k ≤ 2 · time + 2` rounds**, on every ring of `m + 3`
nodes: an instance-wise form of `AsyncTimeLower.time_lower_any_uniform`. -/
theorem ring_time (axes : GraphAgentAxes)
    (hglob : (communicationOf axes.communication).glob = false)
    (u : (composeTCounted axes familyGoal false (partsOf axes familyGoal)).Algo)
    (m k : ℕ) (hk : 1 ≤ k)
    (hbd : (composeTCounted axes familyGoal false (partsOf axes familyGoal)).timeBounded u
      (ringInst m k hk)) :
    k ≤ 2 * (composeTCounted axes familyGoal false (partsOf axes familyGoal)).time u
      (ringInst m k hk) + 2 := by
  let a : (compose axes familyGoal false (partsOf axes familyGoal)).Algo :=
    (partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false) u () k
  have h : a.1.program.agents = (ringInst m k hk).team := Nat.max_eq_right hk
  have hle := le_time_of_late axes hglob a (ringInst m k hk) h rfl hbd (k / 2) fun r hr hd => by
    have := RingTimeLower.card_le_of_dispersed axes a.1.program m k hk h r hd
    omega
  change k ≤ 2 * (compose axes familyGoal false (partsOf axes familyGoal)).time a
    (ringInst m k hk) + 2
  omega

/-- **`k` agents on a corner of a square grid need `√k ≤ 2 · time + 2` rounds**: an instance-wise
form of `GridFaultTimeLower.grid_time_lower_any_uniform`. -/
theorem grid_time (axes : GraphAgentAxes)
    (hglob : (communicationOf axes.communication).glob = false)
    (u : (composeTCounted axes familyGoal false (partsOf axes familyGoal)).Algo)
    (s k : ℕ) (hs : 0 < s) (hk : 1 ≤ k)
    (hbd : (composeTCounted axes familyGoal false (partsOf axes familyGoal)).timeBounded u
      (gridInst s k hs hk)) :
    Nat.sqrt k ≤ 2 * (composeTCounted axes familyGoal false (partsOf axes familyGoal)).time u
      (gridInst s k hs hk) + 2 := by
  let a : (compose axes familyGoal false (partsOf axes familyGoal)).Algo :=
    (partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false) u () k
  have h : a.1.program.agents = (gridInst s k hs hk).team := Nat.max_eq_right hk
  have hle := le_time_of_late axes hglob a (gridInst s k hs hk) h rfl hbd (Nat.sqrt k / 2)
    fun r hr hd => by
      have hc := Nat.sqrt_le_sqrt (GridTimeLower.card_le_of_dispersed axes a.1.program s k hs hk h r hd)
      rw [Nat.sqrt_eq'] at hc
      omega
  change Nat.sqrt k ≤ 2 * (compose axes familyGoal false (partsOf axes familyGoal)).time a
    (gridInst s k hs hk) + 2
  omega

/-! ## Memory: the identifier charge -/

/-- **A program that disperses two or more agents from one node of a ring reads labels**: in the
fault-free run a label-blind program keeps co-located agents together (`LabelSymmetry.sym_run`). -/
theorem not_labelBlind_of_solves (axes : GraphAgentAxes)
    (hglob : (communicationOf axes.communication).glob = false)
    (u : (composeTCounted axes familyGoal false (partsOf axes familyGoal)).Algo)
    (m k : ℕ) (hk : 2 ≤ k)
    (hS : (composeTCounted axes familyGoal false (partsOf axes familyGoal)).Solves u
      (ringInst m k (by omega))) : ¬ u.1.LabelBlind := by
  intro hb
  set w := ringInst m k (by omega) with hw
  let a : (compose axes familyGoal false (partsOf axes familyGoal)).Algo :=
    (partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false) u () k
  have h : a.1.program.agents = w.team := Nat.max_eq_right (show 1 ≤ k by omega)
  have hS' : (partsOf axes familyGoal).graphTask axes a.1 w
    (fun e => (partsOf axes familyGoal).read a.1 w e) := hS
  have hadmE := fullExecution_admitted axes familyGoal (a := a.1) h (by decide) hglob
  have hread := hS'.2.2.2.2 h (fullRun axes a.1 w h) hadmE.1 hadmE.2.1 hadmE.2.2
  change GoodDisperses (goodTeam (a := a.1) (w := w)) (trajectory (fullRun axes a.1 w h)) at hread
  obtain ⟨T, hdT, -⟩ := hread
  have hteam : w.team = k := rfl
  have hgood : ∀ i : Fin a.1.program.agents, i ∈ goodTeam (a := a.1) (w := w) := by
    intro i
    have := i.isLt
    simp only [goodTeam, goodTeamOf, Finset.mem_filter, Finset.mem_univ, true_and]
    change i.val < k
    omega
  let i0 : Fin a.1.program.agents := ⟨0, by omega⟩
  let i1 : Fin a.1.program.agents := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := fun h' => by simpa [i0, i1] using congrArg Fin.val h'
  exact hdT i0 i1 (hgood _) (hgood _) hne (LabelSymmetry.sym_run (w := w) (k := k) hb
    ((partsOf axes familyGoal).initialConf w a.1.program h) (fun i j => ⟨rfl, rfl, rfl⟩) T i0 i1)

/-- **The identifier charge**: a program that reads labels uses at least `log₂ k` bits. -/
theorem log_team_le_bits (axes : GraphAgentAxes)
    (u : (composeTCounted axes familyGoal false (partsOf axes familyGoal)).Algo)
    (hnb : ¬ u.1.LabelBlind) (w : GraphAgentInstance) :
    Nat.log2 w.team ≤
      (composeTCounted axes familyGoal false (partsOf axes familyGoal)).bits u w := by
  have h1 : labelCharge u.1 w = Nat.clog 2 w.team := ite_eq_right hnb
  have h2 := LabelSymmetry.clog_ge_log2 w.team
  change _ ≤ (composeU axes familyGoal false (partsOf axes familyGoal)).bits u w + labelCharge u.1 w
  omega

/-! ## The rows -/

/-- **Row `lb_Kshemkalyani2019Efficient_byzantine_0`** at its bound statement. -/
theorem obligation_lb_Kshemkalyani2019Efficient_byzantine_0_at_model :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_byzantine_0_at_model :=
  obligation_lb_Kshemkalyani2019Efficient_byzantine_0_generated

/-- **Row `lb_Kshemkalyani2019Efficient_strong_byzantine_0`** at its bound statement. -/
theorem obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0_at_model :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0_at_model :=
  obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0_generated

/-- **The strong-Byzantine time bound on a class that has a solver**: `Ω(k)` rounds on the rooted
starts with `k = n ≥ 8`, and one program that disperses the good agents of every admitted instance
of this class in bounded time (`StrongByzTokenSolver.sb_rooted_solver`). -/
theorem strong_byzantine_time_rooted :
    NeedsOmegaTimeT model_strong_byzantine (fun w => model_strong_byzantine.team w)
      (fun w => MobilityMatters.Graphs.Rooted w.start ∧ w.team = w.n ∧ 8 ≤ w.n) ∧
    ∃ u : model_strong_byzantine.Algo, ∀ w, model_strong_byzantine.admits u w →
      MobilityMatters.Graphs.Rooted w.start ∧ w.team = w.n ∧ 8 ≤ w.n →
      model_strong_byzantine.Solves u w ∧ model_strong_byzantine.timeBounded u w := by
  constructor
  · intro u _
    refine ⟨2, two_pos, fun N => ⟨ringInst (N + 5) (N + 8) (by omega),
      (composeU_admits _ _ _ _ u _).2 (ringInst_ok' axes_strong_byzantine (N + 5) (N + 8) (by omega)
        le_rfl rfl rfl (Or.inl rfl) (Or.inl rfl) rfl),
      ⟨fun _ _ => rfl, rfl, show 8 ≤ N + 5 + 3 by omega⟩, show N ≤ N + 8 by omega, ?_⟩⟩
    rw [← imp_iff_not_or]
    exact ring_time axes_strong_byzantine (by decide) u (N + 5) (N + 8) (by omega)
  · obtain ⟨u, hu⟩ := StrongByzTokenSolver.sb_rooted_solver
    refine ⟨u, fun w hw hP => ?_⟩
    obtain ⟨h1, -, h2⟩ := hu w ((composeU_admits _ _ _ _ _ _).1 hw) hP.1 hP.2.1 hP.2.2
    exact ⟨h1, h2⟩

/-- **Row `lb_Augustine2018Tradeoffs_byzantine_2`** at its bound statement: `Ω(log k)` bits, by
the identifier charge. -/
theorem obligation_lb_Augustine2018Tradeoffs_byzantine_2_at_model :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_byzantine_2_at_model := by
  intro u hsol
  have hok : ∀ m k (hk : 1 ≤ k), k ≤ m + 3 → model_byzantine.admits u (ringInst m k hk) :=
    fun m k hk hkn => (composeU_admits _ _ _ _ u _).2 (ringInst_ok' axes_byzantine m k hk hkn
      rfl rfl (Or.inl rfl) (Or.inl rfl) rfl)
  have hnb : ¬ u.1.LabelBlind := not_labelBlind_of_solves axes_byzantine (by decide) u 0 2 le_rfl
    (hsol _ (hok 0 2 (by omega) (by omega)) trivial)
  refine ⟨1, one_pos, fun N => ?_⟩
  have hk : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  refine ⟨ringInst (2 ^ N) (2 ^ N) hk, hok _ _ hk (by omega), trivial, ?_, ?_⟩
  · change N ≤ Nat.log2 (2 ^ N)
    rw [Nat.log2_eq_log_two, Nat.log_pow (by norm_num)]
  · have := log_team_le_bits axes_byzantine u hnb (ringInst (2 ^ N) (2 ^ N) hk)
    change _ ≤ 1 * (composeTCounted axes_byzantine familyGoal false
      (partsOf axes_byzantine familyGoal)).bits u (ringInst (2 ^ N) (2 ^ N) hk) + 1
    rw [one_mul]
    exact this.trans (Nat.le_succ _)

/-- The full rings (`k = n = m + 3`, all agents on one node) are admitted by the ring model. -/
theorem full_ring_admitted (u : model_byzantine_ring.Algo) (m : ℕ) :
    model_byzantine_ring.admits u (ringInst m (m + 3) (by omega)) :=
  (composeU_admits _ _ _ _ u _).2 (ringInst_ok' axes_byzantine_ring m (m + 3) (by omega) le_rfl
    rfl rfl (Or.inl rfl) (Or.inr rfl) rfl)

/-- **Row `lb_Molla2020WeakRing_byzantine_ring_0`** at its bound statement: `Ω(n)` rounds on the
rings with `k = n`. -/
theorem obligation_lb_Molla2020WeakRing_byzantine_ring_0_at_model :
    Claims.dispersion.obligation_lb_Molla2020WeakRing_byzantine_ring_0_at_model := by
  intro u _
  refine ⟨2, two_pos, fun N => ⟨ringInst N (N + 3) (by omega), full_ring_admitted u N, rfl,
    show N ≤ N + 3 by omega, ?_⟩⟩
  rw [← imp_iff_not_or]
  exact ring_time axes_byzantine_ring (by decide) u N (N + 3) (by omega)

/-- **Row `lb_Augustine2018Tradeoffs_byzantine_ring_1`** at its bound statement: `Ω(log n)` bits on
the rings with `k = n`, by the identifier charge. -/
theorem obligation_lb_Augustine2018Tradeoffs_byzantine_ring_1_at_model :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_byzantine_ring_1_at_model := by
  intro u hsol
  have hnb : ¬ u.1.LabelBlind := not_labelBlind_of_solves axes_byzantine_ring (by decide) u 0 3
    (by omega) (hsol _ (full_ring_admitted u 0) rfl)
  refine ⟨1, one_pos, fun N => ⟨ringInst (2 ^ N) (2 ^ N + 3) (Nat.succ_pos _),
    full_ring_admitted u (2 ^ N), rfl, ?_, ?_⟩⟩
  · change N ≤ Nat.log2 (2 ^ N + 3)
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  · have := log_team_le_bits axes_byzantine_ring u hnb (ringInst (2 ^ N) (2 ^ N + 3) (Nat.succ_pos _))
    change _ ≤ 1 * (composeTCounted axes_byzantine_ring familyGoal false
      (partsOf axes_byzantine_ring familyGoal)).bits u (ringInst (2 ^ N) (2 ^ N + 3) (Nat.succ_pos _)) + 1
    rw [one_mul]
    exact this.trans (Nat.le_succ _)

/-- The full square grids (`k = n = s²`, all agents on one corner) are admitted by the grid
model. -/
theorem full_grid_admitted (u : model_byzantine_grid.Algo) (s : ℕ) (hs : 0 < s)
    (hk : 1 ≤ s * s) : model_byzantine_grid.admits u (gridInst s (s * s) hs hk) := by
  have hconn : (GridTimeLower.gridHF s).Connected := (GridTimeLower.gridHIso s).connected_iff.mpr
    (@MobilityMatters.Graphs.gridGraph_connected s s ⟨by omega⟩ ⟨by omega⟩)
  exact (composeU_admits _ _ _ _ u _).2 (Shared.instanceOk_of_grid axes_byzantine_grid
    (gridInst s (s * s) hs hk) (s * s) hk le_rfl rfl (fun _ => rfl) rfl rfl rfl hconn
    (GridTimeLower.gridInst_topology_ok axes_byzantine_grid s (s * s) hs hk rfl)
    rfl rfl rfl rfl rfl)

/-- **Row `lb_Kshemkalyani2020Grids_byzantine_grid_0`** at its bound statement: `Ω(√n)` rounds on
the square grids with `k = n`. -/
theorem obligation_lb_Kshemkalyani2020Grids_byzantine_grid_0_at_model :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_byzantine_grid_0_at_model := by
  intro u _
  refine ⟨2, two_pos, fun N => ?_⟩
  have hs : 0 < N + 1 := N.succ_pos
  have hk : 1 ≤ (N + 1) * (N + 1) := Nat.mul_pos hs hs
  refine ⟨gridInst (N + 1) ((N + 1) * (N + 1)) hs hk, full_grid_admitted u (N + 1) hs hk,
    rfl, ?_, ?_⟩
  · change N ≤ Nat.sqrt ((N + 1) * (N + 1))
    rw [Nat.sqrt_eq]
    omega
  · rw [← imp_iff_not_or]
    exact grid_time axes_byzantine_grid (by decide) u (N + 1) _ hs hk

end MobilityMatters.Survey.Dispersion.ByzantineLowerAtModel
