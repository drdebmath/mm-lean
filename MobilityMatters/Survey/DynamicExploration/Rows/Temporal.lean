module

public import MobilityMatters.Assemble.GraphAgents.TemporalBudget
public import MobilityMatters.Formalization.Claims.DynamicExploration.Temporal
public import MobilityMatters.Formalization.Bound.DynamicExploration.Temporal
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-!
# The survey row of temporally connected graphs: `2η + 1` agents explore (hub task 7677)

[Gotoh2021Dynamic] Theorem 5 (JCSS 122, 2021, p. 7): "Any G ∈ H can be explored by 2η(G) + 1
anonymous agents under the semi-synchronous scheduler", by the rotor-router (Algorithm 1, p. 6).
The model is `TemporalBudget.temporalBudgetModel` (writable whiteboards, sequential Look-Compute in
an order the adversary chooses in each round, ports an agent waits on), with the budget `eta` of
transient edges of the instance (`TemporalBudget.temporalQuantities`). The row is proved as the bound
statement `Claims.dynamic_exploration.obligation_Gotoh2021Dynamic_temporal_0_at_model` of
`Formalization/Bound/DynamicExploration/Temporal.lean`.

| Source | Lean name | Status |
|---|---|---|
| Theorem 5, p. 7, fully synchronous, every team of at least `2 eta + 1` agents (the bound statement of the row) | `obligation_Gotoh2021Dynamic_temporal_0_at_model` | PROVED |
| Theorem 5 on one instance; hypotheses: `InstanceOk w` (connected footprint), `2 * w.eta + 1 ≤ w.inst.team` | `temporal_solves` | PROVED |
| Lemma 4, p. 7 (infinitely many moves); hypotheses: `G` in `H(eta)`, admissible orders, team at least `2 eta + 1`, at least two nodes | `temporal_moves_infinitely_often` | PROVED |
| Proof of Theorem 5: every node is entered infinitely often; same hypotheses as Lemma 4 | `temporal_entered_infinitely_often` | PROVED |
| Proof of Theorem 5: from a node to its neighbour over a recurrent edge; hypotheses: admissible orders, a valid port, its edge in infinitely many snapshots, `v` infinitely often with an agent off the ports | `temporal_entered_of_idle` | PROVED |
| §2.1, p. 3: after some round only recurrent edges appear; no hypothesis | `temporal_recurrent_after` | PROVED |
| Theorem 5 under the semi-synchronous scheduler with eventual transport (§2.3, p. 4) | none | NOT FORMALISED (the model is synchronous) |
| Whiteboards of `O(log δ_v)` bits (§2.3, p. 4) | none | NOT FORMALISED (the model's whiteboards are unbounded and not measured) |
| Theorem 5 from an arbitrary initial configuration of ports and whiteboards | none | NOT FORMALISED (the model starts off the ports, with pointers 0; the start nodes are arbitrary) |
| Theorem 6, p. 7, "only if" | none | NOT STATED here |

**The proof** follows pp. 6-7, arranged around one property of a node `v`: at infinitely many rounds
`v` holds an agent off the ports (`TemporalIdle`).
1. Some node has it (`temporal_exists_idle`). Otherwise all agents hold ports from some round on and
   nobody moves. The agents hold different ports, and a transient edge has two ports, so one of the
   `2 eta + 1` agents holds a port at a recurrent edge, and it crosses. This is the count of Lemma 4.
2. If `v` has it and the edge `vu` is recurrent, then agents enter `u` infinitely often
   (`temporal_entered_of_idle`), and an agent that enters is off the ports. An agent on the port to `u`
   keeps it until it crosses. While that port is free, each agent off the ports takes a port, and the
   distance from the pointer to the port of `u` decreases strictly (`temporal_lookCompute_dist`).
3. A journey that starts after the last transient edge leads from the node of step 1 to every node.

For one node Lemma 4 is false (nobody can move) and exploration is trivial, so
`temporal_moves_infinitely_often` and `temporal_entered_infinitely_often` assume two nodes and the row
does not.
-/

namespace MobilityMatters.Survey.DynamicExploration.RowsTemporal

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.TemporalBudget
open MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.TemporalBudget

/-! ## The rotor-router's choice of a port -/

/-- The port chosen by the rotor is the first free one from the pointer on. -/
theorem temporal_rotorPort_some {deg ptr p : ℕ} {occ : Finset ℕ}
    (h : rotorPort deg occ ptr = some p) :
    ∃ i < deg, p = (ptr + i) % deg ∧ p ∉ occ ∧ ∀ j < i, (ptr + j) % deg ∈ occ := by
  unfold rotorPort at h
  rw [List.find?_map, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  rw [List.find?_range_eq_some] at hi
  obtain ⟨h1, h2, h3⟩ := hi
  refine ⟨i, by simpa using h2, rfl, by simpa using h1, fun j hj => by simpa using h3 j hj⟩

/-- If a port is free, the rotor finds a port. -/
theorem temporal_rotorPort_isSome {deg ptr q d : ℕ} {occ : Finset ℕ} (hq : q < deg)
    (hd : (ptr + d) % deg = q) (hocc : q ∉ occ) : ∃ p, rotorPort deg occ ptr = some p := by
  rw [← Option.isSome_iff_exists]
  unfold rotorPort
  rw [List.find?_isSome]
  refine ⟨q, List.mem_map.2 ⟨d % deg, List.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩, by simpa⟩
  rw [Nat.add_mod_mod, hd]

section Steps

variable {n D k : ℕ} (P : PortGraph (Fin n) D)

/-- An agent on a port changes nothing in its Look-Compute. -/
theorem temporal_lookCompute_of_port {s : TBState n k} {i : Fin k} {p : ℕ}
    (h : s.port i = some p) : lookCompute algorithm1 P s i = s := by
  have hg : ∀ deg occ, grant deg occ (some p) (some p) = some p := by
    intro deg occ; simp [grant]
  have h1 : Function.update s.port i (some p) = s.port := by rw [← h]; simp
  simp [lookCompute, algorithm1, viewOf, h, hg, h1]

/-- An agent off the ports that finds no free port changes nothing. -/
theorem temporal_lookCompute_of_none {s : TBState n k} {i : Fin k} (h : s.port i = none)
    (hr : rotorPort (P.degree (s.pos i)) (occupiedBy s i) (s.board (s.pos i)) = none) :
    lookCompute algorithm1 P s i = s := by
  have h1 : Function.update s.port i none = s.port := by rw [← h]; simp
  simp [lookCompute, algorithm1, viewOf, h, hr, grant, h1]

/-- An agent off the ports takes the port the rotor finds and advances the pointer. -/
theorem temporal_lookCompute_of_some {s : TBState n k} {i : Fin k} {p : ℕ} (h : s.port i = none)
    (hr : rotorPort (P.degree (s.pos i)) (occupiedBy s i) (s.board (s.pos i)) = some p) :
    lookCompute algorithm1 P s i =
      { s with
        board := Function.update s.board (s.pos i) ((p + 1) % P.degree (s.pos i))
        port := Function.update s.port i (some p) } := by
  obtain ⟨j, hj, hp, hocc, -⟩ := temporal_rotorPort_some hr
  have hlt : p < P.degree (s.pos i) := by rw [hp]; exact Nat.mod_lt _ (by omega)
  simp [lookCompute, algorithm1, viewOf, h, hr, grant, hlt, hocc]

/-- Look-Compute does not move an agent. -/
theorem temporal_lookCompute_pos (s : TBState n k) (i : Fin k) :
    (lookCompute algorithm1 P s i).pos = s.pos := rfl

/-- Look-Compute of `i` leaves the ports of the other agents. -/
theorem temporal_lookCompute_port_ne (s : TBState n k) {i j : Fin k} (h : j ≠ i) :
    (lookCompute algorithm1 P s i).port j = s.port j := by
  simp [lookCompute, h]

/-- A port that is held stays held in Look-Compute. -/
theorem temporal_lookCompute_port_mono {s : TBState n k} (i : Fin k) {j : Fin k} {p : ℕ}
    (h : s.port j = some p) : (lookCompute algorithm1 P s i).port j = some p := by
  by_cases hij : j = i
  · subst hij; rw [temporal_lookCompute_of_port P h, h]
  · rw [temporal_lookCompute_port_ne P s hij, h]

/-- The Look-Compute phase moves no agent. -/
theorem temporal_lcPhase_pos (l : List (Fin k)) (s : TBState n k) :
    (lcPhase algorithm1 P l s).pos = s.pos := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact (ih (lookCompute algorithm1 P s a)).trans rfl

/-- A port that is held stays held in the Look-Compute phase. -/
theorem temporal_lcPhase_port_mono (l : List (Fin k)) {s : TBState n k} {j : Fin k} {p : ℕ}
    (h : s.port j = some p) : (lcPhase algorithm1 P l s).port j = some p := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih => exact ih (temporal_lookCompute_port_mono P a h)

/-! ## Ports are valid and held by one agent each -/

/-- **The invariant**: a held port is a port of the node, and no two agents hold the same port. -/
structure TemporalInv (s : TBState n k) : Prop where
  /-- a held port is below the degree -/
  valid : ∀ i p, s.port i = some p → p < P.degree (s.pos i)
  /-- a port has at most one holder -/
  excl : ∀ i j p, s.pos i = s.pos j → s.port i = some p → s.port j = some p → i = j

/-- Look-Compute preserves the invariant. -/
theorem temporal_inv_lookCompute {s : TBState n k} (hs : TemporalInv P s) (a : Fin k) :
    TemporalInv P (lookCompute algorithm1 P s a) := by
  rcases hp : s.port a with _ | p
  · rcases hr : rotorPort (P.degree (s.pos a)) (occupiedBy s a) (s.board (s.pos a)) with _ | p
    · rwa [temporal_lookCompute_of_none P hp hr]
    · rw [temporal_lookCompute_of_some P hp hr]
      obtain ⟨j, hj, hpj, hocc, -⟩ := temporal_rotorPort_some hr
      have hlt : p < P.degree (s.pos a) := by rw [hpj]; exact Nat.mod_lt _ (by omega)
      have hfree : ∀ i, i ≠ a → s.pos i = s.pos a → s.port i ≠ some p := by
        intro i hi hpos hport
        apply hocc
        simp only [occupiedBy, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, ⟨hi, hpos⟩, by simp [hport]⟩
      constructor
      · intro i q hq
        by_cases hi : i = a
        · subst hi
          simp only [Function.update_self, Option.some.injEq] at hq
          subst hq; exact hlt
        · simp only [Function.update_of_ne hi] at hq
          exact hs.valid i q hq
      · intro i i' q hpos hq hq'
        by_cases hi : i = a <;> by_cases hi' : i' = a
        · rw [hi, hi']
        · subst hi
          simp only [Function.update_self, Option.some.injEq] at hq
          simp only [Function.update_of_ne hi'] at hq'
          subst hq
          exact absurd hq' (hfree i' hi' hpos.symm)
        · subst hi'
          simp only [Function.update_self, Option.some.injEq] at hq'
          simp only [Function.update_of_ne hi] at hq
          subst hq'
          exact absurd hq (hfree i hi hpos)
        · simp only [Function.update_of_ne hi] at hq
          simp only [Function.update_of_ne hi'] at hq'
          exact hs.excl i i' q hpos hq hq'
  · rwa [temporal_lookCompute_of_port P hp]

/-- The Look-Compute phase preserves the invariant. -/
theorem temporal_inv_lcPhase (l : List (Fin k)) {s : TBState n k} (hs : TemporalInv P s) :
    TemporalInv P (lcPhase algorithm1 P l s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons a l ih => exact ih (temporal_inv_lookCompute P hs a)

/-- An agent on a port whose edge is present crosses it and arrives off the ports. -/
theorem temporal_movePhase_cross (Gt : SimpleGraph (Fin n)) {s : TBState n k} {i : Fin k}
    {p : ℕ} (hp : p < D) (h : s.port i = some p) (hadj : Gt.Adj (s.pos i) (P.nbr (s.pos i) ⟨p, hp⟩)) :
    (movePhase P Gt s).pos i = P.nbr (s.pos i) ⟨p, hp⟩ ∧ (movePhase P Gt s).port i = none := by
  simp [movePhase, moveAgent, crossing, h, hp, hadj]

/-- An agent on a port whose edge is absent stays on the port. -/
theorem temporal_movePhase_wait (Gt : SimpleGraph (Fin n)) {s : TBState n k} {i : Fin k}
    {p : ℕ} (hp : p < D) (h : s.port i = some p)
    (hadj : ¬ Gt.Adj (s.pos i) (P.nbr (s.pos i) ⟨p, hp⟩)) :
    (movePhase P Gt s).pos i = s.pos i ∧ (movePhase P Gt s).port i = some p := by
  simp [movePhase, moveAgent, crossing, h, hp, hadj]

/-- An agent on a port after the Move phase held that port at that node before it. -/
theorem temporal_movePhase_port (Gt : SimpleGraph (Fin n)) {s : TBState n k} {i : Fin k} {p : ℕ}
    (h : (movePhase P Gt s).port i = some p) :
    s.port i = some p ∧ (movePhase P Gt s).pos i = s.pos i := by
  rcases hq : s.port i with _ | q
  · simp [movePhase, moveAgent, hq] at h
  · rcases hc : crossing P Gt (s.pos i) q with _ | c
    · simp only [movePhase, moveAgent, hq, hc] at h ⊢
      exact ⟨h, trivial⟩
    · simp [movePhase, moveAgent, hq, hc] at h

/-- The Move phase preserves the invariant. -/
theorem temporal_inv_movePhase (Gt : SimpleGraph (Fin n)) {s : TBState n k}
    (hs : TemporalInv P s) : TemporalInv P (movePhase P Gt s) := by
  constructor
  · intro i p h
    obtain ⟨h1, h2⟩ := temporal_movePhase_port P Gt h
    rw [h2]; exact hs.valid i p h1
  · intro i j p hpos hi hj
    obtain ⟨h1, h2⟩ := temporal_movePhase_port P Gt hi
    obtain ⟨h3, h4⟩ := temporal_movePhase_port P Gt hj
    exact hs.excl i j p (by rw [← h2, ← h4, hpos]) h1 h3

/-! ## The pointer approaches a free port -/

/-- One Look-Compute, while the port `q` of `v` is free after it: the distance `d` from the pointer
of `v` to `q` does not increase, and it decreases if the agent is at `v` off the ports. -/
theorem temporal_lookCompute_dist {v : Fin n} {q : ℕ} (hq : q < P.degree v) {s : TBState n k}
    {a : Fin k} {d : ℕ}
    (hfree : ∀ i, s.pos i = v → (lookCompute algorithm1 P s a).port i ≠ some q)
    (hd : (s.board v + d) % P.degree v = q) :
    ∃ d' ≤ d, ((lookCompute algorithm1 P s a).board v + d') % P.degree v = q ∧
      (s.pos a = v → s.port a = none → d' < d) := by
  rcases hp : s.port a with _ | p
  · by_cases hv : s.pos a = v
    · subst hv
      have hocc : q ∉ occupiedBy s a := by
        intro hmem
        simp only [occupiedBy, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Option.mem_toFinset, Option.mem_def] at hmem
        obtain ⟨j, ⟨-, hj⟩, hjq⟩ := hmem
        exact hfree j hj (temporal_lookCompute_port_mono P a hjq)
      obtain ⟨p, hr⟩ := temporal_rotorPort_isSome hq hd hocc
      have hne := hfree a rfl
      rw [temporal_lookCompute_of_some P hp hr] at hne ⊢
      simp only [Function.update_self, ne_eq, Option.some.injEq] at hne
      obtain ⟨i, hi, hpi, -, hmin⟩ := temporal_rotorPort_some hr
      have hid : i < d := by
        rcases lt_trichotomy i d with h | h | h
        · exact h
        · subst h; exact absurd (hpi.trans hd) hne
        · exact absurd (hd ▸ hmin d h) hocc
      refine ⟨d - i - 1, by omega, ?_, fun _ _ => by omega⟩
      simp only [Function.update_self]
      rw [Nat.mod_add_mod, hpi, add_assoc, Nat.mod_add_mod, ← hd]
      congr 1; omega
    · refine ⟨d, le_rfl, ?_, fun h => absurd h hv⟩
      have : (lookCompute algorithm1 P s a).board v = s.board v := by
        simp [lookCompute, Function.update_of_ne (Ne.symm hv)]
      rw [this, hd]
  · rw [temporal_lookCompute_of_port P hp]
    exact ⟨d, le_rfl, hd, fun _ h => by simp at h⟩

/-- The same for a whole Look-Compute phase. -/
theorem temporal_lcPhase_dist {v : Fin n} {q : ℕ} (hq : q < P.degree v) (l : List (Fin k))
    {s : TBState n k} {d : ℕ}
    (hfree : ∀ i, s.pos i = v → (lcPhase algorithm1 P l s).port i ≠ some q)
    (hd : (s.board v + d) % P.degree v = q) :
    ∃ d' ≤ d, ((lcPhase algorithm1 P l s).board v + d') % P.degree v = q ∧
      ((∃ a ∈ l, s.pos a = v ∧ s.port a = none) → d' < d) := by
  induction l generalizing s d with
  | nil => exact ⟨d, le_rfl, hd, fun ⟨a, ha, _⟩ => by simp at ha⟩
  | cons b l ih =>
    have hfree' : ∀ i, s.pos i = v →
        (lcPhase algorithm1 P l (lookCompute algorithm1 P s b)).port i ≠ some q := hfree
    obtain ⟨d1, h1, h2, h3⟩ := temporal_lookCompute_dist P hq (a := b)
      (fun i hi h => hfree' i hi (temporal_lcPhase_port_mono P l h)) hd
    obtain ⟨d2, h4, h5, h6⟩ := ih (s := lookCompute algorithm1 P s b) hfree' h2
    refine ⟨d2, h4.trans h1, h5, ?_⟩
    rintro ⟨a, ha, hav, han⟩
    by_cases hab : a = b
    · subst hab; exact lt_of_le_of_lt h4 (h3 hav han)
    · have hal : a ∈ l := by simpa [hab] using ha
      exact lt_of_lt_of_le
        (h6 ⟨a, hal, hav, by rw [temporal_lookCompute_port_ne P s hab, han]⟩) h1

end Steps

/-! ## Runs -/

section Runs

variable (w : TemporalBudgetInstance) (G : ℕ → SimpleGraph (Fin w.inst.n))
  (ord : ℕ → List (Fin w.inst.team))

/-- The invariant holds in every configuration of a run. -/
theorem temporal_inv_run (t : ℕ) : TemporalInv w.inst.G (run algorithm1 w G ord t) := by
  induction t with
  | zero => constructor <;> simp [run, initState]
  | succ t ih => exact temporal_inv_movePhase _ _ (temporal_inv_lcPhase _ _ ih)

/-- At infinitely many rounds `v` holds an agent off the ports. -/
def TemporalIdle (v : Fin w.inst.n) : Prop :=
  ∀ T, ∃ t ≥ T, ∃ i, (run algorithm1 w G ord t).pos i = v ∧ (run algorithm1 w G ord t).port i = none

/-- At infinitely many rounds an agent enters `v` from another node (and is then off the ports). -/
def TemporalEntered (v : Fin w.inst.n) : Prop :=
  ∀ T, ∃ t ≥ T, ∃ i, (run algorithm1 w G ord t).pos i ≠ v ∧
    (run algorithm1 w G ord (t + 1)).pos i = v ∧ (run algorithm1 w G ord (t + 1)).port i = none

variable {w G ord}

/-- A node entered infinitely often is infinitely often the node of an agent off the ports. -/
theorem TemporalEntered.idle {v : Fin w.inst.n} (h : TemporalEntered w G ord v) :
    TemporalIdle w G ord v := fun T => by
  obtain ⟨t, ht, i, -, h1, h2⟩ := h T
  exact ⟨t + 1, by omega, i, h1, h2⟩

/-- A port of a node leads to another node. -/
theorem temporal_nbr_ne {v : Fin w.inst.n} {q : ℕ} (hD : q < w.inst.D)
    (hq : q < w.inst.G.degree v) : v ≠ w.inst.G.nbr v ⟨q, hD⟩ :=
  ((w.inst.compat v _).2 ⟨⟨q, hD⟩, hq, rfl⟩).ne

/-- An agent that holds the port `q` of `v` after the Look-Compute phase of round `t` crosses in
round `t` or later, if the edge appears in some round from `t` on. -/
theorem temporal_held_crosses {v : Fin w.inst.n} {q : ℕ} (hD : q < w.inst.D)
    (hq : q < w.inst.G.degree v) {i : Fin w.inst.team} (d : ℕ) :
    ∀ t, (G (t + d)).Adj v (w.inst.G.nbr v ⟨q, hD⟩) →
      (run algorithm1 w G ord t).pos i = v →
      (lcPhase algorithm1 w.inst.G (ord t) (run algorithm1 w G ord t)).port i = some q →
      ∃ t' ≥ t, (run algorithm1 w G ord t').pos i ≠ w.inst.G.nbr v ⟨q, hD⟩ ∧
        (run algorithm1 w G ord (t' + 1)).pos i = w.inst.G.nbr v ⟨q, hD⟩ ∧
        (run algorithm1 w G ord (t' + 1)).port i = none := by
  induction d with
  | zero =>
    intro t hadj hpos hport
    have hpos' : (lcPhase algorithm1 w.inst.G (ord t) (run algorithm1 w G ord t)).pos i = v := by
      rw [temporal_lcPhase_pos, hpos]
    have := temporal_movePhase_cross w.inst.G (G t) hD hport (by rw [hpos']; exact hadj)
    rw [hpos'] at this
    exact ⟨t, le_rfl, by rw [hpos]; exact temporal_nbr_ne hD hq, this⟩
  | succ d ih =>
    intro t hadj hpos hport
    have hpos' : (lcPhase algorithm1 w.inst.G (ord t) (run algorithm1 w G ord t)).pos i = v := by
      rw [temporal_lcPhase_pos, hpos]
    by_cases hnow : (G t).Adj v (w.inst.G.nbr v ⟨q, hD⟩)
    · have := temporal_movePhase_cross w.inst.G (G t) hD hport (by rw [hpos']; exact hnow)
      rw [hpos'] at this
      exact ⟨t, le_rfl, by rw [hpos]; exact temporal_nbr_ne hD hq, this⟩
    · have := temporal_movePhase_wait w.inst.G (G t) hD hport (by rw [hpos']; exact hnow)
      rw [hpos'] at this
      obtain ⟨t', ht', h⟩ := ih (t + 1) (by rwa [show t + 1 + d = t + (d + 1) by omega]) this.1
        (temporal_lcPhase_port_mono _ _ this.2)
      exact ⟨t', by omega, h⟩

/-- **From a node to its neighbour** ([Gotoh2021Dynamic], proof of Theorem 5, p. 7): if `v` holds an
agent off the ports at infinitely many rounds and the edge behind the port `q` of `v` is recurrent,
then agents enter the neighbour at infinitely many rounds. -/
theorem temporal_entered_of_idle (hord : OrderOk ord) {v : Fin w.inst.n} {q : ℕ}
    (hD : q < w.inst.D) (hq : q < w.inst.G.degree v)
    (hrec : {t | (G t).Adj v (w.inst.G.nbr v ⟨q, hD⟩)}.Infinite)
    (hidle : TemporalIdle w G ord v) : TemporalEntered w G ord (w.inst.G.nbr v ⟨q, hD⟩) := by
  by_contra hno
  unfold TemporalEntered at hno
  push Not at hno
  obtain ⟨T, hT⟩ := hno
  have hfree : ∀ t ≥ T, ∀ i, (run algorithm1 w G ord t).pos i = v →
      (lcPhase algorithm1 w.inst.G (ord t) (run algorithm1 w G ord t)).port i ≠ some q := by
    intro t ht i hpos hport
    obtain ⟨t1, ht1, hlt⟩ := hrec.exists_gt t
    obtain ⟨t', ht', h1, h2, h3⟩ := temporal_held_crosses hD hq (t1 - t) t
      (by rw [show t + (t1 - t) = t1 by omega]; exact ht1) hpos hport
    exact hT t' (by omega) i h1 h2 h3
  have hround : ∀ t ≥ T, ∀ d,
      ((run algorithm1 w G ord t).board v + d) % w.inst.G.degree v = q →
      ∃ d' ≤ d, ((run algorithm1 w G ord (t + 1)).board v + d') % w.inst.G.degree v = q ∧
        ((∃ a, (run algorithm1 w G ord t).pos a = v ∧ (run algorithm1 w G ord t).port a = none) →
          d' < d) := by
    intro t ht d hd
    obtain ⟨d', h1, h2, h3⟩ := temporal_lcPhase_dist w.inst.G hq (ord t) (hfree t ht) hd
    exact ⟨d', h1, h2, fun ⟨a, ha⟩ => h3 ⟨a, (hord t).mem_iff.2 (List.mem_finRange a), ha⟩⟩
  have hlater : ∀ e, ∀ t ≥ T, ∀ d,
      ((run algorithm1 w G ord t).board v + d) % w.inst.G.degree v = q →
      ∃ d' ≤ d, ((run algorithm1 w G ord (t + e)).board v + d') % w.inst.G.degree v = q := by
    intro e
    induction e with
    | zero => exact fun t _ d hd => ⟨d, le_rfl, hd⟩
    | succ e ih =>
      intro t ht d hd
      obtain ⟨d1, h1, h2⟩ := ih t ht d hd
      obtain ⟨d2, h3, h4, -⟩ := hround (t + e) (by omega) d1 h2
      exact ⟨d2, h3.trans h1, h4⟩
  have hfalse : ∀ d, ∀ t ≥ T,
      ((run algorithm1 w G ord t).board v + d) % w.inst.G.degree v = q → False := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro t ht hd
      obtain ⟨t1, ht1, a, ha⟩ := hidle t
      obtain ⟨d1, h1, h2⟩ := hlater (t1 - t) t ht d hd
      rw [show t + (t1 - t) = t1 by omega] at h2
      obtain ⟨d2, -, h4, h5⟩ := hround t1 (by omega) d1 h2
      exact ih d2 (lt_of_lt_of_le (h5 ⟨a, ha⟩) h1) (t1 + 1) (by omega) h4
  refine hfalse (q + (run algorithm1 w G ord T).board v * (w.inst.G.degree v - 1)) T le_rfl ?_
  obtain ⟨m, hm⟩ : ∃ m, w.inst.G.degree v = m + 1 := ⟨w.inst.G.degree v - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel,
    show ∀ b : ℕ, b + (q + b * m) = q + b * (m + 1) by intro b; ring,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- **After some round only recurrent edges appear** ([Gotoh2021Dynamic] §2.1, p. 3). -/
theorem temporal_recurrent_after {n : ℕ} (G : ℕ → SimpleGraph (Fin n)) :
    ∃ T, ∀ t ≥ T, ∀ a b, (G t).Adj a b → {t | (G t).Adj a b}.Infinite := by
  rw [← Filter.eventually_atTop, Filter.eventually_all]
  intro a
  rw [Filter.eventually_all]
  intro b
  by_cases h : {t | (G t).Adj a b}.Infinite
  · exact Filter.Eventually.of_forall fun _ _ => h
  · have h' := Set.not_infinite.1 h
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [h'.eventually_cofinite_notMem] with t ht hadj
    exact absurd hadj ht

/-- **The count of Lemma 4** ([Gotoh2021Dynamic] p. 7): with at least `2 eta + 1` agents some node
holds an agent off the ports at infinitely many rounds. -/
theorem temporal_exists_idle (hG : reading w.inst w.eta G) (hteam : 2 * w.eta + 1 ≤ w.inst.team) :
    ∃ v, TemporalIdle w G ord v := by
  classical
  by_contra hno
  unfold TemporalIdle at hno
  push Not at hno
  choose T hT using hno
  -- from `S` on every agent holds a port
  obtain ⟨S, hS⟩ : ∃ S, ∀ v, T v ≤ S :=
    ⟨Finset.univ.sup T, fun v => Finset.le_sup (Finset.mem_univ v)⟩
  have hheld : ∀ t ≥ S, ∀ i, (run algorithm1 w G ord t).port i ≠ none := fun t ht i =>
    hT _ t ((hS _).trans ht) i rfl
  have hinv := temporal_inv_run w G ord S
  choose p hp using fun i => Option.ne_none_iff_exists'.1 (hheld S le_rfl i)
  have hdeg : ∀ i, p i < w.inst.G.degree ((run algorithm1 w G ord S).pos i) := fun i =>
    hinv.valid i _ (hp i)
  have hD : ∀ i, p i < w.inst.D := fun i => (hdeg i).trans_le (w.inst.G.degree_le _)
  -- every held port is at a transient edge
  let e : Fin w.inst.team → Sym2 (Fin w.inst.n) := fun i =>
    s((run algorithm1 w G ord S).pos i,
      w.inst.G.nbr ((run algorithm1 w G ord S).pos i) ⟨p i, hD i⟩)
  have htr : ∀ i, e i ∈ transientEdges w.inst G := by
    intro i
    refine ⟨(w.inst.compat _ _).2 ⟨⟨p i, hD i⟩, hdeg i, rfl⟩, ?_⟩
    by_contra hinf
    obtain ⟨t1, ht1, hlt⟩ := Set.Infinite.exists_gt hinf S
    obtain ⟨t', ht', -, -, h3⟩ := temporal_held_crosses (ord := ord) (hD i) (hdeg i) (t1 - S) S
      (by rw [show S + (t1 - S) = t1 by omega]; exact ht1) rfl
      (temporal_lcPhase_port_mono _ _ (hp i))
    exact hheld (t' + 1) (by omega) i h3
  -- one transient edge has three agents
  have hfin : (transientEdges w.inst G).Finite := Set.toFinite _
  have hcard : hfin.toFinset.card ≤ w.eta := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hG.2.2
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (Finset.univ : Finset (Fin w.inst.team))) (t := hfin.toFinset) (f := e) (n := 2)
    (fun i _ => hfin.mem_toFinset.2 (htr i))
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  -- two agents at one end hold the same port
  have hsame : ∀ i j, (run algorithm1 w G ord S).pos i = (run algorithm1 w G ord S).pos j →
      e i = e j → i = j := by
    intro i j hpos he
    have hn : w.inst.G.nbr ((run algorithm1 w G ord S).pos i) ⟨p i, hD i⟩ =
        w.inst.G.nbr ((run algorithm1 w G ord S).pos i) ⟨p j, hD j⟩ := by
      have he' : s((run algorithm1 w G ord S).pos i,
          w.inst.G.nbr ((run algorithm1 w G ord S).pos i) ⟨p i, hD i⟩) =
          s((run algorithm1 w G ord S).pos i,
          w.inst.G.nbr ((run algorithm1 w G ord S).pos i) ⟨p j, hD j⟩) := by
        have := he
        simp only [e] at this
        rw [← hpos] at this
        exact this
      exact Sym2.congr_right.1 he'
    have hpp : p i = p j := by
      by_contra hne
      exact w.inst.G.nbr_inj _ _ _ (hdeg i) (by rw [hpos]; exact hdeg j)
        (fun h => hne (congrArg Fin.val h)) hn
    exact hinv.excl i j (p i) hpos (hp i) (by rw [hpp]; exact hp j)
  have hend : ∀ i, e i = y → (run algorithm1 w G ord S).pos i ∈ y := by
    intro i hi; rw [← hi]; exact Sym2.mem_mk_left _ _
  have h1 := hend a ha
  have h2 := hend b hb
  have h3 := hend c hc
  have n1 : (run algorithm1 w G ord S).pos a ≠ (run algorithm1 w G ord S).pos b :=
    fun h => hab (hsame a b h (ha.trans hb.symm))
  have n2 : (run algorithm1 w G ord S).pos a ≠ (run algorithm1 w G ord S).pos c :=
    fun h => hac (hsame a c h (ha.trans hc.symm))
  have n3 : (run algorithm1 w G ord S).pos b ≠ (run algorithm1 w G ord S).pos c :=
    fun h => hbc (hsame b c h (hb.trans hc.symm))
  rw [(Sym2.mem_and_mem_iff n1).1 ⟨h1, h2⟩, Sym2.mem_iff] at h3
  rcases h3 with h | h
  · exact n2 h.symm
  · exact n3 h.symm

/-- An edge that appears after the last transient edge carries the property from node to node. -/
theorem temporal_entered_of_adj (hG : reading w.inst w.eta G) (hord : OrderOk ord) {t : ℕ}
    {a b : Fin w.inst.n} (hadj : (G t).Adj a b) (hrec : {t | (G t).Adj a b}.Infinite)
    (ha : TemporalIdle w G ord a) : TemporalEntered w G ord b := by
  obtain ⟨q, hq, rfl⟩ := (w.inst.compat a b).1 (hG.1 t hadj)
  exact temporal_entered_of_idle hord q.isLt hq hrec ha

/-- **Every node holds an agent off the ports at infinitely many rounds.** -/
theorem temporal_idle_all (hG : reading w.inst w.eta G) (hord : OrderOk ord)
    (hteam : 2 * w.eta + 1 ≤ w.inst.team) (u : Fin w.inst.n) : TemporalIdle w G ord u := by
  obtain ⟨v, hv⟩ := temporal_exists_idle (ord := ord) hG hteam
  obtain ⟨T, hT⟩ := temporal_recurrent_after G
  obtain ⟨m, p, τ, h0, hm, hstep, -⟩ := hG.2.1 v u T
  have : ∀ i ≤ m, TemporalIdle w G ord (p i) := by
    intro i
    induction i with
    | zero => intro _; rwa [h0]
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := hstep i hi
      exact (temporal_entered_of_adj hG hord h2 (hT _ h1 _ _ h2) (ih (by omega))).idle
  exact hm ▸ this m le_rfl

/-- **Every node is entered infinitely often** ([Gotoh2021Dynamic], proof of Theorem 5, p. 7), on a
footprint with at least two nodes. -/
theorem temporal_entered_infinitely_often (hG : reading w.inst w.eta G) (hord : OrderOk ord)
    (hteam : 2 * w.eta + 1 ≤ w.inst.team) (hn : 2 ≤ w.inst.n) (u : Fin w.inst.n) :
    TemporalEntered w G ord u := by
  have : Nontrivial (Fin w.inst.n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨v, hv⟩ := exists_ne u
  obtain ⟨T, hT⟩ := temporal_recurrent_after G
  obtain ⟨m, p, τ, h0, hm, hstep, -⟩ := hG.2.1 v u T
  rcases m with _ | m
  · exact absurd (h0.symm.trans hm) hv
  · obtain ⟨h1, h2⟩ := hstep m (by omega)
    exact hm ▸ temporal_entered_of_adj hG hord h2 (hT _ h1 _ _ h2)
      (temporal_idle_all hG hord hteam _)

/-- **[Gotoh2021Dynamic] Lemma 4** (p. 7): with at least `2 eta + 1` agents on at least two nodes,
agents move at infinitely many rounds. -/
theorem temporal_moves_infinitely_often (hG : reading w.inst w.eta G) (hord : OrderOk ord)
    (hteam : 2 * w.eta + 1 ≤ w.inst.team) (hn : 2 ≤ w.inst.n) (T : ℕ) :
    ∃ t ≥ T, ∃ i, (run algorithm1 w G ord (t + 1)).pos i ≠ (run algorithm1 w G ord t).pos i := by
  obtain ⟨t, ht, i, h1, h2, -⟩ :=
    temporal_entered_infinitely_often hG hord hteam hn ⟨0, by omega⟩ T
  exact ⟨t, ht, i, by rw [h2]; exact h1.symm⟩

end Runs

/-! ## The row -/

/-- **[Gotoh2021Dynamic] Theorem 5** (p. 7) on one instance: the rotor-router explores perpetually
every well-formed instance with at least `2 eta + 1` agents. -/
theorem temporal_solves (w : TemporalBudgetInstance) (hw : InstanceOk w)
    (hteam : 2 * w.eta + 1 ≤ w.inst.team) : TBSolves algorithm1 w := by
  refine ⟨hw, fun G hG ord hord v T => ?_⟩
  obtain ⟨t, ht, i, hi, -⟩ := temporal_idle_all hG hord hteam v T
  exact ⟨t, ht, i, hi⟩

/-- **The survey row [Gotoh2021Dynamic] Theorem 5** (p. 7): one program, the rotor-router, explores
perpetually every admitted instance whose team has at least `2 eta + 1` agents. This is the
bound statement of the row. -/
theorem obligation_Gotoh2021Dynamic_temporal_0_at_model :
    Claims.dynamic_exploration.obligation_Gotoh2021Dynamic_temporal_0_at_model :=
  ⟨algorithm1, 0, ⟨oneNode 1 0 le_rfl, oneNode_ok _ _ _, le_rfl⟩, trivial, trivial, trivial,
    fun w hw => temporal_solves w hw.1 hw.2⟩

end MobilityMatters.Survey.DynamicExploration.RowsTemporal
