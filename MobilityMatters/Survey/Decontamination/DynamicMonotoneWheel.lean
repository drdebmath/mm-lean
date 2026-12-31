module

public import MobilityMatters.Survey.Decontamination.DynamicMonotoneModel
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Decontamination of dynamic wheels: [Bar2026Monotone], Theorem 2

Hub task #6907.  Model: `DynamicMonotoneModel.lean`.

Theorem 2 (p. 7): "There exists a graph G with n (with n > 4) nodes and maximum degree n-1, with
μ(G) = n-1, on which no deterministic algorithm can solve network decontamination monotonically with
μ(G) many initially co-located agents, in the infinite edge disappearance model."  Its proof uses the
wheel with the home on the hub.  Corollary 1 (p. 8) restates it as `μ(G) + 1` agents being necessary;
on the wheel `μ(G) = m - n + 1 = n - 1`.

| source | Lean name | status |
|---|---|---|
| Theorem 2, p. 7, Corollary 1, p. 8 (every `n ≥ 4`, every team of at most `n - 1`) | `barTheorem2` | PROVED (ports chosen by the adversary) |
| the row for every `n > 4`, the source's quantifiers | `lb_wheel_every_n` | PROVED |
| row 1, `obligation_lb_Bar2026Monotone_dynamic_monotone_1` | `lb_Bar2026Monotone_1` | PROVED, for every `n > 4` (restated 24 Dec 2026); the ports are chosen after the algorithm |
| Theorem 1, p. 6 (some graph needs `n - 1` agents, FTEA) | none | not here: see `DynamicMonotoneMany.lean` (hub task 7368) |
| Theorem 2 with port numbers known to the algorithm | none | NOT STATED; OPEN here |

**Quantifiers.**  In the source the graph comes first and then every algorithm fails on it.  Here, for
every `n`, team and algorithm there are port numbers and a schedule on the `n`-node wheel on which the
algorithm fails.  Row 1 says for every `n > 4` that no algorithm solves all admitted `n`-node
instances with a team of at most `m - n + 1`.  Here rim edges may stay missing, whereas Theorem 1 is
about edges that come back.

**The proof** repairs two steps of the source's (p. 8).  "None of these agents can move" overlooks
that all rim agents may move the same way round in one round, which cleans every rim edge; the
adversary must therefore choose the port numbers too.  And a rim node need not be guarded in every
round, only in one of every two consecutive rounds (`Wiring.guard_window`).

1. Run the algorithm with the whole rim missing; this run does not depend on the rim's wiring
   (`Wiring.run_prefix`).  If it never cleans all nodes, it fails.
2. Otherwise, once all nodes are clean, a rim node `u` that is empty in two consecutive rounds is
   contaminated again through one rim edge shown for one round (`Wiring.guard_window`).
3. So there is one agent for each rim node.  Show the whole rim for ever: whoever leaves its node is
   not replaced, for suitable port numbers (`Wiring.lit_step`), and if nobody leaves, the rim edges
   stay contaminated.

**The recurrence clause of the goal** is respected: the edge that refutes the goal in step 3 is
present in every round from some round on.  An edge missing for ever is never used against the goal.
-/

namespace MobilityMatters.Survey.Decontamination.DynamicMonotoneModel

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Decontamination

/-- Wheel: the home is joined to all nodes and the others form one cycle. -/
def IsWheelFromHub (w : DMWorld) : Prop :=
  ∃ f : Fin w.inst.n ≃ Option (Fin (w.inst.n - 1)), (∀ i, f (w.inst.start i) = none) ∧
    ∀ u v, w.inst.H.Adj u v ↔ u ≠ v ∧ (f u = none ∨ f v = none ∨
      ∃ i j, f u = some i ∧ f v = some j ∧ (SimpleGraph.cycleGraph (w.inst.n - 1)).Adj i j)

/-! ### Wheels with adversarial port numbers -/

/-- The adversary's choices on a wheel with `m + 3` rim nodes: the place of every rim node on the
cycle, and which of its rim ports `1`, `2` leads forward. -/
structure Wiring (m : ℕ) where
  /-- place on the cycle -/
  ring : Equiv.Perm (Fin (m + 3))
  /-- exchange the ports `1` and `2` -/
  flip : Fin (m + 3) → Bool

namespace Wiring

variable {m : ℕ} (W : Wiring m)

/-- The next rim node, forward or backward. -/
def next (i : Fin (m + 3)) (s : Bool) : Fin (m + 3) :=
  W.ring.symm (if s then W.ring i + 1 else W.ring i - 1)

/-- The direction of port `q`. -/
def sgn (i : Fin (m + 3)) (q : ℕ) : Bool := (q == 1) ^^ W.flip i

/-- The port of a direction. -/
def portOf (i : Fin (m + 3)) (s : Bool) : ℕ := if (s ^^ W.flip i) then 1 else 2

theorem sgn_portOf (i : Fin (m + 3)) (s : Bool) : W.sgn i (W.portOf i s) = s := by
  unfold sgn portOf
  cases s <;> cases W.flip i <;> rfl

theorem portOf_cases (i : Fin (m + 3)) (s : Bool) : W.portOf i s = 1 ∨ W.portOf i s = 2 := by
  unfold portOf; split <;> simp

theorem next_back (i : Fin (m + 3)) (s : Bool) : W.next (W.next i s) (!s) = i := by
  unfold next; cases s <;> simp

theorem one_ne : (1 : Fin (m + 3)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

theorem two_ne : (1 : Fin (m + 3)) + 1 ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add] at this
  simp [Nat.mod_eq_of_lt] at this

theorem next_ne (i : Fin (m + 3)) (s : Bool) : W.next i s ≠ i := by
  unfold next
  rw [Ne, Equiv.symm_apply_eq]
  cases s
  · simp
  · simp

theorem next_ne_next (i : Fin (m + 3)) : W.next i true ≠ W.next i false := by
  unfold next
  intro h
  have h := W.ring.symm.injective h
  simp only [ite_true, Bool.false_eq_true, ite_false] at h
  have h2 : (1 : Fin (m + 3)) + 1 = 0 := by
    have := congrArg (fun x => x - W.ring i + 1) h
    simpa [add_comm, add_sub_cancel_left, sub_eq_add_neg, add_assoc, add_left_comm] using this
  exact two_ne h2

theorem next_inj {i : Fin (m + 3)} {s s' : Bool} (h : W.next i s = W.next i s') : s = s' := by
  cases s <;> cases s' <;> first | rfl | exact absurd h (W.next_ne_next i) |
    exact absurd h.symm (W.next_ne_next i)

/-- The wheel with the rim edges at the nodes of `S` only. -/
def graph (S : Set (Fin (m + 3))) : SimpleGraph (Fin (m + 4)) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0) ∨
    ∃ i s, u = i.succ ∧ v = (W.next i s).succ ∧ (i ∈ S ∨ W.next i s ∈ S)
  symm := ⟨by
    rintro u v (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨i, s, h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · refine Or.inr (Or.inr ⟨W.next i s, !s, h2, ?_, ?_⟩)
      · rw [next_back]; exact h1
      · rw [next_back]; exact h3.symm⟩
  loopless := ⟨by
    rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨i, s, h1, h2, -⟩)
    · exact h2 h1
    · exact h1 h2
    · exact W.next_ne i s (Fin.succ_injective _ (h2.symm.trans h1))⟩

variable {W} in
theorem adj_hub {S : Set (Fin (m + 3))} (i : Fin (m + 3)) : (W.graph S).Adj 0 i.succ :=
  Or.inl ⟨rfl, Fin.succ_ne_zero i⟩

variable {W} in
theorem adj_rim {S : Set (Fin (m + 3))} {i j : Fin (m + 3)} :
    (W.graph S).Adj i.succ j.succ ↔ ∃ s, j = W.next i s ∧ (i ∈ S ∨ j ∈ S) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨i', s, h1, h2, h3⟩)
    · exact absurd h1 (Fin.succ_ne_zero i)
    · exact absurd h2 (Fin.succ_ne_zero j)
    · obtain rfl := Fin.succ_injective _ h1
      obtain rfl := Fin.succ_injective _ h2
      exact ⟨s, rfl, h3⟩
  · rintro ⟨s, rfl, h⟩; exact Or.inr (Or.inr ⟨i, s, rfl, rfl, h⟩)

theorem graph_mono {S T : Set (Fin (m + 3))} (h : S ⊆ T) : W.graph S ≤ W.graph T := by
  rintro u v (h1 | h1 | ⟨i, s, h1, h2, h3⟩)
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨i, s, h1, h2, h3.imp (@h _) (@h _)⟩)

theorem graph_connected (S : Set (Fin (m + 3))) : (W.graph S).Connected := by
  have h : ∀ v, (W.graph S).Reachable 0 v := by
    intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · exact .refl _
    · exact (adj_hub i).reachable
  exact { preconnected := fun u v => (h u).symm.trans (h v), nonempty := ⟨0⟩ }

theorem graph_empty (W' : Wiring m) : W.graph ∅ = W'.graph ∅ := by
  ext u v
  simp [graph]

/-- The port numbers: port `i` of the hub leads to rim node `i`; port `0` of a rim node leads to
the hub and its ports `1`, `2` along the cycle. -/
def ports : Graphs.AgentsRound.PortGraph (Fin (m + 4)) (m + 3) where
  degree v := Fin.cases (m + 3) (fun _ => 3) v
  degree_le v := by refine Fin.cases ?_ (fun i => ?_) v <;> simp
  nbr v q := Fin.cases q.succ
    (fun i => if q.val = 0 then 0 else (W.next i (W.sgn i q.val)).succ) v
  nbr_inj v := by
    refine Fin.cases ?_ (fun i => ?_) v
    · intro p q _ _ h h'; exact h (Fin.succ_injective _ h')
    · intro p q hp hq h h'
      simp only [Fin.cases_succ] at hp hq h'
      have hne : p.val ≠ q.val := fun h1 => h (Fin.ext h1)
      by_cases h0 : p.val = 0
      · rw [ite_eq_left h0, ite_eq_right (by omega)] at h'
        exact absurd h'.symm (Fin.succ_ne_zero _)
      · by_cases h1 : q.val = 0
        · rw [ite_eq_left h1, ite_eq_right h0] at h'
          exact absurd h' (Fin.succ_ne_zero _)
        · rw [ite_eq_right h0, ite_eq_right h1] at h'
          have h2 := W.next_inj (Fin.succ_injective _ h')
          have : (p.val = 1 ∧ q.val = 2) ∨ (p.val = 2 ∧ q.val = 1) := by omega
          rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at h2 <;> simp [sgn] at h2
  rev v q := Fin.cases 0
    (fun i => if q.val = 0 then i else
      ⟨W.portOf (W.next i (W.sgn i q.val)) (!W.sgn i q.val), by
        rcases W.portOf_cases (W.next i (W.sgn i q.val)) (!W.sgn i q.val) with h | h <;> omega⟩) v
  rev_valid v := by
    refine Fin.cases ?_ (fun i => ?_) v
    · intro q _; simp
    · intro q _
      by_cases h0 : q.val = 0
      · simp [h0]
      · simp only [Fin.cases_succ, ite_eq_right h0]
        rcases W.portOf_cases (W.next i (W.sgn i q.val)) (!W.sgn i q.val) with h | h <;> omega
  rev_spec v := by
    refine Fin.cases ?_ (fun i => ?_) v
    · intro q _; simp
    · intro q _
      by_cases h0 : q.val = 0
      · simp [h0]
      · have h1 : W.portOf (W.next i (W.sgn i q.val)) (!W.sgn i q.val) ≠ 0 := by
          rcases W.portOf_cases (W.next i (W.sgn i q.val)) (!W.sgn i q.val) with h | h <;> omega
        simp only [Fin.cases_succ, ite_eq_right h0, ite_eq_right h1, sgn_portOf, next_back]

theorem compat (v u : Fin (m + 4)) : (W.graph Set.univ).Adj v u ↔
    ∃ p : Fin (m + 3), p.val < W.ports.degree v ∧ W.ports.nbr v p = u := by
  refine Fin.cases ?_ (fun i => ?_) v
  · refine Fin.cases ?_ (fun j => ?_) u
    · constructor
      · intro h; exact absurd rfl h.ne
      · rintro ⟨p, -, h⟩; exact absurd h (Fin.succ_ne_zero p)
    · exact ⟨fun _ => ⟨j, j.isLt, rfl⟩, fun _ => adj_hub j⟩
  · refine Fin.cases ?_ (fun j => ?_) u
    · exact ⟨fun _ => ⟨0, by simp [ports], by simp [ports]⟩, fun _ => (adj_hub i).symm⟩
    · rw [adj_rim]
      constructor
      · rintro ⟨s, rfl, -⟩
        have h := W.portOf_cases i s
        refine ⟨⟨W.portOf i s, by omega⟩, ?_, ?_⟩
        · change W.portOf i s < 3; omega
        · change (if W.portOf i s = 0 then 0 else (W.next i (W.sgn i (W.portOf i s))).succ) = _
          rw [ite_eq_right (by omega), sgn_portOf]
      · rintro ⟨p, -, h⟩
        change (if p.val = 0 then 0 else (W.next i (W.sgn i p.val)).succ) = _ at h
        by_cases h0 : p.val = 0
        · rw [ite_eq_left h0] at h; exact absurd h.symm (Fin.succ_ne_zero _)
        · rw [ite_eq_right h0] at h
          exact ⟨_, (Fin.succ_injective _ h).symm, Or.inl trivial⟩

/-- The world on the wheel: `k` agents on the hub; in round `t` the rim edges at the nodes of
`S t` are present and the other rim edges are missing. -/
noncomputable abbrev world (S : ℕ → Set (Fin (m + 3))) (k : ℕ) (hk : 1 ≤ k) : DMWorld where
  inst :=
    { n := m + 4, D := m + 3, G := W.ports, H := W.graph Set.univ
      hAdj := Classical.decRel _
      compat := W.compat
      team := k, hteam := hk
      start := fun _ => 0
      labels := Fin.val
      blackHole := 0
      goodCount := k
      hgoodCount := le_rfl
      weights := fun _ => 1
      treasure := 0 }
  labels_inj := Fin.val_injective
  rooted _ _ := rfl
  round t := W.graph (S t)
  round_le _ := W.graph_mono (Set.subset_univ _)
  connected t := W.graph_connected (S t)

theorem world_edges (S : ℕ → Set (Fin (m + 3))) (k : ℕ) (hk : 1 ≤ k) :
    instanceEdges (W.world S k hk).inst = 2 * (m + 3) := by
  classical
  have h0 : instanceEdges (W.world S k hk).inst = (W.graph Set.univ).edgeFinset.card := by
    unfold instanceEdges
    simp only [SimpleGraph.edgeFinset_card]
  have hsum := (W.graph Set.univ).sum_degrees_eq_twice_card_edges
  rw [Fin.sum_univ_succ] at hsum
  have hhub : (W.graph Set.univ).degree 0 = m + 3 := by
    have : (W.graph Set.univ).neighborFinset 0 = Finset.univ.erase 0 := by
      ext v
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun h => ⟨h.ne', Finset.mem_univ _⟩, fun h => Or.inl ⟨rfl, h.1⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, this]; simp
  have hrim : ∀ i : Fin (m + 3), (W.graph Set.univ).degree i.succ = 3 := by
    intro i
    have : (W.graph Set.univ).neighborFinset i.succ =
        {0, (W.next i true).succ, (W.next i false).succ} := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      refine Fin.cases ?_ (fun j => ?_) v
      · simp [(adj_hub i).symm]
      · rw [adj_rim]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.succ_ne_zero, false_or,
          Fin.succ_inj]
        constructor
        · rintro ⟨s, h, -⟩; cases s
          · exact Or.inr h
          · exact Or.inl h
        · rintro (h | h)
          · exact ⟨_, h, Or.inl trivial⟩
          · exact ⟨_, h, Or.inl trivial⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, this, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using W.next_ne_next i
    · simp [(Fin.succ_ne_zero _).symm]
  rw [hhub, Finset.sum_congr rfl fun i _ => hrim i] at hsum
  simp at hsum
  omega

theorem world_wheel (S : ℕ → Set (Fin (m + 3))) (k : ℕ) (hk : 1 ≤ k) :
    IsWheelFromHub (W.world S k hk) := by
  let e : Fin (m + 4) ≃ Option (Fin (m + 3)) :=
    (finSuccEquiv (m + 3)).trans (Equiv.optionCongr W.ring)
  have e0 : e 0 = none := by simp [e]
  have es : ∀ i : Fin (m + 3), e i.succ = some (W.ring i) := by intro i; simp [e]
  refine ⟨e, fun _ => e0, ?_⟩
  change ∀ u v : Fin (m + 4), (W.graph Set.univ).Adj u v ↔ u ≠ v ∧ (e u = none ∨ e v = none ∨
      ∃ i j, e u = some i ∧ e v = some j ∧ (SimpleGraph.cycleGraph (m + 3)).Adj i j)
  intro u v
  refine Fin.cases ?_ (fun i => ?_) u <;> refine Fin.cases ?_ (fun j => ?_) v
  · simp
  · exact ⟨fun h => ⟨h.ne, Or.inl e0⟩, fun _ => adj_hub j⟩
  · exact ⟨fun h => ⟨h.ne, Or.inr (Or.inl e0)⟩, fun _ => (adj_hub i).symm⟩
  · have hc : (∃ s, j = W.next i s) ↔ (SimpleGraph.cycleGraph (m + 3)).Adj (W.ring i) (W.ring j) := by
      rw [SimpleGraph.cycleGraph_adj]
      constructor
      · rintro ⟨s, rfl⟩
        cases s
        · left; simp [next]
        · right; simp [next]
      · rintro (h | h)
        · refine ⟨false, ?_⟩
          simp only [next, Bool.false_eq_true, ite_false]
          rw [Equiv.eq_symm_apply, ← h]; simp
        · refine ⟨true, ?_⟩
          simp only [next, ite_true]
          rw [Equiv.eq_symm_apply, ← h]; simp
    rw [adj_rim, es, es]
    constructor
    · rintro ⟨s, h, -⟩
      have h' := hc.mp ⟨s, h⟩
      refine ⟨fun h2 => ?_, Or.inr (Or.inr ⟨_, _, rfl, rfl, h'⟩)⟩
      rw [Fin.succ_injective _ h2] at h'; exact h'.ne rfl
    · rintro ⟨-, h | h | ⟨x, y, h1, h2, h3⟩⟩
      · cases h
      · cases h
      · cases h1; cases h2
        obtain ⟨s, h⟩ := hc.mpr h3
        exact ⟨s, h, Or.inl trivial⟩

end Wiring

/-! ### What an agent on the wheel can see -/

namespace Wiring

variable {m k : ℕ} {hk : 1 ≤ k} {a : DMAlgo} {t : ℕ}

section Ports

variable {W : Wiring m} {S : ℕ → Set (Fin (m + 3))}

theorem nbr_hub {p : ℕ} (h : p < m + 3) :
    dmNbr (W.world S k hk) (0 : Fin (m + 4)) p = some ((⟨p, h⟩ : Fin (m + 3)).succ, 0) :=
  dite_eq_left h

theorem nbr_hub_none {p : ℕ} (h : ¬ p < m + 3) :
    dmNbr (W.world S k hk) (0 : Fin (m + 4)) p = none :=
  dite_eq_right h

theorem nbr_rim_zero (i : Fin (m + 3)) :
    dmNbr (W.world S k hk) i.succ 0 = some ((0 : Fin (m + 4)), i.val) :=
  dite_eq_left (show 0 < 3 by omega)

theorem nbr_rim (i : Fin (m + 3)) {p : ℕ} (h : p = 1 ∨ p = 2) :
    ∃ q, dmNbr (W.world S k hk) i.succ p = some ((W.next i (W.sgn i p)).succ, q) := by
  rcases h with rfl | rfl
  · exact ⟨_, dite_eq_left (show 1 < 3 by omega)⟩
  · exact ⟨_, dite_eq_left (show 2 < 3 by omega)⟩

theorem nbr_rim_none (i : Fin (m + 3)) {p : ℕ} (h : 3 ≤ p) :
    dmNbr (W.world S k hk) i.succ p = none :=
  dite_eq_right (show ¬ p < 3 by omega)

theorem port_hub (Q : Fin (m + 4) → Prop) (p : ℕ) :
    (∃ u q, dmNbr (W.world S k hk) (0 : Fin (m + 4)) p = some (u, q) ∧ Q u) ↔
      ∃ h : p < m + 3, Q (⟨p, h⟩ : Fin (m + 3)).succ := by
  by_cases h : p < m + 3
  · rw [nbr_hub h]
    constructor
    · rintro ⟨u, q, h1, h2⟩; cases h1; exact ⟨h, h2⟩
    · rintro ⟨_, h2⟩; exact ⟨_, _, rfl, h2⟩
  · rw [nbr_hub_none h]
    constructor
    · rintro ⟨u, q, h1, -⟩; cases h1
    · rintro ⟨h', -⟩; exact absurd h' h

theorem port_rim (Q : Fin (m + 4) → Prop) (i : Fin (m + 3)) (p : ℕ) :
    (∃ u q, dmNbr (W.world S k hk) i.succ p = some (u, q) ∧ Q u) ↔
      (p = 0 ∧ Q 0) ∨ ((p = 1 ∨ p = 2) ∧ Q (W.next i (W.sgn i p)).succ) := by
  by_cases h0 : p = 0
  · subst h0
    rw [nbr_rim_zero]
    constructor
    · rintro ⟨u, q, h1, h2⟩; cases h1; exact Or.inl ⟨rfl, h2⟩
    · rintro (⟨-, h2⟩ | ⟨h, -⟩)
      · exact ⟨_, _, rfl, h2⟩
      · omega
  · by_cases h1 : p = 1 ∨ p = 2
    · obtain ⟨q, hq⟩ := nbr_rim (W := W) (S := S) (hk := hk) i h1
      rw [hq]
      constructor
      · rintro ⟨u, q, h2, h3⟩; cases h2; exact Or.inr ⟨h1, h3⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h h0
        · exact ⟨_, _, rfl, h⟩
    · rw [nbr_rim_none i (by omega)]
      constructor
      · rintro ⟨u, q, h2, -⟩; cases h2
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact absurd h h0
        · exact absurd h h1

/-- A move from a rim node whose rim edges are present. -/
theorem rim_move (i : Fin (m + 3)) (hi : i ∈ S t) (e o : Option ℕ) :
    (dmMove (W.world S k hk) t i.succ e o).1 = i.succ ∧ (∀ p < 3, o ≠ some p) ∨
    (dmMove (W.world S k hk) t i.succ e o).1 = 0 ∧ o = some 0 ∨
    ∃ p, (p = 1 ∨ p = 2) ∧ o = some p ∧
      (dmMove (W.world S k hk) t i.succ e o).1 = (W.next i (W.sgn i p)).succ := by
  cases o with
  | none => exact Or.inl ⟨rfl, fun _ _ h => by cases h⟩
  | some p =>
    by_cases h0 : p = 0
    · subst h0
      refine Or.inr (Or.inl ⟨?_, rfl⟩)
      exact congrArg Prod.fst (dmMove_go (w := W.world S k hk) (t := t) (e := e)
        (nbr_rim_zero i) (adj_hub i).symm)
    · by_cases h1 : p = 1 ∨ p = 2
      · refine Or.inr (Or.inr ⟨p, h1, rfl, ?_⟩)
        obtain ⟨q, hq⟩ := nbr_rim (W := W) (S := S) (hk := hk) i h1
        exact congrArg Prod.fst (dmMove_go (w := W.world S k hk) (t := t) (e := e) hq
          (adj_rim.mpr ⟨_, rfl, Or.inl hi⟩))
      · refine Or.inl ⟨congrArg Prod.fst (dmMove_noPort (w := W.world S k hk) (t := t) (e := e)
          (nbr_rim_none i (by omega))), fun q hq h => ?_⟩
        cases h; omega

end Ports

variable {W W' : Wiring m} {S S' : ℕ → Set (Fin (m + 3))}

theorem view_congr (c : DMConf k (m + 4)) (x : Fin k)
    (hp : ∀ p, (∃ u q, dmNbr (W.world S k hk) (c.pos x) p = some (u, q) ∧
        (W.graph (S t)).Adj (c.pos x) u) ↔
      (∃ u q, dmNbr (W'.world S' k hk) (c.pos x) p = some (u, q) ∧
        (W'.graph (S' t)).Adj (c.pos x) u))
    (hd : ∀ p, (∃ u q, dmNbr (W.world S k hk) (c.pos x) p = some (u, q) ∧
        (W.graph (S t)).Adj (c.pos x) u ∧ s(c.pos x, u) ∈ c.edges) ↔
      (∃ u q, dmNbr (W'.world S' k hk) (c.pos x) p = some (u, q) ∧
        (W'.graph (S' t)).Adj (c.pos x) u ∧ s(c.pos x, u) ∈ c.edges)) :
    dmDecide a (W.world S k hk) t c x = dmDecide a (W'.world S' k hk) t c x := by
  have : dmView (W.world S k hk) t c x = dmView (W'.world S' k hk) t c x := by
    unfold dmView
    congr 1
    · funext p; exact decide_eq_decide.mpr (hp p)
    · funext p; exact decide_eq_decide.mpr (hd p)
  unfold dmDecide
  rw [this]

/-- On the hub an agent learns nothing about the rim. -/
theorem decide_hub (c : DMConf k (m + 4)) (x : Fin k) (hx : c.pos x = 0) :
    dmDecide a (W.world S k hk) t c x = dmDecide a (W'.world S' k hk) t c x := by
  apply view_congr
  · intro p
    rw [hx, port_hub (W := W) fun u => (W.graph (S t)).Adj 0 u,
      port_hub (W := W') fun u => (W'.graph (S' t)).Adj 0 u]
    exact exists_congr fun h => ⟨fun _ => adj_hub _, fun _ => adj_hub _⟩
  · intro p
    rw [hx, port_hub (W := W) fun u => (W.graph (S t)).Adj 0 u ∧ s(0, u) ∈ c.edges,
      port_hub (W := W') fun u => (W'.graph (S' t)).Adj 0 u ∧ s(0, u) ∈ c.edges]
    exact exists_congr fun h => ⟨fun h => ⟨adj_hub _, h.2⟩, fun h => ⟨adj_hub _, h.2⟩⟩

theorem move_hub (e o : Option ℕ) :
    dmMove (W.world S k hk) t (0 : Fin (m + 4)) e o =
      dmMove (W'.world S' k hk) t (0 : Fin (m + 4)) e o := by
  cases o with
  | none => rfl
  | some p =>
    by_cases h : p < m + 3
    · exact (dmMove_go (w := W.world S k hk) (t := t) (e := e) (nbr_hub h) (adj_hub _)).trans
        (dmMove_go (w := W'.world S' k hk) (t := t) (e := e) (nbr_hub h) (adj_hub _)).symm
    · exact (dmMove_noPort (w := W.world S k hk) (t := t) (e := e) (nbr_hub_none h)).trans
        (dmMove_noPort (w := W'.world S' k hk) (t := t) (e := e) (nbr_hub_none h)).symm

/-- On a rim node with both rim edges present and contaminated, an agent cannot tell which rim
port is which. -/
theorem decide_lit (c : DMConf k (m + 4)) (x : Fin k) {i : Fin (m + 3)} (hx : c.pos x = i.succ)
    (hi : i ∈ S t) (hi' : i ∈ S' t)
    (hE : ∀ i j : Fin (m + 3), i ≠ j → s(i.succ, j.succ) ∈ c.edges) :
    dmDecide a (W.world S k hk) t c x = dmDecide a (W'.world S' k hk) t c x := by
  apply view_congr
  · intro p
    rw [hx, port_rim (W := W) fun u => (W.graph (S t)).Adj i.succ u,
      port_rim (W := W') fun u => (W'.graph (S' t)).Adj i.succ u]
    exact or_congr (and_congr_right fun _ => ⟨fun _ => (adj_hub i).symm, fun _ => (adj_hub i).symm⟩)
      (and_congr_right fun _ => ⟨fun _ => adj_rim.mpr ⟨_, rfl, Or.inl hi'⟩,
        fun _ => adj_rim.mpr ⟨_, rfl, Or.inl hi⟩⟩)
  · intro p
    rw [hx, port_rim (W := W) fun u => (W.graph (S t)).Adj i.succ u ∧ s(i.succ, u) ∈ c.edges,
      port_rim (W := W') fun u => (W'.graph (S' t)).Adj i.succ u ∧ s(i.succ, u) ∈ c.edges]
    exact or_congr (and_congr_right fun _ => ⟨fun h => ⟨(adj_hub i).symm, h.2⟩,
        fun h => ⟨(adj_hub i).symm, h.2⟩⟩)
      (and_congr_right fun _ => ⟨fun _ => ⟨adj_rim.mpr ⟨_, rfl, Or.inl hi'⟩,
          hE _ _ (W'.next_ne _ _).symm⟩,
        fun _ => ⟨adj_rim.mpr ⟨_, rfl, Or.inl hi⟩, hE _ _ (W.next_ne _ _).symm⟩⟩)

theorem adj_dark {i : Fin (m + 3)} {v : Fin (m + 4)} (h : (W.graph ∅).Adj i.succ v) : v = 0 := by
  rcases h with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨_, _, -, -, h3 | h3⟩
  · exact absurd h1 (Fin.succ_ne_zero i)
  · exact h2
  · exact h3.elim
  · exact h3.elim

/-- With the whole rim missing, the wiring of the rim is invisible. -/
theorem decide_dark (c : DMConf k (m + 4)) (x : Fin k) (h : S t = ∅) (h' : S' t = ∅) :
    dmDecide a (W.world S k hk) t c x = dmDecide a (W'.world S' k hk) t c x := by
  rcases Fin.eq_zero_or_eq_succ (c.pos x) with hx | ⟨i, hx⟩
  · exact decide_hub c x hx
  apply view_congr
  · intro p
    rw [hx, h, h', port_rim (W := W) fun u => (W.graph ∅).Adj i.succ u,
      port_rim (W := W') fun u => (W'.graph ∅).Adj i.succ u]
    exact or_congr (and_congr_right fun _ => ⟨fun _ => (adj_hub i).symm, fun _ => (adj_hub i).symm⟩)
      (and_congr_right fun _ => ⟨fun h => absurd (adj_dark h) (Fin.succ_ne_zero _),
        fun h => absurd (adj_dark h) (Fin.succ_ne_zero _)⟩)
  · intro p
    rw [hx, h, h', port_rim (W := W) fun u => (W.graph ∅).Adj i.succ u ∧ s(i.succ, u) ∈ c.edges,
      port_rim (W := W') fun u => (W'.graph ∅).Adj i.succ u ∧ s(i.succ, u) ∈ c.edges]
    exact or_congr (and_congr_right fun _ => ⟨fun h => ⟨(adj_hub i).symm, h.2⟩,
        fun h => ⟨(adj_hub i).symm, h.2⟩⟩)
      (and_congr_right fun _ => ⟨fun h => absurd (adj_dark h.1) (Fin.succ_ne_zero _),
        fun h => absurd (adj_dark h.1) (Fin.succ_ne_zero _)⟩)

theorem move_dark (v : Fin (m + 4)) (e o : Option ℕ) (h : S t = ∅) (h' : S' t = ∅) :
    dmMove (W.world S k hk) t v e o = dmMove (W'.world S' k hk) t v e o := by
  rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨i, rfl⟩
  · exact move_hub e o
  cases o with
  | none => rfl
  | some p =>
    have key : ∀ (V : Wiring m) (R : ℕ → Set (Fin (m + 3))), R t = ∅ →
        dmMove (V.world R k hk) t i.succ e (some p) =
          if p = 0 then ((0 : Fin (m + 4)), some i.val) else (i.succ, e) := by
      intro V R hR
      by_cases h0 : p = 0
      · subst h0
        exact dmMove_go (w := V.world R k hk) (nbr_rim_zero i) (adj_hub i).symm
      · rw [ite_eq_right h0]
        by_cases h1 : p = 1 ∨ p = 2
        · obtain ⟨q, hq⟩ := nbr_rim (W := V) (S := R) (hk := hk) i h1
          refine dmMove_absent (w := V.world R k hk) hq ?_
          change ¬ (V.graph (R t)).Adj _ _
          rw [hR]
          exact fun h => absurd (adj_dark h) (Fin.succ_ne_zero _)
        · exact dmMove_noPort (w := V.world R k hk) (nbr_rim_none i (by omega))
    rw [key W S h, key W' S' h']

theorem step_congr {X : DMConf k (m + 4)} (hX : dmRun a (W.world S k hk) t = X)
    (hX' : dmRun a (W'.world S' k hk) t = X) (hG : W.graph (S t) = W'.graph (S' t))
    (hd : ∀ x, dmDecide a (W.world S k hk) t X x = dmDecide a (W'.world S' k hk) t X x)
    (hm : ∀ x, dmMove (W.world S k hk) t (X.pos x) (X.entry x)
        (dmDecide a (W'.world S' k hk) t X x).2 =
      dmMove (W'.world S' k hk) t (X.pos x) (X.entry x)
        (dmDecide a (W'.world S' k hk) t X x).2) :
    (dmRun a (W.world S k hk) (t + 1) : DMConf k (m + 4)) =
      dmRun a (W'.world S' k hk) (t + 1) := by
  change dmApply (W.graph (S t)) (dmRun a (W.world S k hk) t) _ _ =
    dmApply (W'.graph (S' t)) (dmRun a (W'.world S' k hk) t) _ _
  rw [hX, hX', hG]
  congr 1
  · funext x; rw [hd x]; exact hm x
  · funext x; rw [hd x]

/-- As long as the rim is missing, the run does not depend on the wiring. -/
theorem run_prefix (h : ∀ s < t, S s = ∅) (h' : ∀ s < t, S' s = ∅) :
    (dmRun a (W.world S k hk) t : DMConf k (m + 4)) = dmRun a (W'.world S' k hk) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e := h t (by omega)
    have e' := h' t (by omega)
    refine step_congr (ih (fun s hs => h s (by omega)) fun s hs => h' s (by omega)) rfl ?_
      (fun x => decide_dark _ x e e') (fun x => move_dark _ _ _ e e')
    rw [e, e']; exact W.graph_empty W'

theorem pos_step (x : Fin k) :
    (dmRun a (W.world S k hk) (t + 1)).pos x = (dmRun a (W.world S k hk) t).pos x ∨
      (W.graph (S t)).Adj ((dmRun a (W.world S k hk) t).pos x)
        ((dmRun a (W.world S k hk) (t + 1)).pos x) :=
  dmRun_pos_step (w := W.world S k hk) t x

/-- As long as the rim is missing, its edges stay contaminated. -/
theorem rim_dirty (h : ∀ s < t, S s = ∅) (i j : Fin (m + 3)) (hij : i ≠ j) :
    s(i.succ, j.succ) ∈ (dmRun a (W.world S k hk) t).edges := by
  induction t with
  | zero => exact fun h => hij (Fin.succ_injective _ h)
  | succ t ih =>
    refine dmRun_edge_stays (w := W.world S k hk) (ih fun s hs => h s (by omega)) ?_
    rintro ⟨x, hne, he⟩
    have hs := (pos_step (W := W) (S := S) (hk := hk) (a := a) (t := t) x).resolve_left
      (fun h => hne h.symm)
    rw [h t (by omega)] at hs
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2] at hs; exact absurd (adj_dark hs) (Fin.succ_ne_zero _)
    · rw [← h1, ← h2] at hs; exact absurd (adj_dark hs) (Fin.succ_ne_zero _)

theorem nodes_mono (h : DMSource a (W.world S k hk)) {s : ℕ} (hs : t ≤ s)
    (h0 : (dmRun a (W.world S k hk) t).nodes = ∅) : (dmRun a (W.world S k hk) s).nodes = ∅ := by
  induction s, hs using Nat.le_induction with
  | base => exact h0
  | succ s _ ih => exact Set.subset_eq_empty (h.1 s).1 ih

/-! ### Every rim node is guarded in every two consecutive rounds -/

/-- The wiring with the rim in its natural order. -/
def plain (f : Fin (m + 3) → Bool) : Wiring m := ⟨Equiv.refl _, f⟩

variable (m) in
/-- The star: the whole rim missing for ever. -/
noncomputable abbrev star (k : ℕ) (hk : 1 ≤ k) : DMWorld :=
  (plain fun _ : Fin (m + 3) => false).world (fun _ => ∅) k hk

/-- With at most `m + 3` agents, some rim node other than `u` holds at most one agent. -/
theorem exists_single (hkm : k ≤ m + 3) (pos : Fin k → Fin (m + 4)) (u : Fin (m + 3)) :
    ∃ v, v ≠ u ∧ ∀ x y, pos x = v.succ → pos y = v.succ → x = y := by
  by_contra hcon
  push Not at hcon
  choose! x y hx hy hxy using hcon
  let g : {v // v ≠ u} × Bool → Fin k := fun p => 
    if p.2 then x p.1.1 p.1.2 else y p.1.1 p.1.2
  have hg : ∀ p, pos (g p) = p.1.1.succ := by
    rintro ⟨⟨v, hv⟩, b⟩
    cases b
    · exact hy v hv
    · exact hx v hv
  have hinj : Function.Injective g := by
    intro p q h
    have h1 : p.1 = q.1 := Subtype.ext (Fin.succ_injective _ (by rw [← hg, ← hg, h]))
    obtain ⟨⟨v, hv⟩, b⟩ := p
    obtain ⟨v', b'⟩ := q
    simp only at h1
    subst h1
    cases b <;> cases b'
    · rfl
    · exact absurd h.symm (hxy v hv)
    · exact absurd h (hxy v hv)
    · rfl
  have hc := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_subtype_eq] at hc
  omega

theorem guard_window (hkm : k ≤ m + 3)
    (hall : ∀ (W : Wiring m) S, DMSource a (W.world S k hk))
    (h0 : (dmRun a (star m k hk) t).nodes = ∅) (u : Fin (m + 3)) :
    (∃ x : Fin k, (dmRun a (star m k hk) t).pos x = u.succ) ∨
      ∃ x : Fin k, (dmRun a (star m k hk) (t + 1)).pos x = u.succ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hu, hu'⟩ := hcon
  obtain ⟨v, hvu, hv⟩ := exists_single hkm (dmRun a (star m k hk) t).pos u
  set X : DMConf k (m + 4) := dmRun a (star m k hk) t with hX
  let R : Equiv.Perm (Fin (m + 3)) := Equiv.swap (u + 1) v
  have hRu : R u = u := Equiv.swap_apply_of_ne_of_ne (by simp) hvu.symm
  let V : Bool → Wiring m := fun b => ⟨R, fun _ => b⟩
  have hnext : ∀ b, (V b).next u true = v := by
    intro b
    change R.symm (R u + 1) = v
    rw [hRu]; exact Equiv.swap_apply_left _ _
  have hback : ∀ b, (V b).next v false = u := by
    intro b
    have := (V b).next_back u true
    rwa [hnext] at this
  let S : ℕ → Set (Fin (m + 3)) := fun s => if s = t then {v} else ∅
  have hSt : S t = {v} := ite_eq_left rfl
  have hS : ∀ s < t, S s = ∅ := fun s hs => ite_eq_right (by omega)
  have hrun : ∀ b, (dmRun a ((V b).world S k hk) t : DMConf k (m + 4)) = X := fun b =>
    run_prefix hS fun _ _ => rfl
  have hE : ∀ i j : Fin (m + 3), i ≠ j → s(i.succ, j.succ) ∈ X.edges := fun i j hij =>
    rim_dirty (W := plain fun _ => false) (fun _ _ => rfl) i j hij
  have hdec : ∀ b x, X.pos x = v.succ → dmDecide a ((V b).world S k hk) t X x =
      dmDecide a ((V false).world S k hk) t X x := fun b x hx =>
    decide_lit X x hx (hSt ▸ rfl) (hSt ▸ rfl) hE
  -- the ports of `v` are numbered so that its agent does not go to `u`
  obtain ⟨b, hb⟩ : ∃ b, ∀ x, X.pos x = v.succ → ∀ p,
      (dmDecide a ((V false).world S k hk) t X x).2 = some p → (V b).sgn v p = true := by
    by_cases hx : ∃ x, X.pos x = v.succ
    · obtain ⟨x, hx⟩ := hx
      refine ⟨!((dmDecide a ((V false).world S k hk) t X x).2 == some 1), fun y hy p hp => ?_⟩
      obtain rfl := hv x y hx hy
      rw [hp]
      change ((p == 1) ^^ !(some p == some 1)) = true
      by_cases h1 : p = 1 <;> simp [h1]
    · exact ⟨false, fun x hx' => absurd ⟨x, hx'⟩ hx⟩
  have hw := hrun b
  have hstep : ∀ x : Fin k, (dmRun a ((V b).world S k hk) (t + 1)).pos x =
      (dmMove ((V b).world S k hk) t (X.pos x) (X.entry x)
        (dmDecide a ((V b).world S k hk) t X x).2).1 := by
    intro x; rw [← hw]; rfl
  have hempty : ∀ x : Fin k, (dmRun a ((V b).world S k hk) (t + 1)).pos x ≠ u.succ := by
    intro x hx
    rcases Fin.eq_zero_or_eq_succ (X.pos x) with h1 | ⟨i, h1⟩
    · apply hu' x
      rw [hstep, h1, decide_hub (W' := plain fun _ => false) (S' := fun _ => ∅) X x h1,
        move_hub (W' := plain fun _ => false) (S' := fun _ => ∅)] at hx
      rw [← hx]
      change (dmMove (star m k hk) t (X.pos x) (X.entry x) _).1 = _
      rw [h1]
    · have hiu : i ≠ u := fun h => hu x (h ▸ h1)
      by_cases hiv : i = v
      · subst hiv
        rw [hstep, h1, hdec b x h1] at hx
        rcases rim_move (W := V b) (S := S) (hk := hk) (t := t) i (hSt ▸ rfl) (X.entry x)
          (dmDecide a ((V false).world S k hk) t X x).2 with h2 | h2 | ⟨p, -, h2, h3⟩
        · exact hiu (Fin.succ_injective _ (h2.1.symm.trans hx))
        · exact Fin.succ_ne_zero _ (hx.symm.trans h2.1)
        · have h4 := Fin.succ_injective _ (h3.symm.trans hx)
          rw [hb x h1 p h2, ← hback b] at h4
          exact (V b).next_ne_next i h4
      · have hs := pos_step (W := V b) (S := S) (hk := hk) (a := a) (t := t) x
        have hw' : (dmRun a ((V b).world S k hk) t).pos x = i.succ := by rw [← h1, ← hw]
        rw [hx, hw', hSt] at hs
        rcases hs with hs | hs
        · exact hiu (Fin.succ_injective _ hs.symm)
        · obtain ⟨_, -, h3 | h3⟩ := adj_rim.mp hs
          · exact hiv h3
          · exact hvu h3.symm
  have hd : u.succ ∈ (dmRun a ((V b).world S k hk) (t + 1)).nodes := by
    refine dmRun_dirty_of_edge (w := (V b).world S k hk) (v := v.succ) ?_ ?_ ?_ hempty
    · have := hE u v hvu.symm
      rw [← hw] at this; exact this
    · exact adj_rim.mpr ⟨true, (hnext b).symm, Or.inr (hSt ▸ rfl)⟩
    · rintro ⟨x, -, he⟩
      rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, -⟩
      · refine hu x ?_
        rw [h1, ← hw]
      · exact hempty x h1.symm
  have h1 := (hall (V b) S).1 t |>.1 hd
  have h2 : u.succ ∈ X.nodes := by rw [← hw]; exact h1
  rw [h0] at h2; exact h2

/-! ### The whole rim comes back -/

/-- The rim is missing before round `T` and complete from then on. -/
def lit (T : ℕ) : ℕ → Set (Fin (m + 3)) := fun t => if T ≤ t then Set.univ else ∅

/-- With the whole rim present and contaminated and one agent for each rim node, nobody leaves
its node: the adversary would number the rim ports so that nobody replaces it. -/
theorem lit_step (hall : ∀ (W : Wiring m) S, DMSource a (W.world S k hk)) {T : ℕ} (hT : T ≤ t)
    {X : DMConf k (m + 4)}
    (hX : ∀ f, (dmRun a ((plain f).world (lit T) k hk) t : DMConf k (m + 4)) = X)
    (hN : X.nodes = ∅) (hE : ∀ i j : Fin (m + 3), i ≠ j → s(i.succ, j.succ) ∈ X.edges)
    {c : Fin k → Fin (m + 3)} (hc : Function.Bijective c)
    (hpos : ∀ x : Fin k, X.pos x = (c x).succ ∨ (X.pos x = 0 ∧
      ∀ f, (dmRun a ((plain f).world (lit T) k hk) (t + 1)).pos x = (c x).succ)) :
    ∃ Y : DMConf k (m + 4),
      (∀ f, (dmRun a ((plain f).world (lit T) k hk) (t + 1) : DMConf k (m + 4)) = Y) ∧
      Y.nodes = ∅ ∧ (∀ i j : Fin (m + 3), i ≠ j → s(i.succ, j.succ) ∈ Y.edges) ∧
      ∀ x, Y.pos x = (c x).succ := by
  have hlit : (lit T t : Set (Fin (m + 3))) = Set.univ := ite_eq_left hT
  have hin : ∀ i : Fin (m + 3), i ∈ lit T t := fun i => hlit ▸ trivial
  let f0 : Fin (m + 3) → Bool := fun _ => false
  let dec : Fin k → Option ℕ := fun x => (dmDecide a ((plain f0).world (lit T) k hk) t X x).2
  have hdec : ∀ f x, dmDecide a ((plain f).world (lit T) k hk) t X x =
      dmDecide a ((plain f0).world (lit T) k hk) t X x := by
    intro f x
    rcases Fin.eq_zero_or_eq_succ (X.pos x) with h | ⟨i, h⟩
    · exact decide_hub X x h
    · exact decide_lit X x h (hin i) (hin i) hE
  have hstep : ∀ f (x : Fin k), (dmRun a ((plain f).world (lit T) k hk) (t + 1)).pos x =
      (dmMove ((plain f).world (lit T) k hk) t (X.pos x) (X.entry x) (dec x)).1 := by
    intro f x
    change _ = (dmMove ((plain f).world (lit T) k hk) t (X.pos x) (X.entry x)
      (dmDecide a ((plain f0).world (lit T) k hk) t X x).2).1
    rw [← hdec f, ← hX f]; rfl
  have hnodes : ∀ f, (dmRun a ((plain f).world (lit T) k hk) (t + 1)).nodes = ∅ := fun f =>
    nodes_mono (hall _ _) (Nat.le_succ t) (by rw [← hN, ← hX f])
  have hstay : ∀ f (x : Fin k),
      (dmRun a ((plain f).world (lit T) k hk) (t + 1)).pos x = (c x).succ := by
    intro f x
    rcases hpos x with hx | hx
    swap
    · exact hx.2 f
    by_contra hleave
    -- the port numbers that keep the others away from `c x`
    have hg : ∀ j, ∃ b : Bool, ∀ y, c y = j → ∀ p, dec y = some p →
        (plain f0).next j ((p == 1) ^^ b) ≠ c x := by
      intro j
      obtain ⟨y, rfl⟩ := hc.2 j
      obtain ⟨s, hs⟩ : ∃ s, (plain f0).next (c y) s ≠ c x := by
        by_contra h
        push Not at h
        exact (plain f0).next_ne_next (c y) ((h true).trans (h false).symm)
      cases hd : dec y with
      | none =>
        refine ⟨false, fun y' hy' p hp => ?_⟩
        rw [hc.1 hy', hd] at hp; cases hp
      | some p =>
        refine ⟨(p == 1) ^^ s, fun y' hy' p' hp' => ?_⟩
        rw [hc.1 hy', hd] at hp'
        cases hp'
        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]; exact hs
    choose g hg using hg
    have hempty : ∀ y : Fin k,
        (dmRun a ((plain g).world (lit T) k hk) (t + 1)).pos y ≠ (c x).succ := by
      intro y hy
      rcases hpos y with hy1 | hy1
      · rw [hstep, hy1] at hy
        by_cases hyx : y = x
        · subst hyx
          rw [hstep, hy1] at hleave
          rcases rim_move (W := plain g) (S := lit T) (hk := hk) (t := t) (c y) (hin _) (X.entry y)
            (dec y) with h2 | h2 | ⟨p, -, h2, h3⟩
          · rcases rim_move (W := plain f) (S := lit T) (hk := hk) (t := t) (c y) (hin _)
              (X.entry y) (dec y) with h4 | h4 | ⟨p, hp, h4, -⟩
            · exact hleave h4.1
            · exact h2.2 0 (by omega) h4.2
            · exact h2.2 p (by omega) h4
          · exact Fin.succ_ne_zero _ (hy.symm.trans h2.1)
          · exact (plain g).next_ne _ _ (Fin.succ_injective _ (h3.symm.trans hy))
        · rcases rim_move (W := plain g) (S := lit T) (hk := hk) (t := t) (c y) (hin _) (X.entry y)
            (dec y) with h2 | h2 | ⟨p, -, h2, h3⟩
          · exact hyx (hc.1 (Fin.succ_injective _ (h2.1.symm.trans hy)))
          · exact Fin.succ_ne_zero _ (hy.symm.trans h2.1)
          · exact hg (c y) y rfl p h2 (Fin.succ_injective _ (h3.symm.trans hy))
      · have h2 := hc.1 (Fin.succ_injective _ ((hy1.2 g).symm.trans hy))
        subst h2
        exact Fin.succ_ne_zero _ (hx.symm.trans hy1.1)
    obtain ⟨s, hs⟩ : ∃ s, ((plain g).next (c x) s).succ ≠
        (dmRun a ((plain g).world (lit T) k hk) (t + 1)).pos x := by
      by_contra h
      push Not at h
      exact (plain g).next_ne_next (c x) (Fin.succ_injective _ ((h true).trans (h false).symm))
    have hd : (c x).succ ∈ (dmRun a ((plain g).world (lit T) k hk) (t + 1)).nodes := by
      refine dmRun_dirty_of_edge (w := (plain g).world (lit T) k hk)
        (v := ((plain g).next (c x) s).succ) ?_ ?_ ?_ hempty
      · have := hE (c x) _ ((plain g).next_ne (c x) s).symm
        rw [← hX g] at this; exact this
      · exact adj_rim.mpr ⟨s, rfl, Or.inl (hin _)⟩
      · rintro ⟨y, -, he⟩
        rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, -⟩
        · have h3 : X.pos y = (c x).succ := by rw [h1, ← hX g]
          rcases hpos y with h4 | h4
          · obtain rfl := hc.1 (Fin.succ_injective _ (h4.symm.trans h3))
            exact hs h2
          · exact Fin.succ_ne_zero _ (h3.symm.trans h4.1)
        · exact hempty y h1.symm
    rw [hnodes g] at hd; exact hd
  refine ⟨dmRun a ((plain f0).world (lit T) k hk) (t + 1), fun f => ?_, hnodes f0, ?_, hstay f0⟩
  · refine step_congr (hX f) (hX f0) rfl (hdec f) fun x => ?_
    rcases hpos x with hx | hx
    · have h1 := hstay f x
      have h2 := hstay f0 x
      rw [hstep, ← hx] at h1 h2
      exact (dmMove_stay (w := (plain f).world (lit T) k hk) h1).trans
        (dmMove_stay (w := (plain f0).world (lit T) k hk) h2).symm
    · rw [hx.1]; exact move_hub _ _
  · intro i j hij
    refine dmRun_edge_stays (w := (plain f0).world (lit T) k hk) ?_ ?_
    · have := hE i j hij
      rw [← hX f0] at this; exact this
    · rintro ⟨y, hne, he⟩
      have h1 : (dmRun a ((plain f0).world (lit T) k hk) t).pos y = X.pos y := by rw [← hX f0]
      rcases hpos y with h4 | h4
      · exact hne (h1.trans (h4.trans (hstay f0 y).symm))
      · rw [h1, h4.1] at he
        rcases Sym2.eq_iff.mp he with ⟨h5, -⟩ | ⟨-, h5⟩
        · exact Fin.succ_ne_zero _ h5
        · exact Fin.succ_ne_zero _ h5

/-- **At most `n - 1` agents fail on some wheel** with `n = m + 4` nodes. -/
theorem wheel_lower (hk : 1 ≤ k) (hkm : k ≤ m + 3) (a : DMAlgo) :
    ∃ (W : Wiring m) (S : ℕ → Set (Fin (m + 3))), ¬ DMSource a (W.world S k hk) := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ (W : Wiring m) S, DMSource a (W.world S k hk) := hcon
  obtain ⟨T, hT, -⟩ := (hall (plain fun _ => false) fun _ => ∅).2
  have h0 : (dmRun a (star m k hk) T).nodes = ∅ := hT
  -- one agent for each rim node
  have hw := guard_window hkm hall h0
  have hw' : ∀ u : Fin (m + 3), ∃ x : Fin k, (dmRun a (star m k hk) T).pos x = u.succ ∨
      (dmRun a (star m k hk) (T + 1)).pos x = u.succ := by
    intro u
    rcases hw u with ⟨x, h⟩ | ⟨x, h⟩
    · exact ⟨x, Or.inl h⟩
    · exact ⟨x, Or.inr h⟩
  have huniq : ∀ (x : Fin k) (i j : Fin (m + 3)), (dmRun a (star m k hk) T).pos x = i.succ →
      (dmRun a (star m k hk) (T + 1)).pos x = j.succ → i = j := by
    intro x i j hi hj
    have hs := pos_step (m := m) (W := plain fun _ => false) (S := fun _ => ∅) (hk := hk)
      (a := a) (t := T) x
    rw [hi, hj] at hs
    rcases hs with hs | hs
    · exact (Fin.succ_injective _ hs).symm
    · exact absurd (adj_dark hs) (Fin.succ_ne_zero _)
  choose d hd using hw'
  have hdinj : Function.Injective d := by
    intro i j hij
    have hi := hd i
    have hj := hd j
    rw [← hij] at hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact Fin.succ_injective _ (hi.symm.trans hj)
    · exact huniq _ _ _ hi hj
    · exact (huniq _ _ _ hj hi).symm
    · exact Fin.succ_injective _ (hi.symm.trans hj)
  have hdbij : Function.Bijective d := by
    refine (Fintype.bijective_iff_injective_and_card d).mpr ⟨hdinj, ?_⟩
    have := Fintype.card_le_of_injective d hdinj
    simp only [Fintype.card_fin] at this ⊢; omega
  let e := Equiv.ofBijective d hdbij
  have hed : ∀ x, d (e.symm x) = x := fun x => e.apply_symm_apply x
  have hprefix : ∀ f, (dmRun a ((plain f).world (lit T) k hk) T : DMConf k (m + 4)) =
      dmRun a (star m k hk) T := fun f =>
    run_prefix (fun s hs => ite_eq_right (by omega)) fun _ _ => rfl
  have hfirst : ∀ x : Fin k, (dmRun a (star m k hk) T).pos x = (e.symm x).succ ∨
      ((dmRun a (star m k hk) T).pos x = 0 ∧ ∀ f,
        (dmRun a ((plain f).world (lit T) k hk) (T + 1)).pos x = (e.symm x).succ) := by
    intro x
    have hx := hd (e.symm x)
    rw [hed] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · rcases Fin.eq_zero_or_eq_succ ((dmRun a (star m k hk) T).pos x) with h1 | ⟨i, h1⟩
      · refine Or.inr ⟨h1, fun f => ?_⟩
        rw [← hx]
        have h2 : (dmRun a ((plain f).world (lit T) k hk) (T + 1)).pos x =
            (dmMove ((plain f).world (lit T) k hk) T ((dmRun a (star m k hk) T).pos x)
              ((dmRun a (star m k hk) T).entry x)
              (dmDecide a ((plain f).world (lit T) k hk) T (dmRun a (star m k hk) T) x).2).1 := by
          rw [← hprefix f]; rfl
        have h3 : (dmRun a (star m k hk) (T + 1)).pos x =
            (dmMove (star m k hk) T ((dmRun a (star m k hk) T).pos x)
              ((dmRun a (star m k hk) T).entry x)
              (dmDecide a (star m k hk) T (dmRun a (star m k hk) T) x).2).1 := rfl
        rw [h2, h3, h1, decide_hub (W' := plain fun _ => false) (S' := fun _ => ∅) _ x h1,
          move_hub (W' := plain fun _ => false) (S' := fun _ => ∅)]
      · left; rw [h1, huniq x _ _ h1 hx]
  -- from round `T` on nobody moves and the rim stays contaminated
  have key : ∀ s, ∃ Y : DMConf k (m + 4),
      (∀ f, (dmRun a ((plain f).world (lit T) k hk) (T + s + 1) : DMConf k (m + 4)) = Y) ∧
      Y.nodes = ∅ ∧ (∀ i j : Fin (m + 3), i ≠ j → s(i.succ, j.succ) ∈ Y.edges) ∧
      ∀ x, Y.pos x = (e.symm x).succ := by
    intro s
    induction s with
    | zero =>
      exact lit_step hall le_rfl hprefix h0
        (fun i j hij => rim_dirty (W := plain fun _ => false) (fun _ _ => rfl) i j hij)
        e.symm.bijective hfirst
    | succ s ih =>
      obtain ⟨Y, h1, h2, h3, h4⟩ := ih
      exact lit_step hall (by omega) h1 h2 h3 e.symm.bijective fun x => Or.inl (h4 x)
  let i0 : Fin (m + 3) := 0
  let f0 : Fin (m + 3) → Bool := fun _ => false
  let j0 := (plain f0).next i0 true
  have hij : i0 ≠ j0 := ((plain f0).next_ne i0 true).symm
  have hdirty : ∀ t, s(i0.succ, j0.succ) ∈ (dmRun a ((plain f0).world (lit T) k hk) t).edges := by
    intro t
    rcases Nat.lt_or_ge T t with h | h
    · obtain ⟨Y, h1, -, h3, -⟩ := key (t - T - 1)
      have h4 := h1 f0
      rw [show T + (t - T - 1) + 1 = t by omega] at h4
      have h5 := h3 i0 j0 hij
      rw [← h4] at h5; exact h5
    · exact rim_dirty (W := plain f0) (fun s hs => ite_eq_right (by omega)) i0 j0 hij
  obtain ⟨T', -, hT'⟩ := (hall (plain f0) (lit T)).2
  refine hT' s(i0.succ, j0.succ) (fun N => ⟨max N T, le_max_left _ _, ?_⟩) (hdirty T')
  have hl : (lit T (max N T) : Set (Fin (m + 3))) = Set.univ := ite_eq_left (le_max_right N T)
  exact adj_rim.mpr ⟨true, rfl, Or.inl (hl ▸ Set.mem_univ i0)⟩

end Wiring

/-! ### Theorem 2 of the source and the rows -/

/-- **[Bar2026Monotone], Theorem 2 (p.7) and Corollary 1 (p.8)**, for every `n ≥ 4` and every team
of at most `n - 1 = m - n + 1` agents, with the port numbers chosen by the adversary: every
algorithm fails on some dynamic wheel with `n` nodes from the hub. -/
theorem barTheorem2 (n : ℕ) (hn : 4 ≤ n) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n - 1) (a : DMAlgo) :
    ∃ w : DMWorld, w.inst.n = n ∧ IsWheelFromHub w ∧ instanceEdges w.inst = 2 * (n - 1) ∧
      w.inst.team = k ∧ ¬ DMSource a w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  obtain ⟨W, S, h⟩ := Wiring.wheel_lower (m := m) hk (by omega) a
  exact ⟨W.world S k hk, rfl, W.world_wheel S k hk, W.world_edges S k hk, rfl, h⟩

/-- **Row 1 for every `n`** (the source's quantifiers): for every `n > 4`, no algorithm solves all
`n`-node wheels from the hub with at most `n - 1` agents. -/
theorem lb_wheel_every_n (n : ℕ) (hn : 4 < n) :
    QuestionOnT model_dynamic_monotone (fun w : DMWorld => w.inst.n = n ∧ IsWheelFromHub w)
      (Bound.atMost fun _ => n - 1) Bound.finite Bound.finite Bound.finite := by
  rintro ⟨a, C, H⟩
  obtain ⟨w, hw, hwh, -, hk, hs⟩ := barTheorem2 n (by omega) (n - 1) (by omega) le_rfl a
  exact hs (dmSolves_source (H.2.2.2.2 w ⟨⟨trivial, hk.le⟩, hw, hwh⟩))

/-- **Row 1** as stated for every `n > 4` ([Bar2026Monotone], Theorem 2 and Corollary 1): no
algorithm solves all admitted instances with `n` nodes whose team is at most `m - n + 1`.  The
failing instance is the `n`-node wheel from the hub, where `m - n + 1 = n - 1`. -/
theorem lb_Bar2026Monotone_1 :
    Claims.decontamination.obligation_lb_Bar2026Monotone_dynamic_monotone_1 model_dynamic_monotone
      model_dynamic_monotone_assumptions := by
  rintro n hn4 ⟨a, C, H⟩
  obtain ⟨w, hn, -, he, hk, hs⟩ := barTheorem2 n (by omega) (n - 1) (by omega) le_rfl a
  refine hs (dmSolves_source (H.2.2.2.2 w ⟨?_, hn⟩))
  simp only [Covers, Bound.teamIn, model_dynamic_monotone, hn, hk, he]
  constructor
  · trivial
  · omega

end MobilityMatters.Survey.Decontamination.DynamicMonotoneModel
