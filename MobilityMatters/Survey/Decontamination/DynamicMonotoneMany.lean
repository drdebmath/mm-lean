module

public import MobilityMatters.Survey.Decontamination.DynamicMonotoneModel
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Theorem 1 of [Bar2026Monotone]: some graph needs `n - 1` agents, for every `n`

Hub task #7368.  Model: `DynamicMonotoneModel.lean` (`model_dynamic_monotone`).

Theorem 1 (p. 6): "There exists a graph G with n nodes, and maximum degree n/2, on which no
deterministic algorithm can solve network decontamination monotonically with n-2 initially co-located
agents, in the finite edge reappearance model of dynamicity, where n > 4."

**Result.**  Without the words "and maximum degree n/2" the theorem holds for every `n ≥ 3`: the graph
is the complete graph `K_n`, which has maximum degree `n - 1`, so **the degree condition is not met**.
With them it is false for every `n ≥ 10` in the reading below.

| source | Lean name | status |
|---|---|---|
| Theorem 1, p. 6, for one `n` and a condition on the graph (`Site`, in `DynamicMonotoneModel.lean`) | `LowerAt` | DEFINED |
| Theorem 1 without the degree condition, for every `n > 4` (survey row 0, booked in `DynamicMonotoneRows.lean`) | `Row0`, `row0` | PROVED |
| the same as a `QuestionOnT`, with the ports and the home chosen after the program | `Row0Question`, `row0Question` | PROVED |
| the graph is `K_n`, every `n ≥ 3` (ours) | `lowerAt_complete` | PROVED |
| on `K_n` with no edge ever missing, at most `n - 2` agents fail for all ports, homes and identifiers (ours) | `complete_fails` | PROVED |
| Theorem 1 with maximum degree `n/2`, as printed: false for `n ≥ 10` | `not_lowerAt_halfDegree` | PROVED (ports and home fixed before the program) |
| the same with all degrees at most `n/2` | `not_lowerAt_half` | PROVED (same reading) |
| at least `n - 2` agents clean every connected graph with `n ≥ 10` nodes and degrees at most `n/2` (ours) | `half_degree_solved` | PROVED (hypotheses: `FTEA`; the program knows graph, ports and home) |
| at least `n + 1` agents clean every connected graph with `n ≥ 2` nodes (ours, a witness that solvers exist) | `all_solved` | PROVED (same hypotheses) |
| maximum degree `n/2` with port numbers, or the home, chosen after the program (deviation D1 of the model) | none | NOT STATED; OPEN here |
| maximum degree `n/2` for `5 ≤ n ≤ 9` | none | NOT FORMALISED; see the search below |

**The reading.**  The order in `LowerAt` is: `n`; the graph with its port numbers and its home; the
team; the program; the identifiers and the schedule.  The source's graph is "port-labeled"
(Definition 5, p. 5) and its algorithm is any deterministic one, so a program made for one graph
counts.  Its agents "do not have any knowledge about any graph parameters" (p. 4); a lower bound for
programs that know the graph is stronger, and `row0` is of this kind.  The refutation needs this
knowledge: it says nothing about one program for all graphs, nor about port numbers chosen after the
program.  For odd `n` no degree equals `n/2`, and `HalfDegree` is empty; `not_lowerAt_half` covers
`n/2` rounded down, not rounded up.

**Proof for `K_n`** (`complete_fails`).  Take the first round after which all nodes have been visited,
and let `U` be the nodes not visited before it.  Every node outside `U` was guarded, since its edges to
`U` were contaminated, so `|U| ≥ 2`.  After the round two nodes are empty.  Both were visited before,
and all their edges are crossed, so in this round each of them sent an agent to every node of `U`.
Counting these agents and the guards of the other nodes gives at least `n` agents.

**Proof of the refutation.**  A leader walks with all agents that are not needed as guards.  If at
most `k - 2` visited nodes have a neighbour that is not visited, the team can also hold one more node
(`extend`).  On a graph with degrees at most `n/2` complete the home first, then a second node at
distance at most 2 such that two nodes remain not visited; it exists by counting the edges between the
neighbours of the home and the other nodes (`second_node`, which needs `n ≥ 10`).  Then any order works
(`grow_half`).  `scriptAlgo` turns such a plan into a program that waits for missing edges.

**Search** (a program outside Lean, not a proof; no agent model beyond the rules above).
* `n = 4, 5, 6`, all 6, 21 and 112 connected graphs, nothing missing, central control of all agents,
  every home: `K_n` is the only graph on which `n - 2` agents fail.  So for `n = 6` no graph of
  maximum degree 3 needs 5 agents on the static graph with known ports.  With missing edges, the
  order of `grow_half` exists from every home for 0 of the 6, 2 of the 21 and 53 of the 112 graphs; the other
  graphs that are clean in the static case are undecided.
* `n = 7` with maximum degree 3 and `n = 8` with maximum degree 4: that order exists for `n - 2`
  agents on every connected graph and from every home, so `solves_of_growth` applies there too.
* `n = 9` was not searched.
-/

namespace MobilityMatters.Survey.Decontamination.DynamicMonotoneMany

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Decontamination
open MobilityMatters.Survey.Decontamination.DynamicMonotoneModel
open Relation (ReflTransGen)

/-! ### The statements -/

/-- **The exact form of Theorem 1 at the model**, for one `n` and a condition `Q` on the graph:
there is a graph with port numbers and a home, such that for every team of at most `n - 2`
agents and every program there are identifiers and a schedule with finite edge reappearance on
which the program fails.  The order is: `n`, graph, team, program, schedule. -/
def LowerAt (n : ℕ) (Q : Site n → Prop) : Prop :=
  ∃ S : Site n, Q S ∧ ∀ (k : ℕ) (hk : 1 ≤ k), k ≤ n - 2 → ∀ a : model_dynamic_monotone.Algo,
    ∃ w : DMWorld, (∃ lab, w.inst = S.inst k hk lab) ∧ FTEA w ∧
      ¬ model_dynamic_monotone.Solves a w

/-- The largest degree is `n / 2`, as printed in Theorem 1. -/
def HalfDegree {n : ℕ} (S : Site n) : Prop := 2 * Finset.univ.sup S.G.degree = n

/-! ### The complete graph needs `n - 1` agents -/

section Complete

variable {a : DMAlgo} {w : DMWorld}

/-- An edge never crossed is contaminated. -/
theorem edge_dirty {t : ℕ} {e : Sym2 (Fin w.inst.n)} (hd : ¬ e.IsDiag) (h : ¬ DMHist a w t e) :
    e ∈ (dmRun a w t).edges := by
  induction t with
  | zero => exact hd
  | succ t ih =>
    rw [dmHist_succ, not_or] at h
    exact dmRun_edge_stays (ih h.1) h.2

/-- In a monotone run on the static complete graph, an empty visited node has crossed all its
edges. -/
theorem empty_crossed (hr : ∀ t, w.round t = ⊤) (hm : DynMonotone (dmDyn a w)) {t : ℕ}
    {v u : Fin w.inst.n} (hvu : v ≠ u) (hv : DMVisited a w (t + 1) v)
    (he : ∀ i, (dmRun a w (t + 1)).pos i ≠ v) : DMHist a w (t + 1) s(v, u) := by
  by_contra h
  have h' := h
  rw [dmHist_succ, not_or] at h'
  have hdirty := dmRun_dirty_of_edge (edge_dirty (by simpa using hvu) h'.1)
    (by rw [hr]; exact hvu) h'.2 he
  obtain ⟨s, hs, i, rfl⟩ := hv
  exact dm_visited_clean hm hs i hdirty

/-- **At most `n - 2` agents fail on the static complete graph with `n ≥ 3` nodes**, for all port
numbers, homes and identifiers. -/
theorem complete_fails (hr : ∀ t, w.round t = ⊤) (hn : 3 ≤ w.inst.n)
    (hk : w.inst.team ≤ w.inst.n - 2) : ¬ DMSource a w := by
  classical
  rintro ⟨hm, T, hT, -⟩
  have small : ∀ g : Fin w.inst.team → Fin w.inst.n, ¬ Function.Surjective g := by
    intro g hg
    have := Fintype.card_le_of_surjective g hg
    simp only [Fintype.card_fin] at this
    omega
  have hex : ∃ t, ∀ v, DMVisited a w t v := by
    refine ⟨T, fun v => dm_clean_visited ?_⟩
    rw [show (dmRun a w T).nodes = ∅ from hT]; exact Set.notMem_empty v
  have hfind := Nat.find_spec hex
  have hmin := fun s => Nat.find_min hex (m := s)
  rcases ht : Nat.find hex with _ | t
  · rw [ht] at hfind
    refine small (dmRun a w 0).pos fun v => ?_
    obtain ⟨s, hs, i, hi⟩ := hfind v
    obtain rfl : s = 0 := by omega
    exact ⟨i, hi⟩
  rw [ht] at hfind
  have hU := hmin t (by omega)
  push Not at hU
  obtain ⟨u1, hu1⟩ := hU
  -- every visited node is occupied in round `t`
  have occ : ∀ v, DMVisited a w t v → ∃ i, (dmRun a w t).pos i = v := by
    intro v hv
    by_contra hno
    push Not at hno
    cases t with
    | zero =>
      obtain ⟨s, hs, i, hi⟩ := hv
      obtain rfl : s = 0 := by omega
      exact hno i hi
    | succ t =>
      have hne : v ≠ u1 := fun h => hu1 (h ▸ hv)
      have h1 := empty_crossed hr hm hne hv hno
      rw [Sym2.eq_swap] at h1
      exact hu1 h1.visited
  -- two nodes are not visited by round `t`
  obtain ⟨u2, hu2, hu12⟩ : ∃ u2, ¬ DMVisited a w t u2 ∧ u2 ≠ u1 := by
    by_contra hno
    push Not at hno
    have hc : (Finset.univ.erase u1).card ≤
        (Finset.univ.image fun i => (dmRun a w t).pos i).card := by
      refine Finset.card_le_card fun v hv => ?_
      have hv1 : v ≠ u1 := (Finset.mem_erase.mp hv).1
      obtain ⟨i, hi⟩ := occ v (by by_contra h; exact hv1 (hno v h))
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    have h2 := Finset.card_image_le (s := Finset.univ) (f := fun i => (dmRun a w t).pos i)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at hc
    simp only [Finset.card_univ, Fintype.card_fin] at hc h2
    omega
  -- two nodes are empty in round `t + 1`
  obtain ⟨v1, v2, h12, hv1, hv2⟩ : ∃ v1 v2, v1 ≠ v2 ∧ (∀ i, (dmRun a w (t + 1)).pos i ≠ v1) ∧
      ∀ i, (dmRun a w (t + 1)).pos i ≠ v2 := by
    have h2 := Finset.card_image_le (s := Finset.univ) (f := fun i => (dmRun a w (t + 1)).pos i)
    have h3 := Finset.card_compl (Finset.univ.image fun i => (dmRun a w (t + 1)).pos i)
    simp only [Finset.card_univ, Fintype.card_fin] at h2 h3
    obtain ⟨v1, h1, v2, h2, h⟩ := Finset.one_lt_card.mp
      (show 1 < (Finset.univ.image fun i => (dmRun a w (t + 1)).pos i)ᶜ.card by omega)
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at h1 h2
    exact ⟨v1, v2, h, h1, h2⟩
  -- from each of them an agent goes to every node not visited by round `t`
  have go : ∀ v, (∀ i, (dmRun a w (t + 1)).pos i ≠ v) → DMVisited a w t v ∧
      ∀ u, ¬ DMVisited a w t u →
        ∃ i, (dmRun a w t).pos i = v ∧ (dmRun a w (t + 1)).pos i = u := by
    intro v hv
    have hvis : DMVisited a w t v := by
      rcases dmVisited_succ.mp (hfind v) with h | ⟨i, hi⟩
      · exact h
      · exact absurd hi (hv i)
    refine ⟨hvis, fun u hu => ?_⟩
    have hne : v ≠ u := fun h => hu (h ▸ hvis)
    rcases dmHist_succ.mp (empty_crossed hr hm hne (hfind v) hv) with h | ⟨i, -, h⟩
    · rw [Sym2.eq_swap] at h; exact absurd h.visited hu
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨i, h1.symm, h2.symm⟩
      · exact absurd ⟨t, le_rfl, i, h2.symm⟩ hu
  obtain ⟨hw1, go1⟩ := go v1 hv1
  obtain ⟨hw2, go2⟩ := go v2 hv2
  refine small (fun i => if (dmRun a w t).pos i = v1 then (dmRun a w (t + 1)).pos i else
    if (dmRun a w t).pos i = v2 ∧ (dmRun a w (t + 1)).pos i = u1 then v1 else
      (dmRun a w t).pos i) fun x => ?_
  by_cases hx : DMVisited a w t x
  · by_cases hx1 : x = v1
    · obtain ⟨i, h1, h2⟩ := go2 u1 hu1
      exact ⟨i, by simp [h1, h2, h12.symm, hx1]⟩
    · by_cases hx2 : x = v2
      · obtain ⟨i, h1, h2⟩ := go2 u2 hu2
        exact ⟨i, by simp [h1, h2, h12.symm, hx2, hu12]⟩
      · obtain ⟨i, hi⟩ := occ x hx
        exact ⟨i, by simp [hi, hx1, hx2]⟩
  · obtain ⟨i, h1, h2⟩ := go1 x hx
    exact ⟨i, by simp [h1, h2]⟩

end Complete

/-- Port numbers for the complete graph: port `p` of `v` leads to the `p`-th other node. -/
theorem complete_site (n : ℕ) (hn : 1 ≤ n) : ∃ S : Site n, S.H = ⊤ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : ∀ (v : Fin (m + 1)) (p : Fin m), ∃ q : Fin m, (v.succAbove p).succAbove q = v :=
    fun v p => Fin.exists_succAbove_eq (Fin.succAbove_ne v p).symm
  choose r hr using h
  exact ⟨{ D := m
           G :=
            { degree := fun _ => m
              degree_le := fun _ => le_rfl
              nbr := fun v p => v.succAbove p
              nbr_inj := fun v p q _ _ hpq h => hpq (Fin.succAbove_right_injective h)
              rev := r
              rev_valid := fun v p _ => (r v p).isLt
              rev_spec := fun v p _ => hr v p }
           H := ⊤
           compat := fun v u => by
            rw [SimpleGraph.top_adj]
            constructor
            · intro h
              obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq h.symm
              exact ⟨p, p.isLt, hp⟩
            · rintro ⟨p, -, rfl⟩; exact (Fin.succAbove_ne v p).symm
           home := 0 }, rfl⟩

/-- `k` agents on the site `S`, with every edge present in every round. -/
noncomputable abbrev Site.static {n : ℕ} (S : Site n) (hc : S.H.Connected) (k : ℕ) (hk : 1 ≤ k) :
    DMWorld where
  inst := S.inst k hk Fin.val
  labels_inj := Fin.val_injective
  rooted _ _ := rfl
  round _ := S.H
  round_le _ := le_rfl
  connected _ := hc

theorem static_fTEA {n : ℕ} (S : Site n) (hc : S.H.Connected) (k : ℕ) (hk : 1 ≤ k) :
    FTEA (S.static hc k hk) := ⟨0, fun _ he t => ⟨t, le_rfl, le_rfl, he⟩⟩

theorem top_connected {n : ℕ} (hn : 3 ≤ n) : (⊤ : SimpleGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact SimpleGraph.connected_top

/-- **Theorem 1 of the source without the condition on the degree**, for every `n ≥ 3`. -/
theorem lowerAt_complete (n : ℕ) (hn : 3 ≤ n) : LowerAt n fun S => S.H = ⊤ := by
  obtain ⟨S, hS⟩ := complete_site n (by omega)
  have hc : S.H.Connected := hS ▸ top_connected hn
  refine ⟨S, hS, fun k hk hkn a => ⟨S.static hc k hk, ⟨_, rfl⟩, static_fTEA S hc k hk, fun h => ?_⟩⟩
  exact complete_fails (w := S.static hc k hk) (fun _ => hS) hn hkn (dmSolves_source h)

theorem lowerAt_mono {n : ℕ} {Q Q' : Site n → Prop} (h : ∀ S, Q S → Q' S) (hl : LowerAt n Q) :
    LowerAt n Q' := by
  obtain ⟨S, hS, h'⟩ := hl; exact ⟨S, h S hS, h'⟩

/-- **Row 0** as restated on 27 Dec 2026: for every `n > 4` some `n`-node graph needs `n - 1` agents. -/
def Row0 : Prop := ∀ n : ℕ, 4 < n → LowerAt n fun _ => True

theorem row0 : Row0 := fun n hn =>
  lowerAt_mono (fun _ _ => trivial) (lowerAt_complete n (by omega))

/-- The same in the shape of the survey rows: for every `n > 4` there is a graph `H` such that, for
every team `k` of at most `n - 2`, no program solves all worlds with footprint `H`, `k` agents and
finite edge reappearance. -/
def Row0Question : Prop := ∀ n : ℕ, 4 < n → ∃ H : SimpleGraph (Fin n), ∀ k, 1 ≤ k → k ≤ n - 2 →
  QuestionOnT model_dynamic_monotone
    (fun w : DMWorld => Nonempty (w.inst.H ≃g H) ∧ FTEA w ∧ w.inst.team = k)
    (Bound.atMost fun w => model_dynamic_monotone.size w - 2) Bound.finite Bound.finite Bound.finite

theorem row0Question : Row0Question := by
  intro n hn
  obtain ⟨S, -, h⟩ := row0 n hn
  refine ⟨S.H, fun k hk hkn => ?_⟩
  rintro ⟨a, C, H⟩
  obtain ⟨w, ⟨lab, hw⟩, hf, hs⟩ := h k hk hkn a
  refine hs (H.2.2.2.2 w ⟨?_, ?_, hf, by rw [hw]⟩)
  · simp only [Covers, Bound.teamIn, model_dynamic_monotone, hw]
    exact ⟨trivial, hkn⟩
  · rw [hw]; exact ⟨SimpleGraph.Iso.refl⟩

/-! ### Plans: one leader moves with a group of agents -/

section Plan

variable {V : Type*} {k : ℕ}

/-- The node of every agent and the edges crossed so far. -/
abbrev PState (V : Type*) (k : ℕ) := (Fin k → V) × Set (Sym2 V)

open Classical in
/-- The agents of `S` go from the node of the leader `l` to `v`. -/
noncomputable def mv (l : Fin k) (X : PState V k) (S : Set (Fin k)) (v : V) : PState V k :=
  (fun x => if x ∈ S then v else X.1 x, insert s(X.1 l, v) X.2)

/-- One step of a plan: the leader and some agents on its node cross one edge; if they leave the
node empty, all its edges have been crossed. -/
def PStep (H : SimpleGraph V) (l : Fin k) (X Y : PState V k) : Prop :=
  ∃ (S : Set (Fin k)) (v : V), l ∈ S ∧ H.Adj (X.1 l) v ∧ (∀ x ∈ S, X.1 x = X.1 l) ∧ Y = mv l X S v ∧
    ((∀ x, X.1 x = X.1 l → x ∈ S) → ∀ u, H.Adj (X.1 l) u → s(X.1 l, u) ∈ Y.2)

theorem mv_in {l : Fin k} {X : PState V k} {S : Set (Fin k)} {v : V} {x : Fin k} (h : x ∈ S) :
    (mv l X S v).1 x = v := by simp [mv, h]

theorem mv_out {l : Fin k} {X : PState V k} {S : Set (Fin k)} {v : V} {x : Fin k} (h : x ∉ S) :
    (mv l X S v).1 x = X.1 x := by simp [mv, h]

theorem mv_old {l : Fin k} {X : PState V k} {S : Set (Fin k)} {v : V} {e : Sym2 V} (h : e ∈ X.2) :
    e ∈ (mv l X S v).2 := Set.mem_insert_of_mem _ h

theorem mv_new {l : Fin k} {X : PState V k} {S : Set (Fin k)} {v : V} :
    s(X.1 l, v) ∈ (mv l X S v).2 := Set.mem_insert _ _

variable [Fintype V]

open Classical in
/-- The nodes of `M` with a neighbour outside `M`. -/
noncomputable def bd (H : SimpleGraph V) (M : Finset V) : Finset V :=
  M.filter fun u => ∃ y, y ∉ M ∧ H.Adj u y

theorem mem_bd {H : SimpleGraph V} {M : Finset V} {u : V} :
    u ∈ bd H M ↔ u ∈ M ∧ ∃ y, y ∉ M ∧ H.Adj u y := by simp [bd]

/-- The nodes of `M` are visited, all edges inside `M` are crossed, and every node of `M` with a
neighbour outside holds an agent other than the leader. -/
structure Held (H : SimpleGraph V) (l : Fin k) (M : Finset V) (X : PState V k) : Prop where
  pos : ∀ x, X.1 x ∈ M
  crossed : ∀ u ∈ M, ∀ v ∈ M, H.Adj u v → s(u, v) ∈ X.2
  guard : ∀ u ∈ bd H M, ∃ x, x ≠ l ∧ X.1 x = u

/-- `u` holds at most one agent, and none if all its neighbours are in `M`. -/
def Tidy (H : SimpleGraph V) (M : Finset V) (X : PState V k) (u : V) : Prop :=
  ∀ x y, X.1 x = u → X.1 y = u → x = y ∧ u ∈ bd H M

/-- `M` is connected. -/
def Conn (H : SimpleGraph V) (M : Finset V) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, ReflTransGen (fun x y => H.Adj x y ∧ y ∈ M) a b

variable {H : SimpleGraph V} {l : Fin k} {M : Finset V} {X : PState V k}

/-- The leader takes along everybody who is not needed as a guard. -/
theorem walk_one (h : Held H l M X) {b : V} (hb : b ∈ M) (hab : H.Adj (X.1 l) b) :
    ∃ Y, PStep H l X Y ∧ Held H l M Y ∧ Y.1 l = b ∧
      ∀ u, u ≠ b → (u = X.1 l ∨ Tidy H M X u) → Tidy H M Y u := by
  by_cases ha : X.1 l ∈ bd H M
  · obtain ⟨g, hgl, hg⟩ := h.guard _ ha
    let S : Set (Fin k) := {x | X.1 x = X.1 l ∧ x ≠ g}
    have hl : l ∈ S := ⟨rfl, hgl.symm⟩
    have hgS : g ∉ S := fun h => h.2 rfl
    refine ⟨mv l X S b, ⟨S, b, hl, hab, fun x hx => hx.1, rfl, fun h' => absurd (h' g hg) hgS⟩,
      ⟨fun x => ?_, fun u hu v hv huv => mv_old (h.crossed u hu v hv huv), fun u hu => ?_⟩,
      mv_in hl, fun u hub hu x y hx hy => ?_⟩
    · by_cases hx : x ∈ S
      · rw [mv_in hx]; exact hb
      · rw [mv_out hx]; exact h.pos x
    · by_cases hua : u = X.1 l
      · exact ⟨g, hgl, by rw [mv_out hgS, hg, hua]⟩
      · obtain ⟨x, hxl, hx⟩ := h.guard u hu
        exact ⟨x, hxl, by rw [mv_out fun h' => hua (hx ▸ h'.1), hx]⟩
    · have key : ∀ z, (mv l X S b).1 z = u → z ∉ S ∧ X.1 z = u := by
        intro z hz
        have hzS : z ∉ S := fun h' => hub (by rw [← hz, mv_in h'])
        exact ⟨hzS, by rwa [mv_out hzS] at hz⟩
      obtain ⟨hx1, hx2⟩ := key x hx
      obtain ⟨hy1, hy2⟩ := key y hy
      by_cases hua : u = X.1 l
      · have hxg : x = g := by by_contra h'; exact hx1 ⟨hx2.trans hua, h'⟩
        have hyg : y = g := by by_contra h'; exact hy1 ⟨hy2.trans hua, h'⟩
        exact ⟨hxg.trans hyg.symm, hua ▸ ha⟩
      · exact (hu.resolve_left hua) x y hx2 hy2
  · let S : Set (Fin k) := {x | X.1 x = X.1 l}
    have hl : l ∈ S := rfl
    have hin : ∀ u, H.Adj (X.1 l) u → u ∈ M := by
      intro u hu; by_contra h'; exact ha (mem_bd.mpr ⟨h.pos l, u, h', hu⟩)
    refine ⟨mv l X S b, ⟨S, b, hl, hab, fun x hx => hx, rfl,
        fun _ u hu => mv_old (h.crossed _ (h.pos l) u (hin u hu) hu)⟩,
      ⟨fun x => ?_, fun u hu v hv huv => mv_old (h.crossed u hu v hv huv), fun u hu => ?_⟩,
      mv_in hl, fun u hub hu x y hx hy => ?_⟩
    · by_cases hx : x ∈ S
      · rw [mv_in hx]; exact hb
      · rw [mv_out hx]; exact h.pos x
    · have hua : u ≠ X.1 l := fun h' => ha (h' ▸ hu)
      obtain ⟨x, hxl, hx⟩ := h.guard u hu
      exact ⟨x, hxl, by rw [mv_out fun h' => hua (hx ▸ h'), hx]⟩
    · have key : ∀ z, (mv l X S b).1 z = u → X.1 z ≠ X.1 l ∧ X.1 z = u := by
        intro z hz
        have hzS : z ∉ S := fun h' => hub (by rw [← hz, mv_in h'])
        exact ⟨hzS, by rwa [mv_out hzS] at hz⟩
      obtain ⟨hx1, hx2⟩ := key x hx
      exact (hu.resolve_left fun h' => hx1 (hx2.trans h')) x y hx2 (key y hy).2

theorem walk (h : Held H l M X) {b : V}
    (hb : ReflTransGen (fun x y => H.Adj x y ∧ y ∈ M) (X.1 l) b) :
    ∃ Y, ReflTransGen (PStep H l) X Y ∧ Held H l M Y ∧ Y.1 l = b ∧
      ∀ u, u ≠ b → (u = X.1 l ∨ Tidy H M X u) → Tidy H M Y u := by
  induction hb with
  | refl => exact ⟨X, .refl, h, rfl, fun u hu h' => h'.resolve_left hu⟩
  | tail _ hbc ih =>
    obtain ⟨Z, h1, h2, h3, h4⟩ := ih
    obtain ⟨Y, g1, g2, g3, g4⟩ := walk_one h2 hbc.2 (h3 ▸ hbc.1)
    refine ⟨Y, h1.tail g1, g2, g3, fun u hu h' => g4 u hu ?_⟩
    by_cases huc : u = Z.1 l
    · exact Or.inl huc
    · exact Or.inr (h4 u (fun h'' => huc (h''.trans h3.symm)) h')

/-- The leader collects all agents that are not needed as guards. -/
theorem collect (h : Held H l M X) (hM : Conn H M) {b : V} (hb : b ∈ M) :
    ∃ Y, ReflTransGen (PStep H l) X Y ∧ Held H l M Y ∧ Y.1 l = b ∧
      ∀ u ∈ M, u ≠ b → Tidy H M Y u := by
  classical
  have key : ∀ F : Finset V, F ⊆ M → ∃ Y, ReflTransGen (PStep H l) X Y ∧ Held H l M Y ∧
      ∀ u ∈ F, u ≠ Y.1 l → Tidy H M Y u := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨X, .refl, h, by simp⟩
    | insert c F _ ih =>
      intro hF
      obtain ⟨Y, h1, h2, h3⟩ := ih fun x hx => hF (Finset.mem_insert_of_mem hx)
      obtain ⟨Z, g1, g2, g3, g4⟩ := walk h2 (hM _ (h2.pos l) c (hF (Finset.mem_insert_self _ _)))
      refine ⟨Z, h1.trans g1, g2, fun u hu huc => ?_⟩
      rw [g3] at huc
      refine g4 u huc ?_
      by_cases hul : u = Y.1 l
      · exact Or.inl hul
      · exact Or.inr (h3 u ((Finset.mem_insert.mp hu).resolve_left huc) hul)
  obtain ⟨Y, h1, h2, h3⟩ := key M subset_rfl
  obtain ⟨Z, g1, g2, g3, g4⟩ := walk h2 (hM _ (h2.pos l) b hb)
  refine ⟨Z, h1.trans g1, g2, g3, fun u hu hub => g4 u hub ?_⟩
  by_cases hul : u = Y.1 l
  · exact Or.inl hul
  · exact Or.inr (h3 u hu hul)

/-- After collecting on a node with a neighbour outside, two agents besides the leader are there. -/
theorem two_spare {b : V} (hb : b ∈ bd H M) (hk : (bd H M).card + 2 ≤ k) (h : Held H l M X)
    (hl : X.1 l = b) (ht : ∀ u ∈ M, u ≠ b → Tidy H M X u) :
    ∃ x1 x2, x1 ≠ x2 ∧ x1 ≠ l ∧ x2 ≠ l ∧ X.1 x1 = b ∧ X.1 x2 = b := by
  classical
  let A : Finset (Fin k) := Finset.univ.filter fun x => X.1 x = b
  have h1 : Aᶜ.card ≤ ((bd H M).erase b).card := by
    refine Finset.card_le_card_of_injOn X.1 ?_ ?_
    · intro x hx
      have hx' : X.1 x ≠ b := by simpa [A] using hx
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx', (ht _ (h.pos x) hx' x x rfl rfl).2⟩)
    · intro x hx y _ hxy
      have hx' : X.1 x ≠ b := by simpa [A] using hx
      exact (ht _ (h.pos x) hx' x y rfl hxy.symm).1
  rw [Finset.card_erase_of_mem hb, Finset.card_compl, Fintype.card_fin] at h1
  have h0 : 0 < (bd H M).card := Finset.card_pos.mpr ⟨b, hb⟩
  have h2 : (A.erase l).card = A.card - 1 := Finset.card_erase_of_mem (by simp [A, hl])
  obtain ⟨x1, hx1, x2, hx2, h12⟩ := Finset.one_lt_card.mp (show 1 < (A.erase l).card by omega)
  simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
  exact ⟨x1, x2, h12, hx1.1, hx2.1, hx1.2, hx2.2⟩

/-- **One more node**: if `M` has at most `k - 2` nodes with a neighbour outside, the team can also
hold a node next to `M`. -/
theorem extend [DecidableEq V] (h : Held H l M X) (hM : Conn H M) (hk : (bd H M).card + 2 ≤ k)
    {b c : V} (hb : b ∈ M) (hc : c ∉ M) (hbc : H.Adj b c) :
    ∃ Y, ReflTransGen (PStep H l) X Y ∧ Held H l (insert c M) Y := by
  obtain ⟨Z, h1, h2, h3, h4⟩ := collect h hM hb
  have hbb : b ∈ bd H M := mem_bd.mpr ⟨hb, c, hc, hbc⟩
  obtain ⟨x1, x2, h12, hx1, hx2, hp1, hp2⟩ := two_spare hbb hk h2 h3 h4
  let S : Set (Fin k) := {x | Z.1 x = Z.1 l ∧ x ≠ x1}
  have hlS : l ∈ S := ⟨rfl, hx1.symm⟩
  have h1S : x1 ∉ S := fun h => h.2 rfl
  have h2S : x2 ∈ S := ⟨hp2.trans h3.symm, h12.symm⟩
  have hs1 : PStep H l Z (mv l Z S c) := ⟨S, c, hlS, h3 ▸ hbc, fun x hx => hx.1, rfl,
    fun h' => absurd (h' x1 (hp1.trans h3.symm)) h1S⟩
  -- the leader crosses the edges from `c` back into `M`
  have key : ∀ F : Finset V, (∀ v ∈ F, v ∈ M ∧ H.Adj c v) → ∃ Y,
      ReflTransGen (PStep H l) (mv l Z S c) Y ∧ Y.1 l = c ∧ Y.1 x2 = c ∧
      (∀ x, Y.1 x ∈ insert c M) ∧ (∀ u ∈ M, ∀ v ∈ M, H.Adj u v → s(u, v) ∈ Y.2) ∧
      (∀ u ∈ bd H M, ∃ x, x ≠ l ∧ Y.1 x = u) ∧ ∀ v ∈ F, s(c, v) ∈ Y.2 := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      refine fun _ => ⟨_, .refl, mv_in hlS, mv_in h2S, fun x => ?_,
        fun u hu v hv huv => mv_old (h2.crossed u hu v hv huv), fun u hu => ?_, by simp⟩
      · by_cases hx : x ∈ S
        · rw [mv_in hx]; exact Finset.mem_insert_self _ _
        · rw [mv_out hx]; exact Finset.mem_insert_of_mem (h2.pos x)
      · by_cases hub : u = b
        · exact ⟨x1, hx1, by rw [mv_out h1S, hp1, hub]⟩
        · obtain ⟨x, hxl, hx⟩ := h2.guard u hu
          exact ⟨x, hxl, by rw [mv_out fun h' => hub (by rw [← hx, h'.1, h3]), hx]⟩
    | insert v F _ ih =>
      intro hF
      obtain ⟨Y, g1, g2, g3, g4, g5, g6, g7⟩ := ih fun v hv => hF v (Finset.mem_insert_of_mem hv)
      obtain ⟨hvM, hcv⟩ := hF v (Finset.mem_insert_self _ _)
      have hvb : v ∈ bd H M := mem_bd.mpr ⟨hvM, c, hc, hcv.symm⟩
      obtain ⟨g, hgl, hg⟩ := g6 v hvb
      let Y1 := mv l Y {l} v
      have hY1l : Y1.1 l = v := mv_in rfl
      have hY1 : ∀ x, x ≠ l → Y1.1 x = Y.1 x := fun x hx => mv_out hx
      let Y2 := mv l Y1 {l} c
      have hY2l : Y2.1 l = c := mv_in rfl
      have hY2 : ∀ x, x ≠ l → Y2.1 x = Y.1 x := fun x hx =>
        (mv_out (S := {l}) hx).trans (hY1 x hx)
      have s1 : PStep H l Y Y1 := ⟨{l}, v, rfl, g2 ▸ hcv, fun x hx => by rw [hx], rfl,
        fun h' => absurd (h' x2 (g3.trans g2.symm)) hx2⟩
      have s2 : PStep H l Y1 Y2 := ⟨{l}, c, rfl, hY1l ▸ hcv.symm, fun x hx => by rw [hx], rfl,
        fun h' => absurd (h' g ((hY1 g hgl).trans (hg.trans hY1l.symm))) hgl⟩
      refine ⟨Y2, (g1.tail s1).tail s2, hY2l, (hY2 x2 hx2).trans g3, fun x => ?_,
        fun u hu v hv huv => mv_old (mv_old (g5 u hu v hv huv)), fun u hu => ?_, fun u hu => ?_⟩
      · by_cases hx : x = l
        · rw [hx, hY2l]; exact Finset.mem_insert_self _ _
        · rw [hY2 x hx]; exact g4 x
      · obtain ⟨x, hxl, hx⟩ := g6 u hu
        exact ⟨x, hxl, (hY2 x hxl).trans hx⟩
      · rcases Finset.mem_insert.mp hu with rfl | hu
        · refine mv_old ?_
          have := mv_new (l := l) (X := Y) (S := {l}) (v := u)
          rwa [g2] at this
        · exact mv_old (mv_old (g7 u hu))
  classical
  obtain ⟨Y, g1, g2, g3, g4, g5, g6, g7⟩ := key (M.filter fun v => H.Adj c v) (by simp)
  refine ⟨Y, (h1.tail hs1).trans g1, g4, fun u hu v hv huv => ?_, fun u hu => ?_⟩
  · rcases Finset.mem_insert.mp hu with rfl | hu'
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact absurd huv (H.loopless.irrefl _)
      · exact g7 v (Finset.mem_filter.mpr ⟨hv', huv⟩)
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · rw [Sym2.eq_swap]; exact g7 u (Finset.mem_filter.mpr ⟨hu', huv.symm⟩)
      · exact g5 u hu' v hv' huv
  · obtain ⟨hu, y, hy, huy⟩ := mem_bd.mp hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact ⟨x2, hx2, g3⟩
    · exact g6 u (mem_bd.mpr ⟨hu', y, fun h' => hy (Finset.mem_insert_of_mem h'), huy⟩)

omit [Fintype V] in
theorem conn_insert [DecidableEq V] (hM : Conn H M) {b c : V} (hb : b ∈ M) (hbc : H.Adj b c) :
    Conn H (insert c M) := by
  have mono : ∀ {x y}, ReflTransGen (fun x y => H.Adj x y ∧ y ∈ M) x y →
      ReflTransGen (fun x y => H.Adj x y ∧ y ∈ insert c M) x y :=
    by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ⟨h.1, Finset.mem_insert_of_mem h.2⟩
  have hbM := Finset.mem_insert_of_mem (a := b) (b := c) hb
  intro x hx y hy
  have h1 : ReflTransGen (fun x y => H.Adj x y ∧ y ∈ insert c M) x b := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact .single ⟨hbc.symm, hbM⟩
    · exact mono (hM x hx b hb)
  refine h1.trans ?_
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact .single ⟨hbc, Finset.mem_insert_self _ _⟩
  · exact mono (hM b hb y hy)

/-! ### Orders of visiting -/

variable [DecidableEq V]

/-- Add one node next to `A`, while `A` has at most `k - 2` nodes with a neighbour outside. -/
def GStep (H : SimpleGraph V) (k : ℕ) (A B : Finset V) : Prop :=
  ∃ b ∈ A, ∃ c, c ∉ A ∧ H.Adj b c ∧ (bd H A).card + 2 ≤ k ∧ B = insert c A

theorem plan_of_growth {A B : Finset V} (h : ReflTransGen (GStep H k) A B) (hX : Held H l A X)
    (hA : Conn H A) : ∃ Y, ReflTransGen (PStep H l) X Y ∧ Held H l B Y ∧ Conn H B := by
  induction h with
  | refl => exact ⟨X, .refl, hX, hA⟩
  | tail _ hs ih =>
    obtain ⟨Y, h1, h2, h3⟩ := ih
    obtain ⟨b, hb, c, hc, hbc, hk, rfl⟩ := hs
    obtain ⟨Z, g1, g2⟩ := extend h2 h3 hk hb hc hbc
    exact ⟨Z, h1.trans g1, g2, conn_insert h3 hb hbc⟩

/-- Add neighbours of a node `b` of `A`. -/
theorem grow_nbrs {A : Finset V} {b : V} (hb : b ∈ A) (D : Finset V) (hD : ∀ c ∈ D, H.Adj b c)
    (hk : ∀ B, A ⊆ B → B ⊂ A ∪ D → (bd H B).card + 2 ≤ k) :
    ReflTransGen (GStep H k) A (A ∪ D) := by
  induction D using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert c D _ ih =>
    have hsub : A ∪ D ⊆ A ∪ insert c D :=
      Finset.union_subset_union_right (Finset.subset_insert _ _)
    have h1 := ih (fun c hc => hD c (Finset.mem_insert_of_mem hc))
      fun B h1 h2 => hk B h1 (h2.trans_subset hsub)
    rw [Finset.union_insert]
    by_cases hc : c ∈ A ∪ D
    · rwa [Finset.insert_eq_of_mem hc]
    · refine h1.tail ⟨b, Finset.mem_union_left _ hb, c, hc, hD c (Finset.mem_insert_self _ _),
        hk _ Finset.subset_union_left ?_, rfl⟩
      rw [Finset.union_insert]; exact Finset.ssubset_insert hc

/-- Add the remaining nodes in any order. -/
theorem grow_all (hH : H.Connected) {A : Finset V} (hA : A.Nonempty)
    (hk : ∀ B, A ⊆ B → B ≠ Finset.univ → (bd H B).card + 2 ≤ k) :
    ReflTransGen (GStep H k) A Finset.univ := by
  induction hm : Aᶜ.card generalizing A with
  | zero =>
    rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff] at hm
    rw [hm]
  | succ m ih =>
    have hne : A ≠ Finset.univ := by rintro rfl; simp at hm
    obtain ⟨b, hb, c, hc, hbc⟩ : ∃ b ∈ A, ∃ c, c ∉ A ∧ H.Adj b c := by
      by_contra hno
      push Not at hno
      obtain ⟨a, ha⟩ := hA
      refine hne (Finset.eq_univ_iff_forall.mpr fun v => ?_)
      obtain ⟨p⟩ := hH.preconnected a v
      induction p with
      | nil => exact ha
      | cons huv _ ihp =>
        exact ihp (by by_contra h'; exact hno _ ha _ h' huv)
    refine ReflTransGen.head ⟨b, hb, c, hc, hbc, hk A subset_rfl hne, rfl⟩
      (ih (Finset.insert_nonempty _ _)
        (fun B hB => hk B ((Finset.subset_insert _ _).trans hB)) ?_)
    rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.mpr hc)]; omega

omit [DecidableEq V] in
/-- The start: everybody on the home. -/
theorem held_start (hk : 2 ≤ k) (r : V) : Held H l {r} ((fun _ => r, ∅) : PState V k) where
  pos _ := Finset.mem_singleton_self r
  crossed u hu v hv huv := by
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at huv
    exact absurd huv (H.loopless.irrefl _)
  guard u hu := by
    have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
    obtain ⟨x, hx⟩ := exists_ne l
    exact ⟨x, hx, (Finset.mem_singleton.mp (mem_bd.mp hu).1).symm⟩

theorem plan_of_growth_start (hk : 2 ≤ k) (r : V)
    (h : ReflTransGen (GStep H k) {r} Finset.univ) :
    ∃ Y : PState V k, ReflTransGen (PStep H l) (fun _ => r, ∅) Y ∧
      ∀ u v, H.Adj u v → s(u, v) ∈ Y.2 := by
  obtain ⟨Y, h1, h2, -⟩ := plan_of_growth h (held_start (l := l) hk r) (by
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb])
  exact ⟨Y, h1, fun u v => h2.crossed u (Finset.mem_univ _) v (Finset.mem_univ _)⟩

/-! ### Graphs whose degrees are at most `n / 2` -/

open Classical in
/-- The neighbours of `v`. -/
noncomputable def nbs (H : SimpleGraph V) (v : V) : Finset V := Finset.univ.filter (H.Adj v)

omit [DecidableEq V] in
theorem mem_nbs {v u : V} : u ∈ nbs H v ↔ H.Adj v u := by simp [nbs]

/-- A node with all its neighbours in `B` does not count for the boundary. -/
theorem bd_le {B K : Finset V} (hK : K ⊆ B) (hc : ∀ v ∈ K, nbs H v ⊆ B) :
    (bd H B).card + K.card ≤ B.card := by
  have h : bd H B ⊆ B \ K := by
    intro u hu
    obtain ⟨h1, y, hy, huy⟩ := mem_bd.mp hu
    exact Finset.mem_sdiff.mpr ⟨h1, fun h' => hy (hc u h' (mem_nbs.mpr huy))⟩
  have h1 := Finset.card_le_card h
  have h2 := Finset.card_sdiff_add_card_eq_card hK
  omega

/-- The counting step: near the home there is a second node that can be completed while two nodes
are still not visited. -/
theorem second_node (hH : H.Connected) (hn : 10 ≤ Fintype.card V)
    (hd : ∀ v, 2 * (nbs H v).card ≤ Fintype.card V) (r : V) :
    ∃ w, w ≠ r ∧ (H.Adj r w ∨ ∃ c, H.Adj r c ∧ H.Adj c w) ∧
      (insert r (nbs H r) ∪ insert w (nbs H w)).card + 2 ≤ Fintype.card V := by
  classical
  by_contra hno
  push Not at hno
  set n := Fintype.card V with hnV
  let A := nbs H r
  let R := (insert r A)ᶜ
  have hrA : r ∉ A := fun h => H.loopless.irrefl _ (mem_nbs.mp h)
  have hAR : A.card + 1 + R.card = n := by
    have := Finset.card_add_card_compl (insert r A)
    rw [Finset.card_insert_of_notMem hrA] at this
    exact this
  -- a node near `r` misses at most one node of `R`
  have miss : ∀ w, w ≠ r → (H.Adj r w ∨ ∃ c, H.Adj r c ∧ H.Adj c w) →
      R.card ≤ (R.filter fun z => H.Adj w z).card + 1 + (if w ∈ R then 1 else 0) := by
    intro w hw hr
    have h1 := hno w hw hr
    have h2 := Finset.card_add_card_compl (insert r (nbs H r) ∪ insert w (nbs H w))
    have h3 : R ⊆ (R.filter fun z => H.Adj w z) ∪
        ((insert r (nbs H r) ∪ insert w (nbs H w))ᶜ ∪ (if w ∈ R then {w} else ∅)) := by
      intro z hz
      by_cases hwz : H.Adj w z
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hwz⟩)
      · refine Finset.mem_union_right _ ?_
        by_cases hzw : z = w
        · subst hzw; exact Finset.mem_union_right _ (by simp [hz])
        · refine Finset.mem_union_left _ (Finset.mem_compl.mpr fun h' => ?_)
          rcases Finset.mem_union.mp h' with h' | h'
          · exact Finset.mem_compl.mp hz h'
          · rcases Finset.mem_insert.mp h' with h' | h'
            · exact hzw h'
            · exact hwz (mem_nbs.mp h')
    have h4 := Finset.card_le_card h3
    have h5 := Finset.card_union_le (R.filter fun z => H.Adj w z)
      ((insert r (nbs H r) ∪ insert w (nbs H w))ᶜ ∪ (if w ∈ R then {w} else ∅))
    have h6 := Finset.card_union_le (insert r (nbs H r) ∪ insert w (nbs H w))ᶜ
      (if w ∈ R then {w} else ∅)
    have h7 : (if w ∈ R then ({w} : Finset V) else ∅).card = if w ∈ R then 1 else 0 := by
      split <;> simp
    omega
  have hAn := hd r
  change 2 * A.card ≤ n at hAn
  have hA1 : 1 ≤ A.card := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y, hy⟩ := hH.preconnected.exists_adj_of_nontrivial r
    exact Finset.card_pos.mpr ⟨y, mem_nbs.mpr hy⟩
  -- count the edges between `A` and `R`
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := R) H.Adj
  have hlow : A.card * (R.card - 1) ≤ ∑ v ∈ A, (R.bipartiteAbove H.Adj v).card := by
    rw [← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun v hv => ?_
    have hrv := mem_nbs.mp hv
    have hvR : v ∉ R := fun h => Finset.mem_compl.mp h (Finset.mem_insert_of_mem hv)
    have := miss v hrv.ne' (Or.inl hrv)
    rw [ite_eq_right hvR] at this
    change R.card - 1 ≤ (R.filter fun z => H.Adj v z).card
    omega
  have hup : ∑ z ∈ R, (A.bipartiteBelow H.Adj z).card ≤ R.card * (n / 2 + 2 - R.card) := by
    rw [← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_
    change (A.filter fun v => H.Adj v z).card ≤ _
    rcases Finset.eq_empty_or_nonempty (A.filter fun v => H.Adj v z) with h0 | ⟨c, hc⟩
    · rw [h0]; simp
    · obtain ⟨hcA, hcz⟩ := Finset.mem_filter.mp hc
      have hzr : z ≠ r := fun h => Finset.mem_compl.mp hz (h ▸ Finset.mem_insert_self _ _)
      have h1 := miss z hzr (Or.inr ⟨c, mem_nbs.mp hcA, hcz⟩)
      rw [ite_eq_left hz] at h1
      have h2 : (A.filter fun v => H.Adj v z).card + (R.filter fun y => H.Adj z y).card ≤
          (nbs H z).card := by
        rw [← Finset.card_union_of_disjoint]
        · refine Finset.card_le_card fun y hy => ?_
          rcases Finset.mem_union.mp hy with hy | hy
          · exact mem_nbs.mpr (Finset.mem_filter.mp hy).2.symm
          · exact mem_nbs.mpr (Finset.mem_filter.mp hy).2
        · refine Finset.disjoint_left.mpr fun y hy hy' => ?_
          exact Finset.mem_compl.mp (Finset.mem_filter.mp hy').1
            (Finset.mem_insert_of_mem (Finset.mem_filter.mp hy).1)
      have h3 := hd z
      omega
  have hle : A.card * (R.card - 1) ≤ R.card * (n / 2 + 2 - R.card) := by
    rw [hdc] at hlow; exact hlow.trans hup
  generalize A.card = α at *
  generalize R.card = ρ at *
  obtain ⟨p, hp⟩ : ∃ p, n / 2 = p := ⟨_, rfl⟩
  rw [hp] at hle
  have hp5 : 5 ≤ p := by omega
  rcases Nat.lt_or_ge ρ (p + 2) with h1 | h1
  · obtain h2 | h2 | h2 : ρ = p - 1 ∨ ρ = p ∨ ρ = p + 1 := by omega
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 5 := ⟨p - 5, by omega⟩
      obtain rfl : ρ = q + 4 := by omega
      have h3 : q + 5 ≤ α := by omega
      rw [show q + 4 - 1 = q + 3 by omega, show q + 5 + 2 - (q + 4) = 3 by omega] at hle
      nlinarith [Nat.mul_le_mul_right (q + 3) h3]
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 5 := ⟨p - 5, by omega⟩
      subst h2
      have h3 : q + 4 ≤ α := by omega
      rw [show q + 5 - 1 = q + 4 by omega, show q + 5 + 2 - (q + 5) = 2 by omega] at hle
      nlinarith [Nat.mul_le_mul_right (q + 4) h3]
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 5 := ⟨p - 5, by omega⟩
      subst h2
      have h3 : q + 3 ≤ α := by omega
      rw [show q + 5 + 1 - 1 = q + 5 by omega, show q + 5 + 2 - (q + 5 + 1) = 1 by omega] at hle
      nlinarith [Nat.mul_le_mul_right (q + 5) h3]
  · rw [show p + 2 - ρ = 0 by omega, Nat.mul_zero] at hle
    have : 0 < α * (ρ - 1) := Nat.mul_pos (by omega) (by omega)
    omega

/-- **`n - 2` agents have an order of visiting** on every connected graph with `n ≥ 10` nodes and
degrees at most `n / 2`, from every home. -/
theorem grow_half (hH : H.Connected) (hn : 10 ≤ Fintype.card V)
    (hd : ∀ v, 2 * (nbs H v).card ≤ Fintype.card V) (hk : Fintype.card V ≤ k + 2) (r : V) :
    ReflTransGen (GStep H k) {r} Finset.univ := by
  obtain ⟨w, hwr, hw, hcard⟩ := second_node hH hn hd r
  have e1 : {r} ∪ nbs H r = insert r (nbs H r) := rfl
  have hN1 : (insert r (nbs H r)).card ≤ (nbs H r).card + 1 := Finset.card_insert_le _ _
  have hdr := hd r
  -- phase 1: the neighbours of the home
  have p1 : ReflTransGen (GStep H k) {r} (insert r (nbs H r)) := by
    rw [← e1]
    refine grow_nbrs (Finset.mem_singleton_self r) _ (fun c hc => mem_nbs.mp hc) fun B _ h2 => ?_
    have h3 := Finset.card_lt_card h2
    have h4 := bd_le (H := H) (Finset.empty_subset B) (by simp)
    rw [e1] at h3
    simp only [Finset.card_empty] at h4
    omega
  -- phase 2: the second node and its neighbours
  have small : ∀ B, insert r (nbs H r) ⊆ B → B ⊂ insert r (nbs H r) ∪ insert w (nbs H w) →
      (bd H B).card + 2 ≤ k := by
    intro B h1 h2
    have h3 := Finset.card_lt_card h2
    have h4 := bd_le (H := H) (K := {r}) (B := B)
      (by simpa using h1 (Finset.mem_insert_self _ _))
      (by simpa using (Finset.subset_insert _ _).trans h1)
    rw [Finset.card_singleton] at h4
    omega
  have p2 : ReflTransGen (GStep H k) (insert r (nbs H r)) (insert r (nbs H r) ∪ {w}) := by
    have hsub : insert r (nbs H r) ∪ {w} ⊆ insert r (nbs H r) ∪ insert w (nbs H w) :=
      Finset.union_subset_union_right (by simp)
    rcases hw with hw | ⟨c, hrc, hcw⟩
    · exact grow_nbrs (b := r) (Finset.mem_insert_self _ _) _ (by simpa using hw)
        fun B h1 h2 => small B h1 (h2.trans_subset hsub)
    · exact grow_nbrs (b := c) (Finset.mem_insert_of_mem (mem_nbs.mpr hrc)) _ (by simpa using hcw)
        fun B h1 h2 => small B h1 (h2.trans_subset hsub)
  have e2 : (insert r (nbs H r) ∪ {w}) ∪ nbs H w =
      insert r (nbs H r) ∪ insert w (nbs H w) := by
    rw [Finset.union_assoc]; rfl
  have p3 : ReflTransGen (GStep H k) (insert r (nbs H r) ∪ {w})
      (insert r (nbs H r) ∪ insert w (nbs H w)) := by
    rw [← e2]
    refine grow_nbrs (b := w) (by simp) _ (fun c hc => mem_nbs.mp hc) fun B h1 h2 => ?_
    rw [e2] at h2
    exact small B (Finset.subset_union_left.trans h1) h2
  -- phase 3: the other nodes
  refine ((p1.trans p2).trans p3).trans (grow_all hH ⟨r, by simp⟩ fun B h1 h2 => ?_)
  have hlt : B.card < Fintype.card V :=
    (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h2)).trans_eq Finset.card_univ
  rcases Nat.lt_or_ge (B.card + 1) (Fintype.card V) with h3 | h3
  · have h4 := bd_le (H := H) (K := {r, w}) (B := B)
      (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h1 (by simp)
        · rw [Finset.mem_singleton.mp hx]; exact h1 (by simp))
      (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact fun y hy => h1 (by simp [hy])
        · rw [Finset.mem_singleton.mp hx]; exact fun y hy => h1 (by simp [hy]))
    rw [Finset.card_pair hwr.symm] at h4
    omega
  · -- one node `z` is missing: only its neighbours have a neighbour outside
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (show Bᶜ.card = 1 by rw [Finset.card_compl]; omega)
    have h4 : bd H B ⊆ nbs H z := by
      intro u hu
      obtain ⟨-, y, hy, huy⟩ := mem_bd.mp hu
      have : y ∈ Bᶜ := Finset.mem_compl.mpr hy
      rw [hz, Finset.mem_singleton] at this
      exact mem_nbs.mpr (this ▸ huy.symm)
    have h5 := Finset.card_le_card h4
    have h6 := hd z
    omega

end Plan

/-! ### From a plan to a program -/

section Script

open Classical in
/-- The plan step that the agent of rank `r` takes part in: the leader (rank `l`) is on the node
with step `s` next, and the edge of step `s` is present. -/
noncomputable def scriptGo (N l : ℕ) (Sc : ℕ → Set ℕ × ℕ) (r : ℕ) (v : DMView) : Option ℕ :=
  if h : ∃ s, s < N ∧ (∃ b, (b, Nat.pair l s + 1) ∈ v.here) ∧ v.present (Sc s).2 = true ∧
    r ∈ (Sc s).1 then some h.choose else none

/-- **The program of a plan.**  In the first round every agent computes its rank among the
identifiers.  Then only the leader counts the steps; the agents on its node read the number of the
next step from it.  `Sc s` holds the ranks that move in step `s`, and the port. -/
noncomputable def scriptAlgo (N l : ℕ) (Sc : ℕ → Set ℕ × ℕ) : DMAlgo where
  init _ := 0
  step lab m v :=
    if m = 0 then (Nat.pair ((v.here.filter fun x => x.1 < lab).card) 0 + 1, none) else
      match scriptGo N l Sc (Nat.unpair (m - 1)).1 v with
      | none => (m, none)
      | some s => (if (Nat.unpair (m - 1)).1 = l then Nat.pair l (s + 1) + 1 else m,
          some (Sc s).2)

/-- The rank of every agent among the identifiers. -/
theorem exists_rank {k : ℕ} (lab : Fin k → ℕ) (hinj : Function.Injective lab) :
    ∃ e : Fin k ≃ Fin k, ∀ x, (e x).val = (Finset.univ.filter fun y => lab y < lab x).card := by
  have hlt : ∀ x, (Finset.univ.filter fun y => lab y < lab x).card < k := fun x => by
    have := Finset.card_lt_univ_of_notMem (s := Finset.univ.filter fun y => lab y < lab x) (x := x)
      (by simp)
    rwa [Fintype.card_fin] at this
  let g : Fin k → Fin k := fun x => ⟨_, hlt x⟩
  have mono : ∀ x y, lab x < lab y → g x ≠ g y := by
    intro x y hxy h
    have : (Finset.univ.filter fun z => lab z < lab x).card <
        (Finset.univ.filter fun z => lab z < lab y).card := by
      refine Finset.card_lt_card ⟨fun z hz => ?_, fun h' => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; omega
      · have := h' (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩)
        simp at this
    exact absurd (congrArg Fin.val h) this.ne
  have hg : Function.Injective g := by
    intro x y h
    rcases lt_trichotomy (lab x) (lab y) with h1 | h1 | h1
    · exact absurd h (mono x y h1)
    · exact hinj h1
    · exact absurd h.symm (mono y x h1)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), fun _ => rfl⟩

variable {w : DMWorld} {k N : ℕ} {l : Fin k} {Sc : ℕ → Set ℕ × ℕ}
  {e : Fin w.inst.team ≃ Fin k} {f : ℕ → PState (Fin w.inst.n) k}

/-- `Sc s` describes the step of the plan from `f s` to `f (s + 1)`, across an edge to `v`. -/
structure Fits (w : DMWorld) (l : Fin k) (Sc : ℕ → Set ℕ × ℕ) (f : ℕ → PState (Fin w.inst.n) k)
    (s : ℕ) (v : Fin w.inst.n) : Prop where
  lead : l.val ∈ (Sc s).1
  port : ∃ q, dmNbr w ((f s).1 l) (Sc s).2 = some (v, q)
  adj : w.inst.H.Adj ((f s).1 l) v
  same : ∀ x : Fin k, x.val ∈ (Sc s).1 → (f s).1 x = (f s).1 l
  goes : ∀ x : Fin k, x.val ∈ (Sc s).1 → (f (s + 1)).1 x = v
  stays : ∀ x : Fin k, x.val ∉ (Sc s).1 → (f (s + 1)).1 x = (f s).1 x
  edges : (f (s + 1)).2 = insert s((f s).1 l, v) (f s).2
  care : (∀ x : Fin k, (f s).1 x = (f s).1 l → x.val ∈ (Sc s).1) →
    ∀ u, w.inst.H.Adj ((f s).1 l) u → s((f s).1 l, u) ∈ (f (s + 1)).2

/-- In round `t` the next step is `s`. -/
structure Inv (w : DMWorld) (N : ℕ) (l : Fin k) (Sc : ℕ → Set ℕ × ℕ) (e : Fin w.inst.team ≃ Fin k)
    (f : ℕ → PState (Fin w.inst.n) k) (t s : ℕ) : Prop where
  pos : ∀ x, (dmRun (scriptAlgo N l Sc) w t).pos x = (f s).1 (e x)
  mem : ∀ x, (dmRun (scriptAlgo N l Sc) w t).mem x =
    Nat.pair (e x).val (if e x = l then s else 0) + 1
  hist : ∀ d ∈ (f s).2, DMHist (scriptAlgo N l Sc) w t d

/-- Round `t` leaves no node before all its edges are crossed. -/
def Care (a : DMAlgo) (w : DMWorld) (t : ℕ) : Prop := ∀ v, (∃ i, (dmRun a w t).pos i = v) →
  (∀ i, (dmRun a w (t + 1)).pos i ≠ v) → ∀ u, w.inst.H.Adj v u → DMHist a w (t + 1) s(v, u)

variable {t s : ℕ}

theorem Inv.here (h : Inv w N l Sc e f t s) (x : Fin w.inst.team) (s' : ℕ) :
    (∃ b, (b, Nat.pair l.val s' + 1) ∈ (dmView w t (dmRun (scriptAlgo N l Sc) w t) x).here) ↔
      s' = s ∧ (f s).1 (e x) = (f s).1 l := by
  simp only [dmView, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨b, j, hj, -, hm⟩
    rw [h.mem, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at hm
    have hjl : e j = l := Fin.ext hm.1
    rw [ite_eq_left hjl] at hm
    rw [h.pos, h.pos, hjl] at hj
    exact ⟨hm.2.symm, hj.symm⟩
  · rintro ⟨rfl, hx⟩
    refine ⟨_, e.symm l, ?_, rfl, ?_⟩
    · rw [h.pos, h.pos, Equiv.apply_symm_apply, hx]
    · rw [h.mem, Equiv.apply_symm_apply, ite_eq_left rfl]

theorem Inv.decide_eq (h : Inv w N l Sc e f t s) (x : Fin w.inst.team) :
    dmDecide (scriptAlgo N l Sc) w t (dmRun (scriptAlgo N l Sc) w t) x =
      match scriptGo N l Sc (e x).val (dmView w t (dmRun (scriptAlgo N l Sc) w t) x) with
      | none => ((dmRun (scriptAlgo N l Sc) w t).mem x, none)
      | some s' => (if (e x).val = l.val then Nat.pair l.val (s' + 1) + 1 else
          (dmRun (scriptAlgo N l Sc) w t).mem x, some (Sc s').2) := by
  have h0 : (dmRun (scriptAlgo N l Sc) w t).mem x ≠ 0 := by rw [h.mem]; omega
  have h1 : (Nat.unpair ((dmRun (scriptAlgo N l Sc) w t).mem x - 1)).1 = (e x).val := by
    rw [h.mem, Nat.add_sub_cancel, Nat.unpair_pair]
  change (if (dmRun (scriptAlgo N l Sc) w t).mem x = 0 then _ else _) = _
  rw [ite_eq_right h0, h1]

theorem Inv.go_none (h : Inv w N l Sc e f t s) (x : Fin w.inst.team)
    (hx : ¬ (s < N ∧ (f s).1 (e x) = (f s).1 l ∧ (e x).val ∈ (Sc s).1 ∧
      (dmView w t (dmRun (scriptAlgo N l Sc) w t) x).present (Sc s).2 = true)) :
    dmDecide (scriptAlgo N l Sc) w t (dmRun (scriptAlgo N l Sc) w t) x =
      ((dmRun (scriptAlgo N l Sc) w t).mem x, none) := by
  have : scriptGo N l Sc (e x).val (dmView w t (dmRun (scriptAlgo N l Sc) w t) x) = none := by
    unfold scriptGo
    rw [dite_eq_right]
    rintro ⟨s', h1, h2, h3, h4⟩
    obtain ⟨rfl, h5⟩ := (h.here x s').mp h2
    exact hx ⟨h1, h5, h4, h3⟩
  rw [h.decide_eq, this]

theorem Inv.go_some (h : Inv w N l Sc e f t s) (x : Fin w.inst.team) (h1 : s < N)
    (h2 : (f s).1 (e x) = (f s).1 l) (h3 : (e x).val ∈ (Sc s).1)
    (h4 : (dmView w t (dmRun (scriptAlgo N l Sc) w t) x).present (Sc s).2 = true) :
    dmDecide (scriptAlgo N l Sc) w t (dmRun (scriptAlgo N l Sc) w t) x =
      (if (e x).val = l.val then Nat.pair l.val (s + 1) + 1 else
        (dmRun (scriptAlgo N l Sc) w t).mem x, some (Sc s).2) := by
  have hex : ∃ s', s' < N ∧ (∃ b, (b, Nat.pair l.val s' + 1) ∈
      (dmView w t (dmRun (scriptAlgo N l Sc) w t) x).here) ∧
      (dmView w t (dmRun (scriptAlgo N l Sc) w t) x).present (Sc s').2 = true ∧
      (e x).val ∈ (Sc s').1 := ⟨s, h1, (h.here x s).mpr ⟨rfl, h2⟩, h4, h3⟩
  have : scriptGo N l Sc (e x).val (dmView w t (dmRun (scriptAlgo N l Sc) w t) x) = some s := by
    unfold scriptGo
    rw [dite_eq_left hex]
    exact congrArg some ((h.here x _).mp hex.choose_spec.2.1).1
  rw [h.decide_eq, this]

theorem Inv.present (h : Inv w N l Sc e f t s) {v : Fin w.inst.n} (hf : Fits w l Sc f s v)
    (x : Fin w.inst.team) (hx : (f s).1 (e x) = (f s).1 l) :
    (dmView w t (dmRun (scriptAlgo N l Sc) w t) x).present (Sc s).2 = true ↔
      (w.round t).Adj ((f s).1 l) v := by
  obtain ⟨q, hq⟩ := hf.port
  simp only [dmView, decide_eq_true_eq]
  rw [h.pos, hx, hq]
  constructor
  · rintro ⟨u, q', h1, h2⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    rw [h1.1]; exact h2
  · exact fun h' => ⟨v, q, rfl, h'⟩

/-- The edge of the next step is missing, or the plan is over: nobody moves. -/
theorem Inv.stay (h : Inv w N l Sc e f t s) (hf : s < N → ∃ v, Fits w l Sc f s v ∧
    ¬ (w.round t).Adj ((f s).1 l) v) :
    Inv w N l Sc e f (t + 1) s ∧ Care (scriptAlgo N l Sc) w t := by
  have hd : ∀ x, dmDecide (scriptAlgo N l Sc) w t (dmRun (scriptAlgo N l Sc) w t) x =
      ((dmRun (scriptAlgo N l Sc) w t).mem x, none) := by
    refine fun x => h.go_none x ?_
    rintro ⟨h1, h2, -, h4⟩
    obtain ⟨v, hv, hv'⟩ := hf h1
    exact hv' ((h.present hv x h2).mp h4)
  have hp : ∀ x, (dmRun (scriptAlgo N l Sc) w (t + 1)).pos x =
      (dmRun (scriptAlgo N l Sc) w t).pos x := by
    intro x; rw [dmRun_pos_succ, hd]; rfl
  refine ⟨⟨fun x => (hp x).trans (h.pos x), fun x => ?_, fun d hd => (h.hist d hd).mono (by omega)⟩,
    ?_⟩
  · rw [dmRun_mem_succ, hd]; exact h.mem x
  · rintro v ⟨i, hi⟩ hv
    exact absurd ((hp i).trans hi) (hv i)

/-- The edge of the next step is present: the step is taken. -/
theorem Inv.move (h : Inv w N l Sc e f t s) (hs : s < N) {v : Fin w.inst.n}
    (hf : Fits w l Sc f s v) (hv : (w.round t).Adj ((f s).1 l) v) :
    Inv w N l Sc e f (t + 1) (s + 1) ∧ Care (scriptAlgo N l Sc) w t := by
  have hin : ∀ x, (e x).val ∈ (Sc s).1 →
      (dmRun (scriptAlgo N l Sc) w (t + 1)).pos x = v ∧
      (dmRun (scriptAlgo N l Sc) w (t + 1)).mem x =
        if (e x).val = l.val then Nat.pair l.val (s + 1) + 1 else
          (dmRun (scriptAlgo N l Sc) w t).mem x := by
    intro x hx
    have h2 := hf.same _ hx
    have hd := h.go_some x hs h2 hx ((h.present hf x h2).mpr hv)
    obtain ⟨q, hq⟩ := hf.port
    refine ⟨?_, by rw [dmRun_mem_succ, hd]⟩
    rw [dmRun_pos_succ, hd]
    refine congrArg Prod.fst (dmMove_go (q := q) (u := v) ?_ ?_)
    · rw [h.pos, h2]; exact hq
    · rw [h.pos, h2]; exact hv
  have hout : ∀ x, (e x).val ∉ (Sc s).1 →
      (dmRun (scriptAlgo N l Sc) w (t + 1)).pos x = (dmRun (scriptAlgo N l Sc) w t).pos x ∧
      (dmRun (scriptAlgo N l Sc) w (t + 1)).mem x = (dmRun (scriptAlgo N l Sc) w t).mem x := by
    intro x hx
    have hd := h.go_none x fun h' => hx h'.2.2.1
    exact ⟨by rw [dmRun_pos_succ, hd]; rfl, by rw [dmRun_mem_succ, hd]⟩
  have hpos : ∀ x, (dmRun (scriptAlgo N l Sc) w (t + 1)).pos x = (f (s + 1)).1 (e x) := by
    intro x
    by_cases hx : (e x).val ∈ (Sc s).1
    · rw [(hin x hx).1, hf.goes _ hx]
    · rw [(hout x hx).1, hf.stays _ hx, h.pos]
  have hhist : ∀ d ∈ (f (s + 1)).2, DMHist (scriptAlgo N l Sc) w (t + 1) d := by
    intro d hd
    rw [hf.edges] at hd
    rcases hd with rfl | hd
    · refine dmHist_succ.mpr (Or.inr ⟨e.symm l, ?_, ?_⟩)
      · rw [h.pos, hpos, Equiv.apply_symm_apply, hf.goes _ hf.lead]; exact hf.adj.ne
      · rw [h.pos, hpos, Equiv.apply_symm_apply, hf.goes _ hf.lead]
    · exact (h.hist d hd).mono (by omega)
  refine ⟨⟨hpos, fun x => ?_, hhist⟩, ?_⟩
  · by_cases hxl : e x = l
    · have hx : (e x).val ∈ (Sc s).1 := hxl ▸ hf.lead
      rw [(hin x hx).2, ite_eq_left (congrArg Fin.val hxl), ite_eq_left hxl, hxl]
    · have hxl' : (e x).val ≠ l.val := fun h' => hxl (Fin.ext h')
      have : (dmRun (scriptAlgo N l Sc) w (t + 1)).mem x =
          (dmRun (scriptAlgo N l Sc) w t).mem x := by
        by_cases hx : (e x).val ∈ (Sc s).1
        · rw [(hin x hx).2, ite_eq_right hxl']
        · exact (hout x hx).2
      rw [this, h.mem, ite_eq_right hxl, ite_eq_right hxl]
  · rintro u ⟨i, hi⟩ hu y huy
    have hiS : (e i).val ∈ (Sc s).1 := by
      by_contra hx; exact hu i ((hout i hx).1.trans hi)
    have hul : u = (f s).1 l := by rw [← hi, h.pos, hf.same _ hiS]
    subst hul
    refine hhist _ (hf.care (fun x hxl => ?_) y huy)
    by_contra hx
    refine hu (e.symm x) ?_
    rw [(hout (e.symm x) (by rwa [Equiv.apply_symm_apply])).1, h.pos, Equiv.apply_symm_apply, hxl]

/-- The first round: everybody computes its rank and stays. -/
theorem inv_one (he : ∀ x, (e x).val =
      (Finset.univ.filter fun y => w.inst.labels y < w.inst.labels x).card)
    (h0 : ∀ x, w.inst.start x = (f 0).1 (e x)) (h0' : (f 0).2 = ∅) :
    Inv w N l Sc e f 1 0 ∧ Care (scriptAlgo N l Sc) w 0 := by
  have hp : ∀ x, (dmRun (scriptAlgo N l Sc) w 1).pos x = w.inst.start x := fun x => rfl
  refine ⟨⟨fun x => (hp x).trans (h0 x), fun x => ?_, by simp [h0']⟩, ?_⟩
  · have h1 : (dmRun (scriptAlgo N l Sc) w 1).mem x = Nat.pair
        (((dmView w 0 (dmRun (scriptAlgo N l Sc) w 0) x).here.filter
          fun y => y.1 < w.inst.labels x).card) 0 + 1 := rfl
    have h2 : (dmView w 0 (dmRun (scriptAlgo N l Sc) w 0) x).here.filter
        (fun y => y.1 < w.inst.labels x) =
        (Finset.univ.filter fun y => w.inst.labels y < w.inst.labels x).image
          fun y => (w.inst.labels y, 0) := by
      ext ⟨b, m⟩
      simp only [dmView, dmRun, scriptAlgo, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨j, -, rfl, rfl⟩, h⟩; exact ⟨j, h, rfl, rfl⟩
      · rintro ⟨j, h, rfl, rfl⟩; exact ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.rooted j x⟩, rfl, rfl⟩, h⟩
    rw [h1, h2, Finset.card_image_of_injective _ fun y z h => w.labels_inj (congrArg Prod.fst h),
      ← he]
    simp
  · rintro v ⟨i, hi⟩ hv
    exact absurd hi (hv i)

/-- **The program follows the plan** when missing edges come back. -/
theorem script_solves (hn : 2 ≤ w.inst.n) (hF : FTEA w)
    (he : ∀ x, (e x).val =
      (Finset.univ.filter fun y => w.inst.labels y < w.inst.labels x).card)
    (h0 : ∀ x, w.inst.start x = (f 0).1 (e x)) (h0' : (f 0).2 = ∅)
    (hf : ∀ s < N, ∃ v, Fits w l Sc f s v)
    (hall : ∀ u v, w.inst.H.Adj u v → s(u, v) ∈ (f N).2) : DMSolves (scriptAlgo N l Sc) w := by
  obtain ⟨i1, c0⟩ := inv_one (N := N) (l := l) (Sc := Sc) he h0 h0'
  have step : ∀ t s, s ≤ N → Inv w N l Sc e f t s →
      (∃ s' ≤ N, Inv w N l Sc e f (t + 1) s') ∧ Care (scriptAlgo N l Sc) w t := by
    intro t s hs h
    by_cases h1 : ∃ v, s < N ∧ Fits w l Sc f s v ∧ (w.round t).Adj ((f s).1 l) v
    · obtain ⟨v, h2, h3, h4⟩ := h1
      exact ⟨⟨s + 1, h2, (h.move h2 h3 h4).1⟩, (h.move h2 h3 h4).2⟩
    · have := h.stay fun h2 => by
        obtain ⟨v, hv⟩ := hf s h2
        exact ⟨v, hv, fun h' => h1 ⟨v, h2, hv, h'⟩⟩
      exact ⟨⟨s, hs, this.1⟩, this.2⟩
  have always : ∀ t, ∃ s ≤ N, Inv w N l Sc e f (t + 1) s := by
    intro t
    induction t with
    | zero => exact ⟨0, Nat.zero_le _, i1⟩
    | succ t ih =>
      obtain ⟨s, hs, h⟩ := ih
      exact (step _ s hs h).1
  have careful : DMCareful (scriptAlgo N l Sc) w := by
    intro t
    cases t with
    | zero => exact c0
    | succ t =>
      obtain ⟨s, hs, h⟩ := always t
      exact (step _ s hs h).2
  have reach : ∀ s ≤ N, ∃ t, Inv w N l Sc e f t s := by
    intro s
    induction s with
    | zero => exact fun _ => ⟨1, i1⟩
    | succ s ih =>
      intro hs
      obtain ⟨t, ht⟩ := ih (by omega)
      obtain ⟨v, hv⟩ := hf s (by omega)
      obtain ⟨T, hT⟩ := hF
      obtain ⟨t', h1, -, h2⟩ := hT s((f s).1 l, v) hv.adj t
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
      clear h1
      induction d generalizing t with
      | zero => exact ⟨t + 1, (ht.move (by omega) hv h2).1⟩
      | succ d ihd =>
        by_cases h3 : (w.round t).Adj ((f s).1 l) v
        · exact ⟨t + 1, (ht.move (by omega) hv h3).1⟩
        · exact ihd (t + 1) (ht.stay fun _ => ⟨v, hv, h3⟩).1
            (by rwa [show t + 1 + d = t + (d + 1) by omega])
  obtain ⟨T, hT⟩ := reach N le_rfl
  have hcr : ∀ u v, w.inst.H.Adj u v → DMHist (scriptAlgo N l Sc) w T s(u, v) :=
    fun u v huv => hT.hist _ (hall u v huv)
  have hcon : w.inst.H.Connected := (w.connected 0).mono (w.round_le 0)
  refine dmSolves_of_careful careful (fun v => ?_) hcr
  have : Nontrivial (Fin w.inst.n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨y, hy⟩ := hcon.preconnected.exists_adj_of_nontrivial v
  exact (hcr v y hy).visited

end Script

/-- A plan as a sequence. -/
theorem plan_sequence {α : Type*} {R : α → α → Prop} {x y : α} (h : ReflTransGen R x y) :
    ∃ (N : ℕ) (f : ℕ → α), f 0 = x ∧ f N = y ∧ ∀ s < N, R (f s) (f (s + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => x, rfl, rfl, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨N, f, h0, hN, hs⟩ := ih
    refine ⟨N + 1, fun i => if i ≤ N then f i else c, by simp [h0], by simp, fun s h => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | rfl
    · simp only [ite_eq_left h'.le, ite_eq_left (show s + 1 ≤ N from h')]; exact hs s h'
    · simp only [le_refl, ite_true, ite_eq_right (show ¬ s + 1 ≤ s by omega)]; rw [hN]; exact hbc

/-- **An order of visiting gives a program** that knows the graph, its port numbers and the home,
but neither the identifiers nor the schedule. -/
theorem solves_of_growth {n : ℕ} (hn : 2 ≤ n) (S : Site n) {k : ℕ} (hk : 2 ≤ k)
    (h : ReflTransGen (GStep S.H k) {S.home} Finset.univ) :
    ∃ a : DMAlgo, ∀ w : DMWorld, (∃ lab, w.inst = S.inst k (by omega) lab) → FTEA w →
      DMSolves a w := by
  classical
  let l : Fin k := ⟨0, by omega⟩
  obtain ⟨Y, hY, hall⟩ := plan_of_growth_start (l := l) hk S.home h
  obtain ⟨N, f, h0, hN, hs⟩ := plan_sequence hY
  have hsc : ∀ s, ∃ q : Set ℕ × ℕ, s < N → ∃ (P : Set (Fin k)) (v : Fin n) (p : Fin S.D),
      q = (Fin.val '' P, p.val) ∧ p.val < S.G.degree ((f s).1 l) ∧ S.G.nbr ((f s).1 l) p = v ∧
      l ∈ P ∧ S.H.Adj ((f s).1 l) v ∧ (∀ x ∈ P, (f s).1 x = (f s).1 l) ∧
      f (s + 1) = mv l (f s) P v ∧
      ((∀ x, (f s).1 x = (f s).1 l → x ∈ P) → ∀ u, S.H.Adj ((f s).1 l) u →
        s((f s).1 l, u) ∈ (f (s + 1)).2) := by
    intro s
    by_cases hsN : s < N
    · obtain ⟨P, v, h1, h2, h3, h4, h5⟩ := hs s hsN
      obtain ⟨p, hp, hpv⟩ := (S.compat _ _).mp h2
      exact ⟨_, fun _ => ⟨P, v, p, rfl, hp, hpv, h1, h2, h3, h4, h5⟩⟩
    · exact ⟨(∅, 0), fun h => absurd h hsN⟩
  choose Sc hSc using hsc
  refine ⟨scriptAlgo N l Sc, ?_⟩
  rintro ⟨inst, hinj, hroot, round, hle, hcon⟩ ⟨lab, hw⟩ hF
  dsimp only at hw
  subst hw
  obtain ⟨e, he⟩ := exists_rank lab hinj
  refine script_solves (e := e) (f := f) hn hF he (fun x => by rw [h0]) (by rw [h0]) ?_
    (by rw [hN]; exact hall)
  intro s hsN
  obtain ⟨P, v, p, hq, hp, hpv, h1, h2, h3, h4, h5⟩ := hSc s hsN
  have hmem : ∀ x : Fin k, x.val ∈ (Sc s).1 ↔ x ∈ P := by
    intro x
    rw [hq]
    exact ⟨fun ⟨y, hy, hyx⟩ => Fin.ext hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  refine ⟨v, (hmem l).mpr h1, ⟨(S.G.rev ((f s).1 l) p).val, ?_⟩, h2, fun x hx => h3 x ((hmem x).mp hx),
    fun x hx => ?_, fun x hx => ?_, ?_, fun h' => h5 fun x hx => (hmem x).mp (h' x hx)⟩
  · rw [hq]
    unfold dmNbr
    rw [dite_eq_left hp]
    exact congrArg (fun u => some (u, (S.G.rev ((f s).1 l) p).val)) hpv
  · rw [h4]; exact mv_in ((hmem x).mp hx)
  · rw [h4]; exact mv_out fun h' => hx ((hmem x).mpr h')
  · rw [h4]; rfl

/-! ### Maximum degree `n / 2`: refuted for `n ≥ 10` -/

theorem nbs_le_degree {n : ℕ} (S : Site n) (v : Fin n) : (nbs S.H v).card ≤ S.G.degree v := by
  classical
  have h1 : nbs S.H v ⊆ (Finset.univ.filter fun p : Fin S.D => p.val < S.G.degree v).image
      (S.G.nbr v) := by
    intro u hu
    obtain ⟨p, hp, hpu⟩ := (S.compat v u).mp (mem_nbs.mp hu)
    exact Finset.mem_image.mpr ⟨p, by simpa using hp, hpu⟩
  refine ((Finset.card_le_card h1).trans Finset.card_image_le).trans ?_
  have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun p : Fin S.D =>
    p.val < S.G.degree v) (t := Finset.range (S.G.degree v)) Fin.val
    (fun p hp => by simpa using hp) (fun p _ q _ h => Fin.ext h)
  rwa [Finset.card_range] at this

/-- **`n - 2` agents clean every graph with `n ≥ 10` nodes and degrees at most `n / 2`**, from every
home and for all port numbers, whenever missing edges come back within a bounded time.  The program
may depend on the graph, its port numbers and the home. -/
theorem half_degree_solved {n : ℕ} (hn : 10 ≤ n) (S : Site n) (hc : S.H.Connected)
    (hd : ∀ v, 2 * S.G.degree v ≤ n) {k : ℕ} (hk : n - 2 ≤ k) :
    ∃ a : DMAlgo, ∀ w : DMWorld, (∃ lab, w.inst = S.inst k (by omega) lab) → FTEA w →
      DMSolves a w := by
  refine solves_of_growth (by omega) S (by omega) (grow_half hc (by simpa using hn) (fun v => ?_)
    (by simp only [Fintype.card_fin]; omega) S.home)
  rw [Fintype.card_fin]
  exact (Nat.mul_le_mul_left 2 (nbs_le_degree S v)).trans (hd v)

/-- **Theorem 1 with its condition on the degree is false for every `n ≥ 10`** in the reading in
which the port numbers and the home belong to the graph and are fixed before the program. -/
theorem not_lowerAt_half {n : ℕ} (hn : 10 ≤ n) :
    ¬ LowerAt n fun S => ∀ v, 2 * S.G.degree v ≤ n := by
  rintro ⟨S, hd, h⟩
  have hc : S.H.Connected := by
    obtain ⟨w, ⟨lab, hw⟩, -⟩ := h (n - 2) (by omega) le_rfl idleAlgo
    have hcon : w.inst.H.Connected := (w.connected 0).mono (w.round_le 0)
    rw [hw] at hcon; exact hcon
  obtain ⟨a, ha⟩ := half_degree_solved hn S hc hd (k := n - 2) le_rfl
  obtain ⟨w, hw, hF, hs⟩ := h (n - 2) (by omega) le_rfl a
  exact hs (ha w hw hF)

/-- The same with the maximum degree equal to `n / 2`, as printed. -/
theorem not_lowerAt_halfDegree {n : ℕ} (hn : 10 ≤ n) : ¬ LowerAt n HalfDegree := by
  refine fun h => not_lowerAt_half hn (lowerAt_mono (fun S hS v => ?_) h)
  have := Finset.le_sup (f := S.G.degree) (Finset.mem_univ v)
  unfold HalfDegree at hS
  omega

/-- **`n + 1` agents clean every connected graph** with `n ≥ 2` nodes under finite edge
reappearance; so programs that solve complete graphs exist. -/
theorem all_solved {n : ℕ} (hn : 2 ≤ n) (S : Site n) (hc : S.H.Connected) {k : ℕ}
    (hk : n + 1 ≤ k) : ∃ a : DMAlgo, ∀ w : DMWorld,
      (∃ lab, w.inst = S.inst k (by omega) lab) → FTEA w → DMSolves a w := by
  refine solves_of_growth hn S (by omega) (grow_all hc ⟨S.home, by simp⟩ fun B _ hB => ?_)
  have h1 := bd_le (H := S.H) (Finset.empty_subset B) (by simp)
  have h2 := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hB)
  simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at h1 h2
  omega

end MobilityMatters.Survey.Decontamination.DynamicMonotoneMany
