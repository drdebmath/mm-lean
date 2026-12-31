module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# The engine of `online-exploration` with weight estimates (task #60, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #60, 16 Nov 2026).  The problem **Graph Exploration with Edge
Weight Estimates** (GEEWE) of [Gehnen2025Graph], Definition 2 (PDF p.3), whose `α` is the survey's
`ϑ`.  No other engine or model is touched.

## The problem (Definition 2, p.3)

A robot knows a connected graph, for every edge `e` an interval `[ℓ(e), u(e)]`, `0 < ℓ(e)`, that
contains its weight `w(e)`, a start node `s` and a distinct end node `t`.  The true weight of an
edge is revealed as soon as the robot visits one of its endpoints.  The robot must walk from `s`,
visit every node and end at `t`; its cost is the total weight it travels.  The offline optimum is
the least weight of such a walk under the true weights (Definition 1, shortest-path closure: nodes
may be revisited).  The competitive ratio on an instance is cost / optimum.

## The model

* `Known` is what the robot knows in advance (graph, intervals, `s ≠ t`); `Instance` adds the
  true weights.  `Known.vartheta` is `ϑ = max_e u(e)/ℓ(e)`.
* An `Algorithm` is deterministic and reads only its `View`: the known data, the walk so far and
  the **revealed** weights (`revealed`: an edge's weight once an endpoint has been visited; `s` at
  time `0`).  An unrevealed weight is not in the view, so it cannot be read by construction.
* `run` is the walk; the exploration is over (`Done`) when every node has been visited and the
  robot stands at `t`; `Solves` says this happens.  `travelled` is the weight of the walk at that
  first moment, `opt` the offline optimum, and `ratio = travelled / opt` the real competitive
  ratio on the instance.
* `Known.UniformComplete`: the graph is complete and every edge has the same interval `[ℓ, θℓ]`
  (Theorem 6, Corollary 8, Theorem 10).

## What the model does not capture

* The paper's adversary of Theorems 3 and 10 chooses weights adaptively; against a deterministic
  algorithm this is the same as choosing the instance in hindsight, which is what a statement over
  all instances does.
* The robot stops at the first moment the walk is complete; a longer walk only costs more.
* Memory and computation are unbounded, as in the paper ("unbounded computational power and
  space", p.2).

| declaration | meaning | status |
|---|---|---|
| `Known`, `Instance`, `Known.vartheta` | GEEWE instance (Def. 2, p.3) and `ϑ` | DEFINED |
| `View`, `Algorithm`, `revealed`, `run` | deterministic online algorithm on revealed weights | DEFINED |
| `Done`, `Solves`, `walkWeight`, `IsTour`, `opt`, `travelled`, `ratio` | exploration, cost, OPT (Def. 1), ratio | DEFINED |
| `revealed_eq_none` | an edge with no visited endpoint is not revealed | PROVED |
| `exists_covering_walk`, `Known.tour_spec` | a covering walk `s → t` exists | PROVED |
| `precomputed`, `precomputed_solves` | the precomputing algorithm explores every instance | PROVED |
| `Known.UniformComplete`, `Known.vartheta_of_uniform`, `Known.UniformComplete.vartheta` | uniform interval on `K_n` is `[ℓ, ϑℓ]` | DEFINED / PROVED |
| `pairInstance`, `pairKnown_vartheta`, `pairKnown_uniformComplete` | `K₂` with `[1, θ]` has `ϑ = θ` | PROVED |
-/

namespace MobilityMatters.Assemble.WeightEstimates

open SimpleGraph

/-- **What the robot knows in advance** (Definition 2, p.3): the graph `G` on the nodes
`Fin n` (its structure is known), connected; for every edge `e` the announced lower and upper
bounds `lo e = ℓ(e)`, `hi e = u(e)` of its weight, with `0 < ℓ(e) ≤ u(e)`; the start node `s` and
the end node `t`, distinct ("we will assume that they are distinct", p.3).  The true weights are
not part of it. -/
structure Known where
  n : ℕ
  G : SimpleGraph (Fin n)
  connected : G.Connected
  lo : Sym2 (Fin n) → ℝ
  hi : Sym2 (Fin n) → ℝ
  lo_pos : ∀ e ∈ G.edgeSet, 0 < lo e
  lo_le_hi : ∀ e ∈ G.edgeSet, lo e ≤ hi e
  s : Fin n
  t : Fin n
  s_ne_t : s ≠ t

/-- **An instance of GEEWE** (Definition 2, p.3): the known data and the true weight `w e` of every
edge, inside its announced interval `[ℓ(e), u(e)]`. -/
structure Instance where
  known : Known
  w : Sym2 (Fin known.n) → ℝ
  w_mem : ∀ e ∈ known.G.edgeSet, known.lo e ≤ w e ∧ w e ≤ known.hi e

/-- **The ratio `ϑ`** of the instance (the paper's `α`): the largest ratio `u(e)/ℓ(e)` between
the upper and the lower bound of an announced edge weight. -/
noncomputable def Known.vartheta (K : Known) : ℝ := ⨆ e : K.G.edgeSet, K.hi e / K.lo e

/-- **The view of the robot**: besides the known data `K`, the walk so far (in the order of the
visits, the current node last) and the weights revealed so far (`some (w e)` for an edge with a
visited endpoint, `none` otherwise).  This is all an algorithm reads: an unrevealed weight is not
in the view, so no algorithm can read it. -/
structure View (K : Known) where
  walk : List (Fin K.n)
  revealed : Sym2 (Fin K.n) → Option ℝ

/-- **A deterministic online algorithm**: the next node, as a function of the view only.  A choice
that is not a neighbour of the current node is not a move: the robot stays. -/
structure Algorithm where
  next : (K : Known) → View K → Fin K.n

open Classical in
/-- **The weights revealed by the walk `h`** (Definition 2: "revealed as soon as the salesman visits
an incident vertex"; the start `s` is visited at time `0`, as the first node of every walk). -/
noncomputable def revealed (I : Instance) (h : List (Fin I.known.n)) :
    Sym2 (Fin I.known.n) → Option ℝ :=
  fun e => if ∃ x ∈ h, x ∈ e then some (I.w e) else none

/-- An edge with no visited endpoint has no revealed weight. -/
theorem revealed_eq_none (I : Instance) (h : List (Fin I.known.n)) (e : Sym2 (Fin I.known.n))
    (he : ∀ x ∈ h, x ∉ e) : revealed I h e = none := by
  unfold revealed
  split_ifs with hc
  · obtain ⟨x, hx, hxe⟩ := hc
    exact absurd hxe (he x hx)
  · rfl

/-- The view of the robot of the instance `I` after the walk `h`. -/
noncomputable def view (I : Instance) (h : List (Fin I.known.n)) : View I.known :=
  ⟨h, revealed I h⟩

open Classical in
/-- **The walk of the algorithm** after `k` decisions: it starts at `s`; at every step the algorithm
chooses the next node from its view, and the robot moves there along an edge (or stays, if the
choice is not a neighbour). -/
noncomputable def run (A : Algorithm) (I : Instance) : ℕ → List (Fin I.known.n)
  | 0 => [I.known.s]
  | k + 1 =>
    let h := run A I k
    let v := A.next I.known (view I h)
    if I.known.G.Adj (h.getLastD I.known.s) v then h ++ [v] else h

/-- **The exploration is over**: the walk has visited every node and stands at `t`. -/
def Done (K : Known) (h : List (Fin K.n)) : Prop :=
  h.getLastD K.s = K.t ∧ ∀ v, v ∈ h

/-- **The algorithm explores the instance**: its walk is over after finitely many steps. -/
def Solves (A : Algorithm) (I : Instance) : Prop := ∃ k, Done I.known (run A I k)

/-- **The weight of a walk**: the sum of the weights of its consecutive edges. -/
def walkWeight {α : Type} (w : Sym2 α → ℝ) : List α → ℝ
  | a :: b :: l => w s(a, b) + walkWeight w (b :: l)
  | _ => 0

/-- **A feasible offline walk** (Definition 1, p.3): a walk along edges from `s` to `t` that visits
every node (nodes may be repeated, which is the shortest-path closure of Definition 1). -/
def IsTour (K : Known) (P : List (Fin K.n)) : Prop :=
  P.head? = some K.s ∧ P.getLast? = some K.t ∧ P.IsChain K.G.Adj ∧ ∀ v, v ∈ P

/-- **The offline optimum** `OPT(I)`: the least weight, under the true weights, of a walk from `s`
to `t` along edges that visits every node (Definition 1, p.3). -/
noncomputable def opt (I : Instance) : ℝ := sInf (walkWeight I.w '' {P | IsTour I.known P})

open Classical in
/-- **The weight the algorithm travels**: the weight of its walk at the first moment the walk has
visited every node and stands at `t` (junk `0` if that never happens; such an algorithm does not
solve the instance).  Stopping at the first such moment loses nothing: any longer walk of the
paper's algorithm has this one as a prefix, so its weight is at least this one's. -/
noncomputable def travelled (A : Algorithm) (I : Instance) : ℝ :=
  if h : ∃ k, Done I.known (run A I k) then walkWeight I.w (run A I (Nat.find h)) else 0

/-- **The competitive ratio on the instance**: the travelled weight over the offline optimum. -/
noncomputable def ratio (A : Algorithm) (I : Instance) : ℝ := travelled A I / opt I

/-! ## An algorithm that explores every instance, and instances of every `ϑ` (non-vacuity) -/

/-- In a connected finite graph there is a walk from `s` to `t` through every node. -/
theorem exists_covering_walk {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (s t : V) : ∃ p : G.Walk s t, ∀ v, v ∈ p.support := by
  have key : ∀ (L : List V) (a : V), ∃ p : G.Walk a t, ∀ v ∈ L, v ∈ p.support := by
    intro L
    induction L with
    | nil => intro a; exact ⟨(hG.preconnected a t).some, by simp⟩
    | cons x L ih =>
      intro a
      obtain ⟨p, hp⟩ := ih x
      refine ⟨((hG.preconnected a x).some).append p, ?_⟩
      intro v hv
      rw [Walk.mem_support_append_iff]
      rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr p.start_mem_support
      · exact Or.inr (hp v hv)
  obtain ⟨p, hp⟩ := key (Finset.univ.toList) s
  exact ⟨p, fun v => hp v (by simp)⟩

/-- **A precomputed covering walk** from `s` to `t`, chosen from the known data only. -/
noncomputable def Known.tour (K : Known) : List (Fin K.n) :=
  (Classical.choose (exists_covering_walk K.connected K.s K.t)).support

/-- The precomputed walk starts at `s`, ends at `t`, goes along edges and visits every node. -/
theorem Known.tour_spec (K : Known) :
    K.tour.head? = some K.s ∧ K.tour.getLast? = some K.t ∧ K.tour.IsChain K.G.Adj ∧
      ∀ v, v ∈ K.tour := by
  set p := Classical.choose (exists_covering_walk K.connected K.s K.t)
  have hp : ∀ v, v ∈ p.support := Classical.choose_spec (exists_covering_walk K.connected K.s K.t)
  refine ⟨?_, ?_, p.isChain_adj_support, hp⟩
  · show p.support.head? = _
    rw [← p.cons_tail_support]
    rfl
  · show p.support.getLast? = _
    rw [List.getLast?_eq_some_getLast (by simp), Walk.getLast_support]

/-- **The precomputing algorithm** (in the spirit of Theorem 5, p.9): follow a walk computed in
advance from the known data, ignoring the revealed weights.  (Theorem 5 takes the walk that is
shortest under the lower bounds; for non-vacuity any covering walk suffices.) -/
noncomputable def precomputed : Algorithm where
  next K v := K.tour.getD v.walk.length K.t

/-- The precomputing algorithm walks along its precomputed walk. -/
theorem run_precomputed (I : Instance) :
    ∀ k, k < I.known.tour.length → run precomputed I k = I.known.tour.take (k + 1) := by
  obtain ⟨hs, -, hc, -⟩ := I.known.tour_spec
  intro k
  induction k with
  | zero =>
    intro _
    simp [run, List.take_one, hs]
  | succ k ih =>
    intro hk
    have hk' : k < I.known.tour.length := by omega
    have hrun := ih hk'
    have hlen : (run precomputed I k).length = k + 1 := by
      rw [hrun, List.length_take]; omega
    have hnext : precomputed.next I.known (view I (run precomputed I k)) =
        I.known.tour[k + 1] := by
      show I.known.tour.getD (run precomputed I k).length I.known.t = _
      rw [hlen, List.getD_eq_getElem _ _ hk]
    have hlast : (run precomputed I k).getLastD I.known.s = I.known.tour[k] := by
      rw [hrun, List.getLastD_eq_getLast?, List.getLast?_take]
      simp [hk']
    have hadj : I.known.G.Adj I.known.tour[k] I.known.tour[k + 1] :=
      List.IsChain.getElem hc k hk
    simp only [run]
    rw [hnext, hlast]
    simp only [hadj, ↓reduceIte]
    rw [hrun, List.take_add_one (i := k + 1),
      List.getElem?_eq_getElem hk]
    rfl

/-- **The precomputing algorithm explores every instance.** -/
theorem precomputed_solves (I : Instance) : Solves precomputed I := by
  obtain ⟨hs, ht, -, hall⟩ := I.known.tour_spec
  have hne : I.known.tour ≠ [] := by intro h; simp [h] at hs
  have hpos : 0 < I.known.tour.length := List.length_pos_of_ne_nil hne
  refine ⟨I.known.tour.length - 1, ?_⟩
  rw [run_precomputed I _ (by omega), Nat.sub_add_cancel hpos, List.take_length]
  refine ⟨?_, hall⟩
  rw [List.getLastD_eq_getLast?, ht]
  rfl

/-- **Complete graph with one uniform announced interval** `[ℓ, θℓ]` on every edge (the setting of
Theorem 6, Corollary 8 and Theorem 10). -/
def Known.UniformComplete (K : Known) : Prop :=
  K.G = ⊤ ∧ ∃ ℓ θ : ℝ, ∀ e ∈ K.G.edgeSet, K.lo e = ℓ ∧ K.hi e = θ * ℓ

/-- With one uniform interval `[ℓ, θℓ]` and at least one edge, `ϑ = θ`. -/
theorem Known.vartheta_of_uniform (K : Known) {ℓ θ : ℝ}
    (hu : ∀ e ∈ K.G.edgeSet, K.lo e = ℓ ∧ K.hi e = θ * ℓ) (he : s(K.s, K.t) ∈ K.G.edgeSet) :
    K.vartheta = θ := by
  have : Nonempty K.G.edgeSet := ⟨⟨_, he⟩⟩
  have hℓ : 0 < ℓ := (hu _ he).1 ▸ K.lo_pos _ he
  have hc : ∀ e : K.G.edgeSet, K.hi e / K.lo e = θ := by
    rintro ⟨e, hmem⟩
    rw [(hu e hmem).1, (hu e hmem).2]
    field_simp
  simp only [Known.vartheta, hc, ciSup_const]

/-- On a complete graph with one uniform interval, that interval is `[ℓ, ϑℓ]`. -/
theorem Known.UniformComplete.vartheta {K : Known} (h : K.UniformComplete) :
    ∃ θ : ℝ, K.vartheta = θ ∧ ∀ e ∈ K.G.edgeSet, K.hi e = θ * K.lo e := by
  obtain ⟨hG, ℓ, θ, hu⟩ := h
  have he : s(K.s, K.t) ∈ K.G.edgeSet := by
    rw [hG]; simpa using K.s_ne_t
  refine ⟨θ, K.vartheta_of_uniform hu he, fun e hmem => ?_⟩
  rw [(hu e hmem).1, (hu e hmem).2]

/-- The known data of the graph `K₂`, announced interval `[1, θ]`, start `0`, end `1`. -/
noncomputable def pairKnown (θ : ℝ) (hθ : 1 ≤ θ) : Known where
  n := 2
  G := ⊤
  connected := connected_top
  lo := fun _ => 1
  hi := fun _ => θ
  lo_pos := fun _ _ => one_pos
  lo_le_hi := fun _ _ => hθ
  s := 0
  t := 1
  s_ne_t := by decide

/-- The instance on `K₂` with interval `[1, θ]` and true weight `1`. -/
noncomputable def pairInstance (θ : ℝ) (hθ : 1 ≤ θ) : Instance where
  known := pairKnown θ hθ
  w := fun _ => 1
  w_mem := fun _ _ => ⟨le_rfl, hθ⟩

/-- `K₂` with `[1, θ]` is a complete graph with one uniform interval. -/
theorem pairKnown_uniformComplete (θ : ℝ) (hθ : 1 ≤ θ) : (pairKnown θ hθ).UniformComplete :=
  ⟨rfl, 1, θ, fun _ _ => ⟨rfl, (mul_one θ).symm⟩⟩

/-- `K₂` with `[1, θ]` has `ϑ = θ`. -/
theorem pairKnown_vartheta (θ : ℝ) (hθ : 1 ≤ θ) : (pairKnown θ hθ).vartheta = θ :=
  (pairKnown θ hθ).vartheta_of_uniform (ℓ := 1) (fun _ _ => ⟨rfl, (mul_one θ).symm⟩)
    (by rw [SimpleGraph.mem_edgeSet]; exact (top_adj _ _).2 (pairKnown θ hθ).s_ne_t)

end MobilityMatters.Assemble.WeightEstimates
