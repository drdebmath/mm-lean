module

public import MobilityMatters.Formalization.Framework.Core
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

/-!
# Online exploration of weighted graphs revealed on visiting: the cycle class (task #727)

New, additive module (#299 contract item G2, vetted 24 Nov 2026).  The model of the variants
`cycles` (deterministic agent) and `cycles-randomized` (randomized agent) of `online-exploration`.
Sources: [Miyazaki2009Restricted] section 2, p.1621; [Baligacs2026Randomization] pp.1-6.

## The problem (Miyazaki p.1621, Baligacs p.1)

An undirected connected graph with distinct node labels and edge weights `≥ 0`; one agent starts at
the origin `s`.  "Initially, the searcher ... knows only the labels of the nodes adjacent to `o`, and
the length of edges connecting `o` with those neighborhood nodes.  Once the searcher visits a node
`v`, it learns the labels of nodes adjacent to `v` and the length of edges incident to `v`.  The
searcher has a sufficiently large memory so that it can store all information obtained so far"
(Miyazaki p.1621).  "The goal of the searcher is to visit all the nodes and return to the origin.
The cost of the searcher for the graph `G` is the total length of the tour" (p.1621); the measure is
the strict competitive ratio `ALG(G,s)/OPT(G)` (Baligacs p.2 and footnote 1:
`Alg(G,s) ≤ ρ·Opt(G)`, no additive constant), and for a randomized agent `E[ALG]/OPT` against an
oblivious adversary, the graph being fixed independently of the random choices (Baligacs p.3).

## The engine (general graphs, so that #152 can reuse it)

* `Instance`: a finite connected simple graph on `Fin n`, an injective labelling `label`, weights
  `w ≥ 0` and a start `s`.  The node identities `Fin n` are invisible to the agent: it sees labels.
* `View`: everything revealed so far, in labels: the walk (current node last) and `known a b`, the
  weight of the edge `{a,b}` if one endpoint has been visited (`none` otherwise).
* `Algorithm` (deterministic): the label of the next node from the view, or `none` (stop).
  `run` is the walk; once the walk has visited every node and stands at `s` (`Done`) it is frozen.
  `Explores`, `travelled` (the weight of the walk at that moment), `opt` (least weight of a closed
  walk from `s` along edges through every node, nodes and edges may repeat), `ratio`.
* `RAlgorithm` (behavioural randomization): a finite distribution `[(probability, choice)]` over the
  next move given the view, with real probabilities (`nonneg`, `sum_one`).  `law k` is the
  distribution of the walk after `k` steps; `expected` is `E[ALG]`, the supremum over `k` of the
  expected weight of the walks that are done by step `k` (they are frozen, so this is monotone);
  `RSolves`: done with probability tending to `1`, with a finite expected cost.

## The reading of `OPT = 0` (brief item 3)

A real `cost` cannot hold `ALG/0 = ∞`, and `x/0 = 0` in Lean would make the instances with
`OPT = 0 < ALG` free.  The models therefore **exclude the instances with `OPT = 0` by `admits`**
(`Admitted`), and `admitted_iff` characterises exactly the excluded instances: those whose
zero-weight edges connect all nodes (`opt_eq_zero_iff`).  On a cycle, by Fact 1 of
[Miyazaki2009Restricted] p.1621 ("OPT(C) = L if max ≤ L/2, and OPT(C) = 2(L − max) if
max > L/2"), these are exactly the cycles with at most one edge of positive weight.  On every
admitted instance the cost is the strict ratio, and `ratio_le_iff` shows `ratio ≤ ρ ↔ ALG ≤ ρ·OPT`.

## The cycle class

`IsCycle I`: `n ≥ 3` and the graph is Mathlib's `cycleGraph n`.  Since the agent sees only labels,
every labelled weighted cycle with a start is, up to renaming the invisible node identities, one of
these instances.

## Sanity facts (brief item 5, all proved)

(a) `clockwise_explores`, `cycles_clockwise_solves`; (b) `cycles_stayPut_fails`;
(c) `cycles_clockwise_cost_unit`; (d) `expected_dirac`, `rsolves_dirac`;
(e) `heavyTest`, `randHeavyTest` with `cycles_heavyTest_solves_triangle`,
`cyclesRandomized_randHeavyTest_solves_triangle`.
-/

namespace MobilityMatters.Assemble.OnlineExploration.WeightedCycles

open MobilityMatters.Formalization
open SimpleGraph Filter
open Classical

/-! ## Instances and views -/

/-- **An instance**: a finite connected simple graph on `Fin n` with distinct labels, edge weights
`≥ 0` (Miyazaki p.1621: "a non-negative weight") and a start node `s` (the origin). -/
structure Instance where
  n : ℕ
  G : SimpleGraph (Fin n)
  connected : G.Connected
  label : Fin n → ℕ
  label_inj : Function.Injective label
  w : Sym2 (Fin n) → ℝ
  w_nonneg : ∀ e, 0 ≤ w e
  s : Fin n

/-- **The view of the agent**, in labels: the walk so far (current node last) and `known a b`, the
weight of the edge `{a, b}` when it is revealed (an endpoint visited), `none` otherwise. -/
structure View where
  walk : List ℕ
  known : ℕ → ℕ → Option ℝ

namespace Instance

variable (I : Instance)

/-- The node with label `a`, if any. -/
noncomputable def node (a : ℕ) : Option (Fin I.n) :=
  if h : ∃ u, I.label u = a then some (Classical.choose h) else none

variable {I}

theorem node_eq_some {a : ℕ} {u : Fin I.n} : I.node a = some u ↔ I.label u = a := by
  unfold node
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact Classical.choose_spec h
    · intro hu; exact I.label_inj ((Classical.choose_spec h).trans hu.symm)
  · simp only [false_iff]
    exact fun hu => h ⟨u, hu⟩

theorem node_label (u : Fin I.n) : I.node (I.label u) = some u := node_eq_some.2 rfl

theorem node_eq_none {a : ℕ} (h : ∀ u, I.label u ≠ a) : I.node a = none := by
  unfold node
  rw [dif_neg]
  rintro ⟨u, hu⟩
  exact h u hu

variable (I)

/-- **The view after the walk `h`**: the labels of the walk, and the weight of every edge with a
visited endpoint (Miyazaki p.1621: on visiting `v` the agent learns the labels of `v`'s neighbours
and the weights of `v`'s incident edges; the start is visited at time `0`). -/
noncomputable def view (h : List (Fin I.n)) : View where
  walk := h.map I.label
  known a b := (I.node a).bind fun u => (I.node b).bind fun v =>
    if (u ∈ h ∨ v ∈ h) ∧ I.G.Adj u v then some (I.w s(u, v)) else none

variable {I}

theorem view_known_label (h : List (Fin I.n)) (u v : Fin I.n) :
    (I.view h).known (I.label u) (I.label v) =
      if (u ∈ h ∨ v ∈ h) ∧ I.G.Adj u v then some (I.w s(u, v)) else none := by
  simp [view, node_label]

theorem view_known_nonneg {h : List (Fin I.n)} {a b : ℕ} {r : ℝ}
    (hr : (I.view h).known a b = some r) : 0 ≤ r := by
  simp only [view] at hr
  cases ha : I.node a with
  | none => simp [ha] at hr
  | some u =>
    cases hb : I.node b with
    | none => simp [ha, hb] at hr
    | some v =>
      simp only [ha, hb, Option.bind_some] at hr
      split_ifs at hr
      · simp only [Option.some.injEq] at hr
        rw [← hr]; exact I.w_nonneg _

/-- The neighbours of a visited node, as the agent sees them. -/
theorem view_known_isSome {h : List (Fin I.n)} {u : Fin I.n} (hu : u ∈ h) (b : ℕ) :
    ((I.view h).known (I.label u) b).isSome = true ↔ ∃ v, I.G.Adj u v ∧ I.label v = b := by
  cases hb : I.node b with
  | none =>
    simp only [view, node_label, Option.bind_some, hb, Option.bind_none, Option.isSome_none,
      Bool.false_eq_true, false_iff, not_exists, not_and]
    intro v _ hv
    rw [← hv, node_label] at hb
    exact absurd hb (by simp)
  | some v =>
    rw [node_eq_some] at hb
    subst hb
    rw [view_known_label]
    constructor
    · intro hs
      split_ifs at hs with hc
      · exact ⟨v, hc.2, rfl⟩
      · simp at hs
    · rintro ⟨v', hadj, hv'⟩
      have := I.label_inj hv'
      subst this
      simp [hu, hadj]

end Instance

/-! ## Deterministic algorithms, runs, cost and optimum -/

/-- **A deterministic online algorithm**: the label of the next node from the view only, or `none`
(stop).  A label that is not a neighbour of the current node is not a move: the agent stays. -/
structure Algorithm where
  next : View → Option ℕ

/-- **The exploration is over**: the walk stands at the start and has visited every node
(Miyazaki p.1621: "visit all the nodes and return to the origin"). -/
def Done (I : Instance) (h : List (Fin I.n)) : Prop :=
  h.getLastD I.s = I.s ∧ ∀ v, v ∈ h

/-- **One move**: a finished walk is frozen; otherwise the agent crosses to the neighbour with the
chosen label, if there is one. -/
noncomputable def move (I : Instance) (c : Option ℕ) (h : List (Fin I.n)) : List (Fin I.n) :=
  if Done I h then h else
    match c.bind I.node with
    | some v => if I.G.Adj (h.getLastD I.s) v then h ++ [v] else h
    | none => h

/-- **The walk of a deterministic algorithm** after `k` decisions. -/
noncomputable def run (A : Algorithm) (I : Instance) : ℕ → List (Fin I.n)
  | 0 => [I.s]
  | k + 1 => move I (A.next (I.view (run A I k))) (run A I k)

/-- **The algorithm explores the instance**: its walk is done after finitely many steps. -/
abbrev Explores (A : Algorithm) (I : Instance) : Prop := ∃ k, Done I (run A I k)

/-- **The weight of a walk**: the sum of the weights of its consecutive edges. -/
def walkWeight {α : Type} (w : Sym2 α → ℝ) : List α → ℝ
  | a :: b :: l => w s(a, b) + walkWeight w (b :: l)
  | _ => 0

/-- **`ALG(G, s)`**: the weight of the walk at the moment it is done (junk `0` if never). -/
noncomputable def travelled (A : Algorithm) (I : Instance) : ℝ :=
  if h : Explores A I then walkWeight I.w (run A I (Nat.find h)) else 0

/-- **A feasible offline tour**: a closed walk from `s` along edges through every node. -/
def IsTour (I : Instance) (P : List (Fin I.n)) : Prop :=
  P.head? = some I.s ∧ P.getLast? = some I.s ∧ P.IsChain I.G.Adj ∧ ∀ v, v ∈ P

/-- **`OPT(G)`**: the least weight of a feasible offline tour. -/
noncomputable def opt (I : Instance) : ℝ := sInf (walkWeight I.w '' {P | IsTour I P})

/-- **The strict competitive ratio on the instance**, `ALG/OPT` (meaningful on the admitted
instances, where `OPT > 0`). -/
noncomputable def ratio (A : Algorithm) (I : Instance) : ℝ := travelled A I / opt I

theorem walkWeight_nonneg {α : Type} {w : Sym2 α → ℝ} (hw : ∀ e, 0 ≤ w e) :
    ∀ l : List α, 0 ≤ walkWeight w l
  | a :: b :: l => by
    have := walkWeight_nonneg hw (b :: l)
    have := hw s(a, b)
    simp only [walkWeight]; linarith
  | [_] => le_refl _
  | [] => le_refl _

theorem opt_nonneg (I : Instance) : 0 ≤ opt I :=
  Real.sInf_nonneg (by rintro _ ⟨P, -, rfl⟩; exact walkWeight_nonneg I.w_nonneg P)

theorem travelled_nonneg (A : Algorithm) (I : Instance) : 0 ≤ travelled A I := by
  unfold travelled
  split_ifs
  · exact walkWeight_nonneg I.w_nonneg _
  · exact le_refl _

/-- **The strict ratio reading**: on an instance with `OPT > 0`, `ratio ≤ ρ` says exactly
`ALG ≤ ρ · OPT` (Baligacs footnote 1). -/
theorem ratio_le_iff {A : Algorithm} {I : Instance} (h : 0 < opt I) (ρ : ℝ) :
    ratio A I ≤ ρ ↔ travelled A I ≤ ρ * opt I := by
  unfold ratio
  exact div_le_iff₀ h

/-! ## `OPT = 0`, characterised -/

/-- The subgraph of the zero-weight edges. -/
def zeroGraph (I : Instance) : SimpleGraph (Fin I.n) where
  Adj u v := I.G.Adj u v ∧ I.w s(u, v) = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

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

/-- A connected graph has a closed covering walk from `s`, as a list. -/
theorem exists_tour_of {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (s : V) :
    ∃ P : List V, P.head? = some s ∧ P.getLast? = some s ∧ P.IsChain G.Adj ∧ ∀ v, v ∈ P := by
  obtain ⟨p, hp⟩ := exists_covering_walk hG s s
  refine ⟨p.support, ?_, ?_, p.isChain_adj_support, hp⟩
  · rw [← p.cons_tail_support]; rfl
  · rw [List.getLast?_eq_some_getLast (by simp), Walk.getLast_support]

theorem exists_tour (I : Instance) : ∃ P, IsTour I P := exists_tour_of I.connected I.s

theorem walkWeight_eq_zero {α : Type} {w : Sym2 α → ℝ} :
    ∀ l : List α, l.IsChain (fun a b => w s(a, b) = 0) → walkWeight w l = 0
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    simp only [walkWeight, h.1, walkWeight_eq_zero (b :: l) h.2, add_zero]
  | [_], _ => rfl
  | [], _ => rfl

/-- **`OPT = 0` exactly when the zero-weight edges connect all nodes.** -/
theorem opt_eq_zero_iff (I : Instance) : opt I = 0 ↔ (zeroGraph I).Connected := by
  classical
  constructor
  · intro h0
    by_contra hZ
    -- the positive edge weights of `G`
    set S := Finset.univ.filter (fun e : Sym2 (Fin I.n) => e ∈ I.G.edgeSet ∧ 0 < I.w e) with hS
    by_cases hne : S.Nonempty
    · set μ := S.inf' hne I.w with hμ
      have hμpos : 0 < μ := (Finset.lt_inf'_iff hne).2 (fun e he => (Finset.mem_filter.1 he).2.2)
      have hge : ∀ u v, I.G.Adj u v → I.w s(u, v) ≠ 0 → μ ≤ I.w s(u, v) := by
        intro u v huv hw
        apply Finset.inf'_le
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, huv, lt_of_le_of_ne (I.w_nonneg _)
          (Ne.symm hw)⟩
      -- a walk lighter than `μ` stays in one zero-component
      have reach : ∀ (l : List (Fin I.n)) (a : Fin I.n), (a :: l).IsChain I.G.Adj →
          walkWeight I.w (a :: l) < μ → ∀ x ∈ a :: l, (zeroGraph I).Reachable a x := by
        intro l
        induction l with
        | nil =>
          intro a _ _ x hx
          rw [List.mem_singleton] at hx; subst hx; rfl
        | cons b t ih =>
          intro a hc hlt x hx
          rw [List.isChain_cons_cons] at hc
          have h1 := I.w_nonneg s(a, b)
          have h2 := walkWeight_nonneg I.w_nonneg (b :: t)
          simp only [walkWeight] at hlt
          have hw0 : I.w s(a, b) = 0 := by
            by_contra hw
            have := hge a b hc.1 hw
            linarith
          have hab : (zeroGraph I).Adj a b := ⟨hc.1, hw0⟩
          have ih' := ih b hc.2 (by linarith)
          rcases List.mem_cons.1 hx with rfl | hx
          · rfl
          · exact hab.reachable.trans (ih' x hx)
      have hall : ∀ P, IsTour I P → μ ≤ walkWeight I.w P := by
        rintro P ⟨hhd, -, hch, hcov⟩
        by_contra hlt
        push_neg at hlt
        obtain ⟨t, rfl⟩ : ∃ t, P = I.s :: t := by
          cases P with
          | nil => simp at hhd
          | cons a t => simp only [List.head?_cons, Option.some.injEq] at hhd; exact ⟨t, by rw [hhd]⟩
        have hr := reach t I.s hch hlt
        apply hZ
        have : Nonempty (Fin I.n) := ⟨I.s⟩
        exact ⟨fun u v => (hr u (hcov u)).symm.trans (hr v (hcov v))⟩
      obtain ⟨P0, hP0⟩ := exists_tour I
      have : μ ≤ opt I :=
        le_csInf ⟨_, P0, hP0, rfl⟩ (by rintro _ ⟨P, hP, rfl⟩; exact hall P hP)
      linarith
    · apply hZ
      have hle : I.G ≤ zeroGraph I := by
        intro u v huv
        refine ⟨huv, ?_⟩
        by_contra hw
        exact hne ⟨s(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, huv,
          lt_of_le_of_ne (I.w_nonneg _) (Ne.symm hw)⟩⟩
      exact I.connected.mono hle
  · intro hZ
    obtain ⟨P, hhd, hlast, hch, hcov⟩ := exists_tour_of hZ I.s
    have hT : IsTour I P := ⟨hhd, hlast, hch.imp (fun _ _ h => h.1), hcov⟩
    have h0 : walkWeight I.w P = 0 := walkWeight_eq_zero P (hch.imp (fun _ _ h => h.2))
    apply le_antisymm _ (opt_nonneg I)
    rw [← h0]
    exact csInf_le ⟨0, by rintro _ ⟨Q, -, rfl⟩; exact walkWeight_nonneg I.w_nonneg Q⟩ ⟨P, hT, rfl⟩

/-! ## The cycle class and the admitted instances -/

/-- **The cycle class**: `n ≥ 3` and the graph is the cycle on `Fin n`. -/
def IsCycle (I : Instance) : Prop := 3 ≤ I.n ∧ I.G = cycleGraph I.n

/-- **The admitted instances**: cycles with `OPT > 0` (see the module docstring). -/
def Admitted (I : Instance) : Prop := IsCycle I ∧ 0 < opt I

/-- **Exactly the excluded cycles**: a cycle is not admitted iff its zero-weight edges connect all
nodes (by Fact 1 of [Miyazaki2009Restricted] p.1621, iff at most one edge has positive weight). -/
theorem admitted_iff (I : Instance) : Admitted I ↔ IsCycle I ∧ ¬(zeroGraph I).Connected := by
  unfold Admitted
  rw [← opt_eq_zero_iff]
  have := opt_nonneg I
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.ne'⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_le_of_ne this (Ne.symm h2)⟩

/-- A cycle instance from its parts. -/
abbrev cycInst (n : ℕ) (hn : 3 ≤ n) (label : Fin n → ℕ) (hinj : Function.Injective label)
    (w : Sym2 (Fin n) → ℝ) (hw : ∀ e, 0 ≤ w e) (s : Fin n) : Instance where
  n := n
  G := cycleGraph n
  connected := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact cycleGraph_connected
  label := label
  label_inj := hinj
  w := w
  w_nonneg := hw
  s := s

theorem isCycle_cycInst (n : ℕ) (hn : 3 ≤ n) label hinj w hw s :
    IsCycle (cycInst n hn label hinj w hw s) := ⟨hn, rfl⟩

/-- **The all-weights-`1` cycle** on `n ≥ 3` nodes, labels `0, …, n-1`, start `0`. -/
abbrev unitCycle (n : ℕ) (hn : 3 ≤ n) : Instance :=
  cycInst n hn Fin.val Fin.val_injective (fun _ => 1) (fun _ => zero_le_one) ⟨0, by omega⟩

/-- The unit triangle. -/
abbrev triangle : Instance := unitCycle 3 le_rfl

/-! ## Randomized algorithms -/

/-- **A randomized online algorithm** (behavioural randomization): a finite distribution over the
next move, given the view, with real probabilities (Baligacs Def 6 p.6 has real `p_dir`). -/
structure RAlgorithm where
  next : View → List (ℝ × Option ℕ)
  nonneg : ∀ v, ∀ x ∈ next v, 0 ≤ x.1
  sum_one : ∀ v, ((next v).map Prod.fst).sum = 1

/-- **The law of the walk after `k` steps**, a list of (probability, walk); the graph is fixed in
advance (oblivious adversary, Baligacs p.3). -/
noncomputable def law (R : RAlgorithm) (I : Instance) : ℕ → List (ℝ × List (Fin I.n))
  | 0 => [(1, [I.s])]
  | k + 1 => (law R I k).flatMap fun ph =>
      (R.next (I.view ph.2)).map fun qc => (ph.1 * qc.1, move I qc.2 ph.2)

/-- The probability that the walk is done by step `k`. -/
noncomputable def doneMass (R : RAlgorithm) (I : Instance) (k : ℕ) : ℝ :=
  ((law R I k).map fun ph => if Done I ph.2 then ph.1 else 0).sum

/-- The expected cost of the walks done by step `k`. -/
noncomputable def partialCost (R : RAlgorithm) (I : Instance) (k : ℕ) : ℝ :=
  ((law R I k).map fun ph => if Done I ph.2 then ph.1 * walkWeight I.w ph.2 else 0).sum

/-- **`E[ALG]`**: the supremum of the expected cost of the walks done by step `k`. -/
noncomputable def expected (R : RAlgorithm) (I : Instance) : ℝ := ⨆ k, partialCost R I k

/-- **The randomized algorithm explores the instance**: done with probability tending to `1`, with
a finite expected cost. -/
def RSolves (R : RAlgorithm) (I : Instance) : Prop :=
  Tendsto (doneMass R I) atTop (nhds 1) ∧ BddAbove (Set.range (partialCost R I))

/-- **The ratio `E[ALG]/OPT`** on the instance. -/
noncomputable def eratio (R : RAlgorithm) (I : Instance) : ℝ := expected R I / opt I

/-- **A deterministic algorithm as a Dirac randomized one.** -/
noncomputable def Algorithm.dirac (A : Algorithm) : RAlgorithm where
  next v := [(1, A.next v)]
  nonneg v x hx := by simp only [List.mem_singleton] at hx; subst hx; exact zero_le_one
  sum_one v := by simp

/-! ## The two models -/

/-- **The model of `cycles`**: deterministic agent, cost `ALG/OPT` on the admitted instances. -/
noncomputable def cycles (assumptions : Assumptions) : Model where
  assumptions := assumptions
  World := Instance
  Algo := Algorithm
  goal A I := Explores A I
  Solves A I := Explores A I
  team _ := 1
  size I := I.n
  edges I := Nat.card I.G.edgeSet
  degree I := Finset.univ.sup fun v => Nat.card (I.G.neighborSet v)
  agents _ := 1
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0
  cost A I := ratio A I
  admits _ I := Admitted I

/-- **The model of `cycles-randomized`**: randomized agent, cost `E[ALG]/OPT`. -/
noncomputable def cyclesRandomized (assumptions : Assumptions) : Model where
  assumptions := assumptions
  World := Instance
  Algo := RAlgorithm
  goal R I := RSolves R I
  Solves R I := RSolves R I
  team _ := 1
  size I := I.n
  edges I := Nat.card I.G.edgeSet
  degree I := Finset.univ.sup fun v => Nat.card (I.G.neighborSet v)
  agents _ := 1
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0
  cost R I := eratio R I
  admits _ I := Admitted I

/-! ## Frozen runs and Dirac algorithms (sanity fact (d)) -/

theorem run_succ_of_done {A : Algorithm} {I : Instance} {k : ℕ} (h : Done I (run A I k)) :
    run A I (k + 1) = run A I k := by
  simp only [run, move, if_pos h]

theorem run_add_of_done {A : Algorithm} {I : Instance} {k : ℕ} (h : Done I (run A I k)) :
    ∀ j, run A I (k + j) = run A I k
  | 0 => rfl
  | j + 1 => by
    rw [← Nat.add_assoc, run_succ_of_done (by rw [run_add_of_done h j]; exact h),
      run_add_of_done h j]

theorem run_eq_find {A : Algorithm} {I : Instance} (hE : Explores A I) {k : ℕ}
    (hk : Done I (run A I k)) : run A I k = run A I (Nat.find hE) := by
  have hle : Nat.find hE ≤ k := Nat.find_min' hE hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact run_add_of_done (Nat.find_spec hE) j

/-- A randomized algorithm that, along the run of `A`, is the Dirac distribution of `A`'s move. -/
def DiracAlong (R : RAlgorithm) (A : Algorithm) (I : Instance) : Prop :=
  ∀ k, R.next (I.view (run A I k)) = [(1, A.next (I.view (run A I k)))]

theorem law_of_diracAlong {R : RAlgorithm} {A : Algorithm} {I : Instance}
    (hR : DiracAlong R A I) : ∀ k, law R I k = [(1, run A I k)]
  | 0 => rfl
  | k + 1 => by
    simp only [law, law_of_diracAlong hR k, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hR k, List.map_cons, List.map_nil, one_mul, run]

theorem partialCost_of_diracAlong {R : RAlgorithm} {A : Algorithm} {I : Instance}
    (hR : DiracAlong R A I) (k : ℕ) :
    partialCost R I k = if Done I (run A I k) then walkWeight I.w (run A I k) else 0 := by
  simp only [partialCost, law_of_diracAlong hR k, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, one_mul]

theorem doneMass_of_diracAlong {R : RAlgorithm} {A : Algorithm} {I : Instance}
    (hR : DiracAlong R A I) (k : ℕ) :
    doneMass R I k = if Done I (run A I k) then 1 else 0 := by
  simp only [doneMass, law_of_diracAlong hR k, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]

theorem partialCost_le_of_diracAlong {R : RAlgorithm} {A : Algorithm} {I : Instance}
    (hR : DiracAlong R A I) (k : ℕ) : partialCost R I k ≤ travelled A I := by
  rw [partialCost_of_diracAlong hR]
  split_ifs with hk
  · have hE : Explores A I := ⟨k, hk⟩
    unfold travelled
    rw [dif_pos hE, run_eq_find hE hk]
  · exact travelled_nonneg A I

/-- Along a Dirac-like randomized algorithm, the expected cost is the deterministic cost. -/
theorem expected_of_diracAlong {R : RAlgorithm} {A : Algorithm} {I : Instance}
    (hR : DiracAlong R A I) : expected R I = travelled A I := by
  unfold expected
  by_cases hE : Explores A I
  · apply le_antisymm (ciSup_le (partialCost_le_of_diracAlong hR))
    have hb : BddAbove (Set.range (partialCost R I)) :=
      ⟨travelled A I, by rintro _ ⟨k, rfl⟩; exact partialCost_le_of_diracAlong hR k⟩
    refine le_ciSup_of_le hb (Nat.find hE) (le_of_eq ?_)
    rw [partialCost_of_diracAlong hR, if_pos (Nat.find_spec hE)]
    unfold travelled
    rw [dif_pos hE]
  · have h0 : ∀ k, partialCost R I k = 0 := by
      intro k
      rw [partialCost_of_diracAlong hR, if_neg (fun hk => hE ⟨k, hk⟩)]
    simp only [h0, ciSup_const]
    unfold travelled
    rw [dif_neg hE]

/-- Along a Dirac-like randomized algorithm, exploring transfers. -/
theorem rsolves_of_diracAlong {R : RAlgorithm} {A : Algorithm} {I : Instance}
    (hR : DiracAlong R A I) (hE : Explores A I) : RSolves R I := by
  refine ⟨?_, ⟨travelled A I, by rintro _ ⟨k, rfl⟩; exact partialCost_le_of_diracAlong hR k⟩⟩
  apply tendsto_const_nhds.congr'
  rw [EventuallyEq, eventually_atTop]
  refine ⟨Nat.find hE, fun k hk => ?_⟩
  rw [doneMass_of_diracAlong hR, if_pos]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [run_add_of_done (Nat.find_spec hE) j]
  exact Nat.find_spec hE

/-- **Sanity fact (d)**: a deterministic algorithm seen as a Dirac randomized one has the same
expected cost. -/
theorem expected_dirac (A : Algorithm) (I : Instance) : expected A.dirac I = travelled A I :=
  expected_of_diracAlong (fun _ => rfl)

theorem eratio_dirac (A : Algorithm) (I : Instance) : eratio A.dirac I = ratio A I := by
  unfold eratio ratio; rw [expected_dirac]

theorem rsolves_dirac {A : Algorithm} {I : Instance} (h : Explores A I) : RSolves A.dirac I :=
  rsolves_of_diracAlong (fun _ => rfl) h

/-! ## Views: derived quantities -/

namespace View

variable (v : View)

/-- the current node -/
def cur : ℕ := v.walk.getLastD 0
/-- the start -/
def start : ℕ := v.walk.headD 0
/-- the previous node of the walk -/
def prev : ℕ := v.walk.dropLast.getLastD 0
/-- `b` is a known neighbour of `a` -/
def Nbr (a b : ℕ) : Prop := (v.known a b).isSome = true
/-- the known weight of `{a, b}` (`0` if unknown) -/
def wt (a b : ℕ) : ℝ := (v.known a b).getD 0

/-- The least label of a known neighbour of the current node with property `P`. -/
noncomputable def pick (P : ℕ → Prop) : Option ℕ :=
  if h : ∃ b, v.Nbr v.cur b ∧ P b then some (Nat.find h) else none

/-- A visited node with a known unvisited neighbour (an endpoint of a boundary edge). -/
def Frontier (x : ℕ) : Prop := x ∈ v.walk ∧ ∃ b, v.Nbr x b ∧ b ∉ v.walk

/-- The least known unvisited neighbour of `x`. -/
noncomputable def unvisitedNbr (x : ℕ) : Option ℕ :=
  if h : ∃ b, v.Nbr x b ∧ b ∉ v.walk then some (Nat.find h) else none

/-- The weight of a list of labels, along known edges. -/
def chainWeight : List ℕ → ℝ
  | a :: b :: l => v.wt a b + chainWeight (b :: l)
  | _ => 0

/-- A path from `x` to `y` through visited nodes along known edges. -/
def InnerPath (x y : ℕ) (L : List ℕ) : Prop :=
  L.head? = some x ∧ L.getLast? = some y ∧ (∀ a ∈ L, a ∈ v.walk) ∧ L.IsChain v.Nbr

/-- The distance from `x` to `y` through the explored part. -/
noncomputable def dist (x y : ℕ) : ℝ := sInf (v.chainWeight '' {L | v.InnerPath x y L})

/-- The first step of a shortest explored path from the current node to `t`. -/
noncomputable def toward (t : ℕ) : Option ℕ :=
  v.pick fun y => y ∈ v.walk ∧ v.wt v.cur y + v.dist y t = v.dist v.cur t

/-- The lighter edge at the current node (ties: least label). -/
noncomputable def lighter : Option ℕ :=
  v.pick fun y => ∀ z, v.Nbr v.cur z → v.wt v.cur y ≤ v.wt v.cur z

end View

/-! ## The clockwise tour (sanity facts (a) and (c)) -/

/-- **The clockwise tour**: first to the least-labelled neighbour, then always to the neighbour
that is not the previous node; stop when back at the start. -/
noncomputable def clockwise : Algorithm where
  next v :=
    if v.walk.length ≤ 1 then v.pick fun _ => True
    else if v.cur = v.start then none
    else v.pick fun b => b ≠ v.prev

/-- The neighbour chosen by `pick` at a visited current node. -/
theorem pick_view {I : Instance} {h : List (Fin I.n)} {u : Fin I.n} (hu : u ∈ h)
    (hcur : (I.view h).cur = I.label u) {P : ℕ → Prop}
    (hex : ∃ v, I.G.Adj u v ∧ P (I.label v)) :
    ∃ v, I.G.Adj u v ∧ P (I.label v) ∧ (I.view h).pick P = some (I.label v) := by
  have hex' : ∃ b, (I.view h).Nbr (I.view h).cur b ∧ P b := by
    obtain ⟨v, hv, hP⟩ := hex
    exact ⟨I.label v, by
      rw [View.Nbr, hcur, Instance.view_known_isSome hu]; exact ⟨v, hv, rfl⟩, hP⟩
  set b := Nat.find hex' with hb
  have hs : (I.view h).Nbr (I.label u) b ∧ P b := by
    have := Nat.find_spec hex'
    rw [← hb, hcur] at this
    exact this
  rw [View.Nbr, Instance.view_known_isSome hu] at hs
  obtain ⟨⟨v, hv, hlab⟩, hP⟩ := hs
  refine ⟨v, hv, hlab ▸ hP, ?_⟩
  unfold View.pick
  rw [dif_pos hex', ← hb, hlab]

section Ring

open Fin.NatCast Fin.CommRing

variable {m : ℕ}

theorem ring_adj {u v : Fin (m + 3)} : (cycleGraph (m + 3)).Adj u v ↔ v = u - 1 ∨ v = u + 1 := by
  have h := @cycleGraph_neighborSet (m + 1) u
  have : v ∈ (cycleGraph (m + 1 + 2)).neighborSet u ↔
      v ∈ ({u - 1, u + 1} : Set (Fin (m + 1 + 2))) := by rw [h]
  simpa using this

theorem ring_adj_c {c : Fin (m + 3)} (hc : c = 1 ∨ c = -1) {u v : Fin (m + 3)} :
    (cycleGraph (m + 3)).Adj u v ↔ v = u + c ∨ v = u - c := by
  rw [ring_adj]
  rcases hc with rfl | rfl
  · tauto
  · rw [sub_neg_eq_add, ← sub_eq_add_neg]

theorem natCast_ne_zero_of_lt {k : ℕ} (h0 : 0 < k) (hk : k < m + 3) : (k : Fin (m + 3)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hk, Fin.val_zero] at this
  omega

theorem c_mul_c {c : Fin (m + 3)} (hc : c = 1 ∨ c = -1) : c * c = 1 := by
  rcases hc with rfl | rfl <;> simp

theorem c_add_c_ne {c : Fin (m + 3)} (hc : c = 1 ∨ c = -1) : c + c ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : Fin (m + 3)) = 0 := by
    have : ((2 : ℕ) : Fin (m + 3)) = (c + c) * c := by
      rw [add_mul, c_mul_c hc]; push_cast; ring
    rw [this, h, zero_mul]
  exact natCast_ne_zero_of_lt (by norm_num) (by omega) h2

/-- The position after `j` steps in direction `c`. -/
def pos (s c : Fin (m + 3)) (j : ℕ) : Fin (m + 3) := s + (j : Fin (m + 3)) * c

/-- The walk of `k` steps in direction `c`. -/
def tour (s c : Fin (m + 3)) (k : ℕ) : List (Fin (m + 3)) := (List.range (k + 1)).map (pos s c)

theorem pos_zero (s c : Fin (m + 3)) : pos s c 0 = s := by simp [pos]

theorem pos_succ (s c : Fin (m + 3)) (j : ℕ) : pos s c (j + 1) = pos s c j + c := by
  simp only [pos]; push_cast; ring

theorem pos_ne_start {s c : Fin (m + 3)} (hc : c = 1 ∨ c = -1) {k : ℕ} (h0 : 0 < k)
    (hk : k < m + 3) : pos s c k ≠ s := by
  intro h
  have h1 : (k : Fin (m + 3)) * c = 0 := by
    have := congrArg (· - s) h; simpa [pos] using this
  have h2 : (k : Fin (m + 3)) = 0 := by
    have := congrArg (· * c) h1
    simpa [mul_assoc, c_mul_c hc] using this
  exact natCast_ne_zero_of_lt h0 hk h2

theorem tour_succ (s c : Fin (m + 3)) (k : ℕ) : tour s c (k + 1) = tour s c k ++ [pos s c (k + 1)] := by
  simp only [tour, List.range_succ (n := k + 1), List.map_append, List.map_cons, List.map_nil]

theorem tour_zero (s c : Fin (m + 3)) : tour s c 0 = [s] := by simp [tour, pos]

theorem tour_getLastD (s c : Fin (m + 3)) (k : ℕ) (d : Fin (m + 3)) :
    (tour s c k).getLastD d = pos s c k := by
  cases k with
  | zero => simp [tour_zero, pos_zero]
  | succ k => rw [tour_succ, List.getLastD_concat]

theorem tour_map_getLastD {β : Type} (f : Fin (m + 3) → β) (s c : Fin (m + 3)) (k : ℕ) (d : β) :
    ((tour s c k).map f).getLastD d = f (pos s c k) := by
  cases k with
  | zero => simp [tour_zero, pos_zero]
  | succ k => rw [tour_succ, List.map_append, List.map_cons, List.map_nil, List.getLastD_concat]

theorem tour_map_headD {β : Type} (f : Fin (m + 3) → β) (s c : Fin (m + 3)) (k : ℕ) (d : β) :
    ((tour s c k).map f).headD d = f s := by
  simp [tour, List.range_succ_eq_map, pos_zero]

theorem mem_tour {s c : Fin (m + 3)} {j k : ℕ} (hj : j ≤ k) : pos s c j ∈ tour s c k := by
  simp only [tour, List.mem_map, List.mem_range]
  exact ⟨j, by omega, rfl⟩

theorem tour_length (s c : Fin (m + 3)) (k : ℕ) : (tour s c k).length = k + 1 := by
  simp [tour]

theorem tour_isChain {s c : Fin (m + 3)} (hc : c = 1 ∨ c = -1) (k : ℕ) :
    (tour s c k).IsChain (cycleGraph (m + 3)).Adj := by
  unfold tour
  rw [List.isChain_map, List.isChain_range_succ]
  intro j _
  rw [ring_adj_c hc, pos_succ]
  exact Or.inl rfl

theorem tour_covers {s c : Fin (m + 3)} (hc : c = 1 ∨ c = -1) (v : Fin (m + 3)) :
    v ∈ tour s c (m + 3) := by
  have hj : ((v - s) * c).val ≤ m + 3 := by have := ((v - s) * c).isLt; omega
  have := mem_tour (s := s) (c := c) hj
  have he : pos s c ((v - s) * c).val = v := by
    simp only [pos, Fin.cast_val_eq_self, mul_assoc, c_mul_c hc, mul_one]; abel
  rwa [he] at this

theorem tour_done_last (s c : Fin (m + 3)) : pos s c (m + 3) = s := by
  simp [pos]

variable (label : Fin (m + 3) → ℕ) (hinj : Function.Injective label) (w : Sym2 (Fin (m + 3)) → ℝ)
  (hw : ∀ e, 0 ≤ w e) (s : Fin (m + 3))

/-- **The run of the clockwise tour on a cycle**: around the cycle in the direction of its first
move. -/
theorem clockwise_run :
    ∃ c : Fin (m + 3), (c = 1 ∨ c = -1) ∧ ∀ k ≤ m + 3,
      run clockwise (cycInst (m + 3) (by omega) label hinj w hw s) k = tour s c k := by
  set I := cycInst (m + 3) (by omega) label hinj w hw s with hI
  -- the first move
  have h0 : ∃ v : Fin (m + 3), (cycleGraph (m + 3)).Adj s v ∧ True :=
    ⟨(s + 1 : Fin (m + 3)), by rw [ring_adj]; exact Or.inr rfl, trivial⟩
  obtain ⟨v0, hv0, -, hpick0⟩ := pick_view (I := I) (h := [s]) (u := s) (P := fun _ => True)
    (List.mem_singleton_self _) (by simp [View.cur, Instance.view, I]) h0
  have hv0' : v0 = s - 1 ∨ v0 = s + 1 := ring_adj.1 hv0
  set c := v0 - s with hcdef
  have hc : c = 1 ∨ c = -1 := by
    rcases hv0' with h | h <;> [right; left] <;> rw [hcdef, h] <;> abel
  have hv0c : v0 = pos s c 1 := by simp [pos, hcdef]
  refine ⟨c, hc, ?_⟩
  have hstep : ∀ j, j + 1 ≤ m + 3 → run clockwise I (j + 1) = tour s c (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hnd : ¬ Done I [s] := by
        rintro ⟨-, hall⟩
        have := hall (s + c)
        rw [List.mem_singleton] at this
        have h2 : c = 0 := by simpa using this
        rcases hc with h | h <;> rw [h2] at h <;> simp at h
      show move I (clockwise.next (I.view [s])) [s] = _
      have hn : clockwise.next (I.view [s]) = some (I.label v0) := by
        simp only [clockwise]
        rw [if_pos (by simp [Instance.view]), hpick0]
      rw [hn, move, if_neg hnd, Option.bind_some, Instance.node_label]
      dsimp only
      rw [if_pos (show I.G.Adj ([s].getLastD I.s) v0 from hv0), tour_succ, tour_zero, hv0c]
    | succ j ih =>
      intro hj
      have hrun := ih (by omega)
      show move I (clockwise.next (I.view (run clockwise I (j + 1)))) (run clockwise I (j + 1)) = _
      rw [hrun]
      set u := pos s c (j + 1) with hu
      have hwalk : (I.view (tour s c (j + 1))).walk = (tour s c (j + 1)).map I.label := rfl
      have hcur : (I.view (tour s c (j + 1))).cur = I.label u := by
        rw [View.cur, hwalk, tour_map_getLastD]
      have hstart : (I.view (tour s c (j + 1))).start = I.label s := by
        rw [View.start, hwalk, tour_map_headD]
      have hprev : (I.view (tour s c (j + 1))).prev = I.label (pos s c j) := by
        rw [View.prev, hwalk, tour_succ, List.map_append, List.map_cons, List.map_nil,
          List.dropLast_concat, tour_map_getLastD]
      have hne : u ≠ s := pos_ne_start hc (by omega) (by omega)
      have hmem : u ∈ tour s c (j + 1) := mem_tour le_rfl
      have hnext2 : pos s c (j + 2) ≠ pos s c j := by
        rw [pos_succ, pos_succ]
        intro h
        apply c_add_c_ne hc
        have := congrArg (· - pos s c j) h
        simpa [add_assoc] using this
      have hex : ∃ v, I.G.Adj u v ∧ I.label v ≠ I.label (pos s c j) :=
        ⟨pos s c (j + 2), by
          show (cycleGraph (m + 3)).Adj u _
          rw [ring_adj_c hc, hu, ← pos_succ]; exact Or.inl rfl,
          fun h => hnext2 (I.label_inj h)⟩
      obtain ⟨v, hv, hvne, hpk⟩ := pick_view (P := fun b => b ≠ I.label (pos s c j)) hmem hcur hex
      have hvnext : v = pos s c (j + 2) := by
        have h' : v = u + c ∨ v = u - c := (ring_adj_c hc).1 hv
        rcases h' with h' | h'
        · rw [h', hu, ← pos_succ]
        · exfalso; apply hvne
          rw [h', hu, pos_succ]; simp
      have hn : clockwise.next (I.view (tour s c (j + 1))) = some (I.label v) := by
        simp only [clockwise]
        rw [if_neg (by rw [hwalk, List.length_map, tour_length]; omega), hcur, hstart,
          if_neg (fun h => hne (I.label_inj h)), hprev, hpk]
      have hnd : ¬ Done I (tour s c (j + 1)) := by
        rintro ⟨hl, -⟩
        apply hne
        have : (tour s c (j + 1)).getLastD I.s = u := tour_getLastD _ _ _ _
        rw [← this]; exact hl
      rw [hn, move, if_neg hnd, Option.bind_some, Instance.node_label,
        tour_getLastD, ← hu]
      dsimp only
      rw [if_pos hv, hvnext]
      exact (tour_succ s c (j + 1)).symm
  intro k hk
  cases k with
  | zero => rw [tour_zero]; rfl
  | succ k => exact hstep k hk

end Ring

/-- **Sanity fact (a)**: the clockwise tour explores every cycle instance. -/
theorem clockwise_explores (I : Instance) (hI : IsCycle I) : Explores clockwise I := by
  obtain ⟨n, G, hconn, label, hinj, w, hw, s⟩ := I
  obtain ⟨hn, hG⟩ := hI
  simp only at hn hG
  subst hG
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨c, hc, hrun⟩ := clockwise_run label hinj w hw s
  refine ⟨m + 3, ?_⟩
  change Done (cycInst (m + 3) (by omega) label hinj w hw s) (run clockwise _ (m + 3))
  rw [hrun _ le_rfl]
  refine ⟨?_, tour_covers hc⟩
  change (tour s c (m + 3)).getLastD s = s
  rw [tour_getLastD, tour_done_last]

theorem cycles_clockwise_solves (a : Assumptions) (I : Instance) (h : (cycles a).admits clockwise I) :
    (cycles a).Solves clockwise I :=
  clockwise_explores I h.1

/-- The weight of a walk of unit edges is its number of steps. -/
theorem walkWeight_one {α : Type} : ∀ (a : α) (l : List α), walkWeight (fun _ => (1 : ℝ)) (a :: l) = l.length
  | _, [] => by simp [walkWeight]
  | a, b :: l => by
    simp only [walkWeight]
    rw [walkWeight_one b l]
    simp; ring

section Unit

open Fin.NatCast Fin.CommRing

variable (m : ℕ)

theorem tour_cons (s c : Fin (m + 3)) (k : ℕ) :
    tour s c k = s :: (List.range k).map (fun j => pos s c (j + 1)) := by
  simp [tour, List.range_succ_eq_map, pos_zero]

/-- `OPT` of the unit cycle on `n` nodes is `n`, attained by the clockwise tour. -/
theorem opt_unitCycle : opt (unitCycle (m + 3) (by omega)) = m + 3 := by
  have hlow : ∀ P : List (Fin (m + 3)), IsTour (unitCycle (m + 3) (by omega)) P →
      (m + 3 : ℝ) ≤ walkWeight (fun _ => (1 : ℝ)) P := by
    rintro P ⟨hhd, hlast, -, hcov⟩
    obtain ⟨t, rfl⟩ : ∃ t, P = (⟨0, by omega⟩ : Fin (m + 3)) :: t := by
      cases P with
      | nil => simp at hhd
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        exact ⟨t, by rw [hhd]⟩
    rw [walkWeight_one]
    have htne : t ≠ [] := by
      rintro rfl
      have h1 := hcov (⟨1, by omega⟩ : Fin (m + 3))
      simp only [List.mem_singleton] at h1
      have := congrArg Fin.val h1
      simp at this
    have hsub : ∀ v : Fin (m + 3), v ∈ t := by
      intro v
      rcases List.mem_cons.1 (hcov v) with h | h
      · subst h
        obtain ⟨t', x, rfl⟩ : ∃ t' x, t = t' ++ [x] := ⟨t.dropLast, t.getLast htne,
          (List.dropLast_append_getLast htne).symm⟩
        rw [← List.cons_append, List.getLast?_concat, Option.some.injEq] at hlast
        rw [hlast]; simp
      · exact h
    have hcard : m + 3 ≤ t.length := by
      have h1 : (Finset.univ : Finset (Fin (m + 3))) ⊆ t.toFinset := by
        intro v _; simp [hsub v]
      have h2 := Finset.card_le_card h1
      simp only [Finset.card_univ, Fintype.card_fin] at h2
      exact h2.trans (List.toFinset_card_le t)
    exact_mod_cast hcard
  obtain ⟨c, hc, -⟩ := clockwise_run Fin.val Fin.val_injective (fun _ => (1 : ℝ))
    (fun _ => zero_le_one) (⟨0, by omega⟩ : Fin (m + 3))
  have htour : IsTour (unitCycle (m + 3) (by omega)) (tour ⟨0, by omega⟩ c (m + 3)) := by
    refine ⟨?_, ?_, tour_isChain hc _, tour_covers hc⟩
    · rw [tour_cons]; rfl
    · rw [tour_succ, List.getLast?_concat, tour_done_last]
  have hw : walkWeight (fun _ => (1 : ℝ)) (tour (⟨0, by omega⟩ : Fin (m + 3)) c (m + 3)) = m + 3 := by
    rw [tour_cons, walkWeight_one, List.length_map, List.length_range]; push_cast; ring
  apply le_antisymm
  · rw [← hw]
    exact csInf_le ⟨0, by rintro _ ⟨Q, -, rfl⟩; exact walkWeight_nonneg (fun _ => zero_le_one) Q⟩
      ⟨_, htour, rfl⟩
  · exact le_csInf ⟨_, _, htour, rfl⟩ (by rintro _ ⟨P, hP, rfl⟩; exact hlow P hP)

/-- The run of the clockwise tour on the unit cycle. -/
theorem clockwise_run_unit : ∃ c : Fin (m + 3), (c = 1 ∨ c = -1) ∧ ∀ k ≤ m + 3,
    run clockwise (unitCycle (m + 3) (by omega)) k = tour ⟨0, by omega⟩ c k :=
  clockwise_run Fin.val Fin.val_injective (fun _ => (1 : ℝ)) (fun _ => zero_le_one) _

/-- `ALG` of the clockwise tour on the unit cycle on `n` nodes is `n`. -/
theorem travelled_clockwise_unit : travelled clockwise (unitCycle (m + 3) (by omega)) = m + 3 := by
  obtain ⟨c, hc, hrun⟩ := clockwise_run_unit m
  have hE : Explores clockwise (unitCycle (m + 3) (by omega)) :=
    clockwise_explores _ (isCycle_cycInst _ _ _ _ _ _ _)
  have hfind : Nat.find hE = m + 3 := by
    rw [Nat.find_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [hrun _ le_rfl]
      refine ⟨?_, tour_covers hc⟩
      change (tour _ c (m + 3)).getLastD _ = _
      rw [tour_getLastD, tour_done_last]
    · intro k hk hd
      rw [hrun k hk.le] at hd
      obtain ⟨hl, hall⟩ := hd
      change (tour _ c k).getLastD _ = _ at hl
      rw [tour_getLastD] at hl
      cases k with
      | zero =>
        have := hall (⟨0, by omega⟩ + c)
        rw [tour_zero, List.mem_singleton] at this
        have h2 : c = 0 := by simpa using this
        rcases hc with h | h <;> rw [h2] at h <;> simp at h
      | succ k => exact pos_ne_start hc (by omega) hk hl
  unfold travelled
  rw [dif_pos hE, hfind, hrun _ le_rfl]
  show walkWeight (fun _ => (1 : ℝ)) _ = _
  rw [tour_cons, walkWeight_one, List.length_map, List.length_range]; push_cast; ring

/-- **Sanity fact (c)**: on the all-weights-`1` cycle the clockwise tour has cost `1`. -/
theorem cycles_clockwise_cost_unit (a : Assumptions) :
    (cycles a).cost clockwise (unitCycle (m + 3) (by omega)) = 1 := by
  show ratio clockwise _ = 1
  unfold ratio
  rw [travelled_clockwise_unit, opt_unitCycle]
  have : (m + 3 : ℝ) ≠ 0 := by positivity
  exact div_self this

theorem admitted_unitCycle : Admitted (unitCycle (m + 3) (by omega)) :=
  ⟨isCycle_cycInst _ _ _ _ _ _ _, by rw [opt_unitCycle]; positivity⟩

end Unit

/-! ## The stay-put algorithm (sanity fact (b)) -/

/-- **Stay put**: never move. -/
def stayPut : Algorithm := ⟨fun _ => none⟩

theorem run_stayPut (I : Instance) : ∀ k, run stayPut I k = [I.s]
  | 0 => rfl
  | k + 1 => by
    show move I none (run stayPut I k) = _
    rw [run_stayPut I k]
    unfold move
    split_ifs <;> rfl

/-- **Sanity fact (b)**: the stay-put algorithm fails on an admitted instance. -/
theorem cycles_stayPut_fails (a : Assumptions) :
    ∃ I, (cycles a).admits stayPut I ∧ ¬ (cycles a).Solves stayPut I := by
  refine ⟨triangle, admitted_unitCycle 0, ?_⟩
  rintro ⟨k, hk⟩
  rw [run_stayPut] at hk
  have := hk.2 (⟨1, by decide⟩ : Fin 3)
  simp at this

/-! ## HeavyTest and RandHeavyTest (sanity fact (e)) -/

/-- The kind of decision a threshold algorithm makes on a view. -/
inductive Move where
  /-- a forced move (or stop) -/
  | go (c : Option ℕ)
  /-- a decision between the direct move and backtracking, from the values `a, b, d` -/
  | test (a b d : ℝ) (direct back : Option ℕ)

/-- **The common skeleton of HeavyTest and RandHeavyTest** (Baligacs section 2, pp.5-6), read on
the view, in single steps along edges:
* everything known is visited: return to `s` along a shortest explored path, and stop there;
* at the start (first step): take the lighter edge (ties: least label);
* on a node visited before (travelling through the explored part): at an endpoint of a boundary
  edge cross it, otherwise keep going away from the previous node;
* on a newly visited node: a decision with `a` = the explored distance to `s`, `b` = the weight of
  the direct boundary edge, `d` = the explored distance from `s` to the other frontier node plus the
  weight of its boundary edge; `direct` crosses the direct boundary edge, `back` heads for the other
  frontier node. -/
noncomputable def View.step (v : View) : Move :=
  if ¬ ∃ x, v.Frontier x then
    (if v.cur = v.start then .go none else .go (v.toward v.start))
  else if v.walk.length ≤ 1 then .go v.lighter
  else if v.cur ∈ v.walk.dropLast then
    (if v.Frontier v.cur then .go (v.unvisitedNbr v.cur)
      else .go (v.pick fun y => y ∈ v.walk ∧ y ≠ v.prev))
  else
    let x : ℕ := if h : ∃ x, v.Frontier x ∧ x ≠ v.cur then Nat.find h else v.cur
    .test (v.dist v.cur v.start) (v.wt v.cur ((v.unvisitedNbr v.cur).getD 0))
      (v.dist v.start x + v.wt x ((v.unvisitedNbr x).getD 0)) (v.unvisitedNbr v.cur) (v.toward x)

/-- **HeavyTest** (Baligacs Def 5 p.6): move directly iff `b ≤ √3·a + d`. -/
noncomputable def heavyTest : Algorithm where
  next v := match v.step with
    | .go c => c
    | .test a b d dir bk => if b ≤ Real.sqrt 3 * a + d then dir else bk

/-- The probability of the direct move of RandHeavyTest_α when `b > (α+1)a + d`: `α·a/(b−d−a)`
(Baligacs Def 6 p.6), clamped to `[0,1]` so that every view gives a distribution; the clamp is the
identity on the views of an instance (`pdir_eq`). -/
noncomputable def pdir (α a b d : ℝ) : ℝ := min 1 (max 0 (a / (b - d - a) * α))

theorem pdir_eq {α a b d : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : (α + 1) * a + d < b) :
    pdir α a b d = a / (b - d - a) * α := by
  have hpos : 0 < b - d - a := by nlinarith
  have h0 : 0 ≤ a / (b - d - a) * α := by positivity
  have h1 : a / (b - d - a) * α ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hpos]; nlinarith
  unfold pdir
  rw [max_eq_right h0, min_eq_right h1]

/-- **RandHeavyTest_α** (Baligacs Def 6 p.6): move directly with probability `1` if
`b ≤ (α+1)a + d`, and with probability `α·a/(b−d−a)` otherwise (else backtrack). -/
noncomputable def randHeavyTest (α : ℝ) : RAlgorithm where
  next v := match v.step with
    | .go c => [(1, c)]
    | .test a b d dir bk =>
      if b ≤ (α + 1) * a + d then [(1, dir)] else [(pdir α a b d, dir), (1 - pdir α a b d, bk)]
  nonneg v x hx := by
    split at hx
    · simp only [List.mem_singleton] at hx; subst hx; exact zero_le_one
    · split_ifs at hx
      · simp only [List.mem_singleton] at hx; subst hx; exact zero_le_one
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact le_min zero_le_one (le_max_left _ _)
        · exact sub_nonneg.2 (min_le_left _ _)
  sum_one v := by
    split
    · simp
    · split_ifs
      · simp
      · simp

theorem randHeavyTest_next_go {α : ℝ} {v : View} {c : Option ℕ} (hs : v.step = .go c) :
    (randHeavyTest α).next v = [(1, heavyTest.next v)] := by
  simp only [randHeavyTest, heavyTest, hs]

theorem randHeavyTest_next_test {α : ℝ} {v : View} {a b d : ℝ} {dir bk : Option ℕ}
    (hs : v.step = .test a b d dir bk) (h1 : b ≤ (α + 1) * a + d) (h2 : b ≤ Real.sqrt 3 * a + d) :
    (randHeavyTest α).next v = [(1, heavyTest.next v)] := by
  simp only [randHeavyTest, heavyTest, hs, if_pos h1, if_pos h2]

/-! ### Distances in the view of an instance -/

theorem wt_nonneg (I : Instance) (h : List (Fin I.n)) (a b : ℕ) : 0 ≤ (I.view h).wt a b := by
  unfold View.wt
  cases hk : (I.view h).known a b with
  | none => exact le_refl _
  | some r => exact Instance.view_known_nonneg hk

theorem chainWeight_nonneg (I : Instance) (h : List (Fin I.n)) :
    ∀ L, 0 ≤ (I.view h).chainWeight L
  | a :: b :: l => by
    have := chainWeight_nonneg I h (b :: l)
    have := wt_nonneg I h a b
    simp only [View.chainWeight]; linarith
  | [_] => le_refl _
  | [] => le_refl _

theorem dist_nonneg (I : Instance) (h : List (Fin I.n)) (x y : ℕ) : 0 ≤ (I.view h).dist x y :=
  Real.sInf_nonneg (by rintro _ ⟨L, -, rfl⟩; exact chainWeight_nonneg I h L)

theorem dist_self (I : Instance) (h : List (Fin I.n)) {x : ℕ} (hx : x ∈ (I.view h).walk) :
    (I.view h).dist x x = 0 := by
  apply le_antisymm _ (dist_nonneg I h x x)
  exact csInf_le ⟨0, by rintro _ ⟨L, -, rfl⟩; exact chainWeight_nonneg I h L⟩
    ⟨[x], ⟨rfl, rfl, by simp [hx], List.isChain_singleton _⟩, rfl⟩

theorem pick_eq_some {v : View} {P : ℕ → Prop} {b : ℕ} (hb : v.Nbr v.cur b ∧ P b)
    (hmin : ∀ n < b, ¬ (v.Nbr v.cur n ∧ P n)) : v.pick P = some b := by
  unfold View.pick
  rw [dif_pos ⟨b, hb⟩, Option.some.injEq, Nat.find_eq_iff]
  exact ⟨hb, hmin⟩

theorem unvisitedNbr_eq_some {v : View} {x b : ℕ} (hb : v.Nbr x b ∧ b ∉ v.walk)
    (hmin : ∀ n < b, ¬ (v.Nbr x n ∧ n ∉ v.walk)) : v.unvisitedNbr x = some b := by
  unfold View.unvisitedNbr
  rw [dif_pos ⟨b, hb⟩, Option.some.injEq, Nat.find_eq_iff]
  exact ⟨hb, hmin⟩

/-! ### The unit triangle -/

theorem tri_known (h : List (Fin 3)) (a b : ℕ) :
    (triangle.view h).known a b =
      if a < 3 ∧ b < 3 ∧ a ≠ b ∧ (a ∈ h.map Fin.val ∨ b ∈ h.map Fin.val) then some 1 else none := by
  by_cases ha : a < 3
  · by_cases hb : b < 3
    · obtain ⟨u, rfl⟩ : ∃ u : Fin 3, (u : ℕ) = a := ⟨⟨a, ha⟩, rfl⟩
      obtain ⟨v, rfl⟩ : ∃ v : Fin 3, (v : ℕ) = b := ⟨⟨b, hb⟩, rfl⟩
      have key := Instance.view_known_label (I := triangle) h u v
      have hadj : triangle.G.Adj u v ↔ (u : ℕ) ≠ v := by
        show (cycleGraph 3).Adj u v ↔ _
        rw [cycleGraph_three_eq_top, top_adj, Ne, Ne, Fin.val_inj]
      have hm : ∀ x : Fin 3, x ∈ h ↔ (x : ℕ) ∈ h.map Fin.val :=
        fun x => (List.mem_map_of_injective Fin.val_injective).symm
      by_cases hc : (u ∈ h ∨ v ∈ h) ∧ triangle.G.Adj u v
      · rw [if_pos hc] at key
        rw [if_pos ⟨ha, hb, hadj.1 hc.2, by rw [← hm, ← hm]; exact hc.1⟩]
        exact key
      · rw [if_neg hc] at key
        rw [if_neg]
        · exact key
        · rintro ⟨-, -, hne, hor⟩
          exact hc ⟨by rw [hm, hm]; exact hor, hadj.2 hne⟩
    · rw [if_neg (by omega)]
      have hn : ∀ u : Fin triangle.n, triangle.label u ≠ b := by
        intro u; have : (u : ℕ) < 3 := u.isLt; show (u : ℕ) ≠ b; omega
      simp only [Instance.view, Instance.node_eq_none hn, Option.bind_none]
      cases triangle.node a <;> rfl
  · rw [if_neg (by omega)]
    have hn : ∀ u : Fin triangle.n, triangle.label u ≠ a := by
      intro u; have : (u : ℕ) < 3 := u.isLt; show (u : ℕ) ≠ a; omega
    simp only [Instance.view, Instance.node_eq_none hn, Option.bind_none]

theorem tri_nbr (h : List (Fin 3)) (a b : ℕ) :
    (triangle.view h).Nbr a b ↔
      (a < 3 ∧ b < 3 ∧ a ≠ b ∧ (a ∈ h.map Fin.val ∨ b ∈ h.map Fin.val)) := by
  unfold View.Nbr
  rw [tri_known]
  split_ifs with hc
  · exact iff_of_true rfl hc
  · exact iff_of_false (by simp) hc

theorem tri_wt_of_nbr {h : List (Fin 3)} {a b : ℕ} (hn : (triangle.view h).Nbr a b) :
    (triangle.view h).wt a b = 1 := by
  rw [tri_nbr] at hn
  unfold View.wt
  rw [tri_known, if_pos hn]
  rfl

theorem tri_walk (h : List (Fin 3)) : (triangle.view h).walk = h.map Fin.val := rfl

/-- The four walks of HeavyTest on the unit triangle. -/
def h0 : List (Fin 3) := [0]
def h1 : List (Fin 3) := [0, 1]
def h2 : List (Fin 3) := [0, 1, 2]
def h3 : List (Fin 3) := [0, 1, 2, 0]

theorem no_frontier_of_full {h : List (Fin 3)} (hf : ∀ b < 3, b ∈ h.map Fin.val) :
    ¬ ∃ x, (triangle.view h).Frontier x := by
  rintro ⟨x, -, b, hb, hbw⟩
  rw [tri_nbr] at hb
  exact hbw (hf b hb.2.1)

theorem step_h0 : (triangle.view h0).step = .go (some 1) := by
  have hfront : ∃ x, (triangle.view h0).Frontier x :=
    ⟨0, by rw [tri_walk]; decide, 1, by rw [tri_nbr]; decide, by rw [tri_walk]; decide⟩
  have hcur : (triangle.view h0).cur = 0 := rfl
  have hl : (triangle.view h0).lighter = some 1 := by
    unfold View.lighter
    rw [hcur]
    apply pick_eq_some
    · refine ⟨by rw [tri_nbr]; decide, fun z hz => ?_⟩
      rw [tri_wt_of_nbr hz, tri_wt_of_nbr (by rw [tri_nbr]; decide)]
    · intro n hn
      interval_cases n
      rintro ⟨hnb, -⟩
      rw [tri_nbr] at hnb
      exact hnb.2.2.1 rfl
  unfold View.step
  rw [if_neg (not_not.2 hfront), if_pos (by rw [tri_walk]; decide), hl]

theorem step_h1 : (triangle.view h1).step =
    .test ((triangle.view h1).dist 1 0) 1 ((triangle.view h1).dist 0 0 + 1) (some 2)
      ((triangle.view h1).toward 0) := by
  have hF0 : (triangle.view h1).Frontier 0 :=
    ⟨by rw [tri_walk]; decide, 2, by rw [tri_nbr]; decide, by rw [tri_walk]; decide⟩
  have hcur : (triangle.view h1).cur = 1 := rfl
  have hstart : (triangle.view h1).start = 0 := rfl
  have hx : ∃ x, (triangle.view h1).Frontier x ∧ x ≠ (triangle.view h1).cur :=
    ⟨0, hF0, by rw [hcur]; decide⟩
  have hxf : (if h : ∃ x, (triangle.view h1).Frontier x ∧ x ≠ (triangle.view h1).cur then
      Nat.find h else (triangle.view h1).cur) = 0 := by
    rw [dif_pos hx, Nat.find_eq_zero]
    exact ⟨hF0, by rw [hcur]; decide⟩
  have hu1 : (triangle.view h1).unvisitedNbr 1 = some 2 := by
    apply unvisitedNbr_eq_some
    · exact ⟨by rw [tri_nbr]; decide, by rw [tri_walk]; decide⟩
    · intro n hn
      rw [tri_nbr, tri_walk]
      interval_cases n <;> decide
  have hu0 : (triangle.view h1).unvisitedNbr 0 = some 2 := by
    apply unvisitedNbr_eq_some
    · exact ⟨by rw [tri_nbr]; decide, by rw [tri_walk]; decide⟩
    · intro n hn
      rw [tri_nbr, tri_walk]
      interval_cases n <;> decide
  have hw12 : (triangle.view h1).wt 1 2 = 1 := tri_wt_of_nbr (by rw [tri_nbr]; decide)
  have hw02 : (triangle.view h1).wt 0 2 = 1 := tri_wt_of_nbr (by rw [tri_nbr]; decide)
  unfold View.step
  rw [if_neg (not_not.2 ⟨0, hF0⟩), if_neg (by rw [tri_walk]; decide),
    if_neg (by rw [hcur, tri_walk]; decide)]
  dsimp only
  rw [hxf, hcur, hstart, hu1, hu0]
  simp only [Option.getD_some, hw12, hw02]

theorem dist_h2_20 : (triangle.view h2).dist 2 0 = 1 := by
  have hpath : (triangle.view h2).InnerPath 2 0 [2, 0] := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro a ha; rw [tri_walk]; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> decide
    · rw [List.isChain_pair, tri_nbr]; decide
  have hw : (triangle.view h2).chainWeight [2, 0] = 1 := by
    simp only [View.chainWeight, add_zero]
    exact tri_wt_of_nbr (by rw [tri_nbr]; decide)
  apply le_antisymm
  · rw [← hw]
    exact csInf_le ⟨0, by rintro _ ⟨L, -, rfl⟩; exact chainWeight_nonneg _ _ L⟩ ⟨_, hpath, rfl⟩
  · refine le_csInf ⟨_, _, hpath, rfl⟩ ?_
    rintro _ ⟨L, ⟨hhd, hlast, -, hch⟩, rfl⟩
    match L, hhd, hlast, hch with
    | [], hhd, _, _ => simp at hhd
    | [a], hhd, hlast, _ =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      omega
    | a :: b :: t, hhd, _, hch =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      rw [List.isChain_cons_cons] at hch
      simp only [View.chainWeight]
      rw [tri_wt_of_nbr hch.1]
      have := chainWeight_nonneg triangle h2 (b :: t)
      linarith

theorem step_h2 : (triangle.view h2).step = .go (some 0) := by
  have hnf : ¬ ∃ x, (triangle.view h2).Frontier x :=
    no_frontier_of_full (by intro b hb; interval_cases b <;> decide)
  have hcur : (triangle.view h2).cur = 2 := rfl
  have hstart : (triangle.view h2).start = 0 := rfl
  have ht : (triangle.view h2).toward 0 = some 0 := by
    unfold View.toward
    rw [hcur]
    apply pick_eq_some
    · refine ⟨by rw [tri_nbr]; decide, by rw [tri_walk]; decide, ?_⟩
      rw [tri_wt_of_nbr (by rw [tri_nbr]; decide), dist_self triangle h2 (by rw [tri_walk]; decide),
        dist_h2_20]
      norm_num
    · intro n hn; omega
  unfold View.step
  rw [if_pos hnf, hcur, hstart, if_neg (by decide), ht]

theorem step_h3 : (triangle.view h3).step = .go none := by
  have hnf : ¬ ∃ x, (triangle.view h3).Frontier x :=
    no_frontier_of_full (by intro b hb; interval_cases b <;> decide)
  unfold View.step
  rw [if_pos hnf, if_pos (show (triangle.view h3).cur = (triangle.view h3).start from rfl)]

theorem done_h3 : Done triangle h3 := ⟨rfl, by decide⟩

theorem move_some {I : Instance} {h : List (Fin I.n)} {v : Fin I.n} (hnd : ¬ Done I h)
    (hadj : I.G.Adj (h.getLastD I.s) v) : move I (some (I.label v)) h = h ++ [v] := by
  rw [move, if_neg hnd, Option.bind_some, Instance.node_label]
  dsimp only
  rw [if_pos hadj]

theorem tri_adj {u v : Fin 3} (h : u ≠ v) : triangle.G.Adj u v := by
  show (cycleGraph 3).Adj u v
  rw [cycleGraph_three_eq_top, top_adj]; exact h

theorem run_heavy_tri :
    run heavyTest triangle 0 = h0 ∧ run heavyTest triangle 1 = h1 ∧
      run heavyTest triangle 2 = h2 ∧ run heavyTest triangle 3 = h3 := by
  have e0 : run heavyTest triangle 0 = h0 := rfl
  have n0 : heavyTest.next (triangle.view h0) = some 1 := by simp only [heavyTest, step_h0]
  have e1 : run heavyTest triangle 1 = h1 := by
    show move triangle (heavyTest.next (triangle.view (run heavyTest triangle 0))) _ = _
    rw [e0, n0]
    have hnd : ¬ Done triangle h0 := fun hd => absurd (hd.2 1) (by decide)
    exact move_some (I := triangle) (h := h0) (v := 1) hnd (tri_adj (by decide))
  have n1 : heavyTest.next (triangle.view h1) = some 2 := by
    simp only [heavyTest, step_h1]
    rw [if_pos]
    have := dist_nonneg triangle h1 1 0
    have := dist_nonneg triangle h1 0 0
    have := mul_nonneg (Real.sqrt_nonneg 3) this
    nlinarith [mul_nonneg (Real.sqrt_nonneg 3) (dist_nonneg triangle h1 1 0)]
  have e2 : run heavyTest triangle 2 = h2 := by
    show move triangle (heavyTest.next (triangle.view (run heavyTest triangle 1))) _ = _
    rw [e1, n1]
    have hnd : ¬ Done triangle h1 := fun hd => absurd hd.1 (by decide)
    exact move_some (I := triangle) (h := h1) (v := 2) hnd (tri_adj (by decide))
  have n2 : heavyTest.next (triangle.view h2) = some 0 := by simp only [heavyTest, step_h2]
  have e3 : run heavyTest triangle 3 = h3 := by
    show move triangle (heavyTest.next (triangle.view (run heavyTest triangle 2))) _ = _
    rw [e2, n2]
    have hnd : ¬ Done triangle h2 := fun hd => absurd hd.1 (by decide)
    exact move_some (I := triangle) (h := h2) (v := 0) hnd (tri_adj (by decide))
  exact ⟨e0, e1, e2, e3⟩

theorem heavyTest_explores_triangle : Explores heavyTest triangle :=
  ⟨3, by rw [run_heavy_tri.2.2.2]; exact done_h3⟩

/-- **Sanity fact (e), deterministic**: HeavyTest is an algorithm of `cycles`, and it solves the
(admitted) unit triangle. -/
theorem cycles_heavyTest_solves_triangle (a : Assumptions) :
    (cycles a).admits heavyTest triangle ∧ (cycles a).Solves heavyTest triangle :=
  ⟨admitted_unitCycle 0, heavyTest_explores_triangle⟩

/-- On the unit triangle, RandHeavyTest_{1/2} is the Dirac distribution of HeavyTest's move. -/
theorem randHeavyTest_diracAlong_triangle : DiracAlong (randHeavyTest (1 / 2)) heavyTest triangle := by
  obtain ⟨e0, e1, e2, e3⟩ := run_heavy_tri
  intro k
  match k with
  | 0 => rw [e0]; exact randHeavyTest_next_go step_h0
  | 1 =>
    rw [e1]
    have ha := dist_nonneg triangle h1 1 0
    have hd := dist_nonneg triangle h1 0 0
    refine randHeavyTest_next_test step_h1 ?_ ?_
    · nlinarith
    · nlinarith [mul_nonneg (Real.sqrt_nonneg 3) ha]
  | 2 => rw [e2]; exact randHeavyTest_next_go step_h2
  | j + 3 =>
    have : run heavyTest triangle (3 + j) = run heavyTest triangle 3 :=
      run_add_of_done (by rw [e3]; exact done_h3) j
    rw [Nat.add_comm, this, e3]
    exact randHeavyTest_next_go step_h3

/-- **Sanity fact (e), randomized**: RandHeavyTest_{1/2} is an algorithm of `cycles-randomized`,
and it solves the (admitted) unit triangle. -/
theorem cyclesRandomized_randHeavyTest_solves_triangle (a : Assumptions) :
    (cyclesRandomized a).admits (randHeavyTest (1 / 2)) triangle ∧
      (cyclesRandomized a).Solves (randHeavyTest (1 / 2)) triangle :=
  ⟨admitted_unitCycle 0,
    rsolves_of_diracAlong randHeavyTest_diracAlong_triangle heavyTest_explores_triangle⟩

theorem expected_randHeavyTest_triangle :
    expected (randHeavyTest (1 / 2)) triangle = travelled heavyTest triangle :=
  expected_of_diracAlong randHeavyTest_diracAlong_triangle

/-- **Sanity fact (d), in the models**: the Dirac version of a deterministic algorithm has, in
`cycles-randomized`, the cost the algorithm has in `cycles`, and it solves what the algorithm
solves. -/
theorem cyclesRandomized_dirac (a : Assumptions) (A : Algorithm) (I : Instance) :
    (cyclesRandomized a).cost A.dirac I = (cycles a).cost A I ∧
      ((cycles a).Solves A I → (cyclesRandomized a).Solves A.dirac I) :=
  ⟨eratio_dirac A I, rsolves_dirac⟩

end MobilityMatters.Assemble.OnlineExploration.WeightedCycles
