module

public import MobilityMatters.Survey.MapConstruction.MergeTree.Explore
public import MobilityMatters.Survey.MapConstruction.MergeTree.Moves
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Map construction by a team, `k` known: algorithm MERGE-TREE ([Das2007Map] Theorems 5.1 to 5.3)

Hub task 6809.  Source: S. Das, P. Flocchini, S. Kutten, A. Nayak, N. Santoro, *Map construction of
unknown graphs by multiple agents*, §3 to §5 (pp.39-45).  Model: `model_team_coprime .team` of
`Survey/MapConstruction/Model.lean` (hub task 94), unchanged: the agents know `k` (p.41: "At the
start of the algorithm, every agent knows the value of k").

| [Das2007Map] | Lean | status |
|---|---|---|
| Lemma 3.1, p.39: EXPLORE ends, and leaves one tree for every agent, which partition the graph | `MergeTree.explore_ends`, `MergeTree.good_first` | PROVED |
| Theorem 5.1, p.44, first half: the algorithm terminates, on every instance | `mergeTree_terminates` (at most `k - 1` phases: `MergeTree.lastPhase_le`) | PROVED |
| Theorem 5.1, second half: if `gcd(n, k) = 1` exactly one agent reaches the termination condition, with a spanning tree | `MergeTree.leader_tree` (with `MergeTree.exists_lead`, `MergeTree.treeGraph_isTree`) | PROVED |
| Theorem 5.2, p.44: every agent has a uniquely labelled map | `mergeTree_costBound` (`Finished`: one labelling for all agents) | PROVED |
| Theorem 5.3, p.45: `O(k m)` edge traversals | `mergeTree_costBound`, `mergeTree_terminates` (at most `14 k m`) | PROVED |
| generated row `obligation_Das2007Map_team_0` (time `O(k m)`) | `Das2007Map_team_0_at_model` | PROVED |
| on every instance: correct maps, or a failure report of every agent | `mergeTree_map_or_failure` | PROVED |
| Remark p.42 and Lemma 5.5: `n` known instead of `k` | | NOT FORMALISED (the failure test of the remark looks wrong: finding B of the task, from simulations and an argument by hand, not proved in Lean) |
| p.45: `O(log n)` bits of whiteboard for a node suffice | | NOT FORMALISED (memory is not measured by the model, and maps are handed over on a board here) |

Non-vacuity: `oneOnEdge` is admitted (`oneOnEdge_admitted`), solved by `mergeTree`
(`mergeTree_solves_oneOnEdge`), and not solved by `stopAlgo` (`stopAlgo_fails_oneOnEdge`).

## Two repairs, and other differences from the printed text

The algorithm is MERGE-TREE **with two repairs**.  The printed rules can deadlock with
`gcd(n, k) = 1`; this was seen in simulations only and is not proved in Lean.

1. *ADD-ME.*  Printed: one anonymous symbol on a node, deleted by the winner, who then waits for
   "the agent B (which wrote 'ADD-ME')".  If two territories are defeated through the same node, one
   can be lost.  Here the symbol carries the port of the bridge, and the winner takes in the
   territory behind every port with a symbol.
2. *DEFEATED.*  Printed (footnote 3, p.41): writing a Token deletes the older symbols, so an agent
   that waits for DEFEATED can miss it and wait for ever.  Here symbols carry their phase and are
   not deleted, so the symbol is still there when a later Token has been written.

Other differences:
* agents have no direct channel in the model, so a defeated agent writes its map on the node at the
  far end of its bridge (p.41 lets the winner read its memory);
* the winner looks for ADD-ME when it comes back through the port, not at every visit of the node;
* an agent that reports failure outputs the empty map `MergeTree.noMap`, which represents no graph;
* the agents may also cross edges between two nodes of their own territory (equal Tokens), as the
  paper's NT-edges.

`MergeTree.leader_tree` links the execution to the territories `F` left by EXPLORE; the unique leader
and its spanning tree are then stated for the sequence of territories `seq G F r`, not for the states
of the agents.  That the agents carry out these phases is used inside the proof of
`mergeTree_costBound` (`MergeTree.phase_safe`) and has no corollary of its own.

The memory slots of the row are `finite` in the claim and constant in the model: the row says
nothing about memory.
-/

namespace MobilityMatters.Survey.MapConstruction

open MobilityMatters.Formalization

namespace MergeTree

variable {n k : ℕ} {G : MapGraph n} {home : Fin k → Fin n} {σ : ℕ → Fin k}

/-! ## The end of EXPLORE -/

theorem arun_cases (st : List Item → Prog) (t : ℕ) :
    arun G home st σ (t + 1) = arun G home st σ t ∨
      arun G home st σ (t + 1) = astep G st (arun G home st σ t) (σ t) := by
  rw [arun, anext]; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem exists_EG (hinj : Function.Injective home) (st : List Item → Prog) (t : ℕ) :
    ∃ g, EG G home (arun G home st σ t) g := by
  induction t with
  | zero => exact ⟨_, explore_init hinj⟩
  | succ t ih =>
    obtain ⟨g, hg⟩ := ih
    rcases arun_cases (G := G) (home := home) (σ := σ) st t with h | h <;> rw [h]
    · exact ⟨g, hg⟩
    · obtain ⟨g', h1, -⟩ := explore_step st hg (σ t)
      exact ⟨g', h1⟩

theorem run_stays (st : List Item → Prog) {i : Fin k} {t : ℕ} {L : List Item} {P : Prog}
    (h : (arun G home st σ t).st i = .run L P) :
    ∀ s, t ≤ s → ∃ P', (arun G home st σ s).st i = .run L P' := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact ⟨P, h⟩
  | succ s _ ih =>
    obtain ⟨P', h'⟩ := ih
    rcases arun_cases (G := G) (home := home) (σ := σ) st s with h1 | h1 <;> rw [h1]
    · exact ⟨P', h'⟩
    · by_cases hi : i = σ s
      · rw [← hi]; exact (astep_run st _ i h').1
      · rw [(astep_ne G st _ _ hi).1]; exact ⟨P', h'⟩

/-- **EXPLORE ends** for every agent. -/
theorem explore_ends (hinj : Function.Injective home) (hσ : Fair σ) (st : List Item → Prog)
    (i : Fin k) : ∃ t L P, (arun G home st σ t).st i = .run L P := by
  have : ∀ m t, meas (Fintype.card (Darts G)) ((arun G home st σ t).st i) = m →
      ∃ t L P, (arun G home st σ t).st i = .run L P := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro t ht
      by_cases hr : ∃ L P, (arun G home st σ t).st i = .run L P
      · obtain ⟨L, P, h⟩ := hr; exact ⟨t, L, P, h⟩
      · obtain ⟨t', -, h1, h2, -⟩ := next_act (G := G) (home := home) (st := st) hσ i t
        obtain ⟨g, hg⟩ := exists_EG (G := G) (σ := σ) hinj st t'
        obtain ⟨g', -, h3⟩ := explore_step st hg i
        have h4 := (h3 fun L P h => hr ⟨L, P, h2 ▸ h⟩).1
        rw [← h1, h2, ht] at h4
        exact ih _ h4 (t' + 1) rfl
  exact this _ 0 rfl

open Classical in
/-- The territories after EXPLORE. -/
noncomputable def firstF (hk : 0 < k) (g : Fin k → List (GItem n k)) : Forest n k where
  own v := if h : ∃ i, Key.node v ∈ keys (g i) then h.choose else ⟨0, hk⟩
  L := g

/-- **[Das2007Map] Lemma 3.1**: after EXPLORE the territories partition the graph, one for every
agent, and they are trees. -/
theorem good_first (hk : 0 < k) {a : ACfg n k} {g : Fin k → List (GItem n k)}
    (hg : EG G home a g) {L : Fin k → List Item} {P : Fin k → Prog}
    (hr : ∀ i, a.st i = .run (L i) (P i)) :
    Good G home (firstF hk g) ∧ (∀ i, Act home (firstF hk g) i) ∧
      (∀ i, L i = (g i).map (proj G)) ∧ ∀ i, TreeOK G (g i) := by
  have hE : ∀ i, Expl G home i (L i) (g i) := by
    intro i
    have := hg.inv i
    rw [hr i] at this
    exact this
  have hall : ∀ v, (a.bd v).1 = true := by
    intro v
    have h0 : (a.bd (home ⟨0, hk⟩)).1 = true := (hg.mark _).2 ⟨_, (hE ⟨0, hk⟩).reg.base⟩
    induction G.connected (home ⟨0, hk⟩) v with
    | refl => exact h0
    | tail _ h ih =>
      rename_i b c _
      obtain ⟨p, q, hp⟩ := h
      obtain ⟨i, hi⟩ := (hg.mark _).1 ih
      have h1 := (hE i).full (b, p) ((G.exists_port _ _).1 (by rw [hp]; rfl)) hi
      have h2 := hg.closed i _ h1
      rwa [opp_of_port G (d := (b, p)) hp] at h2
  have hown : ∀ v i, (firstF hk g).own v = i ↔ Key.node v ∈ keys (g i) := by
    intro v i
    have hex := (hg.mark v).1 (hall v)
    have h1 : (firstF hk g).own v = hex.choose := by unfold firstF; exact dite_eq_left hex
    rw [h1]
    exact ⟨fun h => h ▸ hex.choose_spec, fun h => hg.disj v _ _ hex.choose_spec h⟩
  have hact : ∀ i, Act home (firstF hk g) i := fun i => (hown _ _).2 (hE i).reg.base
  refine ⟨⟨fun v => hact _, fun i _ => (hE i).reg.tour, fun i _ => (hE i).reg.nodup,
    fun i _ κ => ?_⟩, hact, fun i => (hE i).acc_eq, fun i => (hE i).tree⟩
  change κ ∈ keys (g i) ↔ _
  cases κ with
  | node v => rw [hown]; simp [VK, src]
  | hom j =>
    rw [(hE i).reg.hom, src, show (firstF hk g).own (home j) = j from hact j]
    simp [VK]
  | dart d =>
    rw [hown]
    exact ⟨fun h => (hE i).reg.valid d h, fun h => (hE i).full d h.1 h.2⟩

/-! ## The whole execution -/

/-- The bound on the moves of the agent `i`. -/
noncomputable def budget (G : MapGraph n) (home : Fin k → Fin n) (F : Forest n k) (i : Fin k) :
    ℕ := 2 * Fintype.card (Darts G) +
      5 * ∑ s ∈ Finset.Ico 0 (lastPhase G home F + 1), cost' G home F i s

/-- The invariant of the whole execution, for the territories `F` that EXPLORE will leave. -/
def Inv (G : MapGraph n) (home : Fin k → Fin n) (F : Forest n k) (a : ACfg n k) : Prop :=
  OKB (sys G home F) (bset a) ∧ ∀ i L P, a.st i = .run L P → ∃ K μ, K ⊆ bset a ∧
    Safe G (sys G home F) i P (a.loc i) K μ ∧ a.mv i + μ ≤ budget G home F i

theorem inv_step (hinj : Function.Injective home) {F : Forest n k} (hF : Good G home F)
    (hact : ∀ i, Act home F i) (t : ℕ)
    (hL : ∀ i s L P, (arun G home (start k) σ s).st i = .run L P → L = (F.L i).map (proj G))
    (h : Inv G home F (arun G home (start k) σ t)) :
    Inv G home F (arun G home (start k) σ (t + 1)) ∧
      bset (arun G home (start k) σ t) ⊆ bset (arun G home (start k) σ (t + 1)) := by
  have hL' := fun i => hL i (t + 1)
  rcases arun_cases (G := G) (home := home) (σ := σ) (start k) t with h1 | h1 <;> rw [h1] at hL' ⊢
  · exact ⟨h, subset_rfl⟩
  · obtain ⟨hB, hS⟩ := h
    obtain ⟨g, hg⟩ := exists_EG (G := G) (σ := σ) hinj (start k) t
    generalize arun G home (start k) σ t = a at *
    generalize σ t = i at *
    have others : bset a ⊆ bset (astep G (start k) a i) → ∀ j, j ≠ i → ∀ L P,
        (astep G (start k) a i).st j = .run L P → ∃ K μ, K ⊆ bset (astep G (start k) a i) ∧
          Safe G (sys G home F) j P ((astep G (start k) a i).loc j) K μ ∧
          (astep G (start k) a i).mv j + μ ≤ budget G home F j := by
      intro hsub j hj L P hP
      obtain ⟨e1, e2, -, e4⟩ := astep_ne G (start k) a i hj
      rw [e1] at hP
      obtain ⟨K, μ, h2, h3, h4⟩ := hS j L P hP
      exact ⟨K, μ, h2.trans hsub, by rw [e2]; exact h3, by rw [e4]; exact h4⟩
    by_cases hr : ∃ L P, a.st i = .run L P
    · obtain ⟨L, P, hP⟩ := hr
      obtain ⟨K, μ, h2, h3, h4⟩ := hS i L P hP
      obtain ⟨⟨P', K', μ', h5, h6, h7, h8⟩, h9, h10, -⟩ :=
        safe_step G (start k) a i hP h3 h2 hB
      refine ⟨⟨h9, fun j L' P'' hj => ?_⟩, h10⟩
      by_cases hji : j = i
      · subst hji
        rw [h5] at hj
        cases hj
        exact ⟨K', μ', h7, h6, by omega⟩
      · exact others h10 j hji L' P'' hj
    · obtain ⟨g', -, h3⟩ := explore_step (start k) hg i
      obtain ⟨-, h4, h5⟩ := h3 fun L P h => hr ⟨L, P, h⟩
      refine ⟨⟨by rw [h4]; exact hB, fun j L P hj => ?_⟩, h4.symm.subset⟩
      by_cases hji : j = i
      · subst hji
        obtain ⟨rfl, h7, h8⟩ := h5 L P hj
        obtain rfl := hL' j L _ hj
        refine ⟨∅, _, Set.empty_subset _, h7 ▸ phase_safe hF (k - 1) 0 ∅ (by omega)
          (Nat.zero_le _) (hact j) ?_, Nat.add_le_add_right h8 _⟩
        intro ρ hρ
        have : (toLex ((ofLex ρ).1, (ofLex ρ).2) : Rank) < toLex (0, 0) := hρ
        rcases lex_lt.1 this with h | h <;> omega
      · exact others h4.symm.subset j hji L P hj

theorem darts_ext {a b : Darts G} (h : ((a.1, a.2.val) : Fin n × ℕ) = (b.1, b.2.val)) : a = b := by
  obtain ⟨v, p⟩ := a
  obtain ⟨w, q⟩ := b
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [Fin.ext h]

/-! ## The leader's tree -/

/-- The graph of the tree edges of a list. -/
def treeGraph (G : MapGraph n) (l : List (GItem n k)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => ∃ p, (true, Key.dart (u, p)) ∈ l ∧ (opp G (u, p)).1 = v

theorem treeGraph_reach {l : List (GItem n k)} (hv : ∀ x ∈ l, VK G x.2) :
    ∀ (l' : List (GItem n k)) (s e : Fin n), (∀ x ∈ l', x ∈ l) → Tour G home s l' e →
      ∀ x ∈ l', (treeGraph G l).Reachable s (src home x.2) := by
  intro l'
  induction l' with
  | nil => intro _ _ _ _ x hx; simp at hx
  | cons y l' ih =>
    intro s e hsub ht x hx
    obtain ⟨h1, h2⟩ := ht
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [h1]
    · have h3 := ih _ e (fun x hx => hsub x (by simp [hx])) h2 x hx
      refine SimpleGraph.Reachable.trans ?_ h3
      have hy := hsub y (by simp)
      obtain ⟨b, κ⟩ := y
      cases κ with
      | node w => cases b <;> (simp only [tgt]; rw [h1])
      | hom w => cases b <;> (simp only [tgt]; rw [h1])
      | dart d =>
        cases b with
        | false => simp only [tgt]; rw [h1]
        | true =>
          simp only [src] at h1
          subst h1
          refine SimpleGraph.Adj.reachable ?_
          exact (SimpleGraph.fromRel_adj _ _ _).2
            ⟨(opp_ne G (hv _ hy)).symm, Or.inl ⟨d.2, hy, rfl⟩⟩

/-- **The territory of the leader is a spanning tree** ([Das2007Map] Theorem 5.1). -/
theorem treeGraph_isTree {F : Forest n k} (hF : Good G home F) {i : Fin k} (hl : Lead home F i)
    (hT : TreeOK G (F.L i)) : (treeGraph G (F.L i)).IsTree := by
  classical
  have hval : ∀ x ∈ F.L i, VK G x.2 := fun x hx =>
    ((hF.mem i hl.1 _).1 (List.mem_map_of_mem hx)).1
  have hreach : ∀ v, (treeGraph G (F.L i)).Reachable (home i) v := by
    intro v
    obtain ⟨x, hx, hx'⟩ := List.mem_map.1 (mem_nodesOf.1 (mem_nodes_all hF hl v))
    have := treeGraph_reach hval _ _ _ (fun _ h => h) (hF.tour i hl.1) x hx
    rwa [hx'] at this
  have hconn : (treeGraph G (F.L i)).Connected :=
    { preconnected := fun u v => (hreach u).symm.trans (hreach v)
      nonempty := ⟨home i⟩ }
  have hn : (nodesOf (F.L i)).length = n := by
    rw [hF.nodes_card hl.1, Finset.filter_true_of_mem fun v _ => hl.own_all hF v]
    simp
  -- every direction of an edge is a tree entry of the list
  have hdarts : Fintype.card (treeGraph G (F.L i)).Dart ≤ nt (F.L i) := by
    let f : GItem n k → Fin n × Fin n := fun x => (src home x.2, tgt G home x)
    have hsub : (Finset.univ.image fun e : (treeGraph G (F.L i)).Dart => e.toProd) ⊆
        (((F.L i).filter isT).map f).toFinset := by
      intro p hp
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hp
      rw [List.mem_toFinset, List.mem_map]
      obtain ⟨-, ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 e.adj
      · exact ⟨_, List.mem_filter.2 ⟨h1, rfl⟩, Prod.ext rfl h2⟩
      · refine ⟨_, List.mem_filter.2 ⟨hT.1 _ h1, rfl⟩, Prod.ext h2 ?_⟩
        simp only [f, tgt]
        rw [opp_opp G (hval _ h1)]
    have h1 := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    rw [Finset.card_image_of_injective _ SimpleGraph.Dart.toProd_injective, Finset.card_univ,
      List.length_map, ← List.countP_eq_length_filter] at h1
    exact h1
  have h2 := (treeGraph G (F.L i)).dart_card_eq_twice_card_edges
  have h3 := hconn.card_vert_le_card_edgeSet_add_one
  have h4 := hT.2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← SimpleGraph.edgeFinset_card] at h3
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← SimpleGraph.edgeFinset_card]
  omega

theorem tree_seq {F : Forest n k} (hF : Good G home F)
    (hT : ∀ i, Act home F i → TreeOK G (F.L i)) :
    ∀ r i, Act home (seq G F r) i → TreeOK G ((seq G F r).L i)
  | 0 => hT
  | r + 1 => tree_next (good_seq hF r) (tree_seq hF hT r)

/-- **[Das2007Map] Theorem 5.1**, second half.  In every fair execution EXPLORE leaves
territories `F` (`F.L i` is the list agent `i` starts the phases with), and if `gcd(n, k) = 1` the
phases reach, after at most `k - 1` of them, territories `seq G F r` with exactly one active agent
`i`; it is at the termination condition, owns every node, and its tree edges form a spanning tree. -/
theorem leader_tree (hinj : Function.Injective home) (hk : 0 < k) (hσ : Fair σ) :
    ∃ F : Forest n k, (∀ i, ∃ t P, (arun G home (start k) σ t).st i =
        .run ((F.L i).map (proj G)) P) ∧
      (Nat.gcd n k = 1 → ∃ i, Lead home (lastF G home F) i ∧
        (∀ j, Act home (lastF G home F) j → j = i) ∧ (∀ v, (lastF G home F).own v = i) ∧
        (treeGraph G ((lastF G home F).L i)).IsTree) := by
  choose t L₁ P₁ ht using explore_ends (G := G) (σ := σ) hinj hσ (start k)
  have hTE : ∀ i, ∃ P, (arun G home (start k) σ (Finset.univ.sup t)).st i = .run (L₁ i) P :=
    fun i => run_stays _ (ht i) _ (Finset.le_sup (Finset.mem_univ i))
  choose P hP using hTE
  obtain ⟨g, hg⟩ := exists_EG (G := G) (σ := σ) hinj (start k) (Finset.univ.sup t)
  obtain ⟨hF, hact, hL₁, hTr⟩ := good_first hk hg hP
  refine ⟨firstF hk g, fun i => ⟨_, P i, by rw [hP i, hL₁ i]; rfl⟩, fun hgcd => ?_⟩
  have hF' := good_seq hF (lastPhase G home (firstF hk g))
  obtain ⟨i, hi⟩ : ∃ i, Lead home (lastF G home (firstF hk g)) i := by
    rcases lastPhase_spec (G := G) (home := home) (F := firstF hk g) with h | h
    · unfold lastF; rw [h]; exact exists_lead hF hk hgcd
    · exact h
  exact ⟨i, hi, fun j hj => hi.unique hF' hj, hi.own_all hF',
    treeGraph_isTree hF' hi (tree_seq hF (fun i _ => hTr i) _ i hi.1)⟩

/-- The number of ports is twice the number of edges. -/
theorem card_darts_even (G : MapGraph n) : Even (Fintype.card (Darts G)) := by
  classical
  have h : (∑ _d : Darts G, (1 : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun d _ => ⟨(opp G (d.1, d.2)).1,
      ⟨(opp G (d.1, d.2)).2, opp_valid G (d := (d.1, d.2.val)) d.2.isLt⟩⟩) (fun _ _ => by decide)
      (fun d _ _ h => ?_) (fun _ _ => Finset.mem_univ _) (fun d _ => ?_)
    · exact opp_ne G (d := (d.1, d.2.val)) d.2.isLt (congrArg Sigma.fst h)
    · exact darts_ext (opp_opp G (d := (d.1, d.2.val)) d.2.isLt)
  rw [Finset.sum_const, Finset.card_univ, nsmul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

/-- **MERGE-TREE on every instance** ([Das2007Map] Theorems 5.1 to 5.3).  In every fair
execution all agents terminate, after at most `7 k` times the number of ports (`14 k m`) moves in
all.  Their maps solve LMC, or all agents report failure; with `gcd(n, k) = 1` the maps solve
LMC. -/
theorem merge_tree (hinj : Function.Injective home) (hk : 0 < k) (hσ : Fair σ) :
    ∃ T, ∃ m : Fin k → LabelledMap,
      (∀ i, (run G home (proto (start k)) σ T).status i = .done (m i)) ∧
      movesBefore G home (proto (start k)) σ T ≤ 7 * (k * Fintype.card (Darts G)) ∧
      (LMC G home m ∨ ∀ i, m i = noMap) ∧ (Nat.gcd n k = 1 → LMC G home m) := by
  classical
  -- EXPLORE ends for all agents
  choose t L₁ P₁ ht using explore_ends (G := G) (σ := σ) hinj hσ (start k)
  have hTE : ∀ i, ∃ P, (arun G home (start k) σ (Finset.univ.sup t)).st i = .run (L₁ i) P :=
    fun i => run_stays _ (ht i) _ (Finset.le_sup (Finset.mem_univ i))
  choose P hP using hTE
  obtain ⟨g, hg⟩ := exists_EG (G := G) (σ := σ) hinj (start k) (Finset.univ.sup t)
  obtain ⟨hF, hact, hL₁, hTr⟩ := good_first hk hg hP
  set F := firstF hk g with hFdef
  have hL : ∀ i s L P, (arun G home (start k) σ s).st i = .run L P →
      L = (F.L i).map (proj G) := by
    intro i s L P' h
    obtain ⟨P2, h2⟩ := run_stays _ h _ (le_max_left s (Finset.univ.sup t))
    obtain ⟨P3, h3⟩ := run_stays _ (hP i) _ (le_max_right s (Finset.univ.sup t))
    rw [h2] at h3
    cases h3
    exact hL₁ i
  -- the invariant
  have hinv : ∀ s, Inv G home F (arun G home (start k) σ s) := by
    intro s
    induction s with
    | zero =>
      refine ⟨⟨fun f hf => ?_, fun f hf => ?_⟩, fun i L P h => ?_⟩
      · simp [bset, arun, ainit] at hf
      · simp [bset, arun, ainit] at hf
      · simp [arun, ainit, st0] at h
    | succ s ih => exact (inv_step hinj hF hact s hL ih).1
  have hmono : ∀ s s', s ≤ s' →
      bset (arun G home (start k) σ s) ⊆ bset (arun G home (start k) σ s') := by
    intro s s' h
    induction s', h using Nat.le_induction with
    | base => exact subset_rfl
    | succ s' _ ih => exact ih.trans (inv_step hinj hF hact s' hL (hinv s')).2
  -- all agents stop
  obtain ⟨T, m, hm⟩ := all_stop hmono fun i => by
    obtain ⟨K, μ, h1, h2, -⟩ := (hinv (Finset.univ.sup t)).2 i _ _ (hP i)
    exact settle hσ (fun s => (hinv s).1) hmono i h2 _ (hP i) rfl h1
  obtain ⟨T', hT'⟩ := all_done G home (start k) hσ T m fun i => (hm i).2
  have hF' := good_seq hF (lastPhase G home F)
  have hlmc : (∃ l, Lead home (lastF G home F) l) → LMC G home m := fun hl =>
    ⟨_, lblE_inj hF' hl.choose_spec, fun i => (hm i).1.1 hl⟩
  refine ⟨T', m, hT', ?_, ?_, fun hgcd => hlmc ?_⟩
  · -- the moves
    rw [moves_eq]
    have h1 : ∀ i, (arun G home (start k) σ T').mv i ≤ budget G home F i := by
      intro i
      have h2 := (ref_run G home (start k) σ T').place i
      simp only [hT' i] at h2
      obtain ⟨L, h2⟩ := h2
      obtain ⟨K, μ, -, -, h3⟩ := (hinv T').2 i _ _ h2
      omega
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    unfold budget
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum Finset.univ
        (fun i => ∑ s ∈ Finset.Ico 0 (lastPhase G home F + 1), cost' G home F i s) 5,
      Finset.sum_comm]
    have h4 : ∑ s ∈ Finset.Ico 0 (lastPhase G home F + 1), ∑ i, cost' G home F i s ≤
        k * Fintype.card (Darts G) := by
      refine (Finset.sum_le_card_nsmul _ _ (Fintype.card (Darts G)) fun s _ => ?_).trans ?_
      · rw [card_darts]; exact sum_cost_le hF s
      · rw [Nat.card_Ico, smul_eq_mul]
        have := lastPhase_le (G := G) (home := home) (F := F)
        exact Nat.mul_le_mul_right _ (by omega)
    have h5 : k * (2 * Fintype.card (Darts G)) = 2 * (k * Fintype.card (Darts G)) := by
      rw [Nat.mul_left_comm]
    omega
  · by_cases hl : ∃ l, Lead home (lastF G home F) l
    · exact Or.inl (hlmc hl)
    · exact Or.inr fun i => (hm i).1.2 hl
  · rcases lastPhase_spec (G := G) (home := home) (F := F) with h | h
    · unfold lastF; rw [h]; exact exists_lead hF hk hgcd
    · exact h

end MergeTree

/-! ## The algorithm and the row -/

/-- **Algorithm MERGE-TREE** (with the two repairs of the module docstring), for agents that
know `k`. -/
noncomputable def mergeTree : Algo .team :=
  ⟨fun _ k => MergeTree.proto (MergeTree.start k), fun _ _ _ => rfl⟩

theorem two_edges (w : Inst) : Fintype.card (MergeTree.Darts w.G) = 2 * edges w := by
  have h := MergeTree.card_darts_even w.G
  rw [MergeTree.card_darts] at h ⊢
  unfold edges
  exact (Nat.two_mul_div_two_of_even h).symm

/-- In every fair execution every agent terminates, after at most `c` moves in all. -/
def TerminatesWithin {kn : Knowledge} (alg : Algo kn) (w : Inst) (c : ℕ) : Prop :=
  ∀ σ : ℕ → Fin w.k, Fair σ → ∃ T,
    (∀ i, ∃ m, (run w.G w.home (protoOf alg w) σ T).status i = .done m) ∧
      movesBefore w.G w.home (protoOf alg w) σ T ≤ c
/-- **[Das2007Map] Theorem 5.1, first half, with Theorem 5.3**: on every instance, whatever
`gcd(n, k)`, every agent terminates, after at most `14 k m` moves in all. -/
theorem mergeTree_terminates (w : Inst) :
    TerminatesWithin mergeTree w (14 * (w.k * edges w)) := by
  intro σ hσ
  obtain ⟨T, m, h1, h2, -⟩ := MergeTree.merge_tree (G := w.G) w.home_inj w.hk hσ
  refine ⟨T, fun i => ⟨m i, h1 i⟩, h2.trans (le_of_eq ?_)⟩
  rw [two_edges, Nat.mul_left_comm w.k 2, ← Nat.mul_assoc]

/-- On every instance, every fair execution ends with maps that solve LMC, or with the failure
report (the empty map) of every agent: a wrong map is never given. -/
theorem mergeTree_map_or_failure (w : Inst) (σ : ℕ → Fin w.k) (hσ : Fair σ) :
    ∃ T, Finished w.G w.home (run w.G w.home (protoOf mergeTree w) σ T) ∨
      ∀ i, (run w.G w.home (protoOf mergeTree w) σ T).status i = .done MergeTree.noMap := by
  obtain ⟨T, m, h1, -, h3, -⟩ := MergeTree.merge_tree (G := w.G) w.home_inj w.hk hσ
  refine ⟨T, h3.imp (fun h => ⟨m, h1, h⟩) fun h i => ?_⟩
  rw [← h i]; exact h1 i

/-- **[Das2007Map] Theorems 5.1 to 5.3**: if `gcd(n, k) = 1`, every fair execution of MERGE-TREE
ends with the same labelled map of the graph at every agent, after at most `14 k m` moves. -/
theorem mergeTree_costBound (w : Inst) (hw : Nat.gcd w.n w.k = 1) :
    CostBound mergeTree w (14 * (w.k * edges w)) := by
  intro σ hσ
  obtain ⟨T, m, h1, h2, -, h3⟩ := MergeTree.merge_tree (G := w.G) w.home_inj w.hk hσ
  refine ⟨T, ⟨m, h1, h3 hw⟩, h2.trans (le_of_eq ?_)⟩
  rw [two_edges, Nat.mul_left_comm w.k 2, ← Nat.mul_assoc]

/-- The row follows from one uniform bound on the moves. -/
theorem row_of_costBound (alg : Algo .team) (C : ℕ)
    (h : ∀ w : Inst, Nat.gcd w.n w.k = 1 → CostBound alg w (C * (w.k * edges w))) :
    Claims.map_construction.obligation_Das2007Map_team_0 (model_team_coprime .team)
      (model_team_coprime_assumptions .team) := by
  refine ⟨alg, 0, ⟨single, ⟨trivial, rfl⟩, trivial⟩, trivial, trivial, ⟨⟨C, ?_⟩, ?_⟩, ?_⟩
  · intro w hw
    exact (cost_le alg w _ (h w hw.1.2)).trans (Nat.le_add_right _ _)
  · intro w hw
    exact ⟨_, h w hw.1.2⟩
  · intro w hw
    exact ⟨fun σ hσ => (h w hw.1.2 σ hσ).imp fun _ x => x.1, hw.1.2⟩
/-- **The survey row** [Das2007Map] `_0` of the variant `team`: MERGE-TREE, with `k` known,
solves LMC on every instance with `gcd(n, k) = 1`, with `O(k m)` moves. -/
theorem Das2007Map_team_0_at_model :
    Claims.map_construction.obligation_Das2007Map_team_0 (model_team_coprime .team)
      (model_team_coprime_assumptions .team) :=
  row_of_costBound mergeTree 14 mergeTree_costBound

/-! ## Non-vacuity -/

/-- **An admitted instance**: one agent on the two-node star. -/
def oneOnEdge : Inst := ⟨2, star 2, 1, Nat.one_pos, fun _ => 0, fun a b _ => Subsingleton.elim a b⟩

theorem oneOnEdge_admitted (alg : Algo .team) : (model_team_coprime .team).admits alg oneOnEdge :=
  ⟨trivial, rfl⟩

/-- **A failing algorithm**: stopping at once with the map of one node does not solve
`oneOnEdge`. -/
theorem stopAlgo_fails_oneOnEdge (kn : Knowledge) : ¬ SolvesAt (stopAlgo kn) oneOnEdge := by
  intro h
  obtain ⟨T, maps, hd, f, hf, hr⟩ := h (fun _ => ⟨0, Nat.one_pos⟩)
    (fun i t => ⟨t, le_rfl, Subsingleton.elim (α := Fin 1) _ _⟩)
  have key : ∀ T m, (run oneOnEdge.G oneOnEdge.home (protoOf (stopAlgo kn) oneOnEdge)
      (fun _ => ⟨0, Nat.one_pos⟩) T).status ⟨0, Nat.one_pos⟩ = .done m → m = oneMap := by
    intro T
    induction T with
    | zero => intro m h; simp [run, init] at h
    | succ T ih =>
      intro m h
      simp only [run, step] at h
      split at h
      · simp [actStep, protoOf, stopAlgo, stopProto, afterAct] at h; exact h.symm
      · rename_i p hp
        have hnt : ∀ T p, (run oneOnEdge.G oneOnEdge.home (protoOf (stopAlgo kn) oneOnEdge)
          (fun _ => ⟨0, Nat.one_pos⟩) T).status ⟨0, Nat.one_pos⟩ ≠ .transit p := by
          intro T
          induction T with
          | zero => intro p h; simp [run, init] at h
          | succ T ih2 =>
            intro p h
            simp only [run, step] at h
            split at h
            · simp [actStep, protoOf, stopAlgo, stopProto, afterAct] at h
            · rename_i q hq; exact ih2 _ hq
            · exact ih2 _ h
        exact absurd hp (hnt T p)
      · exact ih m h
  have hm := key T _ (hd ⟨0, Nat.one_pos⟩)
  have h1 := (hr ⟨0, Nat.one_pos⟩).1
  rw [hm] at h1
  have h2 := congrArg Finset.card h1
  rw [Finset.card_image_of_injective _ hf] at h2
  exact absurd (h2.trans (Finset.card_fin 2)) (by simp [oneMap])
/-- **A solver**: MERGE-TREE solves `oneOnEdge`. -/
theorem mergeTree_solves_oneOnEdge : SolvesAt mergeTree oneOnEdge := fun σ hσ =>
  (mergeTree_costBound oneOnEdge rfl σ hσ).imp fun _ h => h.1

end MobilityMatters.Survey.MapConstruction
