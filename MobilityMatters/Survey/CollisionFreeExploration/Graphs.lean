module

public import MobilityMatters.Survey.CollisionFreeExploration.Labelled
public import MobilityMatters.Survey.CollisionFreeExploration.Models.MapGraphs
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.MapGraphs

@[expose] public section

/-!
# Collision-free exploration of labelled graphs: a solver (6 Nov 2026)

A schedule for the phase algorithm of `Flow.lean` that covers **every** labelled graph, not only
trees: the **reversible depth-first schedule** `dfsSched`.  Its instructions are single
transpositions of two labels (`swapI a b`: the agents on the nodes labelled `a` and `b`, if
adjacent, exchange their nodes).  With `E 0 = []` and

  `E (m + 1) = ⋯ ++ [swap a b] ++ E m ++ [swap a b] ++ ⋯`  (over all pairs `a ≠ b ≤ L`),

every block `[swap a b] ++ E m ++ [swap a b]` brings every agent back (`dfsE_id`), and from a
node `x`, the block of the pair `(x, y)` with `y` a neighbour of `x` sends the agent to `y` and
runs `E m` from there: so `E m` visits every node within `m` steps through labels at most `L`
(`dfsE_cover`), and `E L` covers the component (a path through labels at most `L` has fewer than
`L` edges, `path_len`).

The schedule is **exponentially long**: it shows that the variants `labelled` and `map-graphs`
are solvable (the non-vacuity of the `Ω(n²)` lower bound of `labelled`, and the row of
`map-graphs` whose time bound the generator lost), not the `O(n⁵ log n)` of
[Czyzowicz2017Collisionfree], Theorem 4.2, which rests on the non-constructive universal
exploration sequences of Aleliunas et al.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Graphs

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.Flow
open MobilityMatters.Survey.CollisionFreeExploration.Labelled

/-! ## The schedule -/

/-- The transposition of the labels `a` and `b`. -/
def swapI (a b : ℕ) : Instr := fun x => if x = a then b else if x = b then a else 0

/-- The ordered pairs of distinct labels at most `L`. -/
def pairsL (L : ℕ) : List (ℕ × ℕ) :=
  (List.range L).flatMap fun a => (List.range L).filterMap fun b =>
    if a = b then none else some (a + 1, b + 1)

theorem mem_pairsL {L a b : ℕ} (ha : a < L) (hb : b < L) (hab : a ≠ b) :
    (a + 1, b + 1) ∈ pairsL L := by
  simp only [pairsL, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  exact ⟨a, ha, b, hb, by simp [hab]⟩

theorem pairsL_spec {L : ℕ} {p : ℕ × ℕ} (h : p ∈ pairsL L) : 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 := by
  simp only [pairsL, List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
  obtain ⟨a, -, b, -, hb⟩ := h
  split_ifs at hb with hab
  cases hb
  simp; omega

/-- A block: swap, explore, swap back. -/
def blk (E : List Instr) (p : ℕ × ℕ) : List Instr := [swapI p.1 p.2] ++ E ++ [swapI p.1 p.2]

/-- The **reversible depth-first lists**. -/
def dfsE (L : ℕ) : ℕ → List Instr
  | 0 => []
  | m + 1 => (pairsL L).flatMap (blk (dfsE L m))

/-- **The schedule of graphs**: depth `L` with the bound `L`. -/
def dfsSched : Sched := fun L => dfsE L L

theorem swapI_invol {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) : Invol (swapI a b) := by
  intro x hx
  unfold swapI at hx ⊢
  by_cases h1 : x = a
  · subst h1; simp [hab.symm]
  · by_cases h2 : x = b
    · subst h2; simp [h1]
    · simp [h1, h2] at hx

theorem dfsE_ok (L : ℕ) : ∀ m, ∀ f ∈ dfsE L m, Invol f
  | 0 => by simp [dfsE]
  | m + 1 => by
    intro f hf
    simp only [dfsE, List.mem_flatMap, blk, List.mem_append, List.mem_singleton] at hf
    obtain ⟨p, hp, hf⟩ := hf
    obtain ⟨h1, h2, h3⟩ := pairsL_spec hp
    rcases hf with (hf | hf) | hf
    · subst hf; exact swapI_invol h1 h2 h3
    · exact dfsE_ok L m f hf
    · subst hf; exact swapI_invol h1 h2 h3

theorem dfsSched_ok : SchedOk dfsSched := fun L => dfsE_ok L L

/-! ## Every block comes back -/

section Net

variable (g : CFGraph) (hg : g.PortsOk) (L : ℕ)

include hg in
theorem blk_id (E : List Instr) (hE : ∀ v, applyL g E v = v) (p : ℕ × ℕ) (hp : p ∈ pairsL L)
    (v : Fin g.n) : applyL g (blk E p) v = v := by
  obtain ⟨h1, h2, h3⟩ := pairsL_spec hp
  unfold blk
  rw [applyL_append, applyL_append, applyL_single, hE, applyL_single,
    nstep_nstep g hg _ (swapI_invol h1 h2 h3)]

include hg in
theorem flatMap_id (E : List Instr) (hE : ∀ v, applyL g E v = v) :
    ∀ ps : List (ℕ × ℕ), (∀ p ∈ ps, p ∈ pairsL L) → ∀ v, applyL g (ps.flatMap (blk E)) v = v
  | [], _, v => rfl
  | p :: ps, h, v => by
    rw [List.flatMap_cons, applyL_append, blk_id g hg L E hE p (h p (by simp)),
      flatMap_id E hE ps (fun q hq => h q (by simp [hq])) v]

include hg in
/-- **The depth-first lists bring every agent back.** -/
theorem dfsE_id : ∀ m v, applyL g (dfsE L m) v = v
  | 0, v => rfl
  | m + 1, v => flatMap_id g hg L _ (dfsE_id m) _ (fun _ h => h) v

end Net

/-! ## Coverage -/

/-- The graph of the edges between labels at most `L`. -/
def hGraph (g : CFGraph) (L : ℕ) : SimpleGraph (Fin g.n) := SimpleGraph.fromRel (hAdj g L)

theorem hAdj_symm {g : CFGraph} (hg : g.PortsOk) {L : ℕ} {u v : Fin g.n} (h : hAdj g L u v) :
    hAdj g L v u := by
  obtain ⟨hu, hv, p, hp, rfl⟩ := h
  exact ⟨hv, hu, g.back u p, (hg.1 u p hp).1, (hg.1 u p hp).2.1⟩

theorem hGraph_adj {g : CFGraph} (hg : g.PortsOk) {L : ℕ} {u v : Fin g.n} :
    (hGraph g L).Adj u v ↔ hAdj g L u v := by
  unfold hGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact hAdj_symm hg h
  · intro h
    refine ⟨?_, Or.inl h⟩
    obtain ⟨-, -, p, hp, hpv⟩ := h
    exact fun e => hg.2.1 u p hp (by rw [hpv, e])

theorem swap_moves {g : CFGraph} {L : ℕ} {x y : Fin g.n} (h : hAdj g L x y) (hg : g.PortsOk) :
    nstep g (swapI (x.val + 1) (y.val + 1)) x = y := by
  obtain ⟨-, -, p, hp, hpy⟩ := h
  have hne : x.val ≠ y.val := fun e => hg.2.1 x p hp (by rw [hpy]; exact Fin.ext e.symm)
  have := nstep_moves g (swapI (x.val + 1) (y.val + 1)) x (by simp [swapI])
    ⟨p, hp, by rw [hpy]; simp [swapI]⟩
  simp only [swapI, ite_true] at this
  exact Fin.ext (by omega)

/-- **`E m` visits every node within `m` steps.** -/
theorem dfsE_cover (g : CFGraph) (hg : g.PortsOk) (L : ℕ) :
    ∀ m (x v : Fin g.n) (q : (hGraph g L).Walk x v), q.length ≤ m →
      ∃ o ≤ (dfsE L m).length, applyL g ((dfsE L m).take o) x = v
  | m, x, _, .nil, _ => ⟨0, by simp, rfl⟩
  | 0, x, v, .cons h q, hq => by simp at hq
  | m + 1, x, v, .cons (v := y) h q, hq => by
    have hxy : hAdj g L x y := (hGraph_adj hg).1 h
    obtain ⟨o', ho', hov⟩ := dfsE_cover g hg L m y v q (by simp at hq; omega)
    have hne : x.val ≠ y.val := by
      obtain ⟨-, -, p, hp, hpy⟩ := hxy
      exact fun e => hg.2.1 x p hp (by rw [hpy]; exact Fin.ext e.symm)
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (mem_pairsL hxy.1 hxy.2.1 hne)
    set A := pre.flatMap (blk (dfsE L m))
    have hA : applyL g A x = x :=
      flatMap_id g hg L _ (dfsE_id g hg L m) pre
        (fun p hp => by rw [hsplit]; simp [hp]) x
    have hE : dfsE L (m + 1) = A ++ ([swapI (x.val + 1) (y.val + 1)] ++
        (dfsE L m ++ ([swapI (x.val + 1) (y.val + 1)] ++ post.flatMap (blk (dfsE L m))))) := by
      show (pairsL L).flatMap _ = _
      rw [hsplit, List.flatMap_append, List.flatMap_cons]
      simp [A, blk, List.append_assoc]
    refine ⟨A.length + 1 + o', ?_, ?_⟩
    · rw [hE]; simp only [List.length_append, List.length_singleton]; omega
    · rw [hE, List.take_append, List.take_of_length_le (by omega),
        show A.length + 1 + o' - A.length = 1 + o' by omega, List.take_append,
        List.take_of_length_le (by simp), show 1 + o' - [swapI (x.val + 1) (y.val + 1)].length = o'
          by simp only [List.length_singleton]; omega, List.take_append_of_le_length ho', applyL_append, applyL_append, hA,
        applyL_single, swap_moves hxy hg, hov]

/-- A path through labels at most `L` from a node of label at most `L` has at most `L` edges. -/
theorem path_len (g : CFGraph) (L : ℕ) {x v : Fin g.n} (hx : x.val < L)
    (q : (hGraph g L).Walk x v) (hq : q.IsPath) : q.length ≤ L := by
  classical
  have hsupp : ∀ (x v : Fin g.n) (q : (hGraph g L).Walk x v), x.val < L →
      ∀ u ∈ q.support, u.val < L := by
    intro x v q
    induction q with
    | nil => intro hx u hu; simp at hu; rw [hu]; exact hx
    | cons h q ih =>
      intro hx u hu
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hx
      · have h' := (SimpleGraph.fromRel_adj _ _ _).1 h
        exact ih (by rcases h'.2 with h'' | h''; exacts [h''.2.1, h''.1]) u hu
  have h1 := List.toFinset_card_of_nodup hq.support_nodup
  rw [SimpleGraph.Walk.length_support] at h1
  have h2 : q.support.toFinset.card ≤ (Finset.range L).card :=
    Finset.card_le_card_of_injOn (fun u => u.val)
      (fun u hu => by simp only [Finset.coe_range, Set.mem_Iio]
                      exact hsupp x v q hx u (List.mem_toFinset.1 hu))
      (fun a _ b _ h => Fin.ext h)
  rw [h1, Finset.card_range] at h2
  omega

/-- **The depth-first schedule covers every labelled graph.** -/
theorem dfsSched_cov (g : CFGraph) (hg : g.PortsOk) (L : ℕ) : Cov dfsSched g L := by
  classical
  intro ρ hρ v hv
  have hr : (hGraph g L).Reachable ρ v := by
    induction hv with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hab ih => exact ih.trans ((hGraph_adj hg).2 hab).reachable
  obtain ⟨q⟩ := hr
  have hp := q.toPath.2
  exact dfsE_cover g hg L L ρ v q.toPath.1 (path_len g L hρ _ hp)

/-! ## The rows -/

/-- **Some algorithm solves every instance** of a variant on labelled graphs (exponential time). -/
theorem graph_solvable (axes : CFAxes) (ha : FlowAxes axes) (hstart : axes.start = .simultaneous) :
    ∃ alg : (assemble axes familyGoal).Algo, ∀ w, (assemble axes familyGoal).Solves alg w := by
  refine ⟨⟨flowAlg dfsSched, flowAlg_admissible _ _⟩, fun w => ?_⟩
  have hw := w.2
  exact (flow_solves ha dfsSched dfsSched_ok w.1 hw (hw.2.2.2.2.2.1 hstart)
    (fun j => dfsSched_cov w.1.g hw.1 _)).1

/-- **Non-vacuity** of the `Ω(n²)` lower bound of `labelled`: some algorithm (the phase algorithm
with the reversible depth-first schedule) solves every instance of the model. -/
theorem labelled_solvable :
    ∃ alg : model_labelled.Algo, ∀ w, model_labelled.Solves alg w :=
  graph_solvable axes_labelled flowAxes_labelled rfl

theorem flowAxes_map_graphs : FlowAxes axes_map_graphs := ⟨rfl, rfl, rfl⟩

/-- The variant `map-graphs` is solvable, without a time bound: some algorithm explores every
labelled graph with a map, without collisions, and every agent returns and stops.  The row
[Czyzowicz2017Collisionfree, Proposition 3.3], with the time `n Δ*`, is
`MapGraphsBound.obligation_Czyzowicz2017Collisionfree_map_graphs_0`. -/
theorem map_graphs_finite :
    ClaimT model_map_graphs Bound.finite Bound.finite Bound.finite Bound.finite := by
  obtain ⟨alg, h⟩ := graph_solvable axes_map_graphs flowAxes_map_graphs rfl
  exact ⟨alg, 0, ⟨⟨⟨starInst 2, starInst_wf _ rfl (Or.inr rfl) 2 le_rfl⟩, trivial, trivial⟩,
    trivial, trivial, trivial, fun w _ => h w⟩⟩

/-- The variant `labelled` is solvable, without a time bound (not the generated `O(n⁵ log n)`). -/
theorem labelled_finite :
    ClaimT model_labelled Bound.finite Bound.finite Bound.finite Bound.finite := by
  obtain ⟨alg, h⟩ := labelled_solvable
  exact ⟨alg, 0, ⟨⟨⟨starInst 2, starInst_wf _ rfl (Or.inr rfl) 2 le_rfl⟩, trivial, trivial⟩,
    trivial, trivial, trivial, fun w _ => h w⟩⟩

end MobilityMatters.Survey.CollisionFreeExploration.Graphs
