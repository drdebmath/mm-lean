module

public import MobilityMatters.Survey.Exploration.TreeDiksStack
public import MobilityMatters.Survey.Exploration.TreesPerpetualLower
public import MobilityMatters.Survey.Exploration.Models.Assumptions.TreesReturn

@[expose] public section

/-!
# Exploration with return of trees needs `Ω(log n)` bits (Diks et al. 2004, Theorem 4.1)

Diks, Fraigniaud, Kranakis, Pelc, *Tree exploration with little memory*, J. Algorithms 51
(2004), Theorem 4.1 (`papers/Diks2004Tree.pdf`, p. 594): a robot that explores with return
an `n`-node tree needs `Ω(log n)` bits.

**The model.**  The generated model `model_trees_return` measures the memory **on the
instance** (`instanceBits`: the bits of the (state, data, arrival port) values the agent
actually takes, plus the bits of the largest register it holds), and an instance fixes the
start.  Diks's proof compares the runs from *different* starts of one tree (pigeonhole on the
state at the first visit of a fixed node); with a per-instance measure the runs from different
starts are different instances, whose memory sets need not overlap.  The proof below is
therefore a **one-run** argument.

**The argument** (`path_L_le`).  The instance is the port-labelled path of `2L + 1` nodes
(`pathInst`), port `0` to the right and port `1` to the left, with the agent on the middle
node `L`.  On the interior nodes `1, …, 2L - 2` an agent alone sees the same view
(`look_interior`): one round there depends only on its memory, and moves it by `-1`, `0` or
`+1` (`round_interior`).  Take the synchronous run (it is admitted), the round `T` at which
the agent has visited every node and halts at its start, and the last round `a ≤ T` at which
it is off the interior (it must visit the end `0`).  From `a + 1` on the agent stays on the
interior.  Among the `K + 1` memories of the rounds `a + 1, …, a + 1 + K`, where `K` is the
number of memory values it can take (`(control values) · 2 ^ (register bits)`), two coincide
(`rep_of_card`); from there the run is periodic, its drift per period is `0` since it stays on
a bounded interval, so it never gets farther than `K` from where it was at `a + 1`, next to an
end (`drift_bound`).  It halts at `L`, so `L ≤ K + 2`, and `⌊log₂ (2L + 1)⌋ ≤ bits + 2`
(`path_bits_ge`).

**What is proved.**
* `obligation_lb_Diks2004Tree_trees_return_0_generated` -- the survey's row
  `obligation_lb_Diks2004Tree_trees_return_0`, `Ω(log n)`, with `c = 3`, in the generated model.
* `trees_return_solver`, `trees_stop_solver` -- non-vacuity: Diks's STACK-OF-PORTS
  (`TreeDiksStack`) solves every admitted instance of both tree variants.
* `obligation_optimal_memory_trees_return_lower` -- the lower half of the tightness row; the
  row itself follows from the `O(log n)` claim of [Ambuhl2011Tree]
  (`obligation_optimal_memory_trees_return_of_upper`), which is **not** proved here.
* `pathGraph_isTree` -- the path graph is a tree (not in Mathlib).
* `trees_stop_all_trees_lower` -- `Ω(log log log n)` for exploration with stop of **every**
  tree, from the star (`⌊log₂ Δ⌋` bits, [Diks2004Tree] Proposition 2.1, `star_bits_ge_stop`).
  This was the row `obligation_lb_Diks2004Tree_trees_stop_0` as first generated; since 10 Nov
  2026 the row carries the source's class (trees of maximum degree at most 3, `M.degree w ≤ 3`)
  and is PROVED, exactly as generated, in `Survey/Exploration/DiksLower.lean`
  (`obligation_lb_Diks2004Tree_trees_stop_0_generated`, hub task 9).  Non-vacuity of the row in
  its class: `trees_stop_degree_three_solver`.
-/

namespace MobilityMatters.Survey.Exploration.TreeDiks

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Schedule
open MobilityMatters.Problems

/-! ## The path is a tree -/

/-- A walk of the path without the edge `{x, x + 1}` that starts at or left of `x` stays
there. -/
theorem path_side {n : ℕ} (x y : Fin n) (hxy : x.val + 1 = y.val) {a b : Fin n}
    (p : ((SimpleGraph.pathGraph n).deleteEdges {s(x, y)}).Walk a b) :
    a.val ≤ x.val → b.val ≤ x.val := by
  induction p with
  | nil => exact id
  | @cons u c b hadj _ ih =>
    intro ha
    apply ih
    rw [SimpleGraph.deleteEdges_adj, SimpleGraph.pathGraph_adj] at hadj
    obtain ⟨h1 | h1, h2⟩ := hadj
    · by_contra hc
      apply h2
      have hux : u = x := Fin.ext (by omega)
      have hcy : c = y := Fin.ext (by omega)
      rw [hux, hcy]
      exact Set.mem_singleton _
    · omega

/-- **The path graph is a tree.** -/
theorem pathGraph_isTree (n : ℕ) : (SimpleGraph.pathGraph (n + 1)).IsTree := by
  refine ⟨SimpleGraph.pathGraph_connected n, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro v w hvw
  rw [SimpleGraph.pathGraph_adj] at hvw
  rcases hvw with h | h
  · rw [SimpleGraph.isBridge_iff]
    rintro ⟨p⟩
    have := path_side v w h p le_rfl
    omega
  · rw [Sym2.eq_swap, SimpleGraph.isBridge_iff]
    rintro ⟨p⟩
    have := path_side w v h p le_rfl
    omega

/-! ## The port-labelled path -/

section path

variable (L : ℕ)

/-- The degrees: the two ends `0` and `2L` have one port, the other nodes two. -/
def pDeg (v : Fin (2 * L + 1)) : ℕ := if v.val = 0 ∨ v.val = 2 * L then 1 else 2

/-- The neighbours: port `0` leads right and port `1` left; the one port of `2L` leads left.
(Invalid ports lead to a neighbour too, so that no move jumps.) -/
def pNbr (v : Fin (2 * L + 1)) (q : Fin 2) : Fin (2 * L + 1) :=
  if hv : v.val = 2 * L then ⟨2 * L - 1, by omega⟩
  else if q.val = 0 ∨ v.val = 0 then ⟨v.val + 1, by omega⟩ else ⟨v.val - 1, by omega⟩

/-- The arrival ports. -/
def pRev (v : Fin (2 * L + 1)) (q : Fin 2) : Fin 2 :=
  if v.val = 2 * L then 0
  else if q.val = 0 ∨ v.val = 0 then (if v.val + 1 = 2 * L then 0 else 1) else 0

/-- Closed form of `pNbr` on values: the end `2L` goes to `2L - 1`; otherwise port `0` (or the end `0`) goes to `v + 1` and port `1` to `v - 1`. Used in `pathPG`, `pathPG_compat` and `round_interior`. -/
theorem pNbr_val (v : Fin (2 * L + 1)) (q : Fin 2) :
    (pNbr L v q).val =
      if v.val = 2 * L then 2 * L - 1 else if q.val = 0 ∨ v.val = 0 then v.val + 1 else v.val - 1 := by
  unfold pNbr
  split_ifs <;> rfl

/-- Closed form of `pRev` on values: the arrival port is `0` at the end `2L` and when the move lands on `2L`, else `1` after a rightward move and `0` after a leftward one. Used in `pathPG` and `interior_rev`. -/
theorem pRev_val (v : Fin (2 * L + 1)) (q : Fin 2) :
    (pRev L v q).val =
      if v.val = 2 * L then 0
      else if q.val = 0 ∨ v.val = 0 then (if v.val + 1 = 2 * L then 0 else 1) else 0 := by
  unfold pRev
  split_ifs <;> rfl

set_option linter.unusedSimpArgs false in
/-- The port-labelled path with `2L + 1` nodes. -/
def pathPG (hL : 1 ≤ L) : PortGraph (Fin (2 * L + 1)) 2 where
  degree := pDeg L
  degree_le := by intro v; unfold pDeg; split <;> omega
  nbr := pNbr L
  nbr_inj := by
    intro v p q hp hq hpq h
    have h' := congrArg Fin.val h
    rw [pNbr_val L, pNbr_val L] at h'
    unfold pDeg at hp hq
    apply hpq
    apply Fin.ext
    have hp2 := p.isLt
    have hq2 := q.isLt
    split_ifs at hp hq h' <;> omega
  rev := pRev L
  rev_valid := by
    intro v p hp
    unfold pDeg at hp ⊢
    have hp2 := p.isLt
    rw [pNbr_val L, pRev_val L]
    split_ifs at hp ⊢ <;> (try simp only [false_or, or_false, true_or, or_true, not_true_eq_false] at *) <;> omega
  rev_spec := by
    intro v p hp
    apply Fin.ext
    unfold pDeg at hp
    have hp2 := p.isLt
    rw [pNbr_val L, pNbr_val L, pRev_val L]
    split_ifs at hp ⊢ <;> (try simp only [false_or, or_false, true_or, or_true, not_true_eq_false] at *) <;> omega

set_option linter.unusedSimpArgs false in
/-- Compatibility of `pathPG` with `SimpleGraph.pathGraph (2L + 1)`: two nodes are adjacent in the path graph exactly when some valid port (below the degree) of the first leads to the second. Supplies the `compat` field of `pathInst`. -/
theorem pathPG_compat (hL : 1 ≤ L) : ∀ v w : Fin (2 * L + 1),
    (SimpleGraph.pathGraph (2 * L + 1)).Adj v w ↔
      ∃ p : Fin 2, p.val < (pathPG L hL).degree v ∧ (pathPG L hL).nbr v p = w := by
  intro v w
  rw [SimpleGraph.pathGraph_adj]
  have hv := v.isLt
  have hw := w.isLt
  show _ ↔ ∃ p : Fin 2, p.val < pDeg L v ∧ pNbr L v p = w
  constructor
  · rintro (h | h)
    · refine ⟨0, ?_, Fin.ext ?_⟩
      · unfold pDeg; split_ifs <;> simp
      · rw [pNbr_val]; simp only [Fin.val_zero, true_or, ↓reduceIte]; split_ifs <;> omega
    · by_cases h2 : v.val = 2 * L
      · refine ⟨0, ?_, Fin.ext ?_⟩
        · unfold pDeg; split_ifs <;> simp
        · rw [pNbr_val]; simp only [h2, ↓reduceIte]; omega
      · refine ⟨1, ?_, Fin.ext ?_⟩
        · unfold pDeg; split_ifs with h3
          · omega
          · simp
        · have h1 : ((1 : Fin 2) : ℕ) = 1 := rfl
          rw [pNbr_val, h1]; simp only [h2, ↓reduceIte]
          split_ifs <;> (try simp only [false_or, or_false] at *) <;> omega
  · rintro ⟨p, hp, rfl⟩
    have hp2 := p.isLt
    unfold pDeg at hp
    rw [pNbr_val]
    split_ifs at hp ⊢ <;> omega

/-- **The path instance**: `2L + 1` nodes, a team of `k` agents, all on the middle node `L`. -/
noncomputable def pathInst (hL : 1 ≤ L) (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance where
  n := 2 * L + 1
  D := 2
  G := pathPG L hL
  H := SimpleGraph.pathGraph (2 * L + 1)
  hAdj := by classical exact inferInstance
  compat := pathPG_compat L hL
  team := k
  hteam := hk
  start := fun _ => ⟨L, by omega⟩
  labels := fun _ => 0
  blackHole := 0
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- The path instance is well formed for `trees-return`. -/
theorem pathInst_ok (hL : 1 ≤ L) (k : ℕ) (hk : 1 ≤ k) :
    (partsOf axes_trees_return familyGoal).instanceOk axes_trees_return (pathInst L hL k hk) := by
  have htree : (SimpleGraph.pathGraph (2 * L + 1)).IsTree := pathGraph_isTree (2 * L)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _, by first | rfl | decide, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact hk
  · trivial
  · intro i; change 0 < k; omega
  · exact ⟨hk, le_rfl, fun h => by cases h⟩
  · trivial
  · exact htree
  · intro _; exact htree.connected
  · intro _ u v huv; exact huv.symm
  · exact hk

end path

/-! ## The run on the path: the interior looks the same everywhere -/

section interior

variable {L : ℕ} (hL : 1 ≤ L) {k : ℕ} (hk : 1 ≤ k)

/-- The **interior** of the path: the nodes `1, …, 2L - 2`, all of degree two, with the
same arrival ports. -/
def Interior (v : Fin (2 * L + 1)) : Prop := 1 ≤ v.val ∧ v.val + 2 ≤ 2 * L

/-- Every interior node of the path has degree two. Used in `look_interior`. -/
theorem interior_deg (v : Fin (2 * L + 1)) (hv : Interior v) : pDeg L v = 2 := by
  unfold pDeg Interior at *; split_ifs <;> omega

/-- All interior nodes have the same arrival-port map `pRev`, so an agent cannot tell them apart by arrival ports. Used in `look_interior`. -/
theorem interior_rev (v v' : Fin (2 * L + 1)) (hv : Interior v) (hv' : Interior v') :
    pRev L v = pRev L v' := by
  funext q
  apply Fin.ext
  unfold Interior at hv hv'
  rw [pRev_val, pRev_val]
  split_ifs <;> omega

/-- **The view on the interior**: an agent alone on an interior node sees the same thing on
every interior node. -/
theorem look_interior (p : GraphAgentProgram) (env : (graphAgentSystem (pathInst L hL k hk) p).Adv)
    (henv : ∀ u, env.board u = 0)
    (v v' : Fin (2 * L + 1)) (hv : Interior v) (hv' : Interior v')
    (l : p.Mem (pathInst L hL k hk).D) (i : Fin p.agents) :
    (graphAgentSystem (pathInst L hL k hk) p).look env (fun _ => (v, l)) i =
      (graphAgentSystem (pathInst L hL k hk) p).look env (fun _ => (v', l)) i := by
  have hd : pDeg L v = pDeg L v' := by rw [interior_deg v hv, interior_deg v' hv']
  have hr := interior_rev v v' hv hv'
  show AgentSnap.mk _ _ _ _ _ _ _ _ = AgentSnap.mk _ _ _ _ _ _ _ _
  congr 1
  all_goals first
    | rfl
    | exact hd
    | exact hr
    | (-- the masked arrival: same degree and same `pRev` on interior nodes
       have hdeg : (pathInst L hL k hk).G.degree v = (pathInst L hL k hk).G.degree v' := hd
       have hrev : (pathInst L hL k hk).G.rev v = (pathInst L hL k hk).G.rev v' := hr
       rw [hdeg, hrev])
    | (funext a; split_ifs with h1 h2 h3 <;> first | rfl | exact absurd rfl ‹¬v = v› | exact absurd rfl ‹¬v' = v'›)
    | (exact (henv _).trans (henv _).symm)
    | (show (Finset.univ.filter fun _ => v = v).card = (Finset.univ.filter fun _ => v' = v').card
       rw [Finset.filter_true_of_mem (fun _ _ => rfl), Finset.filter_true_of_mem (fun _ _ => rfl)])

end interior

/-! ## A walk driven by a finite memory cannot drift and come back -/

section drift

/-- **No drift.**  A walk `z` on a bounded interval whose memory `μ` evolves by a fixed rule
`Φ`, moving by `δ (μ t)` (at most one step) from round `a` on, and whose memory repeats
within the first `K` rounds after `a`, never gets farther than `K` from where it was at `a`. -/
theorem drift_bound {α : Type*} (μ : ℕ → α) (z : ℕ → ℤ) (Φ : α → α) (δ : α → ℤ)
    (a K B : ℕ)
    (hdyn : ∀ t, a ≤ t → μ (t + 1) = Φ (μ t) ∧ z (t + 1) = z t + δ (μ t))
    (hδ : ∀ t, a ≤ t → |δ (μ t)| ≤ 1)
    (hbd : ∀ t, 0 ≤ z t ∧ z t ≤ B)
    (hrep : ∃ i j, i < j ∧ j ≤ K ∧ μ (a + i) = μ (a + j)) :
    ∀ t, a ≤ t → |z t - z a| ≤ K := by
  obtain ⟨i, j, hij, hjK, hμ⟩ := hrep
  -- the memory repeats with period `j - i` from `a + i` on
  have h1 : ∀ r, μ (a + i + r) = μ (a + j + r) := by
    intro r
    induction r with
    | zero => simpa using hμ
    | succ r ih =>
      rw [← add_assoc, ← add_assoc, (hdyn _ (by omega)).1, (hdyn _ (by omega)).1, ih]
  -- and so does the displacement
  have h2 : ∀ r, z (a + j + r) - z (a + i + r) = z (a + j) - z (a + i) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← add_assoc, ← add_assoc, (hdyn _ (by omega)).2, (hdyn _ (by omega)).2, ← h1 r]
      linarith
  set P := j - i with hP
  set Δ := z (a + j) - z (a + i) with hΔdef
  have h3 : ∀ m : ℕ, z (a + i + m * P) = z (a + i) + m * Δ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := h2 (m * P)
      have e1 : a + j + m * P = a + i + (m + 1) * P := by rw [hP]; ring_nf; omega
      rw [e1] at this
      push_cast
      linarith
  have hΔ : Δ = 0 := by
    by_contra hne
    have hm := h3 (B + 1)
    have hb1 := hbd (a + i + (B + 1) * P)
    have hb2 := hbd (a + i)
    rcases lt_or_gt_of_ne hne with h | h
    · have : ((B + 1 : ℕ) : ℤ) * Δ ≤ -((B + 1 : ℕ) : ℤ) := by
        have : Δ ≤ -1 := by omega
        nlinarith
      push_cast at this hm
      linarith
    · have : ((B + 1 : ℕ) : ℤ) * Δ ≥ ((B + 1 : ℕ) : ℤ) := by
        have : 1 ≤ Δ := by omega
        nlinarith
      push_cast at this hm
      linarith
  -- every position from `a` on is one of the first `j` ones
  have h4 : ∀ t, a ≤ t → ∃ t', a ≤ t' ∧ t' < a + j ∧ z t = z t' := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      by_cases hlt : t < a + j
      · exact ⟨t, ht, hlt, rfl⟩
      · have hper := h2 (t - (a + j))
        have e1 : a + j + (t - (a + j)) = t := by omega
        have e2 : a + i + (t - (a + j)) = t - P := by omega
        rw [e1, e2, hΔ] at hper
        obtain ⟨t', h1', h2', h3'⟩ := ih (t - P) (by omega) (by omega)
        exact ⟨t', h1', h2', by linarith⟩
  -- and those are within `j ≤ K` of the start
  have h5 : ∀ t, a ≤ t → |z t - z a| ≤ (t - a : ℕ) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      rw [(hdyn t ht).2]
      have := hδ t ht
      have e : (t + 1 - a : ℕ) = (t - a : ℕ) + 1 := by omega
      rw [e]
      push_cast
      calc |z t + δ (μ t) - z a| = |(z t - z a) + δ (μ t)| := by ring_nf
        _ ≤ |z t - z a| + |δ (μ t)| := abs_add_le _ _
        _ ≤ _ := by linarith
  intro t ht
  obtain ⟨t', ht1, ht2, ht3⟩ := h4 t ht
  rw [ht3]
  have := h5 t' ht1
  calc |z t' - z a| ≤ ((t' - a : ℕ) : ℤ) := this
    _ ≤ K := by exact_mod_cast (show t' - a ≤ K by omega)

/-- **Pigeonhole**: `K + 1` rounds whose memories are coded injectively into a set of at most
`K` values contain a repetition. -/
theorem rep_of_card {α β : Type*} [DecidableEq β] (μ : ℕ → α) (code : α → β) (S : Finset β)
    (a K : ℕ) (hS : S.card ≤ K) (hmem : ∀ k ≤ K, code (μ (a + k)) ∈ S)
    (hinj : ∀ k k', code (μ (a + k)) = code (μ (a + k')) → μ (a + k) = μ (a + k')) :
    ∃ i j, i < j ∧ j ≤ K ∧ μ (a + i) = μ (a + j) := by
  have hc : S.card < (Finset.range (K + 1)).card := by simp; omega
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun k => code (μ (a + k))) (fun k hk => hmem k (by simp at hk; omega))
  simp only [Finset.mem_range] at hx hy
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h, by omega, hinj x y hf⟩
  · exact ⟨y, x, h, by omega, hinj y x hf.symm⟩

end drift

/-! ## One round on the interior of the path -/

section round

variable {L : ℕ} (hL : 1 ≤ L) {k : ℕ} (hk : 1 ≤ k)

/-- The displacement of an action on the interior: port `0` is one step right, port `1` one
step left. -/
def dpos : AgentAct (Fin 2) → ℤ
  | .stay => 0
  | .leave q => if q.val = 0 then 1 else -1
  | .terminate => 0

/-- The displacement `dpos` of any action is at most one step in absolute value. Used as the step bound `hδ` of `drift_bound` in `path_L_le`. -/
theorem dpos_abs (act : AgentAct (Fin 2)) : |dpos act| ≤ 1 := by
  cases act with
  | stay => simp [dpos]
  | leave q => simp only [dpos]; split_ifs <;> simp
  | terminate => simp [dpos]

/-- The trivial environment of the synchronous run. -/
def env0 (p : GraphAgentProgram) : (graphAgentSystem (pathInst L hL k hk) p).Adv :=
  (⟨fun _ => 0, ()⟩ : AgentEnv (Fin (2 * L + 1)) ℕ Unit)

/-- The output of the Compute phase of an agent alone at an interior node, read at the
reference node `L` (`look_interior`: it is the same at every interior node). -/
noncomputable def outI (hL2 : 2 ≤ L) (p : GraphAgentProgram) (i : Fin p.agents)
    (m : p.Mem (pathInst L hL k hk).D × Fin p.states) :=
  (p.toAlgorithm (pathInst L hL k hk)).compute m.2
    ((graphAgentSystem (pathInst L hL k hk) p).look ⟨fun _ => 0, ()⟩
      (fun _ => ((⟨L, by omega⟩ : Fin (2 * L + 1)), m.1)) i)

/-- **One round on the interior** depends on the memory alone, and moves by `dpos`. -/
theorem round_interior (hL2 : 2 ≤ L) (p : GraphAgentProgram) (hp1 : ∀ a b : Fin p.agents, a = b)
    (c : GraphAgentConf (pathInst L hL k hk) p) (i : Fin p.agents) (hv : Interior (c i).1.1) :
    (graphAgentRound (pathInst L hL k hk) p c i).1.2 = (outI hL hk hL2 p i ((c i).1.2, (c i).2)).2.1 ∧
      (graphAgentRound (pathInst L hL k hk) p c i).2 = (outI hL hk hL2 p i ((c i).1.2, (c i).2)).1 ∧
      (((graphAgentRound (pathInst L hL k hk) p c i).1.1.val : ℤ) =
        (c i).1.1.val + dpos (outI hL hk hL2 p i ((c i).1.2, (c i).2)).2.2) := by
  have hLi : Interior (⟨L, by omega⟩ : Fin (2 * L + 1)) := ⟨by simp; omega, by simp; omega⟩
  have hc : (fun j => (c j).1) = fun _ => (c i).1 := funext (fun j => by rw [hp1 j i])
  have hl : (graphAgentSystem (pathInst L hL k hk) p).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i =
      (graphAgentSystem (pathInst L hL k hk) p).look ⟨fun _ => 0, ()⟩
        (fun _ => ((⟨L, by omega⟩ : Fin (2 * L + 1)), (c i).1.2)) i := by
    rw [hc]
    exact look_interior hL hk p _ (fun _ => rfl) _ _ hv hLi _ i
  have hmove : ∀ act : AgentAct (Fin 2),
      (((graphAgentSystem (pathInst L hL k hk) p).move ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i
        act).val : ℤ) = (c i).1.1.val + dpos act := by
    intro act
    -- an interior node has degree 2, so both ports are valid
    have hdeg2 : pDeg L (c i).1.1 = 2 := interior_deg _ hv
    unfold Interior at hv
    cases act with
    | stay => change (((c i).1.1.val : ℤ)) = _; simp [dpos]
    | leave q =>
      have hm : (graphAgentSystem (pathInst L hL k hk) p).move ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i
          (.leave q) = pNbr L (c i).1.1 q :=
        ite_eq_left (show q.val < pDeg L (c i).1.1 by rw [hdeg2]; exact q.isLt)
      erw [hm]
      have h := pNbr_val L (c i).1.1 q
      have hq := q.isLt
      simp only [dpos]
      split_ifs at h ⊢ <;> omega
    | terminate => change (((c i).1.1.val : ℤ)) = _; simp [dpos]
  unfold graphAgentRound Common.step
  simp only [Set.mem_univ, ite_true]
  rw [hl]
  exact ⟨rfl, rfl, hmove _⟩

end round

/-! ## Diks's Theorem 4.1 in the generated model -/

section lower

/-- A memory value of an admitted run is a used memory value. -/
theorem mem_usedMemory_of (axes : GraphAgentAxes) (goal : GraphAgentGoal) (w : GraphAgentInstance)
    (p : GraphAgentProgram) (h : p.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) (t : ℕ)
    (i : Fin p.agents) (hT : (timingOf axes.timing).predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes goal).initialConf w p h)
    (hok : (partsOf axes goal).execOk axes w h e)
    (hhor : (partsOf axes goal).memoryHorizon e t) :
    ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry) ∈
      (partsOf axes goal).usedMemory axes w p := by
  classical
  unfold Parts.usedMemory
  exact Finset.mem_filter.2
    ⟨Finset.mem_univ (α := Fin p.states × Fin p.dataStates × Option (Fin w.D)) _,
      h, e, t, i, hT, h0, hok, hhor, rfl⟩

/-- **The bound on the path.**  An algorithm that explores with return the path of `2L + 1`
nodes from its middle node, in the generated model, takes at least `L - 2` memory values
there: `L ≤ (control values) · 2 ^ (register bits) + 2`. -/
theorem path_L_le (alg : model_trees_return.Algo) (L : ℕ) (hL2 : 2 ≤ L)
    (hsol : model_trees_return.Solves alg
      (pathInst L (by omega) alg.1.program.agents alg.1.program.hagents)) :
    L ≤ ((partsOf axes_trees_return familyGoal).usedMemory axes_trees_return
        (pathInst L (by omega) alg.1.program.agents alg.1.program.hagents) alg.1.program).card *
      2 ^ (partsOf axes_trees_return familyGoal).registerBits axes_trees_return
        (pathInst L (by omega) alg.1.program.agents alg.1.program.hagents) alg.1.program + 2 := by
  classical
  have hL : 1 ≤ L := by omega
  set p := alg.1.program with hpdef
  set w := pathInst L hL p.agents p.hagents with hwdef
  have h : p.agents = w.team := rfl
  have hk1 : p.agents = 1 := hsol.2.2.1 rfl
  set c₀ := (partsOf axes_trees_return familyGoal).initialConf w p h
  set E := (graphAgentExecution w p c₀).toRelaxed
  have : Nonempty (Fin p.agents) := ⟨⟨0, by omega⟩⟩
  have hT : (timingOf axes_trees_return.timing).predicate E.sched :=
    (IsFSync.isSSync (fun _ => rfl)).2
  have hok : (partsOf axes_trees_return familyGoal).execOk axes_trees_return w h E := by
    refine ⟨⟨∅, AtMostFaulty.empty _, fun t i _ => Execution.noFaults _ t i,
      fun i hi => absurd hi (Set.notMem_empty i), fun _ i hi => absurd hi (Set.notMem_empty i)⟩,
      fun _ t v => rfl,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  have hread := hsol.2.2.2.2 h E hT rfl hok
  let i0 : Fin p.agents := ⟨0, by omega⟩
  have hsub : ∀ a b : Fin p.agents, a = b := fun a b => Fin.ext (by omega)
  let x : ℕ → GraphAgentConf w p := fun t => graphAgentRun w p c₀ t
  have hret' : ExploreReturn (fun t => (x t i0).1.1) := by
    change ExploreReturn (fun s => (E.conf s ⟨0, _⟩).1.1) at hread
    exact hread
  obtain ⟨T, hcov, hhalt, hret⟩ := hret'
  have hLi : Interior (⟨L, by omega⟩ : Fin (2 * L + 1)) :=
    ⟨show 1 ≤ L by omega, show L + 2 ≤ 2 * L by omega⟩
  have hx0 : (x 0 i0).1.1.val = L := rfl
  -- the last round, up to `T`, off the interior
  obtain ⟨t0, ht0T, ht0⟩ := hcov ⟨0, by show 0 < 2 * L + 1; omega⟩
  let P : ℕ → Prop := fun t => ¬ Interior (x t i0).1.1
  have hP0 : P t0 := by
    show ¬ Interior (x t0 i0).1.1
    intro hI
    have h2 : (x t0 i0).1.1.val = 0 := congrArg Fin.val ht0
    have := hI.1
    omega
  set a := Nat.findGreatest P T with hadef
  have haP : P a := Nat.findGreatest_spec ht0T hP0
  have haT : a ≤ T := Nat.findGreatest_le T
  have hint : ∀ t, a < t → Interior (x t i0).1.1 := by
    intro t hat
    by_cases htT : t ≤ T
    · have := Nat.findGreatest_is_greatest hat htT
      by_contra hc
      exact this hc
    · have h1 : (x t i0).1.1 = (x T i0).1.1 := hhalt t (by omega)
      have h2 : (x t i0).1.1.val = L := (congrArg Fin.val (h1.trans hret)).trans hx0
      show 1 ≤ (x t i0).1.1.val ∧ (x t i0).1.1.val + 2 ≤ 2 * L
      omega
  -- the memory values the agent takes
  have hcm : ¬ (partsOf axes_trees_return familyGoal).coverage := fun hc => absurd hc.2 (by decide)
  have hmemU : ∀ t, ((x t i0).2, (x t i0).1.2.mem.data, (x t i0).1.2.mem.entry) ∈
      (partsOf axes_trees_return familyGoal).usedMemory axes_trees_return w p := by
    intro t
    exact mem_usedMemory_of axes_trees_return familyGoal w p h E t i0 hT rfl hok
      (Parts.memoryHorizon_whole _ E hcm t)
  have hregB : ∀ t, regCode p.usesReg (x t i0).1.2.reg <
      2 ^ (partsOf axes_trees_return familyGoal).registerBits axes_trees_return w p := by
    intro t
    apply Nat.size_le.mp
    refine le_csSup (show (partsOf axes_trees_return familyGoal).RegBoundedOn axes_trees_return w p from
      hsol.2.1.2) ⟨_, ⟨h, E, t, i0, ?_, rfl, hok, fun t _ => Execution.noFaults _ t i0,
        Parts.memoryHorizon_whole _ E hcm t, rfl⟩, rfl⟩
    exact hT
  -- the dynamics on the interior
  let μ : ℕ → p.Mem w.D × Fin p.states := fun t => ((x t i0).1.2, (x t i0).2)
  let z : ℕ → ℤ := fun t => ((x t i0).1.1.val : ℤ)
  let Φ : p.Mem w.D × Fin p.states → p.Mem w.D × Fin p.states :=
    fun m => ((outI hL p.hagents hL2 p i0 m).2.1, (outI hL p.hagents hL2 p i0 m).1)
  let δ : p.Mem w.D × Fin p.states → ℤ := fun m => dpos (outI hL p.hagents hL2 p i0 m).2.2
  have hdyn : ∀ t, a + 1 ≤ t → μ (t + 1) = Φ (μ t) ∧ z (t + 1) = z t + δ (μ t) := by
    intro t ht
    have hr := round_interior hL p.hagents hL2 p hsub (x t) i0 (hint t (by omega))
    exact ⟨Prod.ext hr.1 hr.2.1, hr.2.2⟩
  -- the repetition
  let code : p.Mem w.D × Fin p.states → (Fin p.states × Fin p.dataStates × Option (Fin w.D)) × ℕ :=
    fun m => ((m.2, m.1.mem.data, m.1.mem.entry), regCode p.usesReg m.1.reg)
  have hrep : ∃ i j, i < j ∧ j ≤ ((partsOf axes_trees_return familyGoal).usedMemory axes_trees_return w p).card *
      2 ^ (partsOf axes_trees_return familyGoal).registerBits axes_trees_return w p ∧ μ (a + 1 + i) = μ (a + 1 + j) := by
    refine rep_of_card μ code (((partsOf axes_trees_return familyGoal).usedMemory axes_trees_return w p) ×ˢ
      Finset.range (2 ^ (partsOf axes_trees_return familyGoal).registerBits axes_trees_return w p)) (a + 1)
      (((partsOf axes_trees_return familyGoal).usedMemory axes_trees_return w p).card *
        2 ^ (partsOf axes_trees_return familyGoal).registerBits axes_trees_return w p)
      (by rw [Finset.card_product, Finset.card_range]) (fun k _ => Finset.mem_product.2 ⟨hmemU _, Finset.mem_range.2 (hregB _)⟩) ?_
    intro k k' hkk
    have hst := congrArg (fun y => y.1.1) hkk
    have hdat := congrArg (fun y => y.1.2.1) hkk
    have hent := congrArg (fun y => y.1.2.2) hkk
    have hrc := congrArg (fun y => y.2) hkk
    have hl : (x (a + 1 + k) i0).1.2.label = (x (a + 1 + k') i0).1.2.label := by
      rw [TreesPerpetualLower.run_label, TreesPerpetualLower.run_label]
    exact Prod.ext (TreesPerpetualLower.light_ext _ _ hent hdat hl (regCode_injective _ hrc)) hst
  have hdrift := drift_bound μ z Φ δ (a + 1) _ (2 * L) hdyn
    (fun t _ => dpos_abs _) (fun t => ⟨by positivity, by
      have : (x t i0).1.1.val < 2 * L + 1 := (x t i0).1.1.isLt
      show ((x t i0).1.1.val : ℤ) ≤ ((2 * L : ℕ) : ℤ); omega⟩) hrep
  have hzT := hdrift (T + a + 1) (by omega)
  have hzL : z (T + a + 1) = L := by
    show (((x (T + a + 1) i0).1.1.val : ℕ) : ℤ) = L
    have h1 : (x (T + a + 1) i0).1.1 = (x T i0).1.1 := hhalt _ (by omega)
    have h2 : (x (T + a + 1) i0).1.1.val = L := (congrArg Fin.val (h1.trans hret)).trans hx0
    rw [h2]
  -- the round after `a` is next to an end
  have hend : z (a + 1) ≤ 1 ∨ 2 * (L : ℤ) - 2 ≤ z (a + 1) := by
    have hPa : ¬ Interior (x a i0).1.1 := haP
    unfold Interior at hPa
    rcases round_pos w p (x a) i0 with hs | ⟨q, hq⟩
    · have : (x (a + 1) i0).1.1 = (x a i0).1.1 := hs
      show (((x (a + 1) i0).1.1.val : ℕ) : ℤ) ≤ 1 ∨ _ ≤ (((x (a + 1) i0).1.1.val : ℕ) : ℤ)
      have h4 : (x (a + 1) i0).1.1.val = (x a i0).1.1.val := congrArg Fin.val this
      have : (x a i0).1.1.val < 2 * L + 1 := (x a i0).1.1.isLt
      omega
    · have h2 : (x (a + 1) i0).1.1 = pNbr L (x a i0).1.1 q := hq
      have h3 := pNbr_val L (x a i0).1.1 q
      have h4 : (x (a + 1) i0).1.1.val = (pNbr L (x a i0).1.1 q).val := congrArg Fin.val h2
      show (((x (a + 1) i0).1.1.val : ℕ) : ℤ) ≤ 1 ∨ _ ≤ (((x (a + 1) i0).1.1.val : ℕ) : ℤ)
      have : (x a i0).1.1.val < 2 * L + 1 := (x a i0).1.1.isLt
      split_ifs at h3 <;> omega
  rw [hzL] at hzT
  have habs := abs_le.mp hzT
  omega

/-- **Diks et al. 2004, Theorem 4.1, on the path**: an algorithm of the generated model that
explores with return the path of `2L + 1` nodes from its middle uses at least
`⌊log₂ (2L + 1)⌋ - 2` bits there. -/
theorem path_bits_ge (alg : model_trees_return.Algo) (L : ℕ) (hL2 : 2 ≤ L)
    (hsol : model_trees_return.Solves alg
      (pathInst L (by omega) alg.1.program.agents alg.1.program.hagents)) :
    Nat.log2 (2 * L + 1) ≤
      model_trees_return.bits alg (pathInst L (by omega) alg.1.program.agents alg.1.program.hagents)
        + 2 := by
  have hb := path_L_le alg L hL2 hsol
  change Nat.log2 (2 * L + 1) ≤ (Nat.clog 2 ((partsOf axes_trees_return familyGoal).usedMemory axes_trees_return
      (pathInst L (by omega) alg.1.program.agents alg.1.program.hagents) alg.1.program).card +
    (partsOf axes_trees_return familyGoal).registerBits axes_trees_return
      (pathInst L (by omega) alg.1.program.agents alg.1.program.hagents) alg.1.program) + 2
  set A := ((partsOf axes_trees_return familyGoal).usedMemory axes_trees_return
      (pathInst L (by omega) alg.1.program.agents alg.1.program.hagents) alg.1.program).card
  set B := (partsOf axes_trees_return familyGoal).registerBits axes_trees_return
      (pathInst L (by omega) alg.1.program.agents alg.1.program.hagents) alg.1.program
  have hA : A ≤ 2 ^ Nat.clog 2 A := Nat.le_pow_clog (by norm_num) A
  have hL' : L ≤ 2 ^ (Nat.clog 2 A + B) + 2 := by
    rw [pow_add]
    exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hA) 2)
  have hpos : 1 ≤ 2 ^ (Nat.clog 2 A + B) := Nat.one_le_two_pow
  have hlt : 2 * L + 1 < 2 ^ (Nat.clog 2 A + B + 3) := by
    rw [pow_add]
    omega
  rw [Nat.log2_eq_log_two]
  have := Nat.log_lt_of_lt_pow (b := 2) (by omega) hlt
  omega

/-- **The survey's row** (`obligation_lb_Diks2004Tree_trees_return_0`, [Diks2004Tree]
Theorem 4.1), generated model: every algorithm that explores with return every admitted tree
uses `Ω(log n)` bits -- with `c = 3`, on the path of `2N + 5` nodes. -/
theorem obligation_lb_Diks2004Tree_trees_return_0_generated :
    Claims.exploration.obligation_lb_Diks2004Tree_trees_return_0 model_trees_return
      model_trees_return_assumptions := by
  intro alg hsol
  refine ⟨3, by norm_num, fun N => ?_⟩
  have hadm : model_trees_return.admits alg
      (pathInst (N + 2) (by omega) alg.1.program.agents alg.1.program.hagents) :=
    ⟨rfl, pathInst_ok (N + 2) (by omega) _ _⟩
  refine ⟨_, hadm, ?_, ?_⟩
  · show N ≤ 2 * (N + 2) + 1
    omega
  · have := path_bits_ge alg (N + 2) (by omega) (hsol _ hadm)
    show Nat.log2 (2 * (N + 2) + 1) ≤ 3 * model_trees_return.bits alg
      (pathInst (N + 2) (by omega) alg.1.program.agents alg.1.program.hagents) + 3
    omega

/-- The path instance is well formed for `trees-stop` as well. -/
theorem pathInst_ok_stop (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : 1 ≤ k) :
    (partsOf axes_trees_stop familyGoal).instanceOk axes_trees_stop (pathInst L hL k hk) := by
  have htree : (SimpleGraph.pathGraph (2 * L + 1)).IsTree := pathGraph_isTree (2 * L)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _, by first | rfl | decide, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact hk
  · trivial
  · intro i; change 0 < k; omega
  · exact ⟨hk, le_rfl, fun h => by cases h⟩
  · trivial
  · exact htree
  · intro _; exact htree.connected
  · intro _ u v huv; exact huv.symm
  · exact hk

/-- **Non-vacuity, exploration with return**: STACK-OF-PORTS (`TreeDiksStack`) admits an
instance and solves every admitted instance of `model_trees_return`. -/
theorem trees_return_solver :
    ∃ alg : model_trees_return.Algo, alg.1.program.agents = 1 ∧
      (∃ w, model_trees_return.admits alg w) ∧
      ∀ w, model_trees_return.admits alg w → model_trees_return.Solves alg w :=
  ⟨⟨TreeStack.stackAlgorithm, TreeStack.stack_admissible axes_trees_return⟩, rfl,
    ⟨pathInst 2 (by omega) TreeStack.stackProgram.agents TreeStack.stackProgram.hagents,
      rfl, pathInst_ok 2 (by omega) _ _⟩,
    TreeDiksStack.stack_solves_return⟩

/-- **Non-vacuity, exploration with stop**: the same algorithm for `model_trees_stop`. -/
theorem trees_stop_solver :
    ∃ alg : model_trees_stop.Algo, alg.1.program.agents = 1 ∧
      (∃ w, model_trees_stop.admits alg w) ∧
      ∀ w, model_trees_stop.admits alg w → model_trees_stop.Solves alg w :=
  ⟨⟨TreeStack.stackAlgorithm, TreeStack.stack_admissible axes_trees_stop⟩, rfl,
    ⟨pathInst 2 (by omega) TreeStack.stackProgram.agents TreeStack.stackProgram.hagents,
      rfl, pathInst_ok_stop 2 (by omega) _ _⟩,
    TreeDiksStack.stack_solves_stop⟩

/-- **The lower half of the tightness row** (`obligation_optimal_memory_trees_return`): the
`Ω(log n)` half, i.e. row `obligation_lb_Diks2004Tree_trees_return_0`.  The upper half, the
`O(log n)` claim of [Ambuhl2011Tree], is not proved. -/
theorem obligation_optimal_memory_trees_return_lower :
    NeedsOmega model_trees_return (fun alg w => model_trees_return.bits alg w)
      (fun w => Nat.log2 (model_trees_return.size w)) :=
  obligation_lb_Diks2004Tree_trees_return_0_generated

/-- The row's tightness statement reduces to the `O(log n)` claim of [Ambuhl2011Tree]. -/
theorem obligation_optimal_memory_trees_return_of_upper
    (hup : Claim model_trees_return (Bound.finite) (Bound.finite)
      (Bound.bigO (fun w => Nat.log2 (model_trees_return.size w))) (Bound.finite)) :
    Claims.exploration.obligation_optimal_memory_trees_return model_trees_return
      model_trees_return_assumptions :=
  ⟨MobilityMatters.Formalization.Claim.claimT_of_admitted (fun _ _ h => by first | rfl | exact h.1)
    (fun _ _ _ => rfl) hup,
    NeedsOmega.toT (fun N => ⟨2 ^ N, fun w hw => (Nat.le_log2 (by have := Nat.one_le_two_pow (n := N); omega)).2 hw⟩)
      obligation_optimal_memory_trees_return_lower⟩

end lower

/-! ## Exploration with stop: the star (Diks et al. 2004, Proposition 2.1) -/

section stop

open TreesPerpetualLower in
/-- The star is well formed for `trees-stop`. -/
theorem starInst_ok_stop (Δ : ℕ) (hΔ : 1 ≤ Δ) : (partsOf axes_trees_stop familyGoal).instanceOk axes_trees_stop (starInst Δ hΔ) := by
  have htree : (SimpleGraph.starGraph (0 : Fin (Δ + 1))).IsTree := SimpleGraph.isTree_starGraph 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _, by first | rfl | decide, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact (le_rfl : 1 ≤ 1)
  · trivial
  · intro i; change 0 < 1; omega
  · exact ⟨le_rfl, le_rfl, fun h => by cases h⟩
  · trivial
  · exact htree
  · intro _; exact htree.connected
  · intro _ u v huv; exact huv.symm
  · exact (le_rfl : 1 ≤ 1)

open TreesPerpetualLower in
/-- **The star bound for exploration with stop**: an agent that explores with stop the star
with `Δ` leaves from its centre takes at least `Δ` memory values there (its departures
towards the `Δ` leaves, first visits, have pairwise distinct memories). -/
theorem star_usedMemory_ge_stop (Δ : ℕ) (hΔ : 1 ≤ Δ) (alg : model_trees_stop.Algo)
    (hk : alg.1.program.agents = 1)
    (hsol : model_trees_stop.Solves alg (starInst Δ hΔ)) :
    Δ ≤ ((partsOf axes_trees_stop familyGoal).usedMemory axes_trees_stop (starInst Δ hΔ) alg.1.program).card *
      2 ^ (partsOf axes_trees_stop familyGoal).registerBits axes_trees_stop (starInst Δ hΔ) alg.1.program := by
  classical
  set w := starInst Δ hΔ
  set p := alg.1.program
  have h : p.agents = w.team := hk
  set c₀ := (partsOf axes_trees_stop familyGoal).initialConf w p h
  set E := (graphAgentExecution w p c₀).toRelaxed
  have : Nonempty (Fin p.agents) := ⟨⟨0, by omega⟩⟩
  have hT : (timingOf axes_trees_stop.timing).predicate E.sched :=
    (IsFSync.isSSync (fun _ => rfl)).2
  have hok : (partsOf axes_trees_stop familyGoal).execOk axes_trees_stop w h E := by
    refine ⟨⟨∅, AtMostFaulty.empty _, fun t i _ => Execution.noFaults _ t i,
      fun i hi => absurd hi (Set.notMem_empty i), fun _ i hi => absurd hi (Set.notMem_empty i)⟩,
      fun _ t v => rfl,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  have hread := hsol.2.2.2.2 h E hT rfl hok
  let i0 : Fin p.agents := ⟨0, by omega⟩
  have hsub : ∀ a b : Fin p.agents, a = b := fun a b => Fin.ext (by omega)
  let pos : ℕ → Fin (Δ + 1) := fun t => (graphAgentRun w p c₀ t i0).1.1
  have hvisit : ∀ v, ∃ t, pos t = v := by
    have := hread
    change ExploreStop (fun s => (E.conf s ⟨0, _⟩).1.1) at this
    obtain ⟨T, hcov, -⟩ := this
    intro v
    obtain ⟨t, -, ht⟩ := hcov v
    exact ⟨t, ht⟩
  have hcm : ¬ (partsOf axes_trees_stop familyGoal).coverage := fun hc => absurd hc.2 (by decide)
  -- the first visit of leaf `q + 1`, and the round before it
  have hleaf : ∀ q : Fin Δ, ∃ s, pos s = 0 ∧ pos (s + 1) = ⟨q.val + 1, by omega⟩ := by
    intro q
    let leaf : Fin (Δ + 1) := ⟨q.val + 1, by omega⟩
    have hex : ∃ t, pos t = leaf := hvisit leaf
    let t := Nat.find hex
    have ht : pos t = leaf := Nat.find_spec hex
    have ht0 : t ≠ 0 := by
      intro h0
      have : pos 0 = leaf := by rw [← h0]; exact ht
      have h00 : pos 0 = 0 := rfl
      rw [h00] at this
      have := congrArg Fin.val this; simp [leaf] at this
    set s := t - 1 with hsdef
    have hts : t = s + 1 := by omega
    rw [hts] at ht
    have hprev : pos s ≠ leaf := Nat.find_min hex (by omega)
    refine ⟨s, ?_, ht⟩
    rcases round_pos w p (graphAgentRun w p c₀ s) i0 with hs | ⟨q', hq'⟩
    · have hsl : pos s = leaf := by rw [← ht]; exact hs.symm
      exact absurd hsl hprev
    · by_contra hne
      have : pos (s + 1) = w.G.nbr (pos s) q' := hq'
      rw [ht] at this
      change leaf = (if pos s = 0 then _ else 0) at this
      simp only [hne, ↓reduceIte] at this
      have := congrArg Fin.val this; simp [leaf] at this
  choose s hs0 hs1 using hleaf
  set B := (partsOf axes_trees_stop familyGoal).registerBits axes_trees_stop w p
  have hreg : ∀ q, p.regBits (graphAgentRun w p c₀ (s q) i0).1.2.reg ≤ B := by
    intro q
    refine le_csSup (show (partsOf axes_trees_stop familyGoal).RegBoundedOn axes_trees_stop w p from
      hsol.2.1.2) ⟨_, ⟨h, E, s q, i0, ?_, rfl, hok, fun t _ => Execution.noFaults _ t i0,
        Parts.memoryHorizon_whole _ E hcm _, rfl⟩, rfl⟩
    exact hT
  have hlt : ∀ q, regCode p.usesReg (graphAgentRun w p c₀ (s q) i0).1.2.reg < 2 ^ B :=
    fun q => Nat.size_le.mp (hreg q)
  let val : Fin Δ → (Fin p.states × Fin p.dataStates × Option (Fin w.D)) × Fin (2 ^ B) :=
    fun q =>
    let c := graphAgentRun w p c₀ (s q) i0
    ((c.2, c.1.2.mem.data, c.1.2.mem.entry), ⟨regCode p.usesReg c.1.2.reg, hlt q⟩)
  have hmem : ∀ q, val q ∈ (partsOf axes_trees_stop familyGoal).usedMemory axes_trees_stop w p ×ˢ Finset.univ := by
    intro q
    simp only [Finset.mem_product, Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true]
    exact ⟨h, E, s q, i0, hT, rfl, hok, Parts.memoryHorizon_whole _ E hcm _, rfl⟩
  have hinj : Function.Injective val := by
    intro q q' hqq
    have hconf : graphAgentRun w p c₀ (s q) = graphAgentRun w p c₀ (s q') := by
      funext a
      rw [hsub a i0]
      have hp : (graphAgentRun w p c₀ (s q) i0).1.1 = (graphAgentRun w p c₀ (s q') i0).1.1 := by
        change pos (s q) = pos (s q'); rw [hs0, hs0]
      have hl : (graphAgentRun w p c₀ (s q) i0).1.2.label =
          (graphAgentRun w p c₀ (s q') i0).1.2.label := by
        rw [run_label, run_label]
      have hst := congrArg (fun x => x.1.1) hqq
      have hdat := congrArg (fun x => x.1.2.1) hqq
      have hent := congrArg (fun x => x.1.2.2) hqq
      have hrc := congrArg (fun x => (x.2 : ℕ)) hqq
      simp only [val] at hst hdat hent hrc
      exact Prod.ext (Prod.ext hp (light_ext _ _ hent hdat hl (regCode_injective _ hrc))) hst
    have hnext : pos (s q + 1) = pos (s q' + 1) := by
      change (graphAgentRound w p (graphAgentRun w p c₀ (s q)) i0).1.1 =
        (graphAgentRound w p (graphAgentRun w p c₀ (s q')) i0).1.1
      rw [hconf]
    rw [hs1, hs1] at hnext
    exact Fin.ext (by have := congrArg Fin.val hnext; simp at this; omega)
  have hc := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin Δ))) val
    (fun q _ => hmem q) (fun a _ b _ hab => hinj hab)
  simpa [Finset.card_product] using hc

open TreesPerpetualLower in
/-- `⌊log₂ Δ⌋` bits on the star, for exploration with stop. -/
theorem star_bits_ge_stop (Δ : ℕ) (hΔ : 1 ≤ Δ) (alg : model_trees_stop.Algo)
    (hk : alg.1.program.agents = 1)
    (hsol : model_trees_stop.Solves alg (starInst Δ hΔ)) :
    Nat.log2 Δ ≤ model_trees_stop.bits alg (starInst Δ hΔ) := by
  change Nat.log2 Δ ≤ Nat.clog 2
    ((partsOf axes_trees_stop familyGoal).usedMemory axes_trees_stop (starInst Δ hΔ) alg.1.program).card +
      (partsOf axes_trees_stop familyGoal).registerBits axes_trees_stop (starInst Δ hΔ) alg.1.program
  set A := ((partsOf axes_trees_stop familyGoal).usedMemory axes_trees_stop (starInst Δ hΔ) alg.1.program).card
  set B := (partsOf axes_trees_stop familyGoal).registerBits axes_trees_stop (starInst Δ hΔ) alg.1.program
  have hle : Δ ≤ 2 ^ (Nat.clog 2 A + B) := by
    rw [pow_add]
    exact (star_usedMemory_ge_stop Δ hΔ alg hk hsol).trans
      (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) A))
  rw [Nat.log2_eq_log_two]
  calc Nat.log 2 Δ ≤ Nat.log 2 (2 ^ (Nat.clog 2 A + B)) := Nat.log_mono_right hle
    _ = Nat.clog 2 A + B := Nat.log_pow (by norm_num) _

/-- `⌊log₂ n⌋ ≤ n`. Used in `trees_stop_all_trees_lower` to bound the iterated logarithms. -/
theorem log2_le_self (n : ℕ) : Nat.log2 n ≤ n := by
  rw [Nat.log2_eq_log_two]
  exact Nat.log_le_self 2 n

open TreesPerpetualLower in
/-- **Exploration with stop of every tree needs `Ω(log log log n)` bits** -- here even
`⌊log₂ (n - 1)⌋` bits, on the stars ([Diks2004Tree] Proposition 2.1): every algorithm that
explores with stop **every** admitted tree.  This is **not** the survey's row
`obligation_lb_Diks2004Tree_trees_stop_0` any more: since 10 Nov 2026 the row carries the
source's class "trees of maximum degree 3" (`M.degree w ≤ 3`, [Diks2004Tree] Theorem 3.2, p. 593),
which excludes the stars.  That row is PROVED, exactly as generated, in
`Survey/Exploration/DiksLower.lean` (`obligation_lb_Diks2004Tree_trees_stop_0_generated`). -/
theorem trees_stop_all_trees_lower :
    NeedsOmega model_trees_stop (fun alg w => model_trees_stop.bits alg w)
      (fun w => Nat.log2 (Nat.log2 (Nat.log2 (model_trees_stop.size w)))) := by
  intro alg hsol
  refine ⟨1, one_pos, fun N => ?_⟩
  have hadm0 : model_trees_stop.admits alg
      (pathInst 2 (by omega) alg.1.program.agents alg.1.program.hagents) :=
    ⟨rfl, pathInst_ok_stop 2 (by omega) _ _⟩
  have hk : alg.1.program.agents = 1 := (hsol _ hadm0).2.2.1 rfl
  have hadm : model_trees_stop.admits alg (starInst (N + 1) (by omega)) :=
    ⟨by change 1 = _; rw [hk], starInst_ok_stop _ _⟩
  refine ⟨_, hadm, ?_, ?_⟩
  · show N ≤ N + 1 + 1
    omega
  · have hb := star_bits_ge_stop (N + 1) (by omega) alg hk (hsol _ hadm)
    show Nat.log2 (Nat.log2 (Nat.log2 (N + 1 + 1))) ≤
      1 * model_trees_stop.bits alg (starInst (N + 1) (by omega)) + 1
    have h1 : Nat.log2 (N + 1 + 1) ≤ Nat.log2 (N + 1) + 1 := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      calc Nat.log 2 (N + 1 + 1) ≤ Nat.log 2 (2 * (N + 1)) := Nat.log_mono_right (by omega)
        _ = Nat.log 2 (N + 1) + 1 := by
          rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have h2 := log2_le_self (Nat.log2 (N + 1 + 1))
    have h3 : Nat.log2 (Nat.log2 (Nat.log2 (N + 1 + 1))) ≤ Nat.log2 (Nat.log2 (N + 1 + 1)) :=
      log2_le_self _
    omega

/-- **Non-vacuity of row 18 in its class** (`obligation_lb_Diks2004Tree_trees_stop_0`, stated on
the trees of maximum degree at most 3): STACK-OF-PORTS admits a tree of maximum degree at most 3
(the path) and explores with stop every admitted tree of that class. -/
theorem trees_stop_degree_three_solver :
    ∃ alg : model_trees_stop.Algo,
      (∃ w, model_trees_stop.admits alg w ∧ model_trees_stop.degree w ≤ 3) ∧
      ∀ w, model_trees_stop.admits alg w → model_trees_stop.degree w ≤ 3 →
        model_trees_stop.Solves alg w :=
  ⟨⟨TreeStack.stackAlgorithm, TreeStack.stack_admissible axes_trees_stop⟩,
    ⟨pathInst 2 (by omega) TreeStack.stackProgram.agents TreeStack.stackProgram.hagents,
      ⟨rfl, pathInst_ok_stop 2 (by omega) _ _⟩, by show 2 ≤ 3; omega⟩,
    fun w hw _ => TreeDiksStack.stack_solves_stop w hw⟩

end stop

end MobilityMatters.Survey.Exploration.TreeDiks
