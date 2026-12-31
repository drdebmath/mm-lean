module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Nat.Size
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs

@[expose] public section

/-!
# bfs-agents / dispersed: exact counts give a LeaderPost (GuessVisitSafePost.lean, gv_post_of_counts) (piece of hub task 3176)

Graph and arithmetic facts behind `LeaderPost` (Phases.lean) on an admitted instance: one leader
`r`; `size = n`; `edges = (Σ port degrees) / 2 = m` (handshake: the port degree equals the degree in
`w.H`, by `compat` and `nbr_inj`, and `sum_degrees_eq_twice_card_edges`); `deg = maxDeg` with every
degree `≤ maxDeg ≤ D` and `maxDeg < n` (no loops in `w.H`, `nbr_inj`, `team = n ≥ 1`); `len = size`
of the largest label, every label below `2 ^ len`, and `len ≤ 4 log₂ n + 4` (labels `< n + labelBound`,
`labelBound ≤ n ^ 2`, as in `fits_of_le`, LeaderWrap.lean).

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] §4.3: what the leader election makes known | `gv_post_of_counts` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Helper of `gv_post_of_counts`: the port degree equals the degree in the underlying graph. -/
theorem gvp_portDeg_eq_degree (w : GraphAgentInstance) (v : Fin w.n) :
    w.G.degree v = (letI := w.hAdj; w.H.degree v) := by
  let _ : DecidableRel w.H.Adj := w.hAdj
  have hD : w.G.degree v ≤ w.D := w.G.degree_le v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply le_antisymm
  · have h := Finset.card_le_card_of_injOn
      (s := (Finset.univ : Finset (Fin (w.G.degree v))))
      (t := w.H.neighborFinset v)
      (fun k => w.G.nbr v (Fin.castLE hD k))
      (by
        intro k _
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
        exact (w.compat v _).mpr ⟨Fin.castLE hD k, k.2, rfl⟩)
      (by
        intro a _ b _ hab
        by_contra hne
        exact w.G.nbr_inj v (Fin.castLE hD a) (Fin.castLE hD b) a.2 b.2
          (fun h => hne (Fin.castLE_inj.mp h)) hab)
    simpa using h
  · have hsub : w.H.neighborFinset v ⊆ (Finset.univ : Finset (Fin (w.G.degree v))).image
        (fun k => w.G.nbr v (Fin.castLE hD k)) := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      obtain ⟨p, hp, hpu⟩ := (w.compat v u).mp hu
      rw [Finset.mem_image]
      exact ⟨⟨p.val, hp⟩, Finset.mem_univ _, by rw [← hpu]; rfl⟩
    calc (w.H.neighborFinset v).card ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (w.G.degree v))).card := Finset.card_image_le
      _ = w.G.degree v := by simp

/-- Helper of `gv_post_of_counts`: half the port-degree sum is the number of edges. -/
theorem gvp_edges (w : GraphAgentInstance) :
    (∑ v : Fin w.n, w.G.degree v) / 2 = instanceEdges w := by
  let _ : DecidableRel w.H.Adj := w.hAdj
  have h : (∑ v : Fin w.n, w.G.degree v) = ∑ v, w.H.degree v :=
    Finset.sum_congr rfl fun v _ => gvp_portDeg_eq_degree w v
  rw [h, SimpleGraph.sum_degrees_eq_twice_card_edges]
  show 2 * (w.H.edgeFinset).card / 2 = (w.H.edgeFinset).card
  omega

/-- Helper of `gv_post_of_counts`: `n + n ^ 2 ≤ 2 ^ (4 log₂ n + 4)`. -/
theorem gvp_sq_lt (n : ℕ) : n + n ^ 2 < 2 ^ (4 * Nat.log2 n + 4) := by
  have ha : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  set a := 2 ^ (Nat.log2 n + 1) with hadef
  have he : 2 ^ (4 * Nat.log2 n + 4) = a * a * (a * a) := by
    rw [hadef]; simp only [← pow_add]; congr 1; ring
  have h1 : n * (n + 1) < a * (n + 1) := Nat.mul_lt_mul_of_pos_right ha (Nat.succ_pos n)
  have h2 : a * (n + 1) ≤ a * a := Nat.mul_le_mul_left a ha
  have hpos : 0 < a * a := Nat.mul_pos (by omega) (by omega)
  have h3 : a * a ≤ a * a * (a * a) := Nat.le_mul_of_pos_right _ hpos
  rw [he, pow_two]
  have : n + n * n = n * (n + 1) := by ring
  omega

/-- Exact counts, one leader and the size of the largest label give a `LeaderPost`. -/
theorem gv_post_of_counts (w : GraphAgentInstance) (hw : Admitted w)
    (info : Fin w.team → LeaderInfo) (r : Fin w.team)
    (hlead : ∀ i, (info i).leader = true ↔ i = r)
    (hsize : ∀ i, (info i).size = w.n)
    (hedges : ∀ i, (info i).edges = (∑ v : Fin w.n, w.G.degree v) / 2)
    (hdeg : ∀ i, (info i).deg = maxDeg w)
    (hlen : ∀ i, (info i).len = Nat.size (Finset.univ.sup w.labels)) :
    LeaderPost w info := by
  have hn : 1 ≤ w.n := hw.2 ▸ w.hteam
  refine ⟨⟨r, (hlead r).2 rfl, fun i h => (hlead i).1 h⟩, hsize, fun i => (hedges i).trans
    (gvp_edges w), ⟨maxDeg w, hdeg, fun v => ?_, ?_, ?_⟩,
    ⟨Nat.size (Finset.univ.sup w.labels), hlen, fun i => ?_, ?_⟩⟩
  · exact Finset.le_sup (f := fun v => w.G.degree v) (Finset.mem_univ v)
  · exact Finset.sup_le fun v _ => w.G.degree_le v
  · show maxDeg w < w.n
    unfold maxDeg
    rw [Finset.sup_lt_iff (by show (0 : ℕ) < w.n; omega)]
    intro v _
    let _ : DecidableRel w.H.Adj := w.hAdj
    rw [gvp_portDeg_eq_degree w v]
    simpa using w.H.degree_lt_card_verts v
  · exact lt_of_le_of_lt (Finset.le_sup (f := w.labels) (Finset.mem_univ i)) (Nat.lt_size_self _)
  · show Nat.size _ ≤ 4 * Nat.log2 w.n + 4
    rw [Nat.size_le]
    have hb : w.labelBound ≤ w.team ^ 2 := hw.1.2.2.2.2.2.2.2.2.2.2.2
    rw [hw.2] at hb
    have hs : Finset.univ.sup w.labels < w.n + w.n ^ 2 := by
      rw [Finset.sup_lt_iff (show (0 : ℕ) < w.n + w.n ^ 2 by omega)]
      intro i _
      have hl : w.labels i < w.team + w.labelBound := hw.1.2.2.1 i
      rw [hw.2] at hl
      omega
    exact lt_trans hs (gvp_sq_lt w.n)

end MobilityMatters.Survey.BfsAgents.DispersedAbs
