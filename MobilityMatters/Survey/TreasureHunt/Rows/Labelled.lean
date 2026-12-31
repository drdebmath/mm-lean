module

public import MobilityMatters.Formalization.Bound.TreasureHunt.Labelled
public import MobilityMatters.Techniques.MemoryLowerBounds.StarWitness
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Treasure hunt with labelled nodes: the time lower bound `Ω(e(r))` (hub task 6151)

The row `obligation_lb_Bouchard2023Almost_labelled_0` ([Bouchard2023Almost], Proposition 2.1,
PDF p.6) at its bound model `model_labelled_firstHit_ballEdges`: the first-hit sibling of
`model_labelled` (a declared stopgap of hub task 320 until engine task #1364), with the quantity
`e(r, G)`, `r` the radius of the graph from the source.

| source | Lean | status |
|---|---|---|
| [Bouchard2023Almost] Prop. 2.1 (PDF p.6), the survey row: time `Ω(e(r))` | `obligation_lb_Bouchard2023Almost_labelled_0_at_model_proved` | PROVED at the bound model (the first-hit sibling, interim until #1364) |
| first case of the proof (`y < 2`: the treasure at the last-discovered node), on every instance | `exists_late_treasure` | PROVED |
| the witness: radius 2, `e(2) = Δ`, the last node found after at least `Δ` rounds | `leafStar_radius`, `leafStar_ballEdges` | PROVED |
| Prop. 2.1 for every radius `d > 1` and every density `m ≤ x ≤ m²` (midpoints on untraversed edges) | none | NOT FORMALISED (stronger than the row) |

**The argument.** Fix an algorithm with `k` agents. The goal follows the first agent, and its run
does not depend on where the treasure is. In rounds `0, …, n - 2` it stands on at most `n - 1`
nodes, so the adversary has a node left for the treasure, and the first hit is not before round
`n - 1`. On the star with `Δ` leaves and the source at a leaf, `n - 1 = Δ = e(2)` and the radius
is `2`, so `e(r)` is at most the time.

**What the row does and does not say.** The row asks for instances with unbounded `e(r)` on which
the time is at least a constant fraction of `e(r)`. The witnesses here are trees, the sparse end
`x = Θ(m)`, `d = 2` of the proposition, so the bound comes from counting nodes. The proposition is
stronger: it has such graphs for every radius and every edge density, where the cost exceeds the
number of nodes; its second case (`y ≥ 2`) is not used and not formalised.

**Readings.** The team is the algorithm's (`k` agents, all at the source, no communication); the
paper has one agent. Time is counted in rounds, and an agent makes at most one traversal in a
round. The hypothesis that the algorithm solves every admitted instance is not needed. It is not
vacuous: `LabelledBridge.hunt_solves` with `LabelledStrategy.exists_good` gives such an algorithm
for the same underlying model (not imported here, to keep the import closure small).
-/

namespace MobilityMatters.Survey.TreasureHunt.RowsLabelled

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.TreasureHunt.Models
open MobilityMatters.Survey.Lemmas.GraphAgentStar

/-! ## The adversary's treasure -/

/-- The synchronous run does not depend on the treasure. -/
theorem run_treasure (w : GraphAgentInstance) (v : Fin w.n) (p : GraphAgentProgram)
    (h : p.agents = w.team) : ∀ t,
    graphAgentRun { w with treasure := v } p
        (parts_labelled_firstHit.initialConf { w with treasure := v } p h) t =
      graphAgentRun w p (parts_labelled_firstHit.initialConf w p h) t
  | 0 => rfl
  | t + 1 => congrArg (graphAgentRound w p) (run_treasure w v p h t)

/-- The synchronous run is an admitted run of the model. -/
theorem sync_execOk (w : GraphAgentInstance) (p : GraphAgentProgram) (h : p.agents = w.team) :
    parts_labelled_firstHit.execOk axes_labelled w h
      (graphAgentExecution w p (parts_labelled_firstHit.initialConf w p h)).toRelaxed :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
    fun hb => absurd (hb : GraphAgentFamily.treasureHunt = GraphAgentFamily.blackHoleSearch)
      (by decide)⟩

/-- **The last-discovered node** ([Bouchard2023Almost], proof of Proposition 2.1, first case): on
every graph with `n` nodes the adversary has a node for the treasure that the hunter does not
reach before round `n - 1`. -/
theorem exists_late_treasure (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (h : a.program.agents = w.team) :
    ∃ v : Fin w.n, ∀ t,
      parts_labelled_firstHit.TimeBound axes_labelled a { w with treasure := v } h t →
        w.n ≤ t + 1 := by
  classical
  let pos : ℕ → Fin w.n := fun r =>
    (graphAgentRun w a.program (parts_labelled_firstHit.initialConf w a.program h) r
      ⟨0, a.program.hagents⟩).1.1
  have hn : 0 < w.n := (w.start ⟨0, w.hteam⟩).pos
  have hcard : ((Finset.range (w.n - 1)).image pos).card < (Finset.univ : Finset (Fin w.n)).card := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    rw [Finset.card_range, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨v, fun t hT => ?_⟩
  by_contra hlt
  obtain ⟨r, hr, hrv⟩ := hT
    (graphAgentExecution { w with treasure := v } a.program
      (parts_labelled_firstHit.initialConf { w with treasure := v } a.program h)).toRelaxed
    (fun _ => rfl) rfl (sync_execOk { w with treasure := v } a.program h)
  rw [execDelay_of_FSync _ (fun _ => rfl)] at hr
  refine hv (Finset.mem_image.2 ⟨r, Finset.mem_range.2 (by omega), ?_⟩)
  have hp := congrArg (fun c => (c ⟨0, a.program.hagents⟩).1.1) (run_treasure w v a.program h r)
  exact hp.symm.trans hrv

/-! ## The star with the source at a leaf -/

/-- The star with `Δ` leaves, `k` hunters at the leaf `1`, node labels visible. -/
def leafStar (Δ k : ℕ) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k) : GraphAgentInstance :=
  { starInst Δ hΔ with
    team := k
    hteam := hk
    start := fun _ => (⟨1, by omega⟩ : Fin (Δ + 1))
    labels := fun i => i.val
    goodCount := k
    hgoodCount := le_rfl
    labelsVisible := true }

/-- The star is connected. -/
theorem star_connected (Δ : ℕ) : (SimpleGraph.starGraph (0 : Fin (Δ + 1))).Connected :=
  SimpleGraph.connected_starGraph 0

/-- The star is a well-formed instance of the variant, wherever the treasure is. -/
theorem leafStar_ok (Δ k : ℕ) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k) (v : Fin (Δ + 1)) :
    parts_labelled_firstHit.instanceOk axes_labelled
      { leafStar Δ k hΔ hk with treasure := v } :=
  ⟨hk, trivial, fun i => i.isLt, ⟨hk, le_rfl, fun _ => rfl⟩, trivial, star_connected Δ,
    fun _ => star_connected Δ, fun _ _ _ huv => huv.symm, hk,
    ⟨inferInstanceAs (Countable (Fin (Δ + 1))), fun _ => Set.toFinite _⟩, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩

/-- The centre is at distance `1` from the source. -/
theorem star_dist_centre (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    (SimpleGraph.starGraph (0 : Fin (Δ + 1))).dist ⟨1, by omega⟩ 0 = 1 := by
  rw [SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.starGraph_adj]
  exact ⟨fun h => by simpa using congrArg Fin.val h, Or.inr rfl⟩

/-- With at least two leaves, the radius from a leaf is `2`. -/
theorem leafStar_radius (Δ k : ℕ) (hΔ : 2 ≤ Δ) (hk : 1 ≤ k) :
    srcRadius (leafStar Δ k (by omega) hk) = 2 := by
  have hc := star_connected Δ
  have h1 := star_dist_centre Δ (by omega)
  apply le_antisymm
  · refine Finset.sup_le fun (v : Fin (Δ + 1)) _ => ?_
    change (SimpleGraph.starGraph (0 : Fin (Δ + 1))).dist ⟨1, by omega⟩ v ≤ 2
    refine (hc.dist_triangle (v := 0)).trans ?_
    rw [h1]
    by_cases hv : v = 0
    · subst hv; simp
    · have : (SimpleGraph.starGraph (0 : Fin (Δ + 1))).dist 0 v = 1 := by
        rw [SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.starGraph_adj]
        exact ⟨fun h => hv h.symm, Or.inl rfl⟩
      omega
  · have key : 2 ≤ (SimpleGraph.starGraph (0 : Fin (Δ + 1))).dist ⟨1, by omega⟩ ⟨2, by omega⟩ := by
      have h0 : (SimpleGraph.starGraph (0 : Fin (Δ + 1))).dist ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ 0 :=
        fun h => by simpa using congrArg Fin.val (hc.dist_eq_zero_iff.1 h)
      have h1' : (SimpleGraph.starGraph (0 : Fin (Δ + 1))).dist ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ 1 := by
        rw [Ne, SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.starGraph_adj]
        rintro ⟨-, h | h⟩ <;> simpa using congrArg Fin.val h
      omega
    exact key.trans (Finset.le_sup
      (f := fun v : Fin (Δ + 1) => (SimpleGraph.starGraph (0 : Fin (Δ + 1))).dist ⟨1, by omega⟩ v)
      (Finset.mem_univ _))

/-- With at least two leaves, `e(r) = Δ`: every edge has the centre as an extremity, at distance
`1 < 2` from the source. -/
theorem leafStar_ballEdges (Δ k : ℕ) (hΔ : 2 ≤ Δ) (hk : 1 ≤ k) :
    ballEdges (leafStar Δ k (by omega) hk) (srcRadius (leafStar Δ k (by omega) hk)) = Δ := by
  rw [leafStar_radius Δ k hΔ hk]
  change {e : Sym2 (Fin (Δ + 1)) | e ∈ (SimpleGraph.starGraph (0 : Fin (Δ + 1))).edgeSet ∧
    ∃ v ∈ e, (SimpleGraph.starGraph (0 : Fin (Δ + 1))).Reachable ⟨1, by omega⟩ v ∧
      (SimpleGraph.starGraph (0 : Fin (Δ + 1))).dist ⟨1, by omega⟩ v < 2}.ncard = Δ
  have hset : {e : Sym2 (Fin (Δ + 1)) | e ∈ (SimpleGraph.starGraph (0 : Fin (Δ + 1))).edgeSet ∧
      ∃ v ∈ e, (SimpleGraph.starGraph (0 : Fin (Δ + 1))).Reachable ⟨1, by omega⟩ v ∧
        (SimpleGraph.starGraph (0 : Fin (Δ + 1))).dist ⟨1, by omega⟩ v < 2} =
      (fun q : Fin Δ => s((0 : Fin (Δ + 1)), q.succ)) '' Set.univ := by
    have hz : (SimpleGraph.starGraph (0 : Fin (Δ + 1))).Reachable ⟨1, by omega⟩ 0 ∧
        (SimpleGraph.starGraph (0 : Fin (Δ + 1))).dist ⟨1, by omega⟩ 0 < 2 :=
      ⟨(star_connected Δ).preconnected _ _, by rw [star_dist_centre Δ (by omega)]; omega⟩
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj,
        Set.image_univ, Set.mem_range]
      constructor
      · rintro ⟨⟨hne, rfl | rfl⟩, -⟩
        · obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.2 hne.symm
          exact ⟨q, rfl⟩
        · obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.2 hne
          exact ⟨q, Sym2.eq_swap⟩
      · rintro ⟨q, hq⟩
        rcases Sym2.eq_iff.1 hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨(Fin.succ_ne_zero q).symm, Or.inl rfl⟩, 0, Sym2.mem_mk_left _ _, hz⟩
        · exact ⟨⟨Fin.succ_ne_zero q, Or.inr rfl⟩, 0, Sym2.mem_mk_right _ _, hz⟩
  rw [hset, Set.ncard_image_of_injective _ (fun a b hab => ?_), Set.ncard_univ, Nat.card_fin]
  exact Fin.succ_injective _ (Sym2.congr_right.1 hab)

/-! ## The row -/

/-- The least time is a time bound when there is one. -/
theorem leastTime_spec {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (B : a.program.agents = w.team → ℕ → Prop) (h : a.program.agents = w.team)
    (hB : ∃ t, B h t) : B h (leastTime B) := by
  classical
  unfold leastTime
  rw [dite_eq_left h, dite_eq_left hB]
  exact Nat.find_spec hB

/-- **[Bouchard2023Almost], Proposition 2.1 (PDF p.6)**, the row at its bound model: no treasure
hunt algorithm beats time `Ω(e(r))`. The witnesses are the stars with the source at a leaf. -/
theorem obligation_lb_Bouchard2023Almost_labelled_0_at_model_proved :
    Claims.treasure_hunt.obligation_lb_Bouchard2023Almost_labelled_0_at_model := by
  intro alg _
  refine ⟨1, Nat.one_pos, fun N => ?_⟩
  have hk : 1 ≤ alg.1.program.agents := alg.1.program.hagents
  obtain ⟨v, hv⟩ := exists_late_treasure alg.1
    (leafStar (N + 2) alg.1.program.agents (by omega) hk) rfl
  have hq : model_labelled_firstHit_ballEdges.q
      { leafStar (N + 2) alg.1.program.agents (by omega) hk with treasure := v } = N + 2 :=
    leafStar_ballEdges (N + 2) alg.1.program.agents (by omega) hk
  refine ⟨{ leafStar (N + 2) alg.1.program.agents (by omega) hk with treasure := v },
    ⟨rfl, leafStar_ok (N + 2) _ (by omega) hk v⟩, trivial, ?_, ?_⟩
  · exact (show N ≤ N + 2 by omega).trans hq.ge
  · rw [or_iff_not_imp_left, not_not]
    rintro ⟨h, hT⟩
    have hle : N + 2 + 1 ≤ leastTime (parts_labelled_firstHit.TimeBound axes_labelled alg.1
        { leafStar (N + 2) alg.1.program.agents (by omega) hk with treasure := v }) + 1 :=
      hv _ (leastTime_spec _ h hT)
    refine hq.le.trans ?_
    change N + 2 ≤ 1 * leastTime (parts_labelled_firstHit.TimeBound axes_labelled alg.1
        { leafStar (N + 2) alg.1.program.agents (by omega) hk with treasure := v }) + 1
    omega

end MobilityMatters.Survey.TreasureHunt.RowsLabelled
