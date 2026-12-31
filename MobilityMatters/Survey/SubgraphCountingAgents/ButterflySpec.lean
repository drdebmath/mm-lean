module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
public import MobilityMatters.Graphs.Dynamics

@[expose] public section

/-!
# Butterfly counting from a dispersed start: the certificate of a rule (hub task 900)

The interface between the research core (`ButterflyCore.lean`) and the engine bridge
(`ButterflyBridge.lean`) of the row `obligation_Chand2025Butterfly_butterflies_0`
([Chand2025Butterfly] Theorem 4.4 (1) p. 6, with Theorem 3.5 p. 5 for the set-up: an `n`-node
simple connected bipartite graph, `n` agents with distinct IDs in `[0, n^O(1)]` in a dispersed
initial configuration, synchronous rounds, local communication; each agent computes the number
of butterflies through its node; `O(n log λ)` rounds for leader, partition and spanning tree,
then `O(Δ)` rounds and `O(Δ log λ)` bits).  The row is stronger than the source: λ known is
NOT MODELLED (the agents know only the degree bound `D ≥ Δ`, a declared deviation in the other
direction), labels are below `n + n²` (`.powTeam 2`, only `c = 2`).

The rule and its synchronous runs are those of the triangle row (`TriangleSpec.TRule`,
`TriangleSpec.TRun`: `k = n` agents, unique labels below `k + k²`, a connected graph, every
agent active in every round); the butterfly certificate adds the hypotheses of the variant: the
start is dispersed (`R.pos 0` injective) and the graph is bipartite.

`BflyCert ds rule init out C`: on every such run,
* registers of at most `C·(D·log₂ n) + C` bits in every round;
* on the one-node graph the memory contents (data, entry port) stay the initial ones;
* some round `r ≤ C·(n·log₂ n + D) + C` in which every node carries an agent and every agent
  reports (`out`) the number of butterflies through its node (the family goal
  `ReportsEveryNode`, read in a round).

| source | Lean name | status |
|---|---|---|
| [Chand2025Butterfly] Thm 4.4 (1) with Thm 3.5 (certificate shape) | `BflyCert` | DEFINED |
| interface lemma (monotone in the constant) | `BflyCert.mono` | PROVED |
| [Chand2025Butterfly] §4 Phase 2 (B(a) = Σ_b C(N(a,b), 2)) | `butterfliesAt_eq_sum_choose` | PROVED (bipartite simple graph, as in the source) |
| helper: a bipartite graph has no triangle | `bip_no_triangle` | PROVED |
| helper: a 4-cycle gives the opposite node and a common-neighbour pair | `cycle_witness` | PROVED |

Proof of `butterfliesAt_eq_sum_choose`: a bijection from the pairs `(u, {b, b'})`, `u ≠ v`,
`{b, b'}` a 2-subset of `N(v) ∩ N(u)`, to the butterfly 4-sets through `v`,
`(u, {b, b'}) ↦ {v, u, b, b'}`; injective because bipartiteness excludes triangles, so `u` is
not a neighbour of `v` and is the unique node of the set opposite `v`.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflySpec

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Assemble.GraphAgents

/-- **The certificate** of a rule with the output `out`: on every synchronous run from a
dispersed start on a bipartite graph, registers of at most `C·(D·log₂ n) + C` bits, the initial
memory contents on the one-node graph, and some round `r ≤ C·(n·log₂ n + D) + C` in which every
node carries an agent and every agent reports the number of butterflies through its node. -/
def BflyCert (ds : ℕ) (rule : TRule ds) (init : ∀ D, TMem ds D)
    (out : ∀ D, TMem ds D → Option ℕ) (C : ℕ) : Prop :=
  ∀ (w : GraphAgentInstance) (k : ℕ) (R : TRun ds rule init w k),
    Function.Injective (R.pos 0) →
    (letI := w.hAdj; MobilityMatters.Graphs.IsBipartiteTopology w.H) →
    (∀ t i, Nat.size (R.lt t i).reg ≤ C * (w.D * Nat.log2 w.n) + C) ∧
    (w.n = 1 → ∀ t i, (R.lt t i).mem = (init w.D).mem) ∧
    ∃ r ≤ C * (w.n * Nat.log2 w.n + w.D) + C,
      (∀ v, ∃ i, R.pos r i = v) ∧
      ∀ i, out w.D (R.lt r i) = some (letI := w.hAdj; Specs.butterfliesAt w.H (R.pos r i))

/-- The certificate is monotone in its constant. -/
theorem BflyCert.mono {ds : ℕ} {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {C C' : ℕ}
    (h : BflyCert ds rule init out C) (hC : C ≤ C') : BflyCert ds rule init out C' := by
  intro w k R hdisp hbip
  obtain ⟨hreg, hone, r, hr, hcover, hout⟩ := h w k R hdisp hbip
  refine ⟨fun t i => (hreg t i).trans ?_, hone, r, hr.trans ?_, hcover, hout⟩
  · have := Nat.mul_le_mul_right (w.D * Nat.log2 w.n) hC
    omega
  · have := Nat.mul_le_mul_right (w.n * Nat.log2 w.n + w.D) hC
    omega

/-- A bipartite graph has no triangle. -/
theorem bip_no_triangle {V : Type*} {G : SimpleGraph V}
    (hb : MobilityMatters.Graphs.IsBipartiteTopology G) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : False := by
  obtain ⟨c⟩ : G.Colorable 2 := hb
  have key : ∀ p q r : Fin 2, p ≠ q → q ≠ r → p ≠ r → False := by decide
  exact key _ _ _ (c.valid hxy) (c.valid hyz) (c.valid hxz)

/-- A 4-cycle `a b c d a` on four distinct nodes gives, for `a`, the opposite node `c` and the
pair `{b, d}` of common neighbours. -/
theorem cycle_witness {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b c d : V}
    (hcard : ({a, b, c, d} : Finset V).card = 4)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    ∃ x ∈ (Finset.univ.erase a).sigma
        (fun u => (G.neighborFinset a ∩ G.neighborFinset u).powersetCard 2),
      insert a (insert x.1 x.2) = ({a, b, c, d} : Finset V) := by
  have hac : c ≠ a := by
    rintro rfl
    have : ({c, b, c, d} : Finset V) ⊆ {c, b, d} := by
      intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have := (Finset.card_le_card this).trans Finset.card_le_three
    omega
  have hbd : b ≠ d := by
    rintro rfl
    have : ({a, b, c, b} : Finset V) ⊆ {a, b, c} := by
      intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have := (Finset.card_le_card this).trans Finset.card_le_three
    omega
  refine ⟨⟨c, {b, d}⟩, ?_, ?_⟩
  · simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_powersetCard]
    refine ⟨hac, ?_, Finset.card_pair hbd⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl
    · exact ⟨hab, hbc.symm⟩
    · exact ⟨hda.symm, hcd⟩
  · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- **The butterflies through a node of a bipartite graph** ([Chand2025Butterfly] §4, Phase 2,
p. 6: `B(a) = Σ_{b ≠ a} C(N(a, b), 2)`): the number of butterflies through `v` is the sum, over
the other nodes `u`, of the number of pairs of common neighbours of `v` and `u`. -/
theorem butterfliesAt_eq_sum_choose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : MobilityMatters.Graphs.IsBipartiteTopology G) (v : V) :
    Specs.butterfliesAt G v =
      ∑ u ∈ Finset.univ.erase v, ((G.neighborFinset v ∩ G.neighborFinset u).card).choose 2 := by
  have hsum : ∑ u ∈ Finset.univ.erase v,
      ((G.neighborFinset v ∩ G.neighborFinset u).card).choose 2 =
      ((Finset.univ.erase v).sigma
        (fun u => (G.neighborFinset v ∩ G.neighborFinset u).powersetCard 2)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun u _ => (Finset.card_powersetCard _ _).symm
  rw [hsum, Specs.butterfliesAt]
  symm
  apply Finset.card_bij (fun x _ => insert v (insert x.1 x.2))
  · rintro ⟨u, p⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_powersetCard] at hx
    obtain ⟨huv, hsub, hcard⟩ := hx
    obtain ⟨b, b', hbb', rfl⟩ := Finset.card_eq_two.mp hcard
    have hb1 := hsub (by simp : b ∈ ({b, b'} : Finset V))
    have hb2 := hsub (by simp : b' ∈ ({b, b'} : Finset V))
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb1 hb2
    have hvb : v ≠ b := hb1.1.ne
    have hvb' : v ≠ b' := hb2.1.ne
    have hub : u ≠ b := hb1.2.ne
    have hub' : u ≠ b' := hb2.2.ne
    have h4 : (insert v (insert u ({b, b'} : Finset V))).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hbb']
      · simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h)
        · exact huv h.symm
        · exact hvb h
        · exact hvb' h
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨h4, Finset.mem_insert_self _ _, v, b, u, b', ?_, ?_, hb1.1, hb1.2.symm, hb2.2,
      hb2.1.symm⟩
    · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · exact h4
  · rintro ⟨u, p⟩ hx ⟨u', p'⟩ hx' heq
    simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_powersetCard] at hx hx'
    obtain ⟨huv, hsub, hcard⟩ := hx
    obtain ⟨huv', hsub', hcard'⟩ := hx'
    simp only at heq
    -- `u` is not adjacent to `v`: else a triangle with a common neighbour.
    have hnadj : ∀ w (q : Finset V), q ⊆ G.neighborFinset v ∩ G.neighborFinset w →
        q.card = 2 → ¬ G.Adj v w := by
      intro w q hq hq2 hvw
      obtain ⟨y, hy⟩ : q.Nonempty := Finset.card_pos.mp (by omega)
      have := hq hy
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at this
      exact bip_no_triangle hb hvw this.2 this.1
    have hmem : ∀ w (q : Finset V), q ⊆ G.neighborFinset v ∩ G.neighborFinset w →
        ∀ x, x ∈ q → G.Adj v x ∧ G.Adj w x := by
      intro w q hq x hx
      have := hq hx
      simpa only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] using this
    have huu : u = u' := by
      have : u ∈ insert v (insert u' p') := heq ▸ by simp
      simp only [Finset.mem_insert] at this
      rcases this with h | h | h
      · exact absurd h huv
      · exact h
      · exact absurd ((hmem u' p' hsub' u h).1.symm) (fun h' => hnadj u p hsub hcard h'.symm)
    subst huu
    have hpp : p = p' := by
      ext x
      constructor
      · intro hx
        have hxs : x ∈ insert v (insert u p') := heq ▸ by simp [hx]
        have hvx := hmem u p hsub x hx
        simp only [Finset.mem_insert] at hxs
        rcases hxs with h | h | h
        · subst h; exact absurd hvx.1 (G.irrefl)
        · subst h; exact absurd hvx.2 (G.irrefl)
        · exact h
      · intro hx
        have hxs : x ∈ insert v (insert u p) := heq ▸ by simp [hx]
        have hvx := hmem u p' hsub' x hx
        simp only [Finset.mem_insert] at hxs
        rcases hxs with h | h | h
        · subst h; exact absurd hvx.1 (G.irrefl)
        · subst h; exact absurd hvx.2 (G.irrefl)
        · exact h
    subst hpp
    rfl
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs
    obtain ⟨⟨-, hs4⟩, hvs, a, b, c, d, hseq, -, hab, hbc, hcd, hda⟩ := hs
    have hloc : s = ({a, b, c, d} : Finset V) := by
      ext x; rw [hseq]; simp only [Finset.mem_insert, Finset.mem_singleton]
    subst hloc
    have hcard := hs4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvs
    rcases hvs with rfl | rfl | rfl | rfl
    · obtain ⟨x, hx, he⟩ := cycle_witness G hcard hab hbc hcd hda
      exact ⟨x, hx, he⟩
    · have hs : ({v, c, d, a} : Finset V) = {a, v, c, d} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      obtain ⟨x, hx, he⟩ := cycle_witness G (hs ▸ hcard) hbc hcd hda hab
      exact ⟨x, hx, he.trans hs⟩
    · have hs : ({v, d, a, b} : Finset V) = {a, b, v, d} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      obtain ⟨x, hx, he⟩ := cycle_witness G (hs ▸ hcard) hcd hda hab hbc
      exact ⟨x, hx, he.trans hs⟩
    · have hs : ({v, a, b, c} : Finset V) = {a, b, c, v} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      obtain ⟨x, hx, he⟩ := cycle_witness G (hs ▸ hcard) hda hab hbc hcd
      exact ⟨x, hx, he.trans hs⟩

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflySpec
