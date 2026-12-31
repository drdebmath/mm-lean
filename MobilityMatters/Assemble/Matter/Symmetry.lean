module

public import MobilityMatters.Assemble.Matter.Amoebot.Base

@[expose] public section

/-!
# Symmetric starts of programmable matter: the instance classes of two scoped impossibilities

Task #46 (step 2a, 16 Nov 2026), additive module: no existing declaration is changed and no
existing file imports this one.  It gives the **native predicates** on a `MatterInstance` (the
initial shapes of the particles and the target) that bind the parameter `instances` of two
`QuestionOn` obligations (`Formalization/Previews/SymmetryImpossibilities.lean`).  Activations
and orientations are the adversary's in the amoebot engine, so only the class of the starts
(and targets) is stated here.  The witnesses are single configurations, as in the sources; the
survey's broader paraphrases ("symmetric configurations") are **not** stated.

| source | Lean | status |
|---|---|---|
| [DAngelo2020Silent] Thm 2, PDF p.10, Fig. 6 (with a hole) and Fig. 7(b) (without one) | `fig6Nodes`, `fig7bNodes`, `SilbotHolesWitness` | DEFINITION (transcribed from the figures) |
| [Navarra2023Line] Thm 1, PDF p.5, Fig. 2(b) (PDF p.4): three pairwise adjacent particles; the target a line of three | `TriangleStartLineTarget` | DEFINITION |
| the two figures are connected, without repeated node | `connectedShape_fig6`, `connectedShape_fig7b`, `fig6Nodes_nodup`, `fig7bNodes_nodup` | PROVED |
| a list of distinct nodes, joined by lattice edges in order, is a connected shape | `connectedShape_of_chainB` | PROVED |

**Transcription of the figures.**  A node is `(x, y) : ℤ × ℤ`, with the six neighbours of
`Matter.dirVec` (`(1,0)` East, `(0,1)` North-East, `(-1,1)` North-West, …); in the figures of
[DAngelo2020Silent] the rows of the lattice are horizontal, `y` counts the rows upwards and the
node `(x, y)` is drawn at abscissa `x + y/2`.  The origin is the leftmost particle of the lowest
row.  The figures were rendered from the PDF and the transcribed nodes were overlaid on them
(16 Nov 2026); all particles match, 54 in Fig. 6 and 24 in Fig. 7(b).  The colours of the
figures mark particles with the same 2-hop view and are not part of the instance.

* Fig. 6 (54 particles, a ring around one hole): rows `y = 0` and `y = 18` hold six particles
  each (`x = 0..5` and `x = -9..-4`), rows `1, 2, 16, 17` four, rows `3..15` two
  (`fig6Nodes`, listed along the ring).
* Fig. 7(b) (24 particles, a zig-zag strip, no hole): row `0` at `x ∈ {0,1,5,6,7,8,12,13,14,15,19,20}`,
  row `1` at `x ∈ {1,2,3,4,8,9,10,11,15,16,17,18}` (`fig7bNodes`, listed along the strip).
-/

namespace MobilityMatters.Assemble.Matter.Symmetry

open MobilityMatters.Matter MobilityMatters.Assemble.Matter

/-! ## Connected lists of nodes -/

/-- Two nodes are **neighbours** on the triangular lattice (a decidable test). -/
def adjB (x y : Node) : Bool :=
  decide (y - x ∈ ([(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] : List Node))

/-- Soundness of the test `adjB`: if `adjB x y = true`, then `x` and `y` are adjacent in `lattice` (`lattice.Adj x y`). The difference `y - x` is one of the six lattice directions, and the direction index is the witness. -/
theorem adjB_spec {x y : Node} (h : adjB x y = true) : lattice.Adj x y := by
  simp only [adjB, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · exact ⟨0, eq_add_of_sub_eq' h⟩
  · exact ⟨1, eq_add_of_sub_eq' h⟩
  · exact ⟨2, eq_add_of_sub_eq' h⟩
  · exact ⟨3, eq_add_of_sub_eq' h⟩
  · exact ⟨4, eq_add_of_sub_eq' h⟩
  · exact ⟨5, eq_add_of_sub_eq' h⟩

/-- Consecutive nodes of the list are **neighbours** on the lattice (a decidable test). -/
def chainB : List Node → Bool
  | x :: y :: t => adjB x y && chainB (y :: t)
  | _ => true

/-- If every node of the list `x :: t` lies in `S` and `chainB (x :: t) = true`, then every node `z` of the list is reachable from `x` in the induced graph `induced S`. Proved by induction on the list, using `adjB_spec` for each consecutive pair. -/
theorem reach_of_chainB (S : Set Node) :
    ∀ (x : Node) (t : List Node) (hS : ∀ z ∈ x :: t, z ∈ S), chainB (x :: t) = true →
      ∀ z (hz : z ∈ x :: t), (induced S).Reachable ⟨x, hS x (by simp)⟩ ⟨z, hS z hz⟩
  | x, [], hS, _, z, hz => by
      have : z = x := by simpa using hz
      subst this; rfl
  | x, y :: t, hS, hc, z, hz => by
      simp only [chainB, Bool.and_eq_true] at hc
      have hxy : (induced S).Adj ⟨x, hS x (by simp)⟩ ⟨y, hS y (by simp)⟩ := adjB_spec hc.1
      rcases List.mem_cons.1 hz with rfl | hz'
      · rfl
      · exact hxy.reachable.trans
          (reach_of_chainB S y t (fun w hw => hS w (List.mem_cons_of_mem _ hw)) hc.2 z hz')

/-- **A list of nodes joined in order by lattice edges is a connected shape.** -/
theorem connectedShape_of_chainB (x : Node) (t : List Node) (h : chainB (x :: t) = true) :
    ConnectedShape {z | z ∈ x :: t} := by
  have hS : ∀ z ∈ x :: t, z ∈ {z | z ∈ x :: t} := fun z hz => hz
  have : Nonempty {z | z ∈ x :: t} := ⟨⟨x, by simp⟩⟩
  refine SimpleGraph.Connected.mk ?_
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  exact (reach_of_chainB _ x t hS h a ha).symm.trans (reach_of_chainB _ x t hS h b hb)

/-! ## `leader-election-amoebots/silbot-holes`: [DAngelo2020Silent], Theorem 2 -/

/-- **Fig. 6** of [DAngelo2020Silent] (PDF p.10): "A connected configuration with a hole, used in
the proof of Theorem 2", 54 particles, listed along the ring from the leftmost particle of the
lowest row, counter-clockwise. -/
def fig6Nodes : List Node :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0),
   (5, 1), (6, 1), (6, 2), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7),
   (6, 8), (6, 9), (5, 10), (5, 11), (4, 12), (3, 13), (2, 14), (1, 15), (0, 16), (-1, 16),
   (-2, 17), (-3, 17), (-4, 18), (-5, 18), (-6, 18), (-7, 18), (-8, 18), (-9, 18),
   (-9, 17), (-10, 17), (-10, 16), (-11, 16), (-11, 15), (-11, 14), (-11, 13), (-11, 12),
   (-11, 11), (-10, 10), (-10, 9), (-9, 8), (-9, 7), (-8, 6), (-7, 5), (-6, 4), (-5, 3),
   (-4, 2), (-3, 2), (-2, 1), (-1, 1)]

/-- **Fig. 7(b)** of [DAngelo2020Silent] (PDF p.10): "A connected configuration without holes",
24 particles, listed along the strip from left to right. -/
def fig7bNodes : List Node :=
  [(0, 0), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1), (5, 0), (6, 0), (7, 0), (8, 0),
   (8, 1), (9, 1), (10, 1), (11, 1), (12, 0), (13, 0), (14, 0), (15, 0),
   (15, 1), (16, 1), (17, 1), (18, 1), (19, 0), (20, 0)]

/-- The list `fig6Nodes` has 54 entries, the number of particles of Fig. 6 (by `rfl`). -/
theorem fig6Nodes_length : fig6Nodes.length = 54 := rfl

/-- The list `fig7bNodes` has 24 entries, the number of particles of Fig. 7(b) (by `rfl`). -/
theorem fig7bNodes_length : fig7bNodes.length = 24 := rfl

/-- The nodes of `fig6Nodes` are pairwise distinct, so Fig. 6 has one particle per node (by `decide`). -/
theorem fig6Nodes_nodup : fig6Nodes.Nodup := by decide

/-- The nodes of `fig7bNodes` are pairwise distinct, so Fig. 7(b) has one particle per node (by `decide`). -/
theorem fig7bNodes_nodup : fig7bNodes.Nodup := by decide

/-- Fig. 6 is **connected**. -/
theorem connectedShape_fig6 : ConnectedShape {z | z ∈ fig6Nodes} :=
  connectedShape_of_chainB _ _ (by decide)

/-- Fig. 7(b) is **connected**. -/
theorem connectedShape_fig7b : ConnectedShape {z | z ∈ fig7bNodes} :=
  connectedShape_of_chainB _ _ (by decide)

/-- **The particles are contracted on the nodes of `L`**: one particle per node of the list
(the particles are anonymous, so their numbering is any). -/
def ContractedOn (L : List Node) (w : MatterInstance) : Prop :=
  w.n = L.length ∧ (∀ i, (w.init i).tail = none) ∧ w.occupied = {z | z ∈ L}

/-- **The class of Theorem 2** of [DAngelo2020Silent] (PDF p.10): the two starts of its proof,
Fig. 6 (with a hole) and Fig. 7(b) (without one), with contracted particles.  The proof uses
both: from Fig. 6 every move but that of the red particles into the hole disconnects the system
under some schedule (all particles of a colour activated together, each twice in a row; for the
blue group one particle per group of consecutive blue particles), and from Fig. 7(b), where the
red particles have the same view, that move disconnects it.  The schedule is the adversary's. -/
def SilbotHolesWitness (w : MatterInstance) : Prop :=
  ContractedOn fig6Nodes w ∨ ContractedOn fig7bNodes w

/-! ## `shape-formation-amoebots/silbot-chirality`: [Navarra2023Line], Theorem 1 -/

/-- **The set is a line of three nodes** of the lattice, in one of its directions. -/
def IsLineOfThree (S : Set Node) : Prop :=
  ∃ (a : Node) (d : ZMod 6), S = {a, a + dirVec d, a + dirVec d + dirVec d}

/-- **The class of Theorem 1** of [Navarra2023Line] (PDF p.5; the instance is Fig. 2(b), PDF
p.4: "An initial configuration where Line formation is unsolvable within SILBOT"): three
contracted particles, pairwise adjacent (a triangle of the lattice), and the target a line of
three nodes (Line formation, Definition 2, PDF p.4: "all the particles are contracted,
connected and aligned").  The synchronous activation is the adversary's. -/
def TriangleStartLineTarget (w : MatterInstance) : Prop :=
  w.n = 3 ∧ (∀ i, (w.init i).tail = none) ∧
    (∀ i j, i ≠ j → lattice.Adj (w.init i).head (w.init j).head) ∧ IsLineOfThree w.target

/-! ## Instances on a list of nodes -/

/-- The instance whose particles are **contracted on the nodes of `L`**, in its order, with the
target `target` (the other data are those of `lineInstance`). -/
def listInstance (L : List Node) (target : Set Node) : MatterInstance :=
  { lineInstance L.length with init := fun i => ⟨L.get i, none⟩, target := target }

/-- For any list `L` and target `T`, the set of nodes occupied by `listInstance L T` is exactly the set of nodes of `L`. -/
theorem listInstance_occupied (L : List Node) (T : Set Node) :
    (listInstance L T).occupied = {z | z ∈ L} := by
  ext x
  simp only [MatterInstance.occupied, occupiedNodes, listInstance, Amp.occupied,
    Finset.mem_singleton, Set.mem_ofPred_eq]
  rw [List.mem_iff_get]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩

/-- If the list `L` has no repeated node (`h : L.Nodup`), then `listInstance L T` is physically valid for any target `T`: the particles occupy pairwise disjoint nodes. -/
theorem listInstance_physicallyValid (L : List Node) (T : Set Node) (h : L.Nodup) :
    (listInstance L T).PhysicallyValid := by
  refine ⟨fun _ => trivial, ?_⟩
  intro i j hij
  simp only [listInstance, Amp.occupied, Finset.disjoint_singleton]
  intro he
  exact hij (h.get_inj_iff.1 he)

/-- For any list `L` and target `T`, the particles of `listInstance L T` are contracted on the nodes of `L` (`ContractedOn L (listInstance L T)`): `n = L.length`, no particle has a tail, and the occupied set is that of `L`. -/
theorem listInstance_contractedOn (L : List Node) (T : Set Node) :
    ContractedOn L (listInstance L T) :=
  ⟨rfl, fun _ => rfl, listInstance_occupied L T⟩

end MobilityMatters.Assemble.Matter.Symmetry
