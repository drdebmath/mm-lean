module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Cdfs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# CDFS on the labelled three-cycle

| Source | Lean | Status |
|---|---|---|
| Algorithm 5 with depth 2, budget 3 and the initial source map | `cdfs_triangle_darts` | PROVED |
| Algorithm 6 lines 9–12 on the triangle with one pendant vertex | `cdfs_pendant_retained_cycle` | PROVED |
| Lemma 5.2, spanning-tree clause for the raw returned darts | `cdfs_triangle_not_tree` | REFUTED in the submitted CDFS implementation |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The triangle with clockwise port 0, counterclockwise port 1 and source 0. -/
def cdfsTriangle : GraphAgentInstance where
  n := 3
  D := 2
  G := {
    degree := fun _ => 2
    degree_le := by decide
    nbr := fun v p => if p.val = 0 then v + 1 else v + 2
    nbr_inj := by decide
    rev := fun _ p => 1 - p
    rev_valid := by decide
    rev_spec := by decide }
  H := ⊤
  hAdj := inferInstance
  compat := by intro v w; rw [SimpleGraph.top_adj]; revert v w; decide
  team := 1
  hteam := by decide
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := by decide
  weights := fun _ => 0
  treasure := 0

/-- The tree field returned by the actual run of Algorithm 5. -/
def cdfsTriangleTr : Tr :=
  let w := cdfsTriangle
  let o := obsAt w (src w)
  ((cdfs (D := w.D) 2 [] o (initMap o) 3).run w (src w)).1.2.2

/-- Port 0 takes the first branch through 1 to 2. The source then takes its other
port to the previously unmarked 2. All three edges occur in the returned dart list. -/
theorem cdfs_triangle_darts :
    cdfsTriangleTr.2 = [(1, 0, 2, 1), (0, 0, 1, 1), (0, 1, 2, 0)] := by
  rfl

/-- Interpret the edges of a `Tr` as undirected edges between distinct node labels. -/
def trGraphOn {n : ℕ} (T : Tr) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ T.2.any (fun e =>
    (e.1 == a.val && e.2.2.1 == b.val) || (e.1 == b.val && e.2.2.1 == a.val)) = true
  symm := by
    constructor
    rintro a b ⟨hne, he⟩
    exact ⟨hne.symm, by simpa only [Bool.or_comm] using he⟩
  loopless := ⟨fun v h => h.1 rfl⟩

/-- Forgetting the directions and multiplicities still leaves a genuine cycle. -/
theorem cdfs_triangle_not_tree : ¬ (trGraphOn (n := 3) cdfsTriangleTr).IsTree := by
  have ht : trGraphOn (n := 3) cdfsTriangleTr = ⊤ := by
    ext a b
    change (_ ∧ _) ↔ a ≠ b
    rw [cdfs_triangle_darts]
    revert a b
    decide
  rw [ht]
  intro h
  have hcard := h.card_edgeFinset
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hcard
  norm_num at hcard

/-- Port 2 at vertex 2 leads to a fourth vertex. The other triangle ports are unchanged. -/
def cdfsPendantAdj (v u : Fin 4) : Bool :=
  (v != u && v.val < 3 && u.val < 3) || (v == 2 && u == 3) || (v == 3 && u == 2)

/-- The labelled triangle on nodes 0, 1, 2 with a pendant node 3 attached to node 2 through its port 2. Node 3 has degree 1 and its only port leads back to node 2. The graph `H` is given by `cdfsPendantAdj`, the team has one robot starting at node 0, and the depth bound is 3. -/
def cdfsPendant : GraphAgentInstance where
  n := 4
  D := 3
  G := {
    degree := fun v => if v = 3 then 1 else if v = 2 then 3 else 2
    degree_le := by decide
    nbr := fun v p => if v = 3 then 2 else if p = 2 then 3 else
      ⟨(v.val + (if p = 0 then 1 else 2)) % 3, by omega⟩
    nbr_inj := by decide
    rev := fun v p => if v = 3 then 2 else if p = 2 then 0 else if p = 0 then 1 else 0
    rev_valid := by decide
    rev_spec := by decide }
  H := { Adj := fun v u => cdfsPendantAdj v u = true
         symm := ⟨by decide⟩
         loopless := ⟨by decide⟩ }
  hAdj := fun v u => (inferInstance : Decidable (cdfsPendantAdj v u = true))
  compat := by
    intro v u
    change cdfsPendantAdj v u = true ↔ _
    revert v u
    decide
  team := 1
  hteam := by decide
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := by decide
  weights := fun _ => 0
  treasure := 0

/-- The communication graph of `cdfsPendant` is connected: node 2 is adjacent to each of the other three nodes, so every node is reachable from node 2. -/
theorem cdfs_pendant_connected : cdfsPendant.H.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable cdfsPendant.H).mpr
  refine ⟨(2 : Fin 4), fun (v : Fin 4) => ?_⟩
  by_cases hv : v = (2 : Fin 4)
  · subst v
    exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    change cdfsPendantAdj 2 v = true
    revert v
    decide

/-- In the first LocalExpansion at radius 4 and budget 2, Prune leaves the
source singleton. Explore therefore runs precisely this first depth-2 call. -/
def cdfsPendantResult : ℤ × Map × Tr :=
  let w := cdfsPendant
  let o := obsAt w (src w)
  ((cdfs (D := w.D) 2 [] o (initMap o) 2).run w (src w)).1

/-- The bound is exhausted, vertex 0 is complete, vertex 2 has a free port,
and the returned graph on the visited vertices is the same triangle.
Algorithm 6 line 9 thus drops the source singleton and retains the cyclic
output. With one remaining graph the merge at lines 10–12 cannot repair it. -/
theorem cdfs_pendant_retained_cycle :
    cdfsPendantResult.1 = -1 ∧
    cdfsPendantResult.2.1.freePort 0 2 = none ∧
    cdfsPendantResult.2.1.freePort 2 3 = some 2 ∧
    2 ∈ cdfsPendantResult.2.2.1 ∧
    cdfsPendantResult.2.2.2 = cdfsTriangleTr.2 ∧
    ¬ (trGraphOn (n := 3) cdfsPendantResult.2.2).IsTree := by
  have h : cdfsPendantResult.2.2 = cdfsTriangleTr := by rfl
  exact ⟨rfl, rfl, rfl, by decide, rfl, h ▸ cdfs_triangle_not_tree⟩

/-- Algorithm 6 line 9 on a list of components given by their node and dart lists. -/
def trHasIncomplete (M : Map) (T : Tr) : Bool :=
  M.nodes.any fun x => T.1.contains x.1 && (M.freePort x.1 x.2).isSome

/-- The cleanup in the very first iteration on the pendant graph leaves
exactly one component, whose edges form the cycle exhibited above. -/
theorem cdfs_pendant_cleanup :
    ([(([0], []) : Tr), cdfsPendantResult.2.2].filter
      (trHasIncomplete cdfsPendantResult.2.1)) = [cdfsPendantResult.2.2] := by
  rfl

#print axioms cdfs_pendant_cleanup
#print axioms cdfs_triangle_not_tree
#print axioms cdfs_pendant_retained_cycle

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
