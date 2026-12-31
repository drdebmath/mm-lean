module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.NonVertexTransitiveRr

@[expose] public section

/-!
# A witness of the class `noTerminalOrbit_non_vertex_transitive_rr` (hub task 715)

The graph `G(2K₁, K₁; 3)` of the family `H_{A,B}` of [Cicerone2025NonVertexTransitive] §5.2
p.9 (the last graph of Fig. 2, named there): three copies `A₀, A₁, A₂` of `2K₁` and three copies
`B₀, B₁, B₂` of `K₁`, with the joins `Aᵢ + Bᵢ` and `Bᵢ + Aᵢ₊₁` (indices mod 3).

Nodes (`Fin 9`): `Bᵢ = {i}` for `i < 3`; `Aᵢ = {3 + i, 6 + i}`.  So the node `x ≥ 3` lies in
the copy `A_{x mod 3}`, and `i < 3` is adjacent to `x ≥ 3` iff `x mod 3 ∈ {i, i + 1 mod 3}`.

**Automorphism group, computed in Lean.**  The rotation `ρ` (`i ↦ i + 1` on every copy) and the
swap `σ` of the twins `3, 6` are automorphisms (checked by `decide`); the nodes `x ≥ 3` have a
twin (another node with the same neighbours) and the nodes `i < 3` have none
(`hasTwin_iff`, `decide`), and having a twin is preserved by automorphisms.  Hence the orbits
are exactly `O_B = {0, 1, 2}` and `O_A = {3, …, 8}` (`orbit_witnessGraph`), as in the proof of
Theorem 4 p.9.

**No terminal orbit** (Definition 1 p.6, Theorem 4 p.9):
* `O_B`: from `u = 5` to `v = 0`, every walk meets `O_B` before `0`, since the neighbours of
  `5` are `1, 2 ∈ O_B` (`5 ∈ A₂` is joined to `B₁` and `B₂` only);
* `O_A`: from `u = 1` to `v = 3`, every walk meets `O_A` before `3`, since the neighbours of
  `1` are `4, 5, 7, 8 ∈ O_A ∖ {3}`.

The instance `nvtWitness` has two robots on the nodes `0` and `5` (a start that is not gathered,
the source's assumption of at least two occupied nodes).

| Source | Lean | Status |
|---|---|---|
| `G(2K₁, K₁; 3)`, §5.2 p.9 (Fig. 2) | `witnessGraph`, `nvtWitness` | definition |
| its two orbits (proof of Thm 4 p.9) | `orbit_witnessGraph` | PROVED |
| Thm 4 p.9 for this graph (no terminal orbit, Def. 1 p.6) | `nvtWitness_noTerminalOrbit` | PROVED |
| admitted by the model | `nvtWitness_admits`, `noTerminalOrbit_inhabited` | PROVED |

Rows N1/N4 themselves are not proved here.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.NvtWitness

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Models

/-- The half-relation of `G(2K₁, K₁; 3)`: `Bᵢ = {i}` is joined to the copies `Aᵢ` and
`Aᵢ₊₁` (the nodes `x ≥ 3` with `x mod 3 ∈ {i, i + 1 mod 3}`). -/
def joinB (x y : Fin 9) : Bool :=
  decide (x.val < 3 ∧ 3 ≤ y.val ∧ (y.val % 3 = x.val ∨ y.val % 3 = (x.val + 1) % 3))

/-- The adjacency of `G(2K₁, K₁; 3)` as a Boolean. -/
def adjB (x y : Fin 9) : Bool := joinB x y || joinB y x

/-- **The graph `G(2K₁, K₁; 3)`** of [Cicerone2025NonVertexTransitive] §5.2 p.9. -/
def witnessGraph : SimpleGraph (Fin 9) where
  Adj x y := adjB x y = true
  symm := ⟨fun x y (h : adjB x y = true) => by
    show adjB y x = true
    unfold adjB at *
    rw [Bool.or_comm]
    exact h⟩
  loopless := ⟨by
    show ∀ x : Fin 9, ¬ adjB x x = true
    decide⟩

instance : DecidableRel witnessGraph.Adj := fun x y =>
  inferInstanceAs (Decidable (adjB x y = true))

/-- An automorphism from a permutation checked by `decide`. -/
def mkAut (f g : Fin 9 → Fin 9) (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x)
    (h3 : ∀ a b, witnessGraph.Adj (f a) (f b) ↔ witnessGraph.Adj a b) :
    witnessGraph ≃g witnessGraph :=
  ⟨⟨f, g, h1, h2⟩, fun {a b} => h3 a b⟩

/-- The rotation `ρ`: `i ↦ i + 1 (mod 3)` on every copy. -/
def rot : witnessGraph ≃g witnessGraph :=
  mkAut ![1, 2, 0, 4, 5, 3, 7, 8, 6] ![2, 0, 1, 5, 3, 4, 8, 6, 7]
    (by decide) (by decide) (by decide)

/-- The swap `σ` of the twins `3` and `6` (the two nodes of `A₀`). -/
def swp : witnessGraph ≃g witnessGraph :=
  mkAut ![0, 1, 2, 6, 4, 5, 3, 7, 8] ![0, 1, 2, 6, 4, 5, 3, 7, 8]
    (by decide) (by decide) (by decide)

/-- The base node of the orbit of `x`: `0` on `O_B`, `3` on `O_A`. -/
def base (x : Fin 9) : Fin 9 := if x.val < 3 then 0 else 3

/-- An automorphism sending the base of the orbit of `x` to `x`. -/
def gen : Fin 9 → (witnessGraph ≃g witnessGraph) :=
  ![RelIso.refl _, rot, rot.trans rot, RelIso.refl _, rot, rot.trans rot,
    swp, swp.trans rot, swp.trans (rot.trans rot)]

/-- `gen x` maps the base node of the orbit of `x` to `x`, for every node `x` (checked by `decide`). -/
theorem gen_base : ∀ x, gen x (base x) = x := by decide

/-- A node **has a twin**: another node with the same neighbours. -/
def HasTwin (x : Fin 9) : Prop :=
  ∃ y, y ≠ x ∧ ∀ z, witnessGraph.Adj x z ↔ witnessGraph.Adj y z

instance (x : Fin 9) : Decidable (HasTwin x) := by unfold HasTwin; infer_instance

/-- A node has a twin iff it is one of the nodes `x ≥ 3` (the copies of `2K₁`); the nodes `Bᵢ` with `i < 3` have none (checked by `decide`). -/
theorem hasTwin_iff : ∀ x : Fin 9, HasTwin x ↔ 3 ≤ x.val := by decide

/-- Having a twin is preserved by every automorphism `φ` of `G(2K₁, K₁; 3)`: if `x` has a twin, so does `φ x`. -/
theorem hasTwin_map (φ : witnessGraph ≃g witnessGraph) {x : Fin 9} (h : HasTwin x) :
    HasTwin (φ x) := by
  obtain ⟨y, hy, hz⟩ := h
  refine ⟨φ y, fun e => hy (φ.injective e), fun z => ?_⟩
  have hs : φ (φ.symm z) = z := φ.apply_symm_apply z
  rw [← hs, φ.map_adj_iff, φ.map_adj_iff]
  exact hz _

/-- **The orbits of `G(2K₁, K₁; 3)`**: `O_B = {0, 1, 2}` and `O_A = {3, …, 8}`. -/
theorem orbit_witnessGraph (v : Fin 9) :
    orbit_non_vertex_transitive_rr witnessGraph v = {u | (u.val < 3 ↔ v.val < 3)} := by
  ext u
  constructor
  · rintro ⟨φ, rfl⟩
    have h1 : 3 ≤ v.val → 3 ≤ (φ v).val := fun h =>
      (hasTwin_iff _).1 (hasTwin_map φ ((hasTwin_iff v).2 h))
    have h2 : 3 ≤ (φ v).val → 3 ≤ v.val := fun h => by
      have := hasTwin_map φ.symm ((hasTwin_iff (φ v)).2 h)
      rw [φ.symm_apply_apply] at this
      exact (hasTwin_iff v).1 this
    show (φ v).val < 3 ↔ v.val < 3
    constructor
    · intro h; by_contra h'; have := h1 (by omega); omega
    · intro h; by_contra h'; have := h2 (by omega); omega
  · intro hu
    have hb : base u = base v := by
      by_cases h : v.val < 3
      · simp [base, h, hu.mpr h]
      · have h' : ¬ u.val < 3 := fun h' => h (hu.mp h')
        simp [base, h, h']
    have hs : (gen v).symm v = base v :=
      ((gen v).symm_apply_eq).2 (gen_base v).symm
    refine ⟨(gen v).symm.trans (gen u), ?_⟩
    rw [RelIso.trans_apply, hs, ← hb, gen_base]

/-- A walk between two different nodes passes through a neighbour of its start. -/
theorem exists_adj_mem_support {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (h : u ≠ v) : ∃ y ∈ p.support, G.Adj u y := by
  cases p with
  | nil => exact absurd rfl h
  | cons ha q =>
    exact ⟨_, by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ q.start_mem_support, ha⟩

/-- `G(2K₁, K₁; 3)` is connected: every node is reachable from `0` by an explicit walk of at most three edges. -/
theorem witnessGraph_connected : witnessGraph.Connected := by
  have a : ∀ x y : Fin 9, adjB x y = true → witnessGraph.Reachable x y :=
    fun x y h => SimpleGraph.Adj.reachable h
  have h : ∀ v, witnessGraph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (a 0 4 (by decide)).trans (a 4 1 (by decide))
    · exact (a 0 3 (by decide)).trans (a 3 2 (by decide))
    · exact a 0 3 (by decide)
    · exact a 0 4 (by decide)
    · exact ((a 0 4 (by decide)).trans (a 4 1 (by decide))).trans (a 1 5 (by decide))
    · exact a 0 6 (by decide)
    · exact a 0 7 (by decide)
    · exact ((a 0 4 (by decide)).trans (a 4 1 (by decide))).trans (a 1 8 (by decide))
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

/-- `G(2K₁, K₁; 3)` is not vertex-transitive: no automorphism sends `0` to `3`, since `0` and `3` lie in different orbits (`orbit_witnessGraph`). -/
theorem witnessGraph_not_vt : ¬ IsVertexTransitive witnessGraph := by
  intro h
  obtain ⟨φ, hφ⟩ := h 0 3
  have h3 : (3 : Fin 9) ∈ orbit_non_vertex_transitive_rr witnessGraph 0 := ⟨φ, hφ⟩
  rw [orbit_witnessGraph] at h3
  exact (by decide : ¬ ((3 : Fin 9).val < 3 ↔ (0 : Fin 9).val < 3)) h3

/-- **The witness instance**: `G(2K₁, K₁; 3)` with two robots on the nodes `0` and `5`. -/
def nvtWitness : NInstance where
  n := 9
  G := witnessGraph
  connected := witnessGraph_connected
  not_vt := witnessGraph_not_vt
  k := 2
  one_le := by decide
  start := ![0, 5]

/-- **Item 1: `G(2K₁, K₁; 3)` has no terminal orbit** ([Cicerone2025NonVertexTransitive]
Theorem 4 p.9, Definition 1 p.6). -/
theorem nvtWitness_noTerminalOrbit : noTerminalOrbit_non_vertex_transitive_rr nvtWitness := by
  intro (v : Fin 9) hterm
  change isTerminalOrbit_non_vertex_transitive_rr witnessGraph
    (orbit_non_vertex_transitive_rr witnessGraph v) at hterm
  rw [orbit_witnessGraph] at hterm
  by_cases hv : v.val < 3
  · -- `O_B`: every walk from `5` to `0` meets `1` or `2` first
    obtain ⟨p, hp⟩ := hterm 5 (fun h => by have := h.2 hv; simp at this) 0
      (by show (0 : Fin 9).val < 3 ↔ v.val < 3; simp [hv])
    obtain ⟨y, hy, hadj⟩ := exists_adj_mem_support p (by decide)
    have key : ∀ y : Fin 9, witnessGraph.Adj 5 y → y.val < 3 ∧ y ≠ 0 := by decide
    obtain ⟨hy3, hy0⟩ := key y hadj
    exact hy0 (hp y hy (by show y.val < 3 ↔ v.val < 3; simp [hy3, hv]))
  · -- `O_A`: every walk from `1` to `3` meets `4`, `5`, `7` or `8` first
    obtain ⟨p, hp⟩ := hterm 1 (fun h => hv (h.1 (by decide))) 3
      (by show (3 : Fin 9).val < 3 ↔ v.val < 3; simp [hv])
    obtain ⟨y, hy, hadj⟩ := exists_adj_mem_support p (by decide)
    have key : ∀ y : Fin 9, witnessGraph.Adj 1 y → 3 ≤ y.val ∧ y ≠ 3 := by decide
    obtain ⟨hy3, hy0⟩ := key y hadj
    exact hy0 (hp y hy (by
      show y.val < 3 ↔ v.val < 3
      constructor <;> intro h <;> omega))

/-- **Item 2: the witness is admitted by the model** (for every rule). -/
theorem nvtWitness_admits (u : model_non_vertex_transitive_rr.Algo) :
    model_non_vertex_transitive_rr.admits u nvtWitness :=
  True.intro

/-- **The class of N1/N4 is inhabited at the model level** (`QuestionOnT.Inhabited` with the
class bound `finite` of the rows): some rule covers the witness, which has no terminal orbit. -/
theorem noTerminalOrbit_inhabited :
    QuestionOnT.Inhabited model_non_vertex_transitive_rr
      noTerminalOrbit_non_vertex_transitive_rr Bound.finite :=
  ⟨⟨fun _ _ p _ => p⟩, 0, nvtWitness,
    (Covers_finite _ _ _ _).2 (nvtWitness_admits _), nvtWitness_noTerminalOrbit⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.NvtWitness
