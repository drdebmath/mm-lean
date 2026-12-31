module

public import MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflySpec

@[expose] public section

/-!
# Phase contracts for butterfly counting from a dispersed start (hub task #2393)

[Chand2025Butterfly] Theorem 3.5 p. 5 (leader, bipartition, spanning tree) and Theorem 4.4 (1)
p. 6 (butterflies through every node), split as for the triangles (`TrianglePhases`) into
synchronous phases on `PhaseRun`s of `TRule 1`; every handoff is at the agents' homes in one
common first-ready round. Time budget of every phase: `budget w C = C·(n·log₂ n + D) + C`.

* `BSetupCert`: from a dispersed start with zero registers, a rooted spanning tree on the homes
  (`SideTree`: parent ports, depths, the side bit = depth parity) without knowing `n` or `λ`;
* `BDiscoveryCert`: with the sides known on a bipartite graph, every agent learns the labels at
  its neighbours (paper Phase 1, `O(D)` rounds: one side stays home while the other visits);
* `BCountingCert`: the convoy (the leader walks the Euler tour of the tree, every agent joins at
  its first visit, all lights meet at the root, each agent computes `bflyPairs`, a second tour
  drops each agent home);
* `BflyPairFormula`: `bflyPairs` is the butterfly count (`ButterflySpec.butterfliesAt_eq_sum_choose`).

The paper's Phase 2 (per-`a_j` counters) is replaced by the convoy: it needs `Δ²` counters.

| source | Lean name | status |
|---|---|---|
| time budget `O(n log n + D)` | `budget`, `budget_add` | DEFINED / PROVED |
| Thm 3.5: leader, tree, bipartition | `SideTree`, `sideCode`, `BSetupCert` | DEFINED |
| §4 Phase 1: neighbour IDs | `labWidth`, `nbrCode`, `BDiscoveryCert` | DEFINED |
| §4 Phase 2 (replaced by the convoy) | `bflyPairs`, `BCountingCert` | DEFINED |
| §4 Phase 2: `B(a) = Σ_b C(N(a,b),2)` on labels | `BflyPairFormula` | DEFINED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

/-- Time budget of a phase: `C·(n·log₂ n + D) + C` rounds, for the constant `C` and the instance `w` with `n` nodes and diameter bound `D`. -/
def budget (w : GraphAgentInstance) (C : ℕ) : ℕ := C * (w.n * Nat.log2 w.n + w.D) + C

/-- `par` and `side` describe a rooted spanning tree on the homes of the `k` agents: there is a depth function whose parity is the side bit, exactly the root has no parent port and depth 0, and every other agent's parent port is a valid port at its home leading to the home of an agent one level shallower. There is exactly one root. -/
def SideTree (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) : Prop :=
  (∃ depth : Fin k → ℕ, ∀ i, side i = decide (depth i % 2 = 1) ∧
    (par i = none ↔ depth i = 0) ∧
    ∀ q, par i = some q → q.val < w.G.degree (home i) ∧
      ∃ j, home j = w.G.nbr (home i) q ∧ depth i = depth j + 1) ∧
  ∃! i, par i = none

/-- Encodes an agent's parent port (`0` for none, `q + 1` for port `q`) and side bit (`1` or `0`) as one natural number, by `Nat.pair`. -/
def sideCode {D : ℕ} (par : Option (Fin D)) (side : Bool) : ℕ :=
  Nat.pair (match par with
    | none => 0
    | some q => q.val + 1) (if side then 1 else 0)

/-- Bit width used to pack the label set `s`: one more than the largest `Nat.size` of its elements (so `1` for the empty set). -/
def labWidth (s : Finset ℕ) : ℕ := s.sup Nat.size + 1

/-- Encodes a set of neighbour labels as the pair of its width `labWidth s` and the labels packed at that width (`packLabels`). -/
def nbrCode (s : Finset ℕ) : ℕ := Nat.pair (labWidth s) (packLabels (labWidth s) s)

def bflyPairs (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n) (lab : Fin k → ℕ)
    (i : Fin k) : ℕ :=
  ∑ j ∈ Finset.univ.erase i,
    ((neighbourLabels w home lab i ∩ neighbourLabels w home lab j).card).choose 2

def BflyPairFormula : Prop :=
  ∀ (w : GraphAgentInstance) (k : ℕ) (home : Fin k → Fin w.n) (lab : Fin k → ℕ),
    Function.Bijective home → Function.Injective lab →
    (letI := w.hAdj; MobilityMatters.Graphs.IsBipartiteTopology w.H) →
    ∀ i, bflyPairs w home lab i = (letI := w.hAdj; Specs.butterfliesAt w.H (home i))

def BSetupCert (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ) : Prop :=
  ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule w k), 2 ≤ w.n →
    Function.Bijective (R.pos 0) →
    (∀ i, R.lt 0 i = phaseLight w.D 0 (some (R.lab i))) →
    Bounded R C ∧
    ∃ r ≤ budget w C, ∃ (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool),
      SideTree w (R.pos 0) par side ∧
      (∀ i, R.pos r i = R.pos 0 i) ∧
      (∀ t < r, ∀ i, ready w.D (R.lt t i) = none) ∧
      (∀ i, ready w.D (R.lt r i) = some (sideCode (par i) (side i)))

def BDiscoveryCert (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ) : Prop :=
  ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule w k)
      (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool), 2 ≤ w.n →
    (letI := w.hAdj; MobilityMatters.Graphs.IsBipartiteTopology w.H) →
    Function.Bijective (R.pos 0) → SideTree w (R.pos 0) par side →
    (∀ i, R.lt 0 i = phaseLight w.D (sideCode (par i) (side i)) (some (R.lab i))) →
    Bounded R C ∧
    ∃ r ≤ budget w C,
      (∀ i, R.pos r i = R.pos 0 i) ∧
      (∀ t < r, ∀ i, ready w.D (R.lt t i) = none) ∧
      (∀ i, ready w.D (R.lt r i) = some (Nat.pair (sideCode (par i) (side i))
        (nbrCode (neighbourLabels w (R.pos 0) R.lab i))))

def BCountingCert (rule : TRule 1) (out : ∀ D, TMem 1 D → Option ℕ) (C : ℕ) : Prop :=
  ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule w k)
      (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool), 2 ≤ w.n →
    Function.Bijective (R.pos 0) → SideTree w (R.pos 0) par side →
    (∀ i, R.lt 0 i = phaseLight w.D (Nat.pair (sideCode (par i) (side i))
      (nbrCode (neighbourLabels w (R.pos 0) R.lab i))) (some (R.lab i))) →
    Bounded R C ∧
    ∃ r ≤ budget w C, ∀ i, R.pos r i = R.pos 0 i ∧
      out w.D (R.lt r i) = some (bflyPairs w (R.pos 0) R.lab i)

theorem budget_add (w : GraphAgentInstance) (C₁ C₂ : ℕ) :
    budget w C₁ + budget w C₂ = budget w (C₁ + C₂) := by
  unfold budget; ring

/-- Decoding a neighbour code: its first component is the width, its second the packed list. -/
theorem nbrCode_unpair (s : Finset ℕ) :
    Nat.unpair (nbrCode s) = (labWidth s, packLabels (labWidth s) s) := by
  unfold nbrCode; exact Nat.unpair_pair _ _

/-- The width of a neighbour code is positive. -/
theorem labWidth_pos (s : Finset ℕ) : 0 < labWidth s := Nat.succ_pos _

/-- Every label of the set fits strictly inside the width. -/
theorem size_lt_labWidth {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : Nat.size x < labWidth s :=
  Nat.lt_succ_of_le (Finset.le_sup (f := Nat.size) hx)

/-- Every label of the set is below `2 ^ labWidth s`. -/
theorem lt_two_pow_labWidth {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : x < 2 ^ labWidth s :=
  lt_of_lt_of_le (Nat.lt_size_self x)
    (Nat.pow_le_pow_right (by norm_num) (size_lt_labWidth hx).le)

/-- The sides are decoded from a side code. -/
theorem sideCode_unpair {D : ℕ} (par : Option (Fin D)) (side : Bool) :
    (Nat.unpair (sideCode par side)).2 = if side then 1 else 0 := by
  unfold sideCode; rw [Nat.unpair_pair]

/-- **The pair formula holds** (from `ButterflySpec.butterfliesAt_eq_sum_choose`). -/
theorem bflyPairFormula : BflyPairFormula := by
  intro w k home lab hbij hinj hbip i
  let _ := w.hAdj
  rw [ButterflySpec.butterfliesAt_eq_sum_choose w.H hbip (home i), bflyPairs]
  let e := Equiv.ofBijective home hbij
  have hcard : ∀ j, (neighbourLabels w home lab i ∩ neighbourLabels w home lab j).card =
      (w.H.neighborFinset (home i) ∩ w.H.neighborFinset (home j)).card := by
    intro j
    rw [neighbourLabels, neighbourLabels, ← Finset.image_inter_of_injOn _ _
      (hinj.injOn), Finset.card_image_of_injective _ hinj,
      ← Finset.card_image_of_injective _ hbij.1]
    congr 1
    ext v
    obtain ⟨m, rfl⟩ := hbij.2 v
    simp [homeNeighbours, Finset.mem_image, hbij.1.eq_iff]
  simp_rw [hcard]
  refine Finset.sum_nbij home (fun j hj => ?_) (fun a _ b _ h => hbij.1 h) (fun v hv => ?_)
    (fun _ _ => rfl)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact fun h => hj (hbij.1 h)
  · obtain ⟨m, rfl⟩ := hbij.2 v
    simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_image, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and] at hv ⊢
    exact ⟨m, fun h => hv (h ▸ rfl), rfl⟩

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases
