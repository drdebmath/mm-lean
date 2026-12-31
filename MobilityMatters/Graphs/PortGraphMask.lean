module

public import MobilityMatters.Graphs.AgentsRound

@[expose] public section

/-!
# The masked port graph

`PortGraph.mask G` is the port graph the agent engine (`agentSystem` and its variants, engine
repair of 4 Dec 2026) actually runs on: same degrees and same edges at every valid port; an invalid
port (`p.val ≥ degree v`) is a loop (`nbr v p = v`) reversed to itself (`rev v p = p`).

| source | Lean name | status |
|---|---|---|
| engine ruling of 4 Dec 2026 | `PortGraph.mask`, `mask_degree`, `mask_nbr`, `mask_rev` | DEFINED / PROVED |
| #5877 follow-up (21 Dec 2026) | `mask_adj_iff` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Graphs.AgentsRound

namespace PortGraph

/-- `G` with the invalid ports masked as loops reversed to themselves. -/
def mask {V : Type*} {D : ℕ} (G : PortGraph V D) : PortGraph V D where
  degree := G.degree
  degree_le := G.degree_le
  nbr := fun v p => if p.val < G.degree v then G.nbr v p else v
  nbr_inj := fun v p q hp hq hpq => by
    simp only [hp, hq, ite_true] at hpq ⊢
    exact G.nbr_inj v p q hp hq hpq
  rev := fun v p => if p.val < G.degree v then G.rev v p else p
  rev_valid := fun v p hp => by
    simp only [hp, ite_true]
    exact G.rev_valid v p hp
  rev_spec := fun v p hp => by
    have h := G.rev_valid v p hp
    simp only [hp, h, ite_true]
    exact G.rev_spec v p hp

@[simp] theorem mask_degree {V : Type*} {D : ℕ} (G : PortGraph V D) (v : V) :
    (mask G).degree v = G.degree v := rfl

theorem mask_nbr {V : Type*} {D : ℕ} (G : PortGraph V D) (v : V) (p : Fin D)
    (hp : p.val < G.degree v) : (mask G).nbr v p = G.nbr v p := by
  simp [mask, hp]

theorem mask_rev {V : Type*} {D : ℕ} (G : PortGraph V D) (v : V) (p : Fin D)
    (hp : p.val < G.degree v) : (mask G).rev v p = G.rev v p := by
  simp [mask, hp]

/-- Adjacency over the masked graph is adjacency over `G`: a port `p` of `v` below the degree leads to `u` in `mask G` exactly when it does in `G`. -/
theorem mask_adj_iff {V : Type*} {D : ℕ} (G : PortGraph V D) (v u : V) :
    (∃ p : Fin D, p.val < (mask G).degree v ∧ (mask G).nbr v p = u) ↔
      ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = u :=
  ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, (mask_nbr G v p hp).symm.trans h⟩,
   fun ⟨p, hp, h⟩ => ⟨p, hp, (mask_nbr G v p hp).trans h⟩⟩

end PortGraph

end MobilityMatters.Graphs.AgentsRound
