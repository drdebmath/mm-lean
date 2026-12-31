module

public import MobilityMatters.Graphs.AgentsRound
public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The port graph the engine actually runs on (engine repair of hub task 2389)

Since the engine finding of 4 Dec 2026, `agentSystem` (and its labelled variants) moves an agent
that leaves through a port `p` with `p.val ≥ degree v` nowhere, and shows the port itself as the
arrival port there:

```
arrival := fun p => if p.val < G.degree (c i).1 then G.rev (c i).1 p else p
| .leave p => if p.val < G.degree (c i).1 then G.nbr (c i).1 p else (c i).1
```

`maskG G` is the port graph with these `nbr` and `rev`: same degrees, same edges at every valid
port, and the invalid ports are loops reversed to themselves. It is a `PortGraph` in its own
right, so an abstract run stated over an arbitrary port graph can be instantiated with `maskG w.G`,
and the engine steps match it definitionally.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.EngineMask

open MobilityMatters.Graphs.AgentsRound

/-- The port graph `G` with the invalid ports masked as the engine masks them. -/
def maskG {V : Type*} {D : ℕ} (G : PortGraph V D) : PortGraph V D where
  degree := G.degree
  degree_le := G.degree_le
  nbr := fun v p => if p.val < G.degree v then G.nbr v p else v
  nbr_inj := fun v p q hp hq hpq => by
    simp only [hp, hq, if_true]
    exact G.nbr_inj v p q hp hq hpq
  rev := fun v p => if p.val < G.degree v then G.rev v p else p
  rev_valid := fun v p hp => by
    simp only [hp, if_true]
    exact G.rev_valid v p hp
  rev_spec := fun v p hp => by
    have h := G.rev_valid v p hp
    simp only [hp, h, if_true]
    exact G.rev_spec v p hp

@[simp] theorem maskG_degree {V : Type*} {D : ℕ} (G : PortGraph V D) (v : V) :
    (maskG G).degree v = G.degree v := rfl

theorem maskG_nbr {V : Type*} {D : ℕ} (G : PortGraph V D) (v : V) (p : Fin D)
    (hp : p.val < G.degree v) : (maskG G).nbr v p = G.nbr v p := by
  simp [maskG, hp]

theorem maskG_rev {V : Type*} {D : ℕ} (G : PortGraph V D) (v : V) (p : Fin D)
    (hp : p.val < G.degree v) : (maskG G).rev v p = G.rev v p := by
  simp [maskG, hp]

open MobilityMatters.Assemble.GraphAgents in
/-- The instance `w` with its port graph masked (`maskG w.G`): every other field, the underlying
graph `H` included, is that of `w`. -/
abbrev maskInst (w : GraphAgentInstance) : GraphAgentInstance :=
  { w with
    G := maskG w.G
    compat := fun u v => by
      rw [w.compat u v]
      constructor
      · rintro ⟨p, hp, h⟩
        exact ⟨p, hp, by rw [maskG_nbr w.G u p hp]; exact h⟩
      · rintro ⟨p, hp, h⟩
        exact ⟨p, hp, by rw [← maskG_nbr w.G u p hp]; exact h⟩ }

end MobilityMatters.Survey.Dispersion.EngineMask
