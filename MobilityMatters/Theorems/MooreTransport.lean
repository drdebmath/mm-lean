module

public import MobilityMatters.Theorems.ExplorationKnownN

@[expose] public section

/-!
# Transport of Moore-agent executions along port-preserving graph isomorphisms

The graph and execution are those of `Theorems.ExplorationKnownN`. An isomorphism here
preserves the numerical ports, including the port seen on arrival. It therefore preserves
every observation of the same deterministic agent. These are operational support lemmas,
not a lower bound or a new graph-exploration model.
-/

namespace MobilityMatters.Graphs.MooreTransport

open MobilityMatters.Theorems.ExplorationKnownN Classical

variable {n m : ℕ} {S : Type}

/-- A node renaming which preserves degrees and both ends' port numbers. -/
structure PortIso (G : PortGraph n) (H : PortGraph m) where
  nodes : Fin n ≃ Fin m
  degree : ∀ v, H.deg (nodes v) = G.deg v
  ports : ∀ v p, H.port (nodes v) p =
    (G.port v p).map (fun wq => (nodes wq.1, wq.2))

variable {G : PortGraph n} {H : PortGraph m}

/-- The inverse renaming also preserves the complete port observation. -/
theorem port_inverse (e : PortIso G H) (w : Fin m) (p : ℕ) :
    G.port (e.nodes.symm w) p =
      (H.port w p).map (fun vq => (e.nodes.symm vq.1, vq.2)) := by
  have hp := e.ports (e.nodes.symm w) p
  simp only [Equiv.apply_symm_apply] at hp
  rw [hp, Option.map_map]
  cases hg : G.port (e.nodes.symm w) p with
  | none => rfl
  | some vq => simp

/-- The inverse port-preserving isomorphism. -/
def PortIso.symm (e : PortIso G H) : PortIso H G where
  nodes := e.nodes.symm
  degree w := by simpa using (e.degree (e.nodes.symm w)).symm
  ports := port_inverse e

/-- Port-preserving node renaming preserves and reflects adjacency. -/
theorem adjacency_iff (e : PortIso G H) (v w : Fin n) :
    G.Adjacent v w ↔ H.Adjacent (e.nodes v) (e.nodes w) := by
  constructor
  · rintro ⟨p, q, hp⟩
    exact ⟨p, q, by rw [e.ports, hp]; rfl⟩
  · rintro ⟨p, q, hp⟩
    refine ⟨p, q, ?_⟩
    have hi := port_inverse e (e.nodes v) p
    simpa [hp] using hi

/-- Renaming nodes commutes with one actual transition, including halt and invalid ports. -/
theorem step_transport (e : PortIso G H) (A : MooreAgent S) (c : Fin n × S) :
    A.step H (e.nodes c.1, c.2) =
      (e.nodes (A.step G c).1, (A.step G c).2) := by
  rcases c with ⟨v, s⟩
  by_cases hh : A.halt s = true
  · simp [MooreAgent.step, hh]
  · have hf : A.halt s = false := bool_ne_true_eq_false hh
    rw [MooreAgent.step, MooreAgent.step, hf, e.ports]
    cases hp : G.port v (A.lambda s) with
    | none => simp
    | some wq => simp [e.degree]

/-- Every configuration of an operational run is transported by the isomorphism. -/
theorem run_transport (e : PortIso G H) (A : MooreAgent S) (v : Fin n) (t : ℕ) :
    A.run H (e.nodes v) t = (e.nodes (A.run G v t).1, (A.run G v t).2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change A.step H (A.run H (e.nodes v) t) = _
      rw [ih, step_transport]
      rfl

/-- The visited node at each time is renamed by the isomorphism. -/
theorem position_transport (e : PortIso G H) (A : MooreAgent S) (v : Fin n) (t : ℕ) :
    A.pos H (e.nodes v) t = e.nodes (A.pos G v t) := by
  simp only [MooreAgent.pos, run_transport]

/-- Internal states are unchanged, because all port observations are unchanged. -/
theorem state_transport (e : PortIso G H) (A : MooreAgent S) (v : Fin n) (t : ℕ) :
    A.st H (e.nodes v) t = A.st G v t := by
  simp only [MooreAgent.st, run_transport]

/-- The halting observation is preserved at every time. -/
theorem halt_transport (e : PortIso G H) (A : MooreAgent S) (v : Fin n) (t : ℕ) :
    A.halt (A.st H (e.nodes v) t) = A.halt (A.st G v t) := by
  rw [state_transport]

/-- The same agent explores with stop precisely when it does on the renamed graph. -/
theorem explores_transport (e : PortIso G H) (A : MooreAgent S) :
    ExploresWithStop A G ↔ ExploresWithStop A H := by
  constructor
  · intro h w
    obtain ⟨t, hh, hc⟩ := h (e.nodes.symm w)
    refine ⟨t, ?_, ?_⟩
    · simpa using (halt_transport e A (e.nodes.symm w) t).trans hh
    · intro z
      obtain ⟨s, hs, hp⟩ := hc (e.nodes.symm z)
      refine ⟨s, hs, ?_⟩
      simpa using (position_transport e A (e.nodes.symm w) s).trans (congrArg e.nodes hp)
  · intro h v
    obtain ⟨t, hh, hc⟩ := h (e.nodes v)
    refine ⟨t, (halt_transport e A v t).symm.trans hh, ?_⟩
    intro z
    obtain ⟨s, hs, hp⟩ := hc (e.nodes z)
    refine ⟨s, hs, e.nodes.injective ?_⟩
    exact (position_transport e A v s).symm.trans hp

/-- The finite visited prefix on the renamed graph is the image of the original prefix. -/
theorem visited_prefix_image (e : PortIso G H) (A : MooreAgent S) (v : Fin n) (T : ℕ) :
    (Finset.range (T + 1)).image (A.pos H (e.nodes v)) =
      ((Finset.range (T + 1)).image (A.pos G v)).image e.nodes := by
  rw [Finset.image_image]
  congr 1
  funext t
  exact position_transport e A v t

/-- The number of distinct nodes visited through a fixed time is preserved. -/
theorem visited_prefix_card (e : PortIso G H) (A : MooreAgent S) (v : Fin n) (T : ℕ) :
    ((Finset.range (T + 1)).image (A.pos H (e.nodes v))).card =
      ((Finset.range (T + 1)).image (A.pos G v)).card := by
  rw [visited_prefix_image, Finset.card_image_of_injective _ e.nodes.injective]

/-- If a run halts, its least halting time is preserved by node renaming. -/
theorem first_halt_transport (e : PortIso G H) (A : MooreAgent S) (v : Fin n)
    (h : ∃ t, A.halt (A.st G v t) = true) :
    Nat.find h = Nat.find (show ∃ t, A.halt (A.st H (e.nodes v) t) = true from
      by obtain ⟨t, ht⟩ := h; exact ⟨t, (halt_transport e A v t).trans ht⟩) := by
  let hH : ∃ t, A.halt (A.st H (e.nodes v) t) = true := by
    obtain ⟨t, ht⟩ := h
    exact ⟨t, (halt_transport e A v t).trans ht⟩
  change Nat.find h = Nat.find hH
  apply le_antisymm
  · apply Nat.find_min' h
    exact (halt_transport e A v (Nat.find hH)).symm.trans (Nat.find_spec hH)
  · apply Nat.find_min' hH
    exact (halt_transport e A v (Nat.find h)).trans (Nat.find_spec h)

end MobilityMatters.Graphs.MooreTransport
