module

public import MobilityMatters.Papers.IgnoranceRInvariants
public import MobilityMatters.Papers.BlackHoleIgnoranceSafety

@[expose] public section

/-!
# Ignorance-R: at most `deg(b)` agents die (`proof/bhs-ignorance-repair.md`, §4.2)

A dead agent is on the first half of a cautious step, through its pending port, which leads to
the black hole; two agents never have the same pending port (`GInv.pendUniq`).  So the dead
agents inject into the ports of `b` (`dead_charge_injective`), and a team of more than
`deg(b)` agents always has a survivor (`survivor`).
-/

namespace MobilityMatters.Papers.IgnoranceR

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open Classical

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V}
variable {c : Config V (RState D) (RBoard D) D k}

/-- **A dead agent** was on the first half of a cautious step from the node where it stands,
through a port that leads to `b`. -/
lemma Inv.dead_info (hI : Inv G b h c) {i : Fin k} (hd : c.status i = .dead) :
    (c.state i).mode = .OUT ∧ ∃ p : Fin D, (c.state i).p = some p ∧
      follow (net G) h (c.state i).fwd = some (c.pos i) ∧ p.val < G.degree (c.pos i) ∧
      G.nbr (c.pos i) p = b := by
  have hA := hI.ag i
  rw [hd] at hA
  cases hmode : (c.state i).mode <;> simp only [AgOK, hmode] at hA
  · simp at hA
  · rcases hA.2 with ⟨h1, -⟩ | ⟨q, h1, -⟩ <;> cases h1
  · simp at hA
  · obtain ⟨-, p, u, hp, hf, hpu, hst⟩ := hA
    rcases hst with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, hpos, hb⟩
    · cases h1
    · cases h1
    · exact ⟨rfl, p, hp, hpos ▸ hf, hpos ▸ hpu, hpos ▸ hb⟩
  · obtain ⟨-, p, u, -, -, -, -, -, hst⟩ := hA
    rcases hst with ⟨h1, -⟩ | ⟨h1, -⟩ <;> cases h1
  · obtain ⟨-, p, u, -, -, -, -, -, -, hst⟩ := hA
    rcases hst with ⟨h1, -⟩ | ⟨h1, -⟩ <;> cases h1
  · obtain ⟨-, p, u, -, -, -, -, -, -, hw⟩ := hA
    rcases hw with ⟨h1, -⟩ | ⟨q, h1, -⟩ <;> cases h1
  · rcases hA.2 with ⟨h1, -⟩ | ⟨q, h1, -⟩ <;> cases h1
  · obtain ⟨-, u, -, -, hw⟩ := hA
    rcases hw with ⟨h1, -⟩ | ⟨q, h1, -⟩ <;> cases h1

/-- The port of the black hole through which a dead agent died. -/
noncomputable def deadCharge (hI : Inv G b h c) (i : {i : Fin k // c.status i = .dead}) :
    Fin (G.degree b) :=
  let hx := (hI.dead_info i.2).2
  ⟨(G.rev (c.pos i.1) (Classical.choose hx)).val, by
    obtain ⟨-, -, hpd, hb⟩ := Classical.choose_spec hx
    have := G.rev_valid _ _ hpd
    rwa [hb] at this⟩

/-- **Two dead agents died through two different ports of the black hole.** -/
lemma dead_charge_injective (hI : Inv G b h c) : Function.Injective (deadCharge hI) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  simp only [deadCharge, Fin.mk.injEq] at hij
  obtain ⟨hpi, hfi, hdi, hbi⟩ := Classical.choose_spec (hI.dead_info hi).2
  obtain ⟨hpj, hfj, hdj, hbj⟩ := Classical.choose_spec (hI.dead_info hj).2
  generalize Classical.choose (hI.dead_info hi).2 = pi at *
  generalize Classical.choose (hI.dead_info hj).2 = pj at *
  have hrev : G.rev (c.pos i) pi = G.rev (c.pos j) pj := Fin.ext hij
  -- the far ends agree: both nodes are the neighbour of `b` through the same port
  have hpos : c.pos i = c.pos j := by
    have h1 := G.rev_spec _ _ hdi
    have h2 := G.rev_spec _ _ hdj
    rw [hbi] at h1; rw [hbj] at h2
    rw [← h1, ← h2, hrev]
  have hp : pi = pj := by
    by_contra hne
    have := G.nbr_inj (c.pos i) pi pj hdi (hpos ▸ hdj) hne
    rw [hbi, hpos, hbj] at this
    exact this rfl
  by_contra hne
  have hne' : i ≠ j := fun h' => hne (Subtype.ext h')
  refine hI.g.pendUniq i j hne' (by rw [(hI.dead_info hi).1]; trivial)
    (by rw [(hI.dead_info hj).1]; trivial) ?_ ?_
  · rw [hfi, hfj, hpos]
  · rw [hpi, hpj, hp]

/-- **Safety**: a team of more than `deg(b)` agents always has a survivor. -/
theorem Inv.survivor (hI : Inv G b h c) (hk : G.degree b < k) : ∃ i, Alive c i :=
  BlackHoleIgnoranceSafety.survivor_of_injective_dead_charge c hk (deadCharge hI)
    (dead_charge_injective hI)

/-- **Safety along a run.** -/
theorem survivor_run [Fintype V] {n : ℕ} (hn : n = Fintype.card V) (hhb : h ≠ b)
    (hk : G.degree b < k) (σ : ℕ → Fin k × Bool) (t : ℕ) :
    ∃ i, Alive (run (net G) b h (ignoranceR n D) σ t) i :=
  (inv_run hn hhb σ t).survivor hk

end MobilityMatters.Papers.IgnoranceR
