module

public import MobilityMatters.Survey.BfsAgents.Dispersed.Phases

@[expose] public section

/-!
# bfs-agents / dispersed: shared `BfsPortsAt` helper (cleanup of #6613)

| source | Lean name | status |
|---|---|---|
| frozen-round facts give `BfsPortsAt` (used by `dba_ports`, `lw_ports`) | `dup_bfs_ports` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- **`BfsPortsAt` from the facts of a frozen round**: agents on their start nodes, level `1`
exactly at the leader, parent ports of the others valid and recorded in `parent`. Shared by `dba_ports` and `lw_ports`. -/
theorem dup_bfs_ports {w : GraphAgentInstance} (pos : Fin w.team → Fin w.n)
    (out : Fin w.team → Option MobilityMatters.Assemble.GraphAgents.BFSOutput)
    (lev par : Fin w.team → ℕ) (i0 : Fin w.team) (r : Fin w.n)
    (parent : Fin w.n → Option (Fin w.n)) (ag : Fin w.n → Fin w.team)
    (hpos : ∀ i, pos i = w.start i) (hinj : Function.Injective w.start)
    (hag : ∀ v, w.start (ag v) = v) (hr : w.start i0 = r)
    (hout : ∀ i, out i = some (MobilityMatters.Assemble.GraphAgents.BFSOutput.mk
      (if lev i = 1 then 1 else 0) (if lev i = 1 then none else some (par i)) ∅))
    (hlev : ∀ i, lev i = 1 ↔ i = i0)
    (hpar : ∀ i, i ≠ i0 → ∃ p : Fin w.D, p.val = par i ∧ p.val < w.G.degree (w.start i) ∧
      parent (w.start i) = some (w.G.nbr (w.start i) p))
    (hpr : parent r = none) :
    BfsPortsAt w pos out r parent := by
  unfold BfsPortsAt
  refine ⟨⟨i0, by rw [hpos, hr]⟩, fun i => ?_, fun i b hb q hq => ?_, fun i b hb q hq => ?_,
    fun v u hvu => ?_⟩
  · rw [hpos, hout]
    constructor
    · rintro ⟨b, hb, hb0⟩
      obtain rfl := Option.some.inj hb
      by_cases h1 : lev i = 1
      · rw [(hlev i).1 h1]
        exact hr
      · simp [h1] at hb0
    · intro hir
      have h1 : lev i = 1 := (hlev i).2 (hinj (hir.trans hr.symm))
      refine ⟨_, rfl, ?_⟩
      simp [h1]
  · rw [hout] at hb
    obtain rfl := Option.some.inj hb
    rw [hpos]
    by_cases h1 : lev i = 1
    · simp [h1] at hq
    · simp [h1] at hq
      obtain ⟨p, hpv, hdeg, hpe⟩ := hpar i (fun h => h1 ((hlev i).2 h))
      exact ⟨p, hpv.trans hq, hdeg, hpe⟩
  · rw [hout] at hb
    obtain rfl := Option.some.inj hb
    simp at hq
  · have hvr : v ≠ r := by
      intro h
      rw [h, hpr] at hvu
      cases hvu
    have hiv := hag v
    have hi : ag v ≠ i0 := fun h => hvr (by rw [← hiv, h, hr])
    have h1 : ¬ lev (ag v) = 1 := fun h => hi ((hlev _).1 h)
    obtain ⟨p, hpv, hdeg, hpe⟩ := hpar (ag v) hi
    rw [hiv] at hdeg hpe
    have hu : w.G.nbr v p = u := Option.some.inj (hpe.symm.trans hvu)
    refine ⟨ag v, _, hout (ag v), Or.inl ⟨by rw [hpos, hiv], p, hdeg, hu, ?_⟩⟩
    simp [h1, hpv]

end MobilityMatters.Survey.BfsAgents.DispersedAbs
