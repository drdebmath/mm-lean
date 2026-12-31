module

public import MobilityMatters.Assemble.GraphAgentsFacts
public import MobilityMatters.Survey.Dispersion.Models.Rooted
public import MobilityMatters.Techniques.GraphInstances.RingInstance
public import MobilityMatters.Techniques.GraphInstances.RingRunFacts

@[expose] public section

/-!
# Lemmas of `RingTimeLower.lean` used by other proof files

Moved on 13 Nov 2026 from `MobilityMatters/Survey/Dispersion/RingTimeLower.lean`, verbatim and in the same namespaces (the full
names are unchanged), so that a proof file that needs only these lemmas need not import
the whole file (`scripts/move_lemmas.py`).

The ring port graph and instance (`ringPG`, `ringInst`) moved on 18 Dec 2026 to
`Techniques/GraphInstances/RingInstance.lean` (hub task 4674, same names).  The proof of
`run_pos_near` moved on 18 Dec 2026 to `Techniques/GraphInstances/RingRunFacts.lean`
(`run_pos_near_parts`, for every parts record; hub task 4677); `run_pos_near` keeps its name and
statement here, as its instance at `partsOf axes familyGoal` (`partsOf` cannot enter the technique
layer: `ComposeFacts` imports every family's goal).
-/

namespace MobilityMatters.Survey.Dispersion.RingTimeLower

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open Fin.CommRing

/-- The ring instance is well formed for every variant with `count = k-le-n`, unique
labels, no faults, an arbitrary or rooted start, an arbitrary or ring topology and any
team. -/
theorem ringInst_ok (axes : GraphAgentAxes) (m k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ m + 3)
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique) (_hf : axes.faults = .none)
    (hin : axes.initial = .arbitrary ∨ axes.initial = .rooted)
    (ht : axes.topology = .arbitrary ∨ axes.topology = .ring)
    (hteam : axes.team = .any)
    (hnode : axes.nodeIds = .anonymous := by rfl) : (partsOf axes familyGoal).instanceOk axes (ringInst m k hk) := by
  have hconn : (SimpleGraph.cycleGraph (m + 3)).Connected :=
    SimpleGraph.cycleGraph_connected (n := m + 2)
  dsimp only [Parts.instanceOk, partsOf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, graphSizeOf_ok_all axes.graphSize _, by rw [hnode]; rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · rw [hc]; exact ⟨hk, hkn⟩
  · rw [hi]
    intro a b hab
    exact Fin.val_injective hab
  · intro i; exact i.isLt
  · refine ⟨hk, le_rfl, fun _ => rfl⟩
  · rcases hin with h | h <;> rw [h]
    · trivial
    · intro a b; rfl
  · rcases ht with h | h <;> rw [h]
    · exact hconn
    · refine ⟨hconn, ?_⟩
      intro v
      exact SimpleGraph.cycleGraph_degree_three_le
  · intro _; exact hconn
  · intro _ u v huv; exact huv.symm
  · rw [hteam]; exact hk

/-- After `t` synchronous rounds from node `0`, every agent is at `j mod n` with `|j| ≤ t`. -/
theorem run_pos_near (axes : GraphAgentAxes) (p : GraphAgentProgram) (m k : ℕ)
    (hk : 1 ≤ k) (h : p.agents = (ringInst m k hk).team) (t : ℕ) (i : Fin p.agents) :
    ∃ j : ℤ, |j| ≤ t ∧
      (graphAgentRun (ringInst m k hk) p ((partsOf axes familyGoal).initialConf (ringInst m k hk) p h) t i).1.1 =
        ((j : ℤ) : Fin (m + 3)) :=
  run_pos_near_parts (partsOf axes familyGoal) p m k hk h t i

/-- Dispersed agents on the ring after `r` rounds: `k ≤ 2r + 1`. -/
theorem card_le_of_dispersed (axes : GraphAgentAxes) (p : GraphAgentProgram) (m k : ℕ)
    (hk : 1 ≤ k) (h : p.agents = (ringInst m k hk).team) (r : ℕ)
    (hdist : ∀ a b : Fin p.agents, a ≠ b →
      (graphAgentRun (ringInst m k hk) p ((partsOf axes familyGoal).initialConf (ringInst m k hk) p h) r a).1.1 ≠
      (graphAgentRun (ringInst m k hk) p ((partsOf axes familyGoal).initialConf (ringInst m k hk) p h) r b).1.1) :
    k ≤ 2 * r + 1 := by
  let pos : Fin p.agents → Fin (m + 3) := fun i => (graphAgentRun (ringInst m k hk) p
    ((partsOf axes familyGoal).initialConf (ringInst m k hk) p h) r i).1.1
  let S : Finset (Fin (m + 3)) :=
    (Finset.Icc (-(r : ℤ)) r).image (fun j : ℤ => ((j : ℤ) : Fin (m + 3)))
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin p.agents)), pos i ∈ S := by
    intro i _
    obtain ⟨j, hj, hpos⟩ := run_pos_near axes p m k hk h r i
    refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hpos.symm⟩
    · have := neg_abs_le j; linarith
    · have := le_abs_self j; linarith
  have hinj : Set.InjOn pos (Finset.univ : Finset (Fin p.agents)) := by
    intro a _ b _ hab
    by_contra hne
    exact hdist a b hne hab
  have h1 := Finset.card_le_card_of_injOn pos hmaps hinj
  have h2 : S.card ≤ (Finset.Icc (-(r : ℤ)) r).card := Finset.card_image_le
  rw [Int.card_Icc] at h2
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have hk' : p.agents = k := h
  have : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  omega

end MobilityMatters.Survey.Dispersion.RingTimeLower
