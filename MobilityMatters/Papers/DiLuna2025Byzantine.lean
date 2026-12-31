module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

/-!
# Exploring dangerous graphs with Byzantine companions (Di Luna et al.)

Giuseppe Antonio Di Luna, Paola Flocchini, Debasish Pattanayak, Giuseppe Prencipe,
Francesco Piselli, and Nicola Santoro, *Exploring Dangerous Graphs with Byzantine
Companions*, 2025 IEEE 45th International Conference on Distributed Computing Systems
(ICDCS), pp. 352–363, DOI: 10.1109/ICDCS63083.2025.00042.

This file formalises the quorum counting used by the Cascading Cautious Probe technique in
Section III (p. 355): among `2f + 1` probing agents when at most `f` are Byzantine, at least
`f + 1` are good; any return quorum of size `f + 1` therefore includes a good agent. The
network executions, Byzantine messages, and the algorithms' correctness and complexity
proofs are not formalised.

## Model

The paper studies synchronous rounds on anonymous, locally port-labelled graphs. A team of
`k` uniquely identified agents starts at a common homebase; at most `f` are Byzantine and may
collude with the black hole. They may communicate locally when co-located or use authenticated
whiteboards. A black hole destroys good agents that enter it but leaves no trace. A successful
search leaves at least one good agent alive, and all surviving good agents know all links
incident to the black hole. The declarations below isolate only finite agent sets and the
Byzantine bound needed for the quorum step.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| CCP quorum argument, Section III-B, p. 355: a group of `2f + 1` contains at least `f + 1` good agents | `probe_has_good_quorum` | PROVED |
| CCP classification, Section III-B, p. 355: `f + 1` returned agents include a good agent | `return_quorum_has_good_agent` | PROVED |
| Theorems 1–6: team-size lower bounds, algorithms, and round complexities | — | STATED ONLY |

No gap or error in the paper is claimed.
-/

namespace MobilityMatters.Papers.DiLuna2025Byzantine

variable {Agent : Type*} [DecidableEq Agent]

/-- A return quorum of size `f + 1` cannot consist only of at most `f` Byzantine agents. -/
theorem return_quorum_has_good_agent (faulty returned : Finset Agent) (f : ℕ)
    (hfaulty : faulty.card ≤ f) (hquorum : f + 1 ≤ returned.card) :
    ∃ a ∈ returned, a ∉ faulty := by
  by_contra h
  have hsub : returned ⊆ faulty := by
    intro a ha
    by_contra hgood
    exact h ⟨a, ha, hgood⟩
  have hcard := Finset.card_le_card hsub
  omega

/-- A probe group of `2f + 1` agents contains at least `f + 1` good agents when at most
`f` agents are Byzantine. -/
theorem probe_has_good_quorum [Fintype Agent] (faulty : Finset Agent) (f : ℕ)
    (hbound : faulty.card ≤ f) (hsize : Fintype.card Agent = 2 * f + 1) :
    f + 1 ≤ (Finset.univ \ faulty).card := by
  have hdecomp := Finset.card_sdiff_add_card_eq_card (s := faulty) (t := Finset.univ)
    (Finset.subset_univ faulty)
  rw [Finset.card_univ, hsize] at hdecomp
  omega

end MobilityMatters.Papers.DiLuna2025Byzantine
