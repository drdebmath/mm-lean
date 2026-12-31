module

public import MobilityMatters.Variants.Rendezvous.Model
public import MobilityMatters.Papers.Dessmark2006Deterministic
public import MobilityMatters.Papers.TaShma2014Deterministic

@[expose] public section

/-!
# Labelled agents rendezvous on arbitrary finite graphs

The survey variant asks for two deterministic agents with distinct integer labels to meet on an
arbitrary finite connected undirected port-labelled graph. The agents start at arbitrary nodes
and at arbitrary times; they know their own label, learn the local degree and entry port, and
meet only when both occupy one node at one time. The generated model's recorded assumptions are
checked by `assumptions_match_survey`. The paper results below are stated in the explicit model
`Model.Algorithm` and `Model.Instance`; no bridge to the generated model is claimed.

| source (statement, page) | Lean name | status |
|---|---|---|
| Dessmark et al. 2006, Theorem 2.3, pp. 74–75 | `label_length_lower_bound_on_K2` | PROVED, in the paper model |
| Dessmark et al. 2006, Proposition 3.1, pp. 77–78 | `ring_start_distance_lower_bound` | PROVED, in the paper model on oriented rings |
| Dessmark et al. 2006, Theorem 4.4, pp. 94–95 | — | STATED ONLY; its regular-graph port-colouring construction is not formalised |
| Dessmark et al. 2006, Theorem 4.4 proof step | `solo_step_equal_on_matching_local_ports` | PROVED (local transition only) |
| Dessmark et al. 2006, Theorem 4.3, p. 93 | — | STATED ONLY; the general-graph upper-bound algorithm and proof are not formalised |
| Kowalski and Malinowski 2008, Theorem 4.1, p. 152 | — | STATED ONLY; the `Rendezvous` protocol and its analysis are not formalised |
| Ta-Shma and Zwick 2014, Theorem 2.3, §2.4 | — | STATED ONLY; the SUXS-based algorithm is not formalised |
| Dessmark et al. 2006, Theorem 2.1, pp. 73–74 | `Papers.Dessmark2006Deterministic.k2_optimal_cost` | PROVED on `K₂`; witnesses that the label lower bound is non-vacuous there |

The `Ω(log λ)` bound is proved only on the two-node graph, with simultaneous startup, and the
smaller numeric label has `⌊log₂ λ⌋ = m`; it is a lower bound in the paper's faithful model.
The ring statement is the weaker `Ω(n)` part of Proposition 3.1, not the survey's `Ω(n²)`
bound. Three approaches to Theorem 4.4 were checked: the ring lower bound gives only a linear
term; the `K₂` counting argument controls label length but not graph exploration; and the
regular-graph edge-swap proof needs a proper port-colouring construction. The third approach
yielded `solo_step_equal_on_matching_local_ports`, which proves that a route step is preserved
when local port data agrees. The proof still needs the regular-graph construction, the
light-node counting and a prefix argument showing that the swapped edges remain untraversed.
Thus Theorem 4.4 remains STATED ONLY, rather than being inferred from either weaker result.
The other named algorithms remain open in this module.

## Survey linkage (artifact audit, hub task 337, 21 Nov 2026)

Classification **(c) results in the paper model**; a bridge to the generated model is missing.
Records of `rendezvous/labelled`:

* `lower_bound/Dessmark2006Deterministic#94de9c…`, `Claims.rendezvous.obligation_lb_Dessmark2006Deterministic_labelled_3`
  (`Ω(log λ)`): `label_length_lower_bound_on_K2` proves its content on `K₂` in the paper model. The
  row itself is discharged over `paperK2Model assumptions_labelled` (not over `model_labelled`) by
  `Survey.Rendezvous.Proofs.lb_log_label_labelled_k2`, which uses
  `Papers.Dessmark2006Deterministic.theorem2_3_log_cost` directly, not this file.
* `lower_bound/Dessmark2006Deterministic#3544ab…`, `obligation_lb_Dessmark2006Deterministic_labelled_2`
  (`Ω(n²)`): `ring_start_distance_lower_bound` proves only the linear part, in the paper model;
  the row is not proved (`Survey.Rendezvous.LabelledArbitrary.lb_Dessmark2006Deterministic_labelled_0_solver`
  gives only its non-vacuity).
* `result/Dessmark2006Deterministic`, `result/Kowalski2008Meet`, `result/TaShma2014Deterministic`
  (`obligation_…_labelled_0/1/2`): STATED ONLY here, as in the table.

What differs from the generated model: the generated `Survey.Rendezvous.Models.model_labelled`
(`Assemble.GraphAgents.Compose.composeDelay`, `Survey/Rendezvous/Models/Labelled.lean`) does pass
arbitrary distinct positive labels and adversarial wake-up delays; the earlier claim of this file
that it does not pass labels is withdrawn. The missing bridge is a simulation of `Model.Algorithm`
runs by the engine's `GraphAgentProgram` runs (views, ports, register) preserving meeting time.
Only the root `MobilityMatters.lean` imports this module.
-/

namespace MobilityMatters.Variants.Rendezvous.Labelled

open MobilityMatters.Papers.RendezvousModel
open MobilityMatters.Graphs.AgentsRound

/-! ## Route-preservation step for the `Ω(n²)` graph construction -/

/-- If two port-labelled graphs have identical local port data at a node, a deterministic
agent takes the same one-step transition there. This is the local step needed when the
Theorem 4.4 graph swaps two untraversed edges while preserving their common port colour. -/
theorem solo_step_equal_on_matching_local_ports {V : Type} {D : ℕ} {Mem : Type}
    (A : Algo Mem) (G H : PortGraph V D) (v : V) (m : Mem)
    (hdegree : G.degree v = H.degree v)
    (hneighbour : ∀ p, p.val < G.degree v → G.nbr v p = H.nbr v p)
    (hentry : ∀ p, p.val < G.degree v → G.rev v p = H.rev v p)
    (hnextDegree : ∀ p, p.val < G.degree v →
      G.degree (G.nbr v p) = H.degree (H.nbr v p)) :
    MobilityMatters.Papers.RendezvousModel.soloStep A G ((v, m) : V × Mem) =
      MobilityMatters.Papers.RendezvousModel.soloStep A H ((v, m) : V × Mem) := by
  unfold MobilityMatters.Papers.RendezvousModel.soloStep
  cases hact : A.act m with
  | none => dsimp; rw [hdegree]
  | some p =>
    dsimp
    by_cases hp : p < G.degree v
    · have hp' : p < H.degree v := by simpa [hdegree] using hp
      let qG : Fin D := ⟨p, lt_of_lt_of_le hp (G.degree_le v)⟩
      let qH : Fin D := ⟨p, lt_of_lt_of_le hp' (H.degree_le v)⟩
      have hq : qG = qH := Fin.ext rfl
      have hneigh : G.nbr v qG = H.nbr v qH := by
        rw [← hq]
        exact hneighbour qG hp
      have hdeg' : G.degree (G.nbr v qG) = H.degree (H.nbr v qH) := by
        rw [← hq]
        exact hnextDegree qG hp
      have hrev : G.rev v qG = H.rev v qH := by
        rw [← hq]
        exact hentry qG hp
      rw [dite_eq_left hp, dite_eq_left hp']
      change (G.nbr v qG, A.update m (G.degree (G.nbr v qG)) (some (G.rev v qG).val)) =
        (H.nbr v qH, A.update m (H.degree (H.nbr v qH)) (some (H.rev v qH).val))
      rw [hdeg', hneigh, hrev]
    · have hp' : ¬ p < H.degree v := by simpa [hdegree] using hp
      rw [dite_eq_right hp, dite_eq_right hp']
      simp [hdegree]

/-- The generated model records the survey's axes for labelled agents. (Its program semantics do
pass arbitrary distinct positive labels and wake-up delays; see the Survey linkage section. The
earlier remark that they do not read the labels is withdrawn.) -/
theorem assumptions_match_survey :
    Model.labelledSurvey.assumptions = Claims.rendezvous.assumptions_labelled :=
  Model.labelled_assumptions_are_survey_record

/-- Dessmark et al., Theorem 2.3: for every rendezvous algorithm and every `m ≥ 1`, the
adversary chooses two distinct labels with `Nat.log 2` equal to `m` and simultaneous starts at
the endpoints of `K₂`, on which no meeting occurs within `m - 1` steps. -/
theorem label_length_lower_bound_on_K2 {Mem : Type} (A : Algo Mem) (m : ℕ) (hm : 1 ≤ m) :
    ∃ I : Instance (ZMod 2) 1, I.G = k2 ∧ Admissible I ∧ I.Simultaneous ∧
      Nat.log 2 (min (I.label 0) (I.label 1)) = m ∧ ¬ MeetsWithin A I (m - 1) :=
  MobilityMatters.Papers.Dessmark2006Deterministic.theorem2_3_log_cost A m hm

/-- Dessmark et al., Proposition 3.1: for fixed distinct labels, the adversary chooses an
instance on the oriented ring whose rendezvous cost exceeds every `c` with
`4*c + 2 < n/2`. -/
theorem ring_start_distance_lower_bound {Mem : Type} (A : Algo Mem) (n : ℕ) (hn : 3 ≤ n)
    (L₁ L₂ : ℕ) (hne : L₁ ≠ L₂) (h1 : 1 < L₁) (h2 : 1 < L₂) :
    ∃ I : Instance (ZMod n) 2, I.G = ring n hn ∧ Model.Admissible I ∧
      ((I.label 0 = L₁ ∧ I.label 1 = L₂) ∨ (I.label 0 = L₂ ∧ I.label 1 = L₁)) ∧
      ∀ c, 4 * c + 2 < n / 2 → ¬ MeetsWithin A I c :=
  MobilityMatters.Papers.Dessmark2006Deterministic.prop3_1_linear_cost
    A n hn L₁ L₂ hne h1 h2

/-- The two-node lower bound is non-vacuous: Extend-Labels meets in at most `2*m+6` steps
on every admissible `K₂` instance with `Nat.log 2` of the smaller label equal to `m`. -/
theorem k2_upper_bound_completes_label_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    (∀ (Mem : Type) (A : Algo Mem), ∃ I : Instance (ZMod 2) 1, I.G = k2 ∧
      Admissible I ∧ I.Simultaneous ∧
      Nat.log 2 (min (I.label 0) (I.label 1)) = m ∧ ¬ MeetsWithin A I (m - 1)) ∧
    (∀ I : Instance (ZMod 2) 1, I.G = k2 → Admissible I →
      Nat.log 2 (min (I.label 0) (I.label 1)) = m →
      MeetsWithin MobilityMatters.Papers.Dessmark2006Deterministic.extendLabels I (2 * m + 6)) :=
  MobilityMatters.Papers.Dessmark2006Deterministic.k2_optimal_cost m hm

end MobilityMatters.Variants.Rendezvous.Labelled
