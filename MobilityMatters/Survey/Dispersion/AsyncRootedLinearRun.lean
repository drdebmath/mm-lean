module

public import MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Disperse

@[expose] public section

/-!
# Rooted dispersion over fair schedules in `O(k)` epochs: the research core (hub task 512)

[Pattanayak2025OptimalAsync] Algorithm 5 `RootedAsync` (port-one tree, Def 1 p. 8; vacating DFS
with Can Vacate / Retrace, Lemma 8; Thm 2 p. 19), ROOTED starts only, as one rule `ARule` of the
interface `AsyncLinearTimeSpec` (hub task 507) whose every run from a rooted start
(`ARun` with every agent on one node at round 0) meets `RootedLinearCert`: registers of at most
`C·log₂(k + D) + C` bits and dispersion, stable from then on, after `C·k + C` epochs.

The rule is `AsyncRootedLinear.Rule.rootedRule` (hub task 3378; its deviations from the paper are
listed in that file).  One more deviation: the rule reads, for every port of its node, the port number
at the far end (`rv`, the engine's `arrival` view, shown to all agents of the graph-agent models)
before anybody has crossed the edge, and uses it to order the probes and to decide who may vacate.
In the paper (p. 11) an agent learns that number only after it reaches the other node.  So the
certificate is about the engine's view, which shows more than the paper's.  The register half is proved here from `Rule.rootedRule_regOk`; the
dispersion half is `Disperse.rootedRule_disperses` (subtask 3406).

| source | Lean name | status |
|---|---|---|
| certificate shape, rooted starts | `RootedLinearCert` | DEFINED |
| register invariant along every run | `run_regOk` | PROVED |
| `EpochsBy` monotone in the count | `epochsBy_mono` | PROVED |
| [Pattanayak2025OptimalAsync] Thm 2 p. 19, Alg 5 (rooted) | `exists_rootedLinearCert` | PROVED (`Disperse.rootedRule_disperses`, subtask 3406; own variant of Alg. 5, deviations in `Rule.lean`; fair SSYNC with atomic cycles) |
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinearRun

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec

/-- **The rooted certificate** of a rule: on every run whose agents all start on one node,
registers of at most `C·log₂(k + D) + C` bits, and after `C·k + C` epochs the agents are on
pairwise distinct nodes and stay there. -/
def RootedLinearCert (ds : ℕ) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ) : Prop :=
  ∀ (n D k : ℕ) (R : ARun ds rule init n D k), (∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x) →
    (∀ i j, R.pos 0 i = R.pos 0 j) →
    (∀ t i, Nat.size (R.lt t i).reg ≤ C * Nat.log2 (k + D) + C) ∧
    ∀ r, EpochsBy R.act (C * k + C) r →
      ∃ r' ≤ r, (∀ i j, i ≠ j → R.pos r' i ≠ R.pos r' j) ∧
        ∀ t, r' ≤ t → ∀ i, R.pos t i = R.pos r' i

/-- At most `k - 1` agents share a node with an agent. -/
theorem card_coLights_succ_le {n k : ℕ} {L : Type*} (pos : Fin k → Fin n) (lt : Fin k → L)
    (i : Fin k) : Multiset.card (coLights pos lt i) + 1 ≤ k := by
  have hsub : (Finset.univ.filter fun a => a ≠ i ∧ pos a = pos i) ⊆ Finset.univ.erase i := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Finset.mem_erase.2 ⟨ha.1, Finset.mem_univ a⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [coLights, Multiset.card_map, Finset.card_val]
  omega

open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule in
/-- The register invariant reads the register only. -/
theorem regOk_of_reg_eq {k D : ℕ} {m m' : AMem rootedDs D} (h : m'.reg = m.reg)
    (hm : RegOk k D m) : RegOk k D m' := by
  unfold RegOk
  rw [h]
  exact hm

open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule in
/-- **The register invariant holds along every run** of `rootedRule`. -/
theorem run_regOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) :
    ∀ t i, RegOk k D (R.lt t i) := by
  intro t
  induction t with
  | zero =>
    intro i
    exact regOk_of_reg_eq (m := { rootedInit D with label := some (R.lab i) })
      (by rw [R.hlt0 i]) (rootedInit_regOk k D (some (R.lab i)))
  | succ t ih =>
    intro i
    by_cases h : i ∈ R.act t
    · exact regOk_of_reg_eq (by rw [(R.hact t i h).2])
        (rootedRule_regOk (ih i) (card_coLights_succ_le _ _ i))
    · exact regOk_of_reg_eq (by rw [(R.hidle t i h).2]) (ih i)

/-- `EpochsBy` is monotone in the round. -/
theorem epochsBy_mono_round {ι : Type*} (σ : MobilityMatters.Schedule.RoundSchedule ι) :
    ∀ (j r r' : ℕ), r ≤ r' → EpochsBy σ j r → EpochsBy σ j r'
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, hr, ⟨s, hs, h1, h2⟩ =>
    ⟨s, le_trans hs hr, h1, fun i => (h2 i).imp fun _ hu => ⟨hu.1, lt_of_lt_of_le hu.2.1 hr, hu.2.2⟩⟩

/-- `EpochsBy` is antitone in the number of epochs. -/
theorem epochsBy_mono {ι : Type*} (σ : MobilityMatters.Schedule.RoundSchedule ι) {j j' r : ℕ} (hj : j ≤ j')
    (h : EpochsBy σ j' r) : EpochsBy σ j r := by
  induction hj with
  | refl => exact h
  | step _ ih =>
    obtain ⟨s, hs, h1, _⟩ := h
    exact ih (epochsBy_mono_round σ _ s r hs h1)

/-- **The research core** ([Pattanayak2025OptimalAsync] Thm 2 p. 19, Alg 5, rooted starts): some
rule, with some initial light and some constant `C`, keeps registers of `O(log (k + D))` bits and
disperses every fair run from a rooted start within `C·k + C` epochs. -/
theorem exists_rootedLinearCert :
    ∃ (ds : ℕ) (_ : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ),
      RootedLinearCert ds rule init C := by
  obtain ⟨C₁, hC₁⟩ := AsyncRootedLinear.Disperse.rootedRule_disperses
  refine ⟨AsyncRootedLinear.Rule.rootedDs, AsyncRootedLinear.Rule.one_le_rootedDs,
    AsyncRootedLinear.Rule.rootedRule, AsyncRootedLinear.Rule.rootedInit, max 320 C₁, ?_⟩
  intro n D k R hloop hroot
  refine ⟨fun t i => ?_, fun r hr => hC₁ n D k R hloop hroot r (epochsBy_mono R.act ?_ hr)⟩
  · have h1 := (run_regOk R t i).size_le
    have h2 : 320 * Nat.log2 (k + D) ≤ max 320 C₁ * Nat.log2 (k + D) :=
      Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
    have h3 := Nat.le_max_left 320 C₁
    omega
  · have h2 : C₁ * k ≤ max 320 C₁ * k := Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
    have h3 := Nat.le_max_right 320 C₁
    omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinearRun
