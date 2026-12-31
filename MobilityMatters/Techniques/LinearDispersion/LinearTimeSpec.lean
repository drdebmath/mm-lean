module

public import MobilityMatters.Techniques.LinearDispersion.AsyncLinearTimeSpec

@[expose] public section

/-!
# Dispersion in `O(k)` synchronous rounds: the certificate of a rule (hub task 497)

The interface between the research core (`LinearTimeRun.lean`) and the engine bridge
(`LinearTimeBridge.lean`) of the row `base_6` ([Kshemkalyani2025Almost] Thm 8.1 p. 21,
arbitrary starts, SYNC).

The rules and their runs are those of the interface of the asynchronous row
(`AsyncLinearTimeSpec`, hub task 507): `ARule ds` is the Compute of one index-free program with
`ds` data values and a register (from the degree bound `D`, the degree of the node, the reverse
ports `PortGraph.rev`, the own light and the multiset of the co-located lights, the new light and
the action); `ARun` is a run of the rule from an **arbitrary** start, with unique labels in
`[0, k)`, `k ≤ n` and a connected port graph.  A **synchronous** run is an `ARun` in which every
agent is active in every round (`R.act t = Set.univ`): the engine's `timing = sync` (`IsFSync`,
one Look-Compute-Move per round, finding E3), under which the start delay of `model_base` is
inert.

`SyncLinearCert ds rule init C`: on every synchronous run, registers of at most
`C·log₂(k + D) + C` bits, and some round `r ≤ C·k + C` at which the agents are on pairwise
distinct nodes and after which no agent moves (the stabilisation reading of the goal).

| source | Lean name | status |
|---|---|---|
| [Kshemkalyani2025Almost] Thm 8.1 p. 21 (certificate shape) | `SyncLinearCert` | DEFINED |
| interface lemma (monotone in the constant) | `SyncLinearCert.mono` | PROVED |

Moved from `Survey/Dispersion/LinearTimeSpec.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

namespace MobilityMatters.Survey.Dispersion.LinearTimeSpec

open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec

/-- **The synchronous certificate** of a rule: on every run in which every agent is active in
every round, registers of at most `C·log₂(k + D) + C` bits, and within `C·k + C` rounds the agents
are dispersed and stay where they are. -/
def SyncLinearCert (ds : ℕ) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ) : Prop :=
  ∀ (n D k : ℕ) (R : ARun ds rule init n D k), (∀ t, R.act t = Set.univ) →
    (∀ t i, Nat.size (R.lt t i).reg ≤ C * Nat.log2 (k + D) + C) ∧
    ∃ r ≤ C * k + C, (∀ i j, i ≠ j → R.pos r i ≠ R.pos r j) ∧
      ∀ t, r ≤ t → ∀ i, R.pos t i = R.pos r i

/-- The certificate is monotone in its constant. -/
theorem SyncLinearCert.mono {ds : ℕ} {rule : ARule ds} {init : ∀ D, AMem ds D} {C C' : ℕ}
    (h : SyncLinearCert ds rule init C) (hC : C ≤ C') : SyncLinearCert ds rule init C' := by
  intro n D k R hs
  obtain ⟨h1, r, hr, h2, h3⟩ := h n D k R hs
  refine ⟨fun t i => (h1 t i).trans ?_, r, hr.trans ?_, h2, h3⟩
  · have := Nat.mul_le_mul_right (Nat.log2 (k + D)) hC
    omega
  · have := Nat.mul_le_mul_right k hC
    omega

end MobilityMatters.Survey.Dispersion.LinearTimeSpec
