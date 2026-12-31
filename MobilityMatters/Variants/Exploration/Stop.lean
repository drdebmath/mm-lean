module

public import MobilityMatters.Theorems.ExplorationKnownN
public import MobilityMatters.Common.FiniteTrace

@[expose] public section

/-!
# Variant `exploration/stop`: no size bound and no node marker

Dieudonné and Pelc, *Deterministic network exploration by a single agent with Byzantine
tokens*, Information Processing Letters 112 (2012), pp. 467–470, prove impossibility for an
static anonymous connected undirected graph with local ports, no node marking, an adversarial start, no graph-size bound,
unlimited Turing-machine memory, and deterministic eventual stop. On entry the agent sees its
entry port and the node degree. Their lower bound already holds on consistently oriented rings.

| source (paper, statement, page) | Lean name | status |
|---|---|---|
| Dieudonné–Pelc 2012, Introduction/model, p. 468: no deterministic terminating exploration without node marks or size bound, even on oriented rings | `no_uniform_cycle_explorer` | PROVED in the paper-level Moore-agent model, with arbitrary state type |
| Per-size cycle algorithm | `cycle_witness` | PROVED (non-vacuity: a size-specific program solves each fixed cycle) |
| Generated survey obligations for the impossible time and memory bounds | — | not proved here: discharged natively in `Survey/Exploration/Proofs.lean` without this module (see the linkage section) |

No finite-state restriction is imposed. No bridge from this source-level theorem to the generated model is proved. No novelty claim is made.

## Survey linkage (artifact audit, hub task 334, 22 Nov 2026)

Classification: **(c) a result in its own model**, together with its only user
`Variants/Exploration/CycleControl.lean`: no generated row uses either module. Catalogue records
`exploration/stop/lower_bound/Dieudonne2012Tokens` (two occurrences; declarations
`Claims.exploration.obligation_lb_Dieudonne2012Tokens_stop_0` and `..._stop_1`) are discharged
natively, without this file, in `Survey/Exploration/Proofs.lean` (`obligation_lb_Dieudonne2012Tokens_stop_0`,
`obligation_lb_Dieudonne2012Tokens_stop_1`, through `Survey/Exploration/StopImpossibleParts.lean`).
What differs: this module's agent is a paper-level Moore agent on oriented cycles with an arbitrary
state type, not the generated exploration engine. Its only user is
`Variants/Exploration/CycleControl.lean`; both modules are unreachable from the library roots
(listed in `scripts/unreachable_allowlist.txt`), so `lake build` does not check them.
-/

namespace MobilityMatters.Variants.Exploration.Stop

open MobilityMatters.Theorems.ExplorationKnownN

/-- The state transition induced by the identical local observations on every oriented cycle.
If the agent requests a nonexistent port it stays put; the state is unchanged. -/
def controlStep {S : Type} (A : MooreAgent S) (s : S) : S :=
  if A.halt s then s
  else if A.lambda s = 0 then A.delta s 1 2
  else if A.lambda s = 1 then A.delta s 0 2
  else s

/-- The circumference-independent state sequence of an agent on oriented cycles. -/
def controlStates {S : Type} (A : MooreAgent S) : ℕ → S
  | 0 => A.init
  | t + 1 => controlStep A (controlStates A t)

/-- On any oriented cycle, one execution step changes the state according only to
`controlStep`, not to the circumference or the current node. -/
lemma step_state_eq_controlStep {S : Type} (A : MooreAgent S) {n : ℕ}
    (c : Fin n × S) :
    (A.step (orientedCycle n) c).2 = controlStep A c.2 := by
  rcases c with ⟨v, s⟩
  by_cases hh : A.halt s = true
  · simp [MooreAgent.step, hh, controlStep]
  · have hf : A.halt s = false := bool_ne_true_eq_false hh
    by_cases h0 : A.lambda s = 0
    · simp [MooreAgent.step, hf, h0, controlStep, orientedCycle, orientedCyclePort]
    · by_cases h1 : A.lambda s = 1
      · simp [MooreAgent.step, hf, h1, controlStep, orientedCycle, orientedCyclePort]
      · simp [MooreAgent.step, hf, h0, h1, controlStep, orientedCycle, orientedCyclePort]

/-- The state at every fixed time is identical on every consistently port-labelled cycle and
from every start. This holds for an arbitrary state type `S`, with no finite-memory premise. -/
theorem run_state_is_circumference_independent {S : Type} (A : MooreAgent S)
    {n : ℕ} (v : Fin n) (t : ℕ) :
    A.st (orientedCycle n) v t = controlStates A t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change (A.step (orientedCycle n) (A.run (orientedCycle n) v t)).2 = _
      rw [step_state_eq_controlStep A (A.run (orientedCycle n) v t)]
      change (A.run (orientedCycle n) v t).2 = controlStates A t at ih
      rw [ih]
      rfl

/-- No single deterministic agent, even with an arbitrary (possibly infinite) state type,
explores with stop every consistently port-labelled oriented cycle when its size is unknown.
This is the finite-prefix indistinguishability proof of Dieudonné–Pelc, pp. 467–468. -/
theorem no_uniform_cycle_explorer {S : Type} (A : MooreAgent S) :
    ¬ (∀ n : ℕ, 3 ≤ n → ExploresWithStop A (orientedCycle n)) := by
  intro hall
  let v₃ : Fin 3 := ⟨0, by omega⟩
  obtain ⟨T, hstop3, _⟩ := (hall 3 (by omega)) v₃
  let N := T + 4
  have hN : 3 ≤ N := by omega
  let vN : Fin N := ⟨0, by omega⟩
  have hstopN : A.halt (A.st (orientedCycle N) vN T) = true := by
    rw [run_state_is_circumference_independent A vN T,
        ← run_state_is_circumference_independent A v₃ T]
    exact hstop3
  have hstable : ∀ t, T ≤ t →
      A.pos (orientedCycle N) vN t = A.pos (orientedCycle N) vN T := by
    intro t ht
    have hs := MooreAgent.run_stable A (orientedCycle N) vN hstopN (t - T)
    have hadd : T + (t - T) = t := by omega
    have hs' : A.run (orientedCycle N) vN t = A.run (orientedCycle N) vN T := by
      rw [← hadd]
      exact hs
    exact congrArg Prod.fst hs'
  obtain ⟨_, _, hNcover⟩ := (hall N hN) vN
  have hcover : Function.Surjective (A.pos (orientedCycle N) vN) := by
    intro w
    obtain ⟨t, _, hp⟩ := hNcover w
    exact ⟨t, hp⟩
  have hcard := MobilityMatters.Common.FiniteTrace.card_le_of_stable_of_surjective
    (A.pos (orientedCycle N) vN) T hstable hcover
  have hfin : Fintype.card (Fin N) = N := Fintype.card_fin N
  omega

/-- For each fixed cycle size the finite-state clockwise counter algorithm explores with stop.
This is instance-wise solvability; it does not supply one size-independent agent. -/
theorem cycle_witness (n : ℕ) (hn : 3 ≤ n) :
    ExploresWithStop
      (MobilityMatters.Theorems.ExplorationKnownN.clockwiseAgent n (by omega))
      (orientedCycle n) :=
  MobilityMatters.Theorems.ExplorationKnownN.orientedCycle_explored n hn

end MobilityMatters.Variants.Exploration.Stop
