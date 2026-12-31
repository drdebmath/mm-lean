module

public import MobilityMatters.Assemble.LuminousRingCrashBudget
public import MobilityMatters.Assemble.LuminousRingAsyncCrash
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingFsyncPerpetualCrash
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingAsyncPerpetualCrash
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingAsyncPerpetualCrashPhi2

@[expose] public section

/-!
# Statement preview: the crash budget `f` of the luminous ring variants (task #42, step 2a, 15 Nov 2026)

NOT GENERATED.  These are the exact definitions `scripts/formalize.py` is to emit (step 2b,
coordinator) into `Formalization/Claims/ExplorationLuminous/{RingFsyncPerpetualCrash,
RingAsyncPerpetualCrash,RingAsyncPerpetualCrashPhi2}.lean`, namespace
`Claims.exploration_luminous`, for the six entries approved in APPROVAL #42 (D1 shapes, D2
names).  They are in the namespace `Previews.exploration_luminous` here, so they do not clash
with the generated names.  Each is a statement only: no proof is given (STATED ONLY).

The model argument is a **family indexed by the crash budget** `M : ℕ → Model`, with the
variant's assumptions at every `f`.  The intended families are
`LuminousRingCrashBudget.assemblePerpetualF` (FSYNC, `φ = 1`),
`LuminousRingAsyncCrash.assembleAsyncF` (ASYNC, `φ = 1`) and
`LuminousRingAsyncCrash.assemblePhi2F` (ASYNC, `φ = 2`).  The `intended_*` definitions below
apply each obligation to its family.  The `f = 1` rows of the generated files and their
models (`model_ring_*_crash`) are untouched.

Visibility (APPROVAL #42, R2):
* Theorem 2 holds for every `φ`; the FSYNC model has `φ = 1`, a special case.
* Theorem 10 and Corollary 17 are stated for `φ = 1`.
* Corollary 16 holds for every `φ`, and Theorem 11 (second case) for every `φ ≥ 2` on rings
  with `n ≥ 5`; the `phi2` model has `φ = 2`, a special case of both.

A team below the bound is "smaller than" the paper's number: `atMost (f + 1)` for "smaller than
`f + 2`", `atMost (3f + 2)` for "smaller than `3f + 3`", `atMost (2f + 1)` for "smaller than
`2f + 2`".

| entry | source ([Ooshita2024Crash], OPODIS 2024) | Lean | status |
|---|---|---|---|
| ring-fsync-perpetual-crash, lower bound 0 (`f + 2`) | Thm 2, p.12:5 | `obligation_lb_Ooshita2024Crash_ring_fsync_perpetual_crash_0` | STATED ONLY |
| ring-fsync-perpetual-crash, optimality agents (`f + 2`) | Thm 10, p.12:11, and Thm 2 | `obligation_optimal_agents_ring_fsync_perpetual_crash` | STATED ONLY |
| ring-async-perpetual-crash, lower bound 0 (`3f + 3`) | Cor 17, p.12:14 (Thm 14, p.12:13; Lemma 13, p.12:12) | `obligation_lb_Ooshita2024Crash_ring_async_perpetual_crash_0` | STATED ONLY |
| ring-async-perpetual-crash, optimality agents (`3f + 3`) | Thm 11, p.12:12, and Cor 17 | `obligation_optimal_agents_ring_async_perpetual_crash` | STATED ONLY |
| ring-async-perpetual-crash-phi2, lower bound 0 (`2f + 2`) | Cor 16, p.12:14 (Thm 14; Lemma 12, p.12:12) | `obligation_lb_Ooshita2024Crash_ring_async_perpetual_crash_phi2_0` | STATED ONLY |
| ring-async-perpetual-crash-phi2, optimality agents (`2f + 2`) | Thm 11, p.12:12, and Cor 16 | `obligation_optimal_agents_ring_async_perpetual_crash_phi2` | STATED ONLY |
-/

namespace Previews

open MobilityMatters.Formalization

namespace exploration_luminous

/-- **Survey lower bound [Ooshita2024Crash]** on the measure `agents`: at least `f + 2`.
Bottleneck: trivial.  Preconditions: at least two robots must survive (fault-free bound of two
robots); any `φ` and any number of colours.
Source: [Ooshita2024Crash] Theorem 2, p.12:5: "If the number of robots is smaller than `f + 2`,
the robots cannot achieve perpetual exploration regardless of the number of colors when at most
`f` robots crash" (FSYNC; the proof crashes `f` robots at the start on a sufficiently large
ring).  The paper's statement holds for every `φ`; the intended model has `φ = 1`.
Stated for every budget `f`, uniformly: no algorithm with at most `f + 1` robots meets the goal
on every ring `n ≥ 3`.  Intended model: `LuminousRingCrashBudget.assemblePerpetualF`. -/
def obligation_lb_Ooshita2024Crash_ring_fsync_perpetual_crash_0 (M : ℕ → Model)
    (hassumptions : ∀ f, (M f).assumptions =
      Claims.exploration_luminous.assumptions_ring_fsync_perpetual_crash) : Prop :=
  ∀ f, QuestionOn (M f) (fun _ => True) (Bound.atMost (fun _ => f + 1)) Bound.finite
    Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Rings, FSYNC, perpetual, up to
`f` crashes" is tight: `f + 2`.
Upper side: [Ooshita2024Crash] Theorem 10, p.12:11: "Algorithm 1 solves perpetual exploration
on rings with `n ≥ 4` in the FSYNC model even if at most `f` robots crash.  It uses `f + 2`
robots and `3f + 2` colors" (`φ = 1`).  Lower side: Theorem 2, p.12:5 (any `φ`).
Stated for every `f` on the rings of Theorem 10, `n ≥ 4`.  Intended model:
`LuminousRingCrashBudget.assemblePerpetualF`. -/
def obligation_optimal_agents_ring_fsync_perpetual_crash (M : ℕ → Model)
    (hassumptions : ∀ f, (M f).assumptions =
      Claims.exploration_luminous.assumptions_ring_fsync_perpetual_crash) : Prop :=
  ∀ f, AgentComplexityIsOn (M f) (fun w => 4 ≤ (M f).size w) (f + 2)

/-- **Survey lower bound [Ooshita2024Crash]** on the measure `agents`: at least `3f + 3`.
Bottleneck: indistinguishable crashes.  Preconditions: any number of colours, SSYNC (hence
ASYNC); a slow robot looks crashed, so `f` dispersed crashes force `f + 1` groups of the
fault-free minimum of three.
Source: [Ooshita2024Crash] Corollary 17, p.12:14: "In the SSYNC and ASYNC models, if the number
of robots is smaller than `3f + 3` and `ϕ = 1` holds, the robots cannot achieve perpetual
exploration regardless of the number of colors when at most `f` robots crash" (from Theorem 14,
p.12:13, and Lemma 13, p.12:12).  `φ = 1`, the intended model's visibility.
Intended model: `LuminousRingAsyncCrash.assembleAsyncF`. -/
def obligation_lb_Ooshita2024Crash_ring_async_perpetual_crash_0 (M : ℕ → Model)
    (hassumptions : ∀ f, (M f).assumptions =
      Claims.exploration_luminous.assumptions_ring_async_perpetual_crash) : Prop :=
  ∀ f, QuestionOn (M f) (fun _ => True) (Bound.atMost (fun _ => 3 * f + 2)) Bound.finite
    Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Rings, ASYNC, perpetual, up to
`f` crashes, `φ = 1`" is tight: `3f + 3`.
Upper side: [Ooshita2024Crash] Theorem 11, p.12:12: "In the SSYNC and ASYNC models, when at
most `f` robots crash, `3f + 3` (resp., `2f + 2`) robots with `2f + 2` colors can achieve
perpetual exploration on rings with `n ≥ 3` (resp., `n ≥ 5`) if `ϕ = 1` (resp., `ϕ ≥ 2`)" (the
first case).  Lower side: Corollary 17, p.12:14.
Stated for every `f` on the rings `n ≥ 3`.  Intended model:
`LuminousRingAsyncCrash.assembleAsyncF`. -/
def obligation_optimal_agents_ring_async_perpetual_crash (M : ℕ → Model)
    (hassumptions : ∀ f, (M f).assumptions =
      Claims.exploration_luminous.assumptions_ring_async_perpetual_crash) : Prop :=
  ∀ f, AgentComplexityIsOn (M f) (fun w => 3 ≤ (M f).size w) (3 * f + 3)

/-- **Survey lower bound [Ooshita2024Crash]** on the measure `agents`: at least `2f + 2`.
Bottleneck: indistinguishable crashes.  Preconditions: any number of colours, SSYNC (hence
ASYNC); `f + 1` groups of the fault-free minimum of two.
Source: [Ooshita2024Crash] Corollary 16, p.12:14: "In the SSYNC and ASYNC models, if the number
of robots is smaller than `2f + 2`, the robots cannot achieve perpetual exploration regardless
of the number of colors when at most `f` robots crash" (from Theorem 14, p.12:13, and Lemma 12,
p.12:12; any `φ`).  The intended model has `φ = 2`, a special case.
Intended model: `LuminousRingAsyncCrash.assemblePhi2F`. -/
def obligation_lb_Ooshita2024Crash_ring_async_perpetual_crash_phi2_0 (M : ℕ → Model)
    (hassumptions : ∀ f, (M f).assumptions =
      Claims.exploration_luminous.assumptions_ring_async_perpetual_crash_phi2) : Prop :=
  ∀ f, QuestionOn (M f) (fun _ => True) (Bound.atMost (fun _ => 2 * f + 1)) Bound.finite
    Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Rings, ASYNC, perpetual, up to
`f` crashes, `φ ≥ 2`" is tight: `2f + 2`.
Upper side: [Ooshita2024Crash] Theorem 11, p.12:12 (the second case: `2f + 2` robots with
`2f + 2` colors on rings with `n ≥ 5` if `ϕ ≥ 2`).  Lower side: Corollary 16, p.12:14.
Stated for every `f` on the rings of Theorem 11, `n ≥ 5`; the intended model has `φ = 2`.
Intended model: `LuminousRingAsyncCrash.assemblePhi2F`. -/
def obligation_optimal_agents_ring_async_perpetual_crash_phi2 (M : ℕ → Model)
    (hassumptions : ∀ f, (M f).assumptions =
      Claims.exploration_luminous.assumptions_ring_async_perpetual_crash_phi2) : Prop :=
  ∀ f, AgentComplexityIsOn (M f) (fun w => 5 ≤ (M f).size w) (2 * f + 2)

/-! ## The obligations at their intended model families -/

open MobilityMatters.Assemble

/-- Theorem 2 of [Ooshita2024Crash] at the FSYNC family. -/
def intended_lb_ring_fsync_perpetual_crash : Prop :=
  obligation_lb_Ooshita2024Crash_ring_fsync_perpetual_crash_0
    (fun f => LuminousRingCrashBudget.assemblePerpetualF f) (fun _ => rfl)

/-- The optimality `f + 2` at the FSYNC family. -/
def intended_optimal_agents_ring_fsync_perpetual_crash : Prop :=
  obligation_optimal_agents_ring_fsync_perpetual_crash
    (fun f => LuminousRingCrashBudget.assemblePerpetualF f) (fun _ => rfl)

/-- Corollary 17 of [Ooshita2024Crash] at the ASYNC `φ = 1` family. -/
def intended_lb_ring_async_perpetual_crash : Prop :=
  obligation_lb_Ooshita2024Crash_ring_async_perpetual_crash_0
    (fun f => LuminousRingAsyncCrash.assembleAsyncF f) (fun _ => rfl)

/-- The optimality `3f + 3` at the ASYNC `φ = 1` family. -/
def intended_optimal_agents_ring_async_perpetual_crash : Prop :=
  obligation_optimal_agents_ring_async_perpetual_crash
    (fun f => LuminousRingAsyncCrash.assembleAsyncF f) (fun _ => rfl)

/-- Corollary 16 of [Ooshita2024Crash] at the ASYNC `φ = 2` family. -/
def intended_lb_ring_async_perpetual_crash_phi2 : Prop :=
  obligation_lb_Ooshita2024Crash_ring_async_perpetual_crash_phi2_0
    (fun f => LuminousRingAsyncCrash.assemblePhi2F f) (fun _ => rfl)

/-- The optimality `2f + 2` at the ASYNC `φ = 2` family. -/
def intended_optimal_agents_ring_async_perpetual_crash_phi2 : Prop :=
  obligation_optimal_agents_ring_async_perpetual_crash_phi2
    (fun f => LuminousRingAsyncCrash.assemblePhi2F f) (fun _ => rfl)

end exploration_luminous

end Previews
