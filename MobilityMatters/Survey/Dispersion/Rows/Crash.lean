module

public import MobilityMatters.Survey.Dispersion.CrashGroupDFSSolver
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Crash
public import MobilityMatters.Survey.Dispersion.GraphFacts

@[expose] public section

/-!
# The rooted rows of the variant `crash` of `dispersion` (hub task 418)

Over the generated model `model_crash` (`composeTCounted`: identifiers charged `⌈log₂ k⌉` bits;
synchronous; at most one crash, `crashes := 1`), exactly as generated, each bound to its instance
class `CrashRooted` (the rooted starts, `INSTANCE_CLASS` of hub task 202 G1), with the witness
`GraphFacts.oneDispInst` (one node, one agent) that the class is inhabited.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2021Tolerating] Thm 1.1 p. 2 (rooted, `O(min(m, kΔ) · f)` rounds, `O(log max(k, Δ))` bits), at `f = 1` | `obligation_Pattanayak2021Tolerating_crash_0` | PROVED (rooted starts; crash-tolerant group DFS of subtasks #498, #499) |
| [Chand2023FaultTolerant] Thm 5.6 p. 7 (rooted, `O(k²)` rounds, `O(log (k + Δ))` bits), at `f = 1` | `obligation_Chand2023FaultTolerant_crash_1` | PROVED (rooted starts; same program) |

**The program** (`CrashGroupDFS.cgProgram`, subtask #498): the group DFS of
`GroupDFS.lean` ([Augustine2018Tradeoffs] §4, [Kshemkalyani2019Efficient]) with a parity
heartbeat for the agents of the group, so that a crashed agent, which stays visible in the engine,
is ignored in every other round.  Both rows hold with this one program: its time is at most
`2 min (2 m, k D, k²) + 8` rounds (`CrashGroupDFSSolver.cg_time_le`, subtask #499), since the
scan count of the traversal is at most the number of ordered pairs of adjacent settled nodes; its
memory is `⌈log₂ (5 (D + 1))⌉` bits plus the identifier charge `⌈log₂ k⌉`
(`CrashGroupDFSSolver.cg_bits_le`, `bits_le` here).  It is **not** the algorithm of either source:
[Pattanayak2021Tolerating] restarts a DFS when the agent carrying its state crashes, and
[Chand2023FaultTolerant] Alg. 1 also uses `k` for its `7k²` termination loop; the rows assert
existence of an algorithm with the stated bounds, which the group DFS gives.

**Declared deviations of the audit (#202, ruling of 19 Nov 2026) the proof relies on:**
* GA-crash-vis: a crashed agent stays visible with its light frozen, while the sources' crashed
  robots vanish; the transfer is realised here by the heartbeat (Lean-checked through
  `CrashGroupDFS.CRun.disperses`, #498, and its engine bridge, #499), not argued.
* GA-budget: `f = 1` (the variant's `crashes := 1`); the sources allow `f ≤ k`, unknown.
* M4 / G1: the rows are restricted to rooted starts (`CrashRooted`), the sources' own hypothesis
  ([Pattanayak2021Tolerating] p. 3; [Chand2023FaultTolerant] Thm 5.6).
* C_1, `k` not given to the program: the program reads no `k` (`knowledge := .none`).
* The degree bound `D` stands for `Δ` (engine finding "degree bound D"); labels in `[0, k)`,
  charged `⌈log₂ k⌉` bits; the time is the stabilisation time ([Chand2023FaultTolerant] Def. 1
  also asks for termination: the row is weaker).

The one-node instance and `clog_five_le` come from the light lemma file `GraphFacts` (#421);
the witness is `GraphFacts.oneDispInst` itself (dedup #4636).
-/

namespace MobilityMatters.Survey.Dispersion.RowsCrash

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.CrashGroupDFSSolver

/-- The instance class of the two rows (`INSTANCE_CLASS`, hub task 202 G1): the rooted starts,
every agent on one node. -/
def CrashRooted (w : model_crash.World) : Prop := MobilityMatters.Graphs.Rooted w.start

/-! ## The one-node instance (from `GraphFacts`) -/

/-- The one-node instance `GraphFacts.oneDispInst` (one agent, labelled `0`, rooted) satisfies the instance conditions of the parts of `axes_crash` for `familyGoal` (from `GraphFacts.oneDispInst_ok`, with the two side conditions discharged by `rfl` and `Or.inl rfl`). -/
theorem oneInst_ok : (partsOf axes_crash familyGoal).instanceOk axes_crash
    GraphFacts.oneDispInst :=
  GraphFacts.oneDispInst_ok axes_crash rfl (Or.inl rfl)

/-! ## Arithmetic -/

/-- `⌈log₂ k⌉ ≤ log₂ k + 1`. -/
theorem clog_le_log_succ (k : ℕ) : Nat.clog 2 k ≤ Nat.log2 k + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.log2_eq_log_two]
  exact (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k).le

/-- **The memory**: `O(log₂ (k + D))` bits, the identifier charge included. -/
theorem bits_le (w : GraphAgentInstance) :
    (composeTCounted axes_crash familyGoal false (partsOf axes_crash familyGoal)).bits cgAlg w ≤
      2 * Nat.log2 (w.team + w.D) + 5 := by
  have h1 := composeTCounted_bits_le axes_crash familyGoal false (partsOf axes_crash familyGoal)
    cgAlg w
  have h2 := cg_bits_le w
  have h3 := GraphFacts.clog_five_le w.D
  have h4 := clog_le_log_succ w.team
  have h5 : Nat.log2 w.D ≤ Nat.log2 (w.team + w.D) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
  have h6 : Nat.log2 w.team ≤ Nat.log2 (w.team + w.D) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
  change _ ≤ (composeU axes_crash familyGoal false (partsOf axes_crash familyGoal)).bits cgAlg w +
    Nat.clog 2 w.team at h1
  omega

/-- The common part of the two rows: the algorithm `cgAlg` meets the goal on every covered rooted
instance, with memory `O(log₂ (k + D))` and time `O(min (2 m) (min (k D) (k²)))`. -/
theorem claim_min :
    ClaimTOn model_crash CrashRooted Bound.finite Bound.finite
      (Bound.bigO (fun w => Nat.log2 (model_crash.team w + model_crash.degree w)))
      (Bound.bigO (fun w : GraphAgentInstance =>
        min (2 * instanceEdges w) (min (w.team * w.D) (w.team * w.team)))) := by
  have hadm : ∀ w : GraphAgentInstance, Covers (composeTCounted axes_crash familyGoal false
      (partsOf axes_crash familyGoal)) .finite 0 cgAlg w →
      (partsOf axes_crash familyGoal).instanceOk axes_crash w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨(cgAlg : (composeTCounted axes_crash familyGoal false
    (partsOf axes_crash familyGoal)).Algo), 0, ⟨⟨GraphFacts.oneDispInst, ?_, fun a b => rfl⟩, trivial, ⟨5, fun w hw => ?_⟩,
    ⟨⟨8, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩⟩
  · exact (Covers_finite _ _ _ _).2
      ((composeU_admits axes_crash familyGoal false (partsOf axes_crash familyGoal) cgAlg GraphFacts.oneDispInst).2
        oneInst_ok)
  · have := bits_le w
    show (composeTCounted axes_crash familyGoal false (partsOf axes_crash familyGoal)).bits cgAlg w
      ≤ 5 * Nat.log2 (w.team + w.D) + 5
    omega
  · have := (cg_time_le w (hadm w hw.1) hw.2).1
    show (composeU axes_crash familyGoal false (partsOf axes_crash familyGoal)).time cgAlg w ≤
      8 * min (2 * instanceEdges w) (min (w.team * w.D) (w.team * w.team)) + 8
    omega
  · exact (cg_time_le w (hadm w hw.1) hw.2).2
  · exact cg_solves w (hadm w hw.1) hw.2

/-- A claim with a time bound `O(f)` gives the claim with `O(g)` when `f ≤ K g + K` on every
instance. -/
theorem claimTOn_time_mono {M : Model} {P : M.World → Prop} {a c b : Bound M.World}
    {f g : M.World → ℕ} (K : ℕ) (hfg : ∀ w, f w ≤ K * g w + K)
    (h : ClaimTOn M P a c b (.bigO f)) : ClaimTOn M P a c b (.bigO g) := by
  obtain ⟨alg, C, hin, hc, hb, ⟨⟨C', ht⟩, htb⟩, hs⟩ := h
  refine ⟨alg, C, hin, hc, hb, ⟨⟨C' * K + C', fun w hw => ?_⟩, htb⟩, hs⟩
  have h1 := ht w hw
  have h2 := hfg w
  calc M.time alg w ≤ C' * f w + C' := h1
    _ ≤ C' * (K * g w + K) + C' := by gcongr
    _ ≤ (C' * K + C') * g w + (C' * K + C') := by nlinarith [Nat.zero_le (C' * g w)]

/-! ## The rows -/

/-- **Row `crash_0`** ([Pattanayak2021Tolerating] Thm 1.1 p. 2, at `f = 1`): memory
`O(log (k + Δ))`, time `O(1 · min (m, k Δ))`, rooted starts, over `model_crash`, exactly as
generated. -/
theorem obligation_Pattanayak2021Tolerating_crash_0 :
    Claims.dispersion.obligation_Pattanayak2021Tolerating_crash_0 model_crash
      model_crash_assumptions CrashRooted := by
  unfold Claims.dispersion.obligation_Pattanayak2021Tolerating_crash_0
  refine claimTOn_time_mono 2 (fun w => ?_) claim_min
  show min (2 * instanceEdges w) (min (w.team * w.D) (w.team * w.team)) ≤
    2 * (1 * min (instanceEdges w) (w.team * w.D)) + 2
  have h1 := min_le_left (2 * instanceEdges w) (min (w.team * w.D) (w.team * w.team))
  have h2 := min_le_right (2 * instanceEdges w) (min (w.team * w.D) (w.team * w.team))
  have h3 := min_le_left (w.team * w.D) (w.team * w.team)
  rcases le_total (instanceEdges w) (w.team * w.D) with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

/-- **Row `crash_1`** ([Chand2023FaultTolerant] Thm 5.6 p. 7, at `f = 1`, `k` not given to the
program): memory `O(log (k + Δ))`, time `O(k²)`, rooted starts, over `model_crash`, exactly as
generated. -/
theorem obligation_Chand2023FaultTolerant_crash_1 :
    Claims.dispersion.obligation_Chand2023FaultTolerant_crash_1 model_crash
      model_crash_assumptions CrashRooted := by
  unfold Claims.dispersion.obligation_Chand2023FaultTolerant_crash_1
  refine claimTOn_time_mono 1 (fun w => ?_) claim_min
  show min (2 * instanceEdges w) (min (w.team * w.D) (w.team * w.team)) ≤ 1 * w.team ^ 2 + 1
  have h1 := min_le_right (2 * instanceEdges w) (min (w.team * w.D) (w.team * w.team))
  have h2 := min_le_right (w.team * w.D) (w.team * w.team)
  rw [sq]; omega

end MobilityMatters.Survey.Dispersion.RowsCrash
