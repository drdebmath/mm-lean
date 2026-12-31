module

public import MobilityMatters.Survey.MisAgents.Program.Defs
public import MobilityMatters.Survey.MisAgents.Program.Record
public import MobilityMatters.Survey.MisAgents.Program.Projection
public import MobilityMatters.Survey.MisAgents.Program.Learn
public import MobilityMatters.Survey.MisAgents.Program.Decide
public import MobilityMatters.Graphs.BoundedPortEncoding

@[expose] public section

/-!
# Dispersion from any start followed by an MIS decision: the main theorem (hub task 2007)

The program `disperseMIS` (`Program/Defs.lean`: an ID-DFS dispersion layer, probes in time
slices, a label-bit meeting schedule, and a greedy-by-label decision) on a synchronous run
`DRun` from any start with `k = n` reaches, within `10⁴ n (Δ + 1) + 10⁴` rounds (`Δ` the true
maximum degree, not the degree bound `D`), a round from which every agent is decided and stands
still, on distinct nodes, the black agents forming a maximal independent set (`DRun.final`).

It is the composition of the pieces of the approved contract (coordinator ruling of 4 Dec 2026):
dispersion (`DRun.dispersed`, P4), learning (`DRun.learns`, P5) and decision (`DRun.decides`, P6),
with `size_sq_le` (`Program/Record.lean`).  The engine bridge to `model_no_knowledge` is
`Program/Bridge.lean` (P7).

**An own program, not a formalisation of the algorithm of [Kshemkalyani2024AgentLE] §5**: it
gives the *result* of its Theorem 20 (PDF p. 22), `O(n Δ)` rounds with `O(n log n)` bits.

| source | Lean name | status |
|---|---|---|
| [Kshemkalyani2024AgentLE] Thm 20, time part, for `disperseMIS` | `DRun.final` | PROVED from P4-P6 |
-/

namespace MobilityMatters.Survey.MisAgents.Program

open MobilityMatters.Graphs.AgentsRound

variable {n D k : ℕ}

namespace DRun

variable (R : DRun n D k)

/-- The sum of the degrees is at most `n` times the largest degree. -/
theorem sum_deg_le : ∑ v, R.G.degree v ≤ n * R.maxDeg := by
  calc ∑ v, R.G.degree v ≤ ∑ _v : Fin n, R.maxDeg :=
        Finset.sum_le_sum (fun v _ => Finset.le_sup (f := fun v => R.G.degree v) (Finset.mem_univ v))
    _ = n * R.maxDeg := by simp

/-- The largest degree is at most `n`. -/
theorem maxDeg_le : R.maxDeg ≤ n :=
  Finset.sup_le (fun v _ => by simpa using degree_le_card R.G v)

/-- **The main theorem of the program** (the result of [Kshemkalyani2024AgentLE] Theorem 20 for
this program): from any start with `k = n`, there is a round `T ≤ 10⁴ n (Δ + 1) + 10⁴`, in the
true maximum degree `Δ`, from which every agent is decided and stands still, the agents are on
distinct nodes, the black agents are pairwise non-adjacent and every white agent has a black
neighbour. -/
theorem final (hkn : k = n) :
    ∃ T, T ≤ 10000 * (n * (R.maxDeg + 1)) + 10000 ∧ R.Final T := by
  obtain ⟨T0, hT0, h0⟩ := R.dispersed
  obtain ⟨T1, h01, hT1, h1⟩ := R.learns hkn h0
  obtain ⟨T, -, hT, hF⟩ := R.decides hkn h0 h01 h1
  refine ⟨T, ?_, hF⟩
  have hs := R.sum_deg_le
  have hm := R.maxDeg_le
  have hq := size_sq_le k
  subst hkn
  set Δ := R.maxDeg
  set S := ∑ v, R.G.degree v
  set q := (Nat.size k + 2) ^ 2
  have e0 : S ≤ k * (Δ + 1) := by nlinarith
  have e1 : k ≤ k * (Δ + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos _)
  have e2 : (Δ + 1) ^ 2 ≤ k * (Δ + 1) + k + 1 := by nlinarith
  have e3 : (Δ + 1) * q ≤ 16 * (k * (Δ + 1)) + 16 * k + 16 := by nlinarith
  have e4 : 100 * (Δ + 1) * q = 100 * ((Δ + 1) * q) := by ring
  omega

end DRun

end MobilityMatters.Survey.MisAgents.Program
