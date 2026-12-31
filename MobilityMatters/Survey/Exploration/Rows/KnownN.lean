module

public import MobilityMatters.Survey.Exploration.Models.Assumptions.KnownN
public import MobilityMatters.Survey.Exploration.Lemmas.KnownNDartProgram

@[expose] public section

/-!
# Exploration with stop when the size bound is known

| Source | Lean name | Status |
|---|---|---|
| [Reingold2008Undirected] Thm 5.4 / Cor. 5.5, p. 18 (source of the row only); agent consequence in [Disser2019Pebbles] pp. 2, 4 | `obligation_Reingold2008Undirected_known_n_0` | PROVED (generated model, bound-indexed reading of audit #235) via a polynomial-length universal dart word (`KnownNDartWord.dartWord_covers`, hub task 595, a counting construction) walked by a program with a word counter (`KnownNDartProgram.wordAlgorithm_correct`, hub task 596); not via Reingold's §5 construction |
| [Reingold2008Undirected] §5, the uniform log-space generator of the exploration sequence | none | NOT FORMALISED (no Lean statement) |

What is proved is not Reingold's construction. For each announced bound `N`,
`KnownNDartWord.dartWord N` is one dart word of length `12 (N + 1) ^ 10` that
covers every connected port graph with at most `N` nodes; its existence is a
counting argument (`dartWord_covers`, hub task 595). The program
`KnownNDartProgram.wordProgram N (dartWord N)` (hub task 596) walks that word with
a word counter, one letter per activation and one more activation to terminate.
It is non-uniform: the word, hence the program table, depends on `N` (permitted by
the bound-indexed model of audit #235, coordinator ruling of 21 Nov 2026 on #440).
Its memory is `O(log N)` bits in the engine's state-count measure: the word counter
has `(dartWord N).length + 1` states and the virtual port `N + 1` data values, so
`memory_bound` gives at most `15 · log₂ N + 15` bits.

On a crossing the program stores, in the entry field of its memory, the arrival
port that the engine's arrival-port preview gives for the port it leaves by
(`Graphs/AgentsRound.lean:44-54`; ruling of 21 Nov 2026 on #596), so the entry field
holds the back port of the dart. That entry value is part of the (state, data, entry)
memory tuple; under the bound-n charge used here the count reduces to the declared
states and data (`memory_bound`; engine finding GA-boundn-bits), and the entry
values the program writes are ports below the degree, at most `N` of them.

The program reads its entry field, the local degree and the arrival ports, and stores
the virtual port in charged data. Its `compute` takes the degree bound `D` as an
argument, and `KnownNDartProgram.wordAlgorithm_correct` holds for every admitted
instance, whatever its `D`. There is one anonymous agent and no fault. Time is
measured in epochs under fair schedules, and the goal is coverage followed by a
fixed position.
-/

namespace MobilityMatters.Survey.Exploration.RowsKnownN

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Exploration.KnownNDartWord
open MobilityMatters.Survey.Exploration.KnownNDartProgram

/-- The bound-indexed algorithm: for each announced size bound `N` it pairs the word-walking program `wordAlgorithm N (dartWord N)` with the proof `wordProgram_admissible` that it is admissible in the composed model. -/
noncomputable def baseAlgorithm (N : ℕ) :
    (Compose.compose axes_known_n familyGoal true parts_known_n).Algo :=
  ⟨wordAlgorithm N (dartWord N), wordProgram_admissible N (dartWord N)⟩

/-- The algorithm family of `model_known_n`, given by `baseAlgorithm`; the agreement with the base algorithm holds by `rfl`. -/
noncomputable def family : model_known_n.Algo :=
  ⟨baseAlgorithm, fun _ => rfl⟩

/-- Counted memory of `family` on a world of size bound `N` is at most `15 * log2 N + 15` bits: the word counter contributes at most `10 * (log2 N + 1) + 4` bits, the virtual port at most `log2 N + 1`, and no registers are charged. -/
private theorem memory_bound (w : model_known_n.World) :
    model_known_n.bits family w ≤ 15 * Nat.log2 (model_known_n.size w) + 15 := by
  obtain ⟨w, N⟩ := w
  change Common.bits (S := Fin ((dartWord N).length + 1)) + Common.bits (S := Fin (N + 1)) +
    parts_known_n.registerBits axes_known_n w (wordProgram N (dartWord N)) ≤ _
  rw [parts_known_n.registerBits_of_not_usesReg axes_known_n w
    (wordProgram N (dartWord N)) rfl, Nat.add_zero, Common.bits_fin, Common.bits_fin]
  change Nat.clog 2 ((dartWord N).length + 1) + Nat.clog 2 (N + 1) ≤ 15 * Nat.log2 N + 15
  let g := Nat.log2 N + 1
  have hN : N + 1 ≤ 2 ^ g := by
    dsimp [g]
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) N
  have hdata : Nat.clog 2 (N + 1) ≤ g := Nat.clog_le_of_le_pow hN
  have hstates : Nat.clog 2 ((dartWord N).length + 1) ≤ 10 * g + 4 := by
    apply Nat.clog_le_of_le_pow
    rw [dartWord_length]
    have hpos : 1 ≤ (N + 1) ^ 10 := Nat.one_le_pow _ _ (by omega)
    calc
      12 * (N + 1) ^ 10 + 1 ≤ 16 * (N + 1) ^ 10 := by omega
      _ ≤ 16 * (2 ^ g) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN _)
      _ = (2 ^ g) ^ 10 * 2 ^ 4 := by
        change 16 * (2 ^ g) ^ 10 = (2 ^ g) ^ 10 * 16
        exact Nat.mul_comm _ _
      _ = 2 ^ (10 * g + 4) := by
        rw [Nat.mul_comm 10 g, Nat.pow_add 2 (g * 10) 4, Nat.pow_mul 2 g 10]
  dsimp [g] at hdata hstates
  omega

/-- For an admitted world (at most `N` nodes, one agent, instance conditions), `family` solves the problem, its time is at most `(dartWord N).length + 1` epochs, and it is time-bounded. Connectivity gives coverage by `dartWord_covers`, and `wordAlgorithm_correct` gives the rest. -/
private theorem time_and_solves (w : model_known_n.World) (hw : model_known_n.admits family w) :
    model_known_n.Solves family w ∧
      model_known_n.time family w ≤ (dartWord (model_known_n.size w)).length + 1 ∧
      model_known_n.timeBounded family w := by
  obtain ⟨w, N⟩ := w
  change w.n ≤ N ∧ w.team = 1 ∧ parts_known_n.instanceOk axes_known_n w at hw
  obtain ⟨hsize, hteam, hok⟩ := hw
  have hconn : w.H.Connected := hok.2.2.2.2.2.2.1 (by trivial)
  obtain ⟨hsolve, hagents, htime⟩ :=
    wordAlgorithm_correct N (dartWord N) w hsize hteam hok (dartWord_covers N w hsize hconn)
  refine ⟨hsolve, ?_, ⟨hagents, _, htime⟩⟩
  change Compose.leastTime
    (parts_known_n.EpochTimeBound axes_known_n (wordAlgorithm N (dartWord N)) w) ≤ _
  classical
  unfold Compose.leastTime
  rw [dite_eq_left hagents, dite_eq_left ⟨_, htime⟩]
  exact Nat.find_min' _ htime

/-- One agent explores with stop in polynomial epoch time and logarithmic counted memory. -/
theorem obligation_Reingold2008Undirected_known_n_0 :
    Claims.exploration.obligation_Reingold2008Undirected_known_n_0
      model_known_n model_known_n_assumptions := by
  refine ⟨10, family, 0, ?_, trivial, ⟨15, fun w _ => memory_bound w⟩, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨(StopImpossible.cycInst 0 1 le_rfl, 3), ?_⟩
    exact ⟨⟨le_rfl, rfl, StopImpossible.cycInst_ok 0 1 le_rfl⟩, trivial⟩
  · refine ⟨12, fun w hw => ?_⟩
    have ht := (time_and_solves w hw.1).2.1
    rw [dartWord_length] at ht
    change model_known_n.time family w ≤ 12 * (model_known_n.size w + 1) ^ 10 + 12
    omega
  · exact fun w hw => (time_and_solves w hw.1).2.2
  · exact fun w hw => (time_and_solves w hw.1).1

end MobilityMatters.Survey.Exploration.RowsKnownN
