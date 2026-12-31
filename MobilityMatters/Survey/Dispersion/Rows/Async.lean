module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Async
public import MobilityMatters.Survey.Dispersion.AsyncLinearTimeBridge
public import MobilityMatters.Survey.Dispersion.AsyncLinearTimeCore
public import MobilityMatters.Survey.Dispersion.GraphFacts
public import MobilityMatters.Survey.Dispersion.Shared.NLeEdges
public import MobilityMatters.Survey.Dispersion.RowLemmas
public import MobilityMatters.Survey.Dispersion.Shared.TeamLeMinedges

@[expose] public section

/-!
# The rows of the variant `async` of `dispersion` (hub task 415)

Over the generated model `model_async` (`composeTCounted … true`: time in epochs, identifiers
charged `⌈log₂ k⌉` bits), with the rows exactly as generated.

**No row of this variant is proved unconditionally.**  The `O(k)`-epoch row `async_3`
([Pattanayak2025OptimalAsync] Thm 2, arbitrary starts) is NOT FORMALISED: coordinator ruling of
20 Nov 2026 on hub task 509 (three attempts in its notes: [Pattanayak2025OptimalAsync] §6 p. 19-20
is a sketch that does not handle foreign DFS trees settling on vacated or scout-absent nodes;
[Kshemkalyani2025Almost] §8.2 p. 21-22 needs a port-labelling assumption absent from
`model_async` and gives `O(k log k)` epochs).  The library has no asynchronous dispersion solver
with an epoch bound (IDDFS, Asvl and CoverDFS are synchronous; UniformRotor has no time bound), so
the rows `async_0`, `async_1`, `async_2` cannot be proved on their own either; they are NOT
FORMALISED (coordinator, 21 Nov 2026 on hub task 415).

What this file proves is the reduction of every row to `async_3`, and hence (through the engine
bridge `AsyncLinearTimeBridge.async_3_of_linearCert`, hub task 508) to the certificate
`AsyncLinearTimeSpec.LinearCert` of one rule.  The reduction of `async_3` itself is
`AsyncLinearTimeCore.obligation_Pattanayak2025OptimalAsync_async_3_of_linearCert` (hub task 500),
imported and used here (the former local duplicate of the same name was removed, hub task 573).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (rooted; arbitrary start sketched, §6 p. 20) | `obligation_Pattanayak2025OptimalAsync_async_3` | NOT FORMALISED; `AsyncLinearTimeCore.obligation_Pattanayak2025OptimalAsync_async_3_of_linearCert` PROVED (CONDITIONAL: some rule has `LinearCert`; hub task 500, used here) |
| [Kshemkalyani2021NearOptimal] Thm 1.2 p. 2 | `obligation_Kshemkalyani2021NearOptimal_async_1` | NOT FORMALISED; `obligation_Kshemkalyani2021NearOptimal_async_1_of_async_3` PROVED (CONDITIONAL: row `async_3`), `…_of_linearCert` PROVED (CONDITIONAL: `LinearCert`); `k ≤ min (m, k D) + 1` |
| [Kshemkalyani2025Almost] Thm 8.2 p. 22 | `obligation_Kshemkalyani2025Almost_async_2` | NOT FORMALISED; `…_of_async_3`, `…_of_linearCert` PROVED (CONDITIONAL); `k ≤ 2 k log₂ k + 2` |
| [Kshemkalyani2019Efficient] Thm 4.1 p. 9, read through [Kshemkalyani2025AsyncTCS] Thm 5.1 p. 6 (no knowledge of `k`) | `obligation_Kshemkalyani2019Efficient_async_0` | NOT FORMALISED; `…_of_async_3`, `…_of_linearCert` PROVED (CONDITIONAL); time `k ≤ m + 1`, memory `log₂ (k + D) ≤ 2 k log₂ D + 2` |
| survey optimality (time), [Pattanayak2025OptimalAsync] Thm 2 + [Kshemkalyani2019Efficient] Thm 2.1 p. 5 | `obligation_optimal_time_async` | NOT FORMALISED; `obligation_optimal_time_async_of_async_3` PROVED (CONDITIONAL: row `async_3` and the `Ω(k)` row, which is proved as `AsyncTimeLower.obligation_lb_Kshemkalyani2019Efficient_async_0_generated`, not imported here: its closure alone is 77 files) |

A conditional row holds with the program of `async_3`; only the time slot (and, for `async_0`,
the memory slot) is converted (`claimT_time_bigO_mono` of the family lemma file
`Survey/Dispersion/RowLemmas.lean`, hub task 696, and `claimT_bits_bigO_mono`), so the derived
rows are not stronger than `async_3` and use none of the sources' own algorithms.
Declared deviations of the audit (#197, coordinator ruling of 19 Nov 2026) carried by the
conditional results: the engine's `async` is a fair schedule with atomic Look-Compute-Move
(graph-agent finding A1), so a bound proved here certifies fair SSYNC only; the degree bound `D`
stands for `Δ`; labels in `[0, k)` (narrower than the `[1, k^O(1)]` identifiers of
[Kshemkalyani2025Almost] and [Pattanayak2025OptimalAsync]); co-located agents read and write one
another's memory (finding N1); the time is the stabilisation time in epochs (the sources'
termination is not read); the [Kshemkalyani2019Efficient] row is read without the knowledge of
`k` (via [Kshemkalyani2025AsyncTCS] Thm 5.1); `async_3` is stated over arbitrary starts, which the
source only sketches (§6 p. 20).  `degree_eq_H` is `GraphFacts.degree_eq_H` (lemma file of hub
task 421); `one_le_D` is `RowLemmas.one_le_D` (hub task 696); `n_le_edges` uses `Shared.n_le_edges`. `team_le_minEdges` uses `Shared.team_le_minEdges` (hub task 5103). The facts
`twoM_le_nD` and `two_le_D` have no lemma-file version and stay copied from
`Rows/Base.lean` so as not to import another row's proof file.
-/

namespace MobilityMatters.Survey.Dispersion.RowsAsync

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.RowLemmas

/-- The hypothesis of the conditional results: some rule has the certificate `LinearCert`
(`O(k)` epochs from arbitrary starts, `O(log (k + D))` register bits).  NOT FORMALISED (hub
task 509). -/
def LinearCertExists : Prop :=
  ∃ (ds : ℕ) (_ : 1 ≤ ds) (rule : AsyncLinearTimeSpec.ARule ds)
    (init : ∀ D, AsyncLinearTimeSpec.AMem ds D) (C : ℕ),
    AsyncLinearTimeSpec.LinearCert ds rule init C

/-- The memory-bound analogue of `RowLemmas.claimT_time_bigO_mono`. -/
theorem claimT_bits_bigO_mono {M : Model} {a c t : Bound M.World} {f g : M.World → ℕ} (K : ℕ)
    (hfg : ∀ alg C w, Covers M a C alg w → f w ≤ K * g w + K)
    (h : ClaimT M a c (.bigO f) t) : ClaimT M a c (.bigO g) t := by
  obtain ⟨alg, C, hin, hc, ⟨C', hb⟩, ht, hs⟩ := h
  refine ⟨alg, C, hin, hc, ⟨C' * K + C', fun w hw => ?_⟩, ht, hs⟩
  have h1 := hb w hw
  have h2 := hfg alg C w hw
  calc M.bits alg w ≤ C' * f w + C' := h1
    _ ≤ C' * (K * g w + K) + C' := by gcongr
    _ ≤ (C' * K + C') * g w + (C' * K + C') := by nlinarith [Nat.zero_le (C' * g w)]

/-- The facts of an admitted instance of `model_async`: connected, `1 ≤ k ≤ n`. -/
theorem admitted_facts {alg : model_async.Algo} {w : model_async.World}
    (hw : model_async.admits alg w) :
    w.H.Connected ∧ 1 ≤ w.team ∧ w.team ≤ w.n := by
  have hw' : (partsOf axes_async familyGoal).instanceOk axes_async w :=
    (composeU_admits _ _ _ _ _ _).1 hw
  exact ⟨hw'.2.2.2.2.2.2.1 trivial, w.hteam, hw'.1.2⟩


/-- **A connected graph has at least `n − 1` edges.** -/
theorem n_le_edges (w : GraphAgentInstance) (hc : w.H.Connected) : w.n ≤ instanceEdges w + 1 :=
  MobilityMatters.Survey.Dispersion.Shared.n_le_edges w hc

/-- `2 m ≤ n D`. -/
theorem twoM_le_nD (w : GraphAgentInstance) : 2 * instanceEdges w ≤ w.n * w.D := by
  let := w.hAdj
  unfold instanceEdges
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  calc ∑ v, w.H.degree v ≤ ∑ _v : Fin w.n, w.D :=
        Finset.sum_le_sum (fun v _ => (GraphFacts.degree_eq_H w v) ▸ w.G.degree_le v)
    _ = w.n * w.D := by simp

/-- On a connected graph with at least three nodes, the degree bound is at least two. -/
theorem two_le_D (w : GraphAgentInstance) (hc : w.H.Connected) (hn : 3 ≤ w.n) : 2 ≤ w.D := by
  by_contra h
  have h1 := twoM_le_nD w
  have h2 := n_le_edges w hc
  have : w.n * w.D ≤ w.n * 1 := Nat.mul_le_mul_left _ (by omega)
  omega

/-- On an admitted instance (`hc : w.H.Connected`, `hkn : w.team ≤ w.n`), the team size satisfies `k ≤ min(m, k D) + 1`, where `m = instanceEdges w` is the number of edges and `D` the degree bound.  Used by `obligation_Kshemkalyani2021NearOptimal_async_1_of_async_3` to convert the time bound of row `async_3` into row `async_1` ([Kshemkalyani2021NearOptimal] Thm 1.2). -/
theorem team_le_minEdges (w : GraphAgentInstance) (hc : w.H.Connected) (hkn : w.team ≤ w.n) :
    w.team ≤ 1 * min (instanceEdges w) (w.team * w.D) + 1 :=
  MobilityMatters.Survey.Dispersion.Shared.team_le_minEdges w hc hkn


/-- `k ≤ 2 k log₂ k + 2`. -/
theorem team_le_klogk (k : ℕ) : k ≤ 2 * (k * Nat.log2 k) + 2 := by
  rcases Nat.lt_or_ge k 2 with h | h
  · omega
  · have hl : 1 ≤ Nat.log2 k := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    have : k ≤ k * Nat.log2 k := Nat.le_mul_of_pos_right _ hl
    omega

/-- `log₂ (k + D) ≤ 2 k log₂ D + 2` when `k ≥ 1` and `D ≥ 2`. -/
theorem log_add_le (k D : ℕ) (hkpos : 0 < k) (hD : 2 ≤ D) :
    Nat.log2 (k + D) ≤ 2 * (k * Nat.log2 D) + 2 := by
  set L := Nat.log2 D with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hDlt : D < 2 ^ (L + 1) := by
    rw [hL, Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) D
  have hk : k < 2 ^ (k * L) := by
    calc k < 2 ^ k := Nat.lt_two_pow_self
      _ ≤ 2 ^ (k * L) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hL1)
  have hLk : L + 1 ≤ k * L + 1 := by
    have : L ≤ k * L := Nat.le_mul_of_pos_left _ hkpos
    omega
  have h2 : 2 ^ (L + 1) ≤ 2 ^ (k * L + 1) := Nat.pow_le_pow_right (by norm_num) hLk
  have hsum : k + D < 2 ^ (2 * (k * L) + 2 + 1) := by
    have h3 : 2 ^ (k * L + 1) = 2 * 2 ^ (k * L) := by rw [pow_succ]; ring
    have h4 : 2 ^ (2 * (k * L) + 2 + 1) = 8 * 2 ^ (k * L) * 2 ^ (k * L) := by
      rw [show 2 * (k * L) + 2 + 1 = (k * L) + (k * L) + 3 by ring, pow_add, pow_add]; ring
    have h5 : 1 ≤ 2 ^ (k * L) := Nat.one_le_two_pow
    rw [h4]
    nlinarith
  have := Nat.log2_lt (n := k + D) (by omega) |>.2 hsum
  omega

/-- The memory of the `O(k)` row is within the memory of the [Kshemkalyani2019Efficient] row on
every admitted instance: `log₂ (k + D) ≤ 2 k log₂ D + 2`. -/
theorem logkD_le (w : GraphAgentInstance) (hc : w.H.Connected) (hkn : w.team ≤ w.n) :
    Nat.log2 (w.team + w.D) ≤ 2 * (w.team * Nat.log2 w.D) + 2 := by
  rcases Nat.lt_or_ge w.D 2 with hD | hD
  · have hn : w.n ≤ 2 := by
      by_contra hn
      have := two_le_D w hc (by omega)
      omega
    have : w.team + w.D < 2 ^ 2 := by norm_num; omega
    have := Nat.log2_lt (n := w.team + w.D) (by have := w.hteam; omega) |>.2 this
    omega
  · exact log_add_le _ _ w.hteam hD

/-- `k ≤ m + 1` on a connected instance with `k ≤ n`. -/
theorem team_le_edges (w : GraphAgentInstance) (hc : w.H.Connected) (hkn : w.team ≤ w.n) :
    w.team ≤ 1 * instanceEdges w + 1 := by
  have := n_le_edges w hc; omega

/-! ## The rows, conditionally -/

/-- **Row `async_1` from row `async_3`** ([Kshemkalyani2021NearOptimal] Thm 1.2). -/
theorem obligation_Kshemkalyani2021NearOptimal_async_1_of_async_3
    (h3 : Claims.dispersion.obligation_Pattanayak2025OptimalAsync_async_3 model_async
      model_async_assumptions) :
    Claims.dispersion.obligation_Kshemkalyani2021NearOptimal_async_1 model_async
      model_async_assumptions := by
  unfold Claims.dispersion.obligation_Kshemkalyani2021NearOptimal_async_1
  refine claimT_time_bigO_mono 1 (fun alg C w hw => ?_) h3
  obtain ⟨hc, -, hkn⟩ := admitted_facts ((Covers_finite _ _ _ _).1 hw)
  exact team_le_minEdges w hc hkn

/-- **Row `async_2` from row `async_3`** ([Kshemkalyani2025Almost] Thm 8.2). -/
theorem obligation_Kshemkalyani2025Almost_async_2_of_async_3
    (h3 : Claims.dispersion.obligation_Pattanayak2025OptimalAsync_async_3 model_async
      model_async_assumptions) :
    Claims.dispersion.obligation_Kshemkalyani2025Almost_async_2 model_async
      model_async_assumptions := by
  unfold Claims.dispersion.obligation_Kshemkalyani2025Almost_async_2
  exact claimT_time_bigO_mono 2 (fun _ _ w _ => team_le_klogk w.team) h3

/-- **Row `async_0` from row `async_3`** ([Kshemkalyani2019Efficient] via
[Kshemkalyani2025AsyncTCS] Thm 5.1). -/
theorem obligation_Kshemkalyani2019Efficient_async_0_of_async_3
    (h3 : Claims.dispersion.obligation_Pattanayak2025OptimalAsync_async_3 model_async
      model_async_assumptions) :
    Claims.dispersion.obligation_Kshemkalyani2019Efficient_async_0 model_async
      model_async_assumptions := by
  unfold Claims.dispersion.obligation_Kshemkalyani2019Efficient_async_0
  have h1 := claimT_time_bigO_mono (g := fun w => model_async.edges w) 1
    (fun alg C w hw => by
      obtain ⟨hc, -, hkn⟩ := admitted_facts ((Covers_finite _ _ _ _).1 hw)
      exact team_le_edges w hc hkn) h3
  refine claimT_bits_bigO_mono 2 (fun alg C w hw => ?_) h1
  obtain ⟨hc, -, hkn⟩ := admitted_facts ((Covers_finite _ _ _ _).1 hw)
  exact logkD_le w hc hkn

/-- **The time optimality from row `async_3` and the `Ω(k)` row** (the latter is proved as
`AsyncTimeLower.obligation_lb_Kshemkalyani2019Efficient_async_0_generated`). -/
theorem obligation_optimal_time_async_of_async_3
    (h3 : Claims.dispersion.obligation_Pattanayak2025OptimalAsync_async_3 model_async
      model_async_assumptions)
    (hlb : Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_async_0 model_async
      model_async_assumptions) :
    Claims.dispersion.obligation_optimal_time_async model_async model_async_assumptions :=
  ⟨h3, hlb⟩

/-- Row `async_1` ([Kshemkalyani2021NearOptimal] Thm 1.2) conditional on `LinearCertExists`: applies `obligation_Kshemkalyani2021NearOptimal_async_1_of_async_3` to `AsyncLinearTimeCore.obligation_Pattanayak2025OptimalAsync_async_3_of_linearCert h`. -/
theorem obligation_Kshemkalyani2021NearOptimal_async_1_of_linearCert (h : LinearCertExists) :
    Claims.dispersion.obligation_Kshemkalyani2021NearOptimal_async_1 model_async
      model_async_assumptions :=
  obligation_Kshemkalyani2021NearOptimal_async_1_of_async_3
    (AsyncLinearTimeCore.obligation_Pattanayak2025OptimalAsync_async_3_of_linearCert h)

/-- Row `async_2` ([Kshemkalyani2025Almost] Thm 8.2) conditional on `LinearCertExists`: applies `obligation_Kshemkalyani2025Almost_async_2_of_async_3` to `AsyncLinearTimeCore.obligation_Pattanayak2025OptimalAsync_async_3_of_linearCert h`. -/
theorem obligation_Kshemkalyani2025Almost_async_2_of_linearCert (h : LinearCertExists) :
    Claims.dispersion.obligation_Kshemkalyani2025Almost_async_2 model_async
      model_async_assumptions :=
  obligation_Kshemkalyani2025Almost_async_2_of_async_3
    (AsyncLinearTimeCore.obligation_Pattanayak2025OptimalAsync_async_3_of_linearCert h)

/-- Row `async_0` ([Kshemkalyani2019Efficient] Thm 4.1 via [Kshemkalyani2025AsyncTCS] Thm 5.1) conditional on `LinearCertExists`: applies `obligation_Kshemkalyani2019Efficient_async_0_of_async_3` to `AsyncLinearTimeCore.obligation_Pattanayak2025OptimalAsync_async_3_of_linearCert h`. -/
theorem obligation_Kshemkalyani2019Efficient_async_0_of_linearCert (h : LinearCertExists) :
    Claims.dispersion.obligation_Kshemkalyani2019Efficient_async_0 model_async
      model_async_assumptions :=
  obligation_Kshemkalyani2019Efficient_async_0_of_async_3
    (AsyncLinearTimeCore.obligation_Pattanayak2025OptimalAsync_async_3_of_linearCert h)

end MobilityMatters.Survey.Dispersion.RowsAsync
