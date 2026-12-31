module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Base
public import MobilityMatters.Survey.Dispersion.RingTimeLower
public import MobilityMatters.Survey.Dispersion.LinearTimeCore
public import MobilityMatters.Survey.Dispersion.RowLemmas
public import MobilityMatters.Survey.Dispersion.GraphFacts
public import MobilityMatters.Survey.Dispersion.Shared.NLeEdges
public import MobilityMatters.Survey.Dispersion.Shared.TeamLeMinedges

@[expose] public section

/-!
# The rows of the variant `base` of `dispersion`, as reductions from a linear-time certificate (hub task 416); unconditional forms in `GeneralStartLinear` (hub task 1181)

Over the generated model `model_base` (`composeTCounted`, identifiers charged `⌈log₂ k⌉` bits),
with the generated statements unchanged as conclusions.  The `O(k)`-round row `base_6`
([Kshemkalyani2025Almost] Thm 8.1 p. 21, arbitrary starts) is proved unconditionally in
`GeneralStartLinear.obligation_Kshemkalyani2025Almost_base_6_at_model` (hub task 1181), by
feeding `SyncLinearSettle.exists_syncLinearCert_unconditional` into the reduction of subtask 497,
`LinearTimeCore.obligation_Kshemkalyani2025Almost_base_6_of_syncLinearCert`.  The local
statements below therefore keep the existence of a rule with a synchronous linear-time
certificate `LinearTimeSpec.SyncLinearCert` (hub task 587) for arbitrary starts as an explicit
hypothesis and are booked PROVED (CONDITIONAL on `SyncLinearCert`); their unconditional
bound-statement forms are in `GeneralStartLinear`.  The printed algorithms of the sources are
not formalised: the program is our completion of the §8.1 sketch (hub task 1181).

| source | Lean name | status |
|---|---|---|
| [Kshemkalyani2025Almost] Thm 8.1 p. 21, row `base_6` | `obligation_Kshemkalyani2025Almost_base_6_of_syncLinearCert` (this file) and `MobilityMatters.Survey.Dispersion.GeneralStartLinear.obligation_Kshemkalyani2025Almost_base_6_at_model` | PROVED (CONDITIONAL on `SyncLinearCert`) for the reduction; PROVED for the generated row unconditionally in `GeneralStartLinear`; the printed algorithm is NOT FORMALISED |
| [Kshemkalyani2021NearOptimal] Thm 1.1 p. 2, row `base_4` | `obligation_Kshemkalyani2021NearOptimal_base_4_of_syncLinearCert` (this file) and `MobilityMatters.Survey.Dispersion.GeneralStartLinear.obligation_Kshemkalyani2021NearOptimal_base_4_at_model` | PROVED (CONDITIONAL on `SyncLinearCert`) for the reduction, from `base_6`: `k ≤ min (m, k D) + 1` on connected instances (`m ≥ n − 1 ≥ k − 1`, `D ≥ 1` when `k ≥ 2`); PROVED for the generated row unconditionally in `GeneralStartLinear`; the algorithm of the source is NOT FORMALISED |
| [Sudo2024NearLinear] Thm 2 p. 13, row `base_5` | `obligation_Sudo2024NearLinear_base_5_of_syncLinearCert` (this file) and `MobilityMatters.Survey.Dispersion.GeneralStartLinear.obligation_Sudo2024NearLinear_base_5_at_model` | PROVED (CONDITIONAL on `SyncLinearCert`) for the reduction, from `base_6`: `k ≤ 2 k log₂ k log₂ min (k, D) + 2` (`k ≥ 3` forces `D ≥ 2`, as `2 m ≤ n D` and `m ≥ n − 1`); PROVED for the generated row unconditionally in `GeneralStartLinear`; the algorithm of the source is NOT FORMALISED |
| survey optimality (time), [Kshemkalyani2025Almost] + [Kshemkalyani2019Efficient] Thm 2.1 p. 5 | `obligation_optimal_time_base_of_syncLinearCert` (this file) and `MobilityMatters.Survey.Dispersion.GeneralStartLinear.obligation_optimal_time_base_at_model` | PROVED (CONDITIONAL on `SyncLinearCert`) for the reduction: upper half from `base_6`, lower half `Ω(k)` unconditional (`RingTimeLower.obligation_lb_Kshemkalyani2019Efficient_base_0_generated`); PROVED for the generated row unconditionally in `GeneralStartLinear` |

The memory slot `O(log₂ (k + D))` is the same in the four rows, so only the time slot is
converted (`claimT_time_bigO_mono`, from the family lemma file `Survey/Dispersion/RowLemmas.lean`,
hub task 696, as is `one_le_D`).  Derived rows are not stronger than `base_6`: they hold with the program of `base_6` (the
certified rule), not with the merge DFS of [Kshemkalyani2021NearOptimal] or the algorithm of
[Sudo2024NearLinear].  Declared deviations of the audit (#198, ruling of 19 Nov 2026) the
results rely on, through the bridge
`LinearTimeBridge.base_6_of_syncLinearCert` (hub task 588): the degree bound `D` stands for
`Δ`; labels in `[0, k)` (narrower than the `poly(k)` identifiers of [Sudo2024NearLinear] and
[Kshemkalyani2025Almost]); co-located agents read and write one another's memory (finding N1,
pre-compute co-located lights); the time is the stabilisation time (dispersion followed by
frozen positions; the sources' local termination is not read).  The graph facts
are `GraphFacts.degree_eq_H` (the family's lemma file) and `n_le_edges` (a wrapper around
`Shared.n_le_edges`).

Import closure (`scripts/check_closure.py`): above the budget of 60, from `RingTimeLower`
(75 files alone; it imports `UniformTime`, which imports every dispersion model), needed for
the `Ω(k)` half of the optimality row.
-/

namespace MobilityMatters.Survey.Dispersion.RowsBase

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.RowLemmas

/-! ## Graph facts on the instances (`degree_eq_H` is `GraphFacts.degree_eq_H`, dedup #4636) -/

open MobilityMatters.Survey.Dispersion.GraphFacts (degree_eq_H)

/-- **A connected graph has at least `n − 1` edges.** -/
theorem n_le_edges (w : GraphAgentInstance) (hc : w.H.Connected) : w.n ≤ instanceEdges w + 1 :=
  MobilityMatters.Survey.Dispersion.Shared.n_le_edges w hc

/-- `2 m ≤ n D`. -/
theorem twoM_le_nD (w : GraphAgentInstance) : 2 * instanceEdges w ≤ w.n * w.D := by
  let := w.hAdj
  unfold instanceEdges
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  calc ∑ v, w.H.degree v ≤ ∑ _v : Fin w.n, w.D :=
        Finset.sum_le_sum (fun v _ => (degree_eq_H w v) ▸ w.G.degree_le v)
    _ = w.n * w.D := by simp

/-- On a connected graph with at least three nodes, the degree bound is at least two. -/
theorem two_le_D (w : GraphAgentInstance) (hc : w.H.Connected) (hn : 3 ≤ w.n) : 2 ≤ w.D := by
  by_contra h
  have h1 := twoM_le_nD w
  have h2 := n_le_edges w hc
  have : w.n * w.D ≤ w.n * 1 := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The facts of an admitted instance of `model_base`: connected, `1 ≤ k ≤ n`. -/
theorem admitted_facts {alg : model_base.Algo} {w : model_base.World}
    (hw : model_base.admits alg w) :
    w.H.Connected ∧ 1 ≤ w.team ∧ w.team ≤ w.n := by
  have hw' : (partsOf axes_base familyGoal).instanceOk axes_base w :=
    (composeU_admits _ _ _ _ _ _).1 hw
  exact ⟨hw'.2.2.2.2.2.2.1 trivial, w.hteam, hw'.1.2⟩

/-! ## The arithmetic of the rows -/

/-- For a connected instance with `k ≤ n` robots, `k ≤ min (m, k D) + 1` (`m` the number of edges): the case `k < 2` is trivial, and for `k ≥ 2` one has `D ≥ 1`, `m ≥ n − 1 ≥ k − 1` and `k ≤ k D`. This converts `O(k)` into `O(min (m, k D))` in row `base_4`. -/
theorem team_le_minEdges (w : GraphAgentInstance) (hc : w.H.Connected) (hkn : w.team ≤ w.n) :
    w.team ≤ 1 * min (instanceEdges w) (w.team * w.D) + 1 :=
  MobilityMatters.Survey.Dispersion.Shared.team_le_minEdges w hc hkn

/-- For a connected instance with `k ≤ n` robots, `k ≤ 2 (k log₂ k log₂ min (k, D)) + 2`: the case `k < 3` is trivial, and for `k ≥ 3` the degree bound satisfies `D ≥ 2`, so both logarithms are at least one. This converts `O(k)` into `O(k log k log min (k, D))` in row `base_5`. -/
theorem team_le_sudo (w : GraphAgentInstance) (hc : w.H.Connected) (hkn : w.team ≤ w.n) :
    w.team ≤ 2 * ((w.team * Nat.log2 w.team) * Nat.log2 (min w.team w.D)) + 2 := by
  rcases Nat.lt_or_ge w.team 3 with h | h
  · omega
  · have hD := two_le_D w hc (by omega)
    have hl1 : 1 ≤ Nat.log2 w.team := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hl2 : 1 ≤ Nat.log2 (min w.team w.D) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_log_of_pow_le (by norm_num) (by simp; omega)
    have : w.team ≤ (w.team * Nat.log2 w.team) * Nat.log2 (min w.team w.D) := by
      calc w.team = (w.team * 1) * 1 := by ring
        _ ≤ (w.team * Nat.log2 w.team) * Nat.log2 (min w.team w.D) := by gcongr
    omega

/-! ## The rows, conditional on a synchronous linear-time certificate -/

/-- **Row `base_6`** ([Kshemkalyani2025Almost] Thm 8.1, p. 21), exactly as generated, given a rule with a
synchronous linear-time certificate for arbitrary starts (subtask 497's reduction).  The
unconditional bound statement is `MobilityMatters.Survey.Dispersion.GeneralStartLinear.obligation_Kshemkalyani2025Almost_base_6_at_model`
(hub task 1181). -/
theorem obligation_Kshemkalyani2025Almost_base_6_of_syncLinearCert
    (h : ∃ (ds : ℕ) (_ : 1 ≤ ds) (rule : AsyncLinearTimeSpec.ARule ds)
      (init : ∀ D, AsyncLinearTimeSpec.AMem ds D) (C : ℕ),
      LinearTimeSpec.SyncLinearCert ds rule init C) :
    Claims.dispersion.obligation_Kshemkalyani2025Almost_base_6 model_base
      model_base_assumptions :=
  LinearTimeCore.obligation_Kshemkalyani2025Almost_base_6_of_syncLinearCert h

/-- **Row `base_4`** ([Kshemkalyani2021NearOptimal] Thm 1.1, p. 2), exactly as generated, given the
certificate: `O(k) ⊆ O(min (m, k D))` on the covered instances.  The unconditional bound
statement is `MobilityMatters.Survey.Dispersion.GeneralStartLinear.obligation_Kshemkalyani2021NearOptimal_base_4_at_model` (hub task 1181). -/
theorem obligation_Kshemkalyani2021NearOptimal_base_4_of_syncLinearCert
    (h : ∃ (ds : ℕ) (_ : 1 ≤ ds) (rule : AsyncLinearTimeSpec.ARule ds)
      (init : ∀ D, AsyncLinearTimeSpec.AMem ds D) (C : ℕ),
      LinearTimeSpec.SyncLinearCert ds rule init C) :
    Claims.dispersion.obligation_Kshemkalyani2021NearOptimal_base_4 model_base
      model_base_assumptions := by
  unfold Claims.dispersion.obligation_Kshemkalyani2021NearOptimal_base_4
  refine claimT_time_bigO_mono 1 (fun alg C w hw => ?_)
    (obligation_Kshemkalyani2025Almost_base_6_of_syncLinearCert h)
  obtain ⟨hc, -, hkn⟩ := admitted_facts ((Covers_finite _ _ _ _).1 hw)
  exact team_le_minEdges w hc hkn

/-- **Row `base_5`** ([Sudo2024NearLinear] Thm 2, p. 13), exactly as generated, given the certificate:
`O(k) ⊆ O(k log k log min (k, D))` on the covered instances.  The unconditional bound
statement is `MobilityMatters.Survey.Dispersion.GeneralStartLinear.obligation_Sudo2024NearLinear_base_5_at_model` (hub task 1181). -/
theorem obligation_Sudo2024NearLinear_base_5_of_syncLinearCert
    (h : ∃ (ds : ℕ) (_ : 1 ≤ ds) (rule : AsyncLinearTimeSpec.ARule ds)
      (init : ∀ D, AsyncLinearTimeSpec.AMem ds D) (C : ℕ),
      LinearTimeSpec.SyncLinearCert ds rule init C) :
    Claims.dispersion.obligation_Sudo2024NearLinear_base_5 model_base
      model_base_assumptions := by
  unfold Claims.dispersion.obligation_Sudo2024NearLinear_base_5
  refine claimT_time_bigO_mono 2 (fun alg C w hw => ?_)
    (obligation_Kshemkalyani2025Almost_base_6_of_syncLinearCert h)
  obtain ⟨hc, -, hkn⟩ := admitted_facts ((Covers_finite _ _ _ _).1 hw)
  exact team_le_sudo w hc hkn

/-- **Survey optimality (time)**, exactly as generated, given the certificate: the upper half is
`base_6`, the lower half `Ω(k)` is unconditional (Kshemkalyani–Ali 2019, Thm 2.1, p. 5).  The
unconditional bound statement is `MobilityMatters.Survey.Dispersion.GeneralStartLinear.obligation_optimal_time_base_at_model` (hub task 1181). -/
theorem obligation_optimal_time_base_of_syncLinearCert
    (h : ∃ (ds : ℕ) (_ : 1 ≤ ds) (rule : AsyncLinearTimeSpec.ARule ds)
      (init : ∀ D, AsyncLinearTimeSpec.AMem ds D) (C : ℕ),
      LinearTimeSpec.SyncLinearCert ds rule init C) :
    Claims.dispersion.obligation_optimal_time_base model_base model_base_assumptions :=
  ⟨obligation_Kshemkalyani2025Almost_base_6_of_syncLinearCert h,
    RingTimeLower.obligation_lb_Kshemkalyani2019Efficient_base_0_generated⟩

end MobilityMatters.Survey.Dispersion.RowsBase
