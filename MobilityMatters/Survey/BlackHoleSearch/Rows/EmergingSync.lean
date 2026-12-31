module

public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.EmergingSync
public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChain
public import MobilityMatters.Survey.BlackHoleSearch.Shared.EsolvesNotOne

@[expose] public section

/-!
# The rows of `black-hole-search/emerging_sync` over the generated model (hub task 400)

The two rows of the variant "Eventually emerging black hole, synchronous agents, arbitrary
graphs", stated over `model_emerging_sync` with the reading of the accepted audit (hub task 173,
commit `5dd6379b`; rulings ES1, ES2, ES3).

| source | Lean name | status |
|---|---|---|
| [Kaur2026Black] Theorem 3.1, Remark 3.2 (4 agents, `poly(n)` rounds after the appearance) | `obligation_Kaur2026Black_emerging_sync_0` | PROVED (from `EmergingSyncUxs.uxs_poly`, hub task 448, and `EmergingSyncChain.chain_solves`, hub task 449; over simple 2-connected graphs, E7) |
| optimality: [Kaur2026Black] Theorem 3.1 ∧ [Bonnet2026Searching] Theorem 1 | `obligation_optimal_agents_emerging_sync` | PROVED: upper half as above, lower half `lower_emerging_sync` (whether three agents suffice stays open, ES3) |

**How the upper bound is obtained.** `uxs_poly` gives, for one exponent `c`, a universal
exploration sequence `L n` of length at most `(n + 1) ^ c` for the simple 2-connected port
graphs on `n` nodes ([Kaur2026Black] p. 20, citing Reingold; Aleliunas et al.); `chain_solves`
gives one algorithm with four agents (the cautious chain movement of §3.1 along the sequence,
repeated forever, Remark 3.2) and a constant `C` locating the black hole within
`C * (|L n| + 1)` rounds after its appearance on every instance.  The time is therefore at most
`C * (n + 1) ^ c + C`: the `poly(n)` of the survey with the exponent `p = c`.  The bound counts
the rounds after the appearance (`EventualCostBound`), as [Kaur2026Black] p. 4 does.

**Declared deviations of the audit the proofs rely on** (hub task 173):
* E7 / ES1: the instances are **simple 2-connected** port graphs (`GraphInst`), while Kaur works on
  all connected graphs: the upper bound is proved on fewer graphs (the universality of `L` is
  asked only for them); the lower bound's ring of five nodes is an instance.
* E2: memory is not measured (`bits = 0`); the `O(log n)` memory of Remark 3.2 stays text.
* E8: a view lists only the active co-located agents; the upper bound holds for agents blind to
  terminated mates (weaker agents, so it transfers to the paper's), and the lower bound
  certifies only such agents (ES2, with #172's S2 qualification).
* The goal (`ESolves` with `SSolved`) asks every survivor to terminate with a port path to the
  black hole, and the home base is not safe from time `1`: stricter than the paper's (C1, ES0).
* ES3: the survey records "3 or 4" as tight; this file proves the conjunction as generated
  (four suffice in polynomial time, two do not), which is a gap: whether three suffice stays
  open (`open_emerging_sync_black_hole_search_0`).
* Not modelled: node storage, so the depth-first `O(m)` variant of Remark 3.3 stays text.

The lower half repeats the bridge of `GeneratedEmerging.lb_emerging_sync` (no row file imports
another row's proof file): teams of at most one agent fail by the initial black hole
(`erun_zero`, `sync_one_agent_fails`) and two agents fail on the ring of five nodes
(`BlackHoleEmerging.two_agents_fail_emerging`, [Bonnet2026Searching] Theorem 1).
`lower_emerging_sync_met`: the class of the lower half is met by the algorithm of the upper half.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.RowsEmergingSync

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Papers.BlackHoleSyncModel
open MobilityMatters.Papers.BlackHoleEmerging MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxs
open MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChain

/-- The ring of five nodes, as a graph instance (a simple 2-connected graph). -/
def ring5Inst : GraphInst where
  n := 5
  D := 2
  G := ring 5 (by norm_num) 2 le_rfl
  h := 0
  noLoops := ring_noLoops (n := 5) (by norm_num) le_rfl
  twoConnected := ring_twoConnected (n := 5) (by norm_num) le_rfl

/-- Every instance of the variant is admitted (no sense of direction). -/
theorem admitted_emerging_sync (alg : Algo axes_emerging_sync)
    (w : World axes_emerging_sync.topology) : model_emerging_sync.admits alg w :=
  fun h => nomatch h

/-- **The upper bound, from its two parts**: a universal exploration sequence of length at most
`(n + 1) ^ c` (`uxs_poly`) and the cautious chain movement (`chain_solves`) give one algorithm with
four agents that solves every instance within `C * (n + 1) ^ c + C` rounds after the appearance. -/
theorem upper_emerging_sync :
    ∃ p : ℕ, ClaimT model_emerging_sync (Bound.atMost (fun _ => 4)) (Bound.finite)
      (Bound.finite) (Bound.bigO (fun w => (model_emerging_sync.size w + 1) ^ p)) := by
  obtain ⟨c, hc⟩ := uxs_poly
  choose L hLlen hLuniv using hc
  obtain ⟨alg, hteam, C, hall⟩ := chain_solves L hLuniv
  refine ⟨c, alg, 0, ⟨⟨ring5Inst, admitted_emerging_sync alg _, ?_⟩, trivial, trivial,
    ⟨⟨C, fun w _ => ?_⟩, fun w _ => ⟨_, (hall w).2⟩⟩, fun w _ => (hall w).1⟩⟩
  · show team axes_emerging_sync alg ≤ 4
    rw [hteam]
  · have h1 : model_emerging_sync.time alg w ≤
        C * ((L (size axes_emerging_sync.topology w)).length + 1) :=
      cost_le axes_emerging_sync alg w _ (hall w).2
    have h2 := hLlen (size axes_emerging_sync.topology w)
    have h3 : C * ((L (size axes_emerging_sync.topology w)).length + 1) ≤
        C * ((size axes_emerging_sync.topology w + 1) ^ c + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    show model_emerging_sync.time alg w ≤
      C * (size axes_emerging_sync.topology w + 1) ^ c + C
    calc model_emerging_sync.time alg w
        ≤ C * ((size axes_emerging_sync.topology w + 1) ^ c + 1) := h1.trans h3
      _ = C * (size axes_emerging_sync.topology w + 1) ^ c + C := by ring

/-- **[Kaur2026Black] Theorem 3.1 with Remark 3.2, over the generated model**: four agents that
know `n` locate an eventually-emerging black hole in time polynomial in `n` after its
appearance.  PROVED from the subtask lemmas `uxs_poly` and `chain_solves`. -/
theorem obligation_Kaur2026Black_emerging_sync_0 :
    Claims.black_hole_search.obligation_Kaur2026Black_emerging_sync_0
      model_emerging_sync model_emerging_sync_assumptions :=
  upper_emerging_sync

/-! ## The lower half: the bridge of `GeneratedEmerging.lb_emerging_sync`, repeated here because a
row file imports no other row's proof file -/

/-- No agent, or one agent, fails (the initial black hole: `erun_zero`, `sync_one_agent_fails`). -/
theorem esolves_lt_two {V : Type} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (hG : NoLoops G)
    (P : SProtocol ℕ ℕ D) (h u v : V) (hu : u ≠ h) (hv : v ≠ h) (huv : u ≠ v) (k : ℕ)
    (hk : k < 2) : ¬ ESolves G h P k :=
  Shared.EsolvesNotOne.esolves_not_one G hG P h u v hu hv huv k hk

/-- On the ring of five nodes no team of at most two agents solves the problem
([Bonnet2026Searching] Theorem 1: `two_agents_fail_emerging`). -/
theorem ring5_le_two_fails (P : SProtocol ℕ ℕ 2) (k : ℕ) (hk : k ≤ 2) :
    ¬ ESolves (ring 5 (by norm_num) 2 le_rfl) 0 P k := by
  rcases Nat.lt_or_eq_of_le hk with hk | rfl
  · exact esolves_lt_two _ (ring_noLoops (n := 5) (by norm_num) le_rfl) P 0 1 2 (by decide)
      (by decide) (by decide) k hk
  · exact two_agents_fail_emerging 5 le_rfl P

/-- At most two agents fail on the ring of five nodes, in the generated model. -/
theorem lower_emerging_sync :
    QuestionOn model_emerging_sync (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite
      Bound.finite Bound.finite := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have hk : team axes_emerging_sync alg ≤ 2 := ha ring5Inst
  have hsol := hall ring5Inst (fun h => nomatch h) trivial
  change ESolves (ring 5 (by norm_num) 2 le_rfl) (0 : ZMod 5)
    (proto axes_emerging_sync (alg : Algo axes_emerging_sync) ring5Inst)
    (team axes_emerging_sync alg) at hsol
  exact ring5_le_two_fails _ _ hk hsol

/-- The class of the lower half is inhabited, and met by the algorithm of the upper half. -/
theorem lower_emerging_sync_met :
    ∃ alg : model_emerging_sync.Algo, ∃ w : model_emerging_sync.World,
      model_emerging_sync.admits alg w ∧ model_emerging_sync.Solves alg w := by
  obtain ⟨c, hc⟩ := uxs_poly
  choose L _ hLuniv using hc
  obtain ⟨alg, -, C, hall⟩ := chain_solves L hLuniv
  exact ⟨alg, ring5Inst, admitted_emerging_sync alg _, (hall ring5Inst).1⟩

/-- **The survey's optimality row** (four agents suffice in polynomial time, two do not):
the conjunction of `obligation_Kaur2026Black_emerging_sync_0` and of the lower bound of
[Bonnet2026Searching] Theorem 1. -/
theorem obligation_optimal_agents_emerging_sync :
    Claims.black_hole_search.obligation_optimal_agents_emerging_sync
      model_emerging_sync model_emerging_sync_assumptions :=
  ⟨upper_emerging_sync, lower_emerging_sync⟩

end MobilityMatters.Survey.BlackHoleSearch.RowsEmergingSync
