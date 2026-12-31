module

public import MobilityMatters.Survey.BlackHoleSearch.Models.AsyncWhiteboards
public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.AsyncWhiteboards
public import MobilityMatters.Formalization.Claims.BlackHoleSearch.AsyncWhiteboards
public import MobilityMatters.Papers.Dobrev2006Searching
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.Relabel

@[expose] public section

/-!
# Black hole search, `async-whiteboards`: the lower bound `Δ + 1` (hub task 614)

A lemma file of the family (variant `async-whiteboards`, model `Models.model_async_whiteboards`):
the one copy of the proof of the survey's lower bound, used by
`GeneratedWhiteboards.lb_async_whiteboards` and `RowsAsyncWhiteboards.lower_async_whiteboards`
(which used to repeat it).  It proves [Dobrev2006Searching] Thm 3.4 p.9, the obligation
`lb_Dobrev2006Searching_async_whiteboards_0` (at least `Δ + 1` agents), as `lb_async_whiteboards`;
the status row of this result is kept only in `GeneratedWhiteboards.lean`, so that the trackers
count it once.

For every `d ≥ 3`, no algorithm of at most `d` agents (knowing `n`, and `d` as the bound on the
ports) solves every simple 2-connected instance of maximum degree at most `d`: on `d + 4` nodes,
the graph of Theorem 3.4 (`Papers.Dobrev2006Searching.theorem3_4_cover`, inside the paper's range
`3 ≤ Δ ≤ n - 4`), relabelled onto `Fin (d + 4)` (`Lemmas/Relabel.lean`), defeats it.  The goal is
the covering walk (audit of hub task 170, W0), weaker than the per-edge goal of D06 §2.1, so the
lower bound implies the per-edge one.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.LowerBound

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Survey.BlackHoleSearch.Relabel

/-- **The survey's lower bound [Dobrev2006Searching] for `async-whiteboards`: at least `Δ + 1`
agents — PROVED in the generated model.**  For every `d ≥ 3`, no algorithm of at most `d`
agents solves every simple 2-connected instance of maximum degree at most `d`: on `d + 4` nodes,
the graph of Theorem 3.4, relabelled onto `Fin (d + 4)`, defeats it. -/
theorem lb_async_whiteboards :
    Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_whiteboards_0
      model_async_whiteboards model_async_whiteboards_assumptions := by
  refine ⟨3, fun d hd => ?_⟩
  rintro ⟨alg, hag, -, -, -, ⟨w₀, -, -⟩, hall⟩
  have hk : (alg : KnownAlgo .async).k ≤ d := hag w₀
  obtain ⟨V, hV, G, h, b, hcard, h2c, hdeg, -, hnl, hbh, hns⟩ :=
    Papers.Dobrev2006Searching.theorem3_4_cover (d + 4) d d hd le_rfl le_rfl
      ((alg : KnownAlgo .async).P (d + 4) d) (alg : KnownAlgo .async).k hk
  let e : V ≃ Fin (d + 4) := (Fintype.equivFin V).trans (finCongr hcard)
  let w : GraphInst :=
    { n := d + 4, D := d, G := relabel G e, h := e h, noLoops := noLoops_relabel e hnl,
      twoConnected := twoConnected_relabel e h2c }
  have hwdeg : model_async_whiteboards.degree w ≤ d := by
    change Finset.univ.sup (relabel G e).degree ≤ d
    exact Finset.sup_le fun y _ => maxDegreeLE_relabel e hdeg y
  have hsol := hall w (fun h => nomatch h) hwdeg
  change ∀ b', b' ≠ e h → SolvesCover (relabel G e) (e h) b'
    ((alg : KnownAlgo .async).P (d + 4) d) (alg : KnownAlgo .async).k at hsol
  exact hns ((solvesCover_relabel_iff G e h b _ _).mp
    (hsol (e b) (fun hc => hbh (e.injective hc))))

end MobilityMatters.Survey.BlackHoleSearch.LowerBound
