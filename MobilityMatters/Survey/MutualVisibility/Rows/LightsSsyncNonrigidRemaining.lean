module

public import MobilityMatters.Survey.MutualVisibility.Readiness
public import MobilityMatters.Formalization.Bound.MutualVisibility.LightsSsyncNonrigid
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Sharma2015Optimal

@[expose] public section

/-!
# Mutual visibility, "Lights, SSYNC, non-rigid": the outstanding rows (hub task #919)

Model `model_lights_ssync_nonrigid` (contract: note of hub task #919, 26 Nov 2026; source audit
#294).  The 2-colour row of [Sharma2015Optimal] is proved in subtask #1706; the other two rows
follow from it here.  The program behind all three is the accepted one-state program of #920
(`fsta-ssync`) ported to lights with a constant light (`Solver.two_colour_solver_exists`, #1723):
the rows are existence statements, and they are proved by that program, not by the sources' own
algorithms (Algorithm 1 of [Sharma2015Optimal], the algorithm of [DiLuna2017Mutual]), which are
not formalised.  The goal reads positional stopping (`StoppedFrom`), which is more demanding than
the sources' explicit termination (PE-weak-termination, engine task #1405).  Each derivation
keeps the non-vacuity conjunct of `MeetsOn` (an admitted instance exists); Bindings.json lists no
extra witness for these rows.

| source | row (bound statement `Claims.mutual_visibility.<row>_at_model`) | Lean | status |
|---|---|---|---|
| [Sharma2015Optimal] Thm 3(a) p. 198, Thm 6 p. 207 (2 colours) | `obligation_Sharma2015Optimal_lights_ssync_nonrigid_1` | `LightsSsyncNonrigid.Sharma2015Optimal.obligation_Sharma2015Optimal_lights_ssync_nonrigid_1_discharged` | PROVED (#1706; program: #920 port, existence only) |
| [DiLuna2017Mutual] Thm 1.2(c) p. 6, Thm 4.1 p. 39 (3 colours) | `obligation_DiLuna2017Mutual_lights_ssync_nonrigid_0` | `obligation_DiLuna2017Mutual_lights_ssync_nonrigid_0_discharged` | PROVED here, from the 2-colour row by weakening the colour bound (`claimT_colours_mono`); program: #920 port, existence only |
| survey optimality, upper half (2 colours) | `obligation_optimal_colours_lights_ssync_nonrigid_upper` | `obligation_optimal_colours_lights_ssync_nonrigid_upper_discharged` | PROVED here: the 2-colour row itself (`Readiness.optimal_colours_lights_ssync_nonrigid_upper_of`); program: #920 port, existence only |
| [DiLuna2017Mutual] fn. 1 p. 55 (one-colour lower bound) | `obligation_lb_DiLuna2017Mutual_lights_ssync_nonrigid_0` | — | NOT STATED (weak termination; waits on engine task #1405) |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigidRemaining

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

/-- Weakening the colour bound of a team-class claim from `atMost f` to `atMost g`, `f ≤ g`. -/
theorem claimT_colours_mono {M : Model} {a b t : Bound M.World} {f g : M.World → ℕ}
    (hfg : ∀ w, f w ≤ g w) (h : ClaimT M a (Bound.atMost f) b t) :
    ClaimT M a (Bound.atMost g) b t := by
  obtain ⟨alg, C, hin, hc, hb, ht, hs⟩ := h
  exact ⟨alg, C, hin, fun w hw => (hc w hw).trans (hfg w), hb, ht, hs⟩

/-- [DiLuna2017Mutual] Theorem 1.2(c): three colours suffice; from the two colours of
[Sharma2015Optimal]. -/
theorem obligation_DiLuna2017Mutual_lights_ssync_nonrigid_0_discharged :
    Claims.mutual_visibility.obligation_DiLuna2017Mutual_lights_ssync_nonrigid_0_at_model :=
  claimT_colours_mono (fun _ => by norm_num)
    LightsSsyncNonrigid.Sharma2015Optimal.obligation_Sharma2015Optimal_lights_ssync_nonrigid_1_discharged

/-- The upper half of the colour optimality: the two-colour row. -/
theorem obligation_optimal_colours_lights_ssync_nonrigid_upper_discharged :
    Claims.mutual_visibility.obligation_optimal_colours_lights_ssync_nonrigid_upper_at_model :=
  Readiness.optimal_colours_lights_ssync_nonrigid_upper_of _ _
    LightsSsyncNonrigid.Sharma2015Optimal.obligation_Sharma2015Optimal_lights_ssync_nonrigid_1_discharged

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigidRemaining
