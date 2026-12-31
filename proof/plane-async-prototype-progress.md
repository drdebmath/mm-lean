# Progress log: plane ASYNC prototype (Phase 3 of replan-2026-11-10)

Owner: implementation sub-agent, 10 Nov 2026. Only new files.

## Inventory (done)
- `Common/Async.lean`: generic events idle/look/compute/move; Move is atomic (jump) and
  evaluated in the configuration seen at Look; bridge `Execution.toAsync_*`.
- `Assemble/Plane.lean`: `PlaneAsync.holdsRun e` = fair round schedule ∧ the run is the
  trace at round boundaries of a fair `Common.Async` execution. Since every round run is
  such a trace, admitted ASYNC runs = fair SSYNC round runs ("SSYNC SEMANTICS").
- Epochs: `RoundEpoch`, `EpochsBetween`, `PlaneGoal.doneWithin` on the round schedule.
- Heriban rule: `Survey/Gathering/HeribanTwoLights.lean` (`rule`, `native_rule`, `step`).
- Sources: Heriban2018Optimally (Alg. 1, ASYNC non-rigid, arbitrary colours; proof by
  configuration graph), Okumura2017Rendezvous (Alg. 1 = Viglietta's; fails in ASYNC rigid
  from colour B, Fig. 2; Thm 3 ASYNC rigid from A).

## Plan
1. `MobilityMatters/Assemble/PlaneAsync.lean` (namespace `MobilityMatters.Assemble.PlaneEvents`):
   phases idle/looked(adv, seen)/moving(target); events look, compute (= Compute + Move-start),
   progress i q (q on the path), arrive (= Move-end); fairness = infinitely many completed
   cycles; embedding of round executions (3n slots per round); goal/epoch transfer.
2. `MobilityMatters/Survey/Gathering/HeribanTwoLightsAsync.lean`: Heriban's rule under the
   event model.
3. `proof/plane-async-prototype.md`: design, relation, migration estimate, decisions.

## Status
- [x] PlaneAsync.lean compiles (event model, roundRun embedding, fairness, goals/epochs transfer,
      round_solves_of_event(_ok), not_solves_of_round, gathers_of_event re-targeting).
- [x] HeribanTwoLightsAsync.lean compiles: compute_eq, run_* lemmas, global system GS/gstep,
      abs_run (simulation), sep_gathered_then_apart (gathered at t=10, apart at t=12).
- [x] HeribanTwoLightsAsyncRigid.lean: heriban_async_rigid (every fair event run with full
      moves gathers; any start, colours, frames), heriban_rounds_rigid (transfer to rounds).
      Axioms clean. Non-rigid extension NOT done (needs distance cycle, Heriban Lemmas 7-9).
- [ ] report

Lean pitfall: `Configuration` is a semireducible def; `Function.update s.conf` terms are not
type-correct at instances transparency, so simp/rw on them fail. Work at the GS level instead.

## Non-rigid (started 10 Nov, after the sweep)
- HeribanTwoLightsAsyncNonRigid.lean: geometry (Ln, double_h_bound, cycle_real), GOwn, exitN,
  g_stepN, frz_stepN, fza_stepN, frz_reachN (distance induction) -- compiled.
- Next: E1N (both white), D1N, HHN, BBM, induction on N = ceil(dist), main theorem.
- Sweep result (tracker): 77 rows = 62 STATED + 15 restricted unchanged; 12 PROVED (SSYNC SEM.)
  all gathering; see report section 7.
- e1n_step/e1n_reach, d1n, hhn, bbm_step compiled; remaining: bbm_reach, induction, main.
- DONE: bbm_reach, e1n_reachG (induction), reach_GN, gathersN, heriban_async, heriban_current_async_runs. Build exit 0, axioms clean, no sorry. Report sections 0, 5.4, 7, 8, 9 written.
