# Gathering row 41 (`two-fcom`): two colours do not suffice, even with termination

Status: **PROVED, 11 Nov 2026** — `TwoFcomTerminate.obligation_lb_Otaka2026TwoState_two_fcom_0_discharged`
(row 41) and `TwoFcomTerminate.obligation_optimal_colours_two_fcom_discharged` (row 42), in
`MobilityMatters/Survey/Gathering/TwoFcomTerminate.lean`; axioms propext, Classical.choice, Quot.sound.

Row: `obligation_lb_Otaka2026TwoState_two_fcom_0` over `model_two_fcom` — no uniform FCOM
program with at most two colours gathers every instance; programs may terminate
(`axes_two_fcom.terminate`), ASYNC event runs, non-rigid moves `δ = 1`, unit `known`.
Previous state: `proof/plane-fcom-keep-terminate.md` §13 (adversary design, open "commit"
lemma), replays `search/plane-async/two_colour_terminate{,_macro,_bands}.py`.

## 1. The adversary (round runs, mirror frames, full moves)

Frames: as in `TwoRobotMirror` (scale 1; each robot sees itself at the origin and the other at
`(r, 0)`), so a robot's view is `(r, b)`, `b` the other's colour, and its outcome is
`(D(r,b), n(r,b), halt(r,b))`.  Types of a view: **H** (halt), **G** (`D = (r,0)`, go to the
other), **S** (`D = 0`), **M** (anything else: a genuine move).  Rounds: an active set of
robots that have not terminated; each active robot looks, computes, and (unless its view
halts) arrives; a halting robot computes, does not move, and has no event afterwards.

**Certificate at `d`**: every colour at `d` is H, S or G.  Then the FSYNC run from two robots of
the initial colour at distance `d` keeps the colours equal and both views equal: both stay,
swap, or terminate together (apart).  Never gathered.

**No certificate at any `d`** (so every distance has an M colour).  Start at distance 1, both
with the initial colour.  While both robots run, the round is:
* both views H: activate both — both terminate apart;
* exactly one view H (a **commit**; `u` the robot whose view is H, `v` the other): the colours
  differ (one view H, the other not), so `v`'s view is the other colour, hence **M** (no
  certificate at `r`, two colours).  Look ahead along the *chain*: the configurations obtained
  by activating `v` alone repeatedly.  If every configuration of the chain is again a commit
  with the same `u` (**infinite chain**), activate both; otherwise activate `v` alone;
* no view H: activate both unless they would meet, else the robot `turn` alone (and flip
  `turn`); a single activation is safe (Otaka's argument: unsafe ⇒ certificate);
* one robot running: activate it.

**Why it works.**
* Positions stay apart in every round: genuine moves (M) never land on the other robot;
  halting robots do not move; normal rounds as in `TwoRobotMirror`.
* **The commit lemma.**  Activating both or `v` alone moves `v` in the same way (its view is
  the same); only `u`'s fate differs.  If the chain is infinite and we activate both, `u`
  terminates with colour `h` and `v` sits where the chain puts it, `chain₁`.
  - `h` = `u`'s colour in the chain: then the survivor `v` sees exactly what it sees in the
    chain (same distance, same colour), so its moves follow the chain for ever; at every chain
    configuration `v`'s view is M (commit), so it never reaches `u`.
  - `h` ≠ `u`'s colour: at `chain₁`, `u`'s view (`v`'s colour) is H and `v`'s (`u`'s colour) is
    not, so the two colours differ and `h` is `v`'s colour at `chain₁`, whose view is H: the
    survivor terminates apart at its next activation.
* **Fairness.**  If both robots run for ever and robot `k` is activated finitely often, then
  after some time every round activates the other robot only: normal rounds would activate
  `k` (both, or `turn = k` at the latest the second time), so all rounds are commit rounds
  with a finite chain; but a finite chain reaches a non-commit configuration after finitely
  many solo rounds.  Contradiction.  The survivor is activated every round.

The event run: round `t` occupies the times `6t … 6t+5` (looks, computes, arrivals; no arrival
for a halting robot); a terminated robot is never in an active set again, so it has no event
after its terminating *Compute*; every robot that never terminates completes a cycle in every
round in which it is active.

## 2. Replay check

`search/plane-async/row41_adversary.py`: the adversary above (lookahead 60) against all 1296
colour-only programs and 3000 random 4-band distance programs (each from both initial
colours): 8592 runs, 0 failures (never gathered, fair proxy, the mover's view M in every
commit).  Sanity: "always the mover alone" gives 57 unfair runs.

## 3. Lean plan (`Survey/Gathering/TwoFcomTerminate.lean`)

1. The event run of a round policy with halting (`6t + k` slots) and its round lemma.
2. Types of views; round lemmas on configurations (`TwoRobotMirror.stepM_*`).
3. Certificate run; adaptive run with the commit lookahead; invariants; fairness.
4. Admissibility, non-gathering, the row; rows 41, 42 booked with `two_fcom_nonvacuousT` and
   `FcomAlg5.obligation_optimal_colours_two_fcom_of_lb`.

## 4. Progress log

* 11 Nov 2026: paper argument (§1), replay check (§2).
* 11 Nov 2026: `Survey/Gathering/TwoFcomTerminate.lean` compiles up to the adaptive run: the
  event run of a round policy with termination (`theRun`, `theRun_state`, `runSlots_eq`), views
  and per-round apartness (`apart_single`, `apart_both`, `apart_halt_move`, `mover_genuine`), the
  policy `polA` with the lookahead `ChainInf`, the modes R1/R3/SE/SH and **`commit_inf_step`**
  (the commit lemma), `inv_step`, `fair_rounds` (starvation ⇒ infinite chain).  Next: the
  certificate run, the event-level admissibility, the row.
* 11 Nov 2026 (second lane): the event level and the rows, all compiled.
  - Inside a round (`theRun_step`, `theRun_state2`, `theRun_state4`, `run_phase_ne`, `slot_robot`):
    the state after the *Looks* is `lookSt`, after the *Computes* `compSt`.
  - `haltsAt_round`: a terminating *Compute* of the event run is the *Compute* of an active robot
    whose view terminates (`hl`); `halts_of_active`, `completes_of_active`.
  - `no_event_after`: after its terminating *Compute* a robot has no event (later in its round its
    *Arrive* slot is idle; in later rounds it is never active, `stopped_forever`).
  - `fair_event`, `admitted_theRun`: `PlaneEventAdmitted` of the generated model for every policy
    that activates waiting robots only and, round after round, activates each robot again or has
    stopped it (`polC`: trivially; `polA`: `fair_rounds`).
  - `not_holds_of_apart`: apart at every round start (time `6 t`) ⇒ the gathering goal fails.
  - `startT`/`instT` (`0`, `(d, 0)` with `d` a certificate with termination, else `(1, 0)`),
    `term_not_solves`, `fcom_questionT`, and the rows:
    `obligation_lb_Otaka2026TwoState_two_fcom_0_discharged` (row 41; non-vacuity
    `FcomAlg5.two_fcom_nonvacuousT`) and `obligation_optimal_colours_two_fcom_discharged` (row 42,
    `FcomAlg5.obligation_optimal_colours_two_fcom_of_lb`).
  - Build: `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.Gathering.TwoFcomTerminate`, exit 0;
    `#print axioms` on both rows and on `two_fcom_nonvacuousT`: propext, Classical.choice, Quot.sound.
  - Module not yet imported from `MobilityMatters.lean` (the main session adds
    `import MobilityMatters.Survey.Gathering.TwoFcomTerminate`).
