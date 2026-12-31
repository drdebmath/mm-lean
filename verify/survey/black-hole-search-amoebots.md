# Tracker: black-hole-search-amoebots

Rows of `MobilityMatters/Formalization/Claims/BlackHoleSearchAmoebots/`, all from [DiLuna2026Proximity].
Models: `model_proximity` and `model_exact` of `Survey/BlackHoleSearchAmoebots/ParticleModel.lean`
(hand-written, hub task 6801), bound on 23 Dec 2026.

| # | variant | obligation (`Claims.black_hole_search_amoebots.…`) | source | status |
|---|---|---|---|---|
| 1 | `proximity` | `obligation_DiLuna2026Proximity_proximity_0` | Theorem 5, algorithm OPBHS | PROVED (`ProximityLinear.row_proximity_0`) — hub tasks 7379 and 7391, accepted 27 Dec 2026 (Lean 96c25d726, ec085362d; user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: the witness is a two-colour rule of our own, not OPBHS, whose printed tables loop on an admitted 7 x 7 rhombus (`theorem5_printed_false`, hub task 6802); the row was restated on 27 Dec 2026 with O(N) rounds, proved with constant 18; the lower half Omega(N) of the survey's Theta(N) is row 4; the model admits no Delta start |
| 2 | `proximity` | `obligation_lb_DiLuna2026Proximity_proximity_1` | Corollary 2, three particles with one colour | STATED ONLY. Uniform shape since 23 Dec 2026, equivalent to `cor2_three_one` (`uniform_proximity_iff`); the per-instance shape it had before is false (`not_needs_proximity`) |
| 3 | `exact` | `obligation_lb_DiLuna2026Proximity_exact_1` | Theorems 3 and 4 | STATED ONLY. Uniform shape since 23 Dec 2026, equivalent to `thm3 ∧ thm4` (`uniform_exact_iff`); the per-instance shape is false (`not_needs_exact`). `thm3_fresh` (hub task 6812) proves Theorem 3 when rotations are chosen anew at each look; `oneColourFixed_thm3` (hub task 7367, Lean 014d31d6a) proves the fixed-rotation `thm3`; `thm4` is open |
| 4 | `proximity` | `obligation_lb_DiLuna2026Proximity_proximity_2` | Theorem 5, lower half (p. 22, one sentence) | PROVED (`ProximityTimeLower.row_lb_proximity_2`) — hub task 7397, accepted 27 Dec 2026 (Lean e474ca7d4; user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'); the row was stated in the generator on 27 Dec 2026 as `NeedsOmegaTimeT` over the number of nodes. Caveat: the black hole is chosen by the adversary, so the bound is not made for each place of it; up to 18 nodes need not be visited, unlike the source's sentence that each is |
