# Uniform deployment by robots with limited visibility on rings (`uniform-deployment-myopic`): the status of the obligations

Three variants, each with a hand-written model that the coordinator accepted as the variant's model
(hub tasks 837 to 839, contracts 893 to 895). `scripts/formalize.py` binds the rows to these models
(`Formalization/Bound/UniformDeploymentMyopic/`, table `HAND_WRITTEN_BINDINGS`).

The three rows of `explicit-termination` are one impossibility, as are the three of `no-direction`:
the survey records the impossible case under the lower bound and under two measures.

| Variant | Obligation | Status | Source and remarks |
|---|---|---|---|
| `explicit-termination` | `obligation_lb_Shibata2026Myopic_explicit_termination_0` | PROVED (`RowsExplicitTermination.obligation_lb_Shibata2026Myopic_explicit_termination_0_at_model`) — hub tasks 837 and 6103, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding of 22 Dec 2026). Earlier: STATED ONLY | [Shibata2026Myopic] Thm 3 (p. 514) |
| `explicit-termination` | `obligation_optimal_colours_explicit_termination` | PROVED (`RowsExplicitTermination.obligation_optimal_colours_explicit_termination_at_model`) — hub tasks 837 and 6103, accepted 22 Dec 2026 (as above). Earlier: STATED ONLY | the same impossibility |
| `explicit-termination` | `obligation_optimal_visibility_explicit_termination` | PROVED (`RowsExplicitTermination.obligation_optimal_visibility_explicit_termination_at_model`) — hub tasks 837 and 6103, accepted 22 Dec 2026 (as above). Earlier: STATED ONLY | the same impossibility |
| `no-direction` | `obligation_lb_Shibata2026Myopic_no_direction_0` | PROVED (`RowsNoDirection.obligation_lb_Shibata2026Myopic_no_direction_0_at_model`) — hub tasks 838 and 6104, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding of 22 Dec 2026). Earlier: STATED ONLY | [Shibata2026Myopic] Thm 1 (p. 513); the hard instance has 12 nodes and 4 robots |
| `no-direction` | `obligation_optimal_colours_no_direction` | PROVED (`RowsNoDirection.obligation_optimal_colours_no_direction_at_model`) — hub tasks 838 and 6104, accepted 22 Dec 2026 (as above). Earlier: STATED ONLY | the same impossibility |
| `no-direction` | `obligation_optimal_visibility_no_direction` | PROVED (`RowsNoDirection.obligation_optimal_visibility_no_direction_at_model`) — hub tasks 838 and 6104, accepted 22 Dec 2026 (as above). Earlier: STATED ONLY | the same impossibility |
| `ssync-quiescent` | `obligation_Shibata2026Myopic_ssync_quiescent_0` | STATED ONLY | [Shibata2026Myopic] Thm 4 (p. 525). Algorithms 1, 2 and 4 as printed deadlock on an admitted start of 6 nodes and 2 robots (`SsyncQuiescentThm4.literal_reading_fails_worldN`, hub task 3315); the row needs a repaired protocol |

The visibility lower bound of [Shibata2026Myopic] Theorem 2 (p. 513) is PROVED as `visibility_lb` in the
model file of `ssync-quiescent`; the survey has no row for it.
