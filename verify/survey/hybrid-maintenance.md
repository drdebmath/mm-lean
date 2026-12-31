# Dynamic maintenance of tile structures by hybrid agents (`hybrid-maintenance`): the status of the obligations

Four variants, each with a hand-written model that the coordinator accepted as the variant's model
(hub tasks 822 to 825). `scripts/formalize.py` binds the rows to these models
(`Formalization/Bound/HybridMaintenance/`, table `HAND_WRITTEN_BINDINGS` and the two checks files).
The rows leave the time free: the survey records no time bound that the model could state.

| Variant | Obligation | Status | Source and remarks |
|---|---|---|---|
| `line` | `obligation_Nokhanji2023Dynamic_line_0` | PROVED (`RowsLine.obligation_Nokhanji2023Dynamic_line_0`) — hub task 6148, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding of 22 Dec 2026). Earlier: STATED ONLY | [Nokhanji2023Dynamic] Thm 3 (p. 27). Another algorithm than the paper's DLR1 |
| `line-many` | `obligation_Nokhanji2023Dynamic_line_many_0` | PROVED (`RowsLineMany.obligation_Nokhanji2023Dynamic_line_many_0`) — hub task 6088, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding of 22 Dec 2026). Earlier: STATED ONLY | [Nokhanji2023Dynamic] Thm 7 (p. 45). Another algorithm than the paper's DLR; Lemma 9 is not formalised; the retired robots leave the line for good |
| `line-many-no-direction` | `obligation_optimal_time_line_many_no_direction` | PROVED (`RowsLineManyNoDirection.obligation_optimal_time_line_many_no_direction_at_model`) — hub tasks 824 and 6089, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding of 22 Dec 2026). Earlier: STATED ONLY | [Nokhanji2023Dynamic] Thm 1 (p. 22), an impossibility. The hard instance is the p. 22 one with three tiles and two robots; the family of every odd number of tiles is not formalised |
| `tree` | `obligation_Wang2026Tree_tree_0` | PROVED (`RowsTree.obligation_Wang2026Tree_tree_0_at_model`) — hub task 6149, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding of 22 Dec 2026). Earlier: STATED ONLY | [Wang2026Tree] Thm 2 (p. 7). Another algorithm than the paper's DTM |

The lower bound of [Nokhanji2023Dynamic] Theorem 2 (p. 23) is a property of trajectories, not a bound
on a measure of the model: NOT STATED. The open questions of the family are text only.
