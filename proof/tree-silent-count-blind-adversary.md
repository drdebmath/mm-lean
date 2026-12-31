# W8 port: the count-blind Ω(k) lower bound for silent tree exploration

Date: 10 November 2026. Scope: implementation sub-agent for the Lean port of
`proof/silent-tree-lower-design.md` (Fraigniaud, Gąsieniec, Kowalski, Pelc 2006,
Theorem 5.1, restricted to count-blind programs). The rows are **not booked** here.

**Status: all eight items of the design's dependency table (§4.7) are proved.** The
restricted lower bound

```lean
theorem TreeSilentLower.competitiveLower_countBlind :
    CompetitiveLower (model_tree_silent.onPrograms countBlindClass)
      ((measures axes_tree_silent (by decide)).onPrograms countBlindClass)
```

is proved with the constant `C = 20` and an explicit positive offline optimum
`0 < opt ≤ 4k`. Its axioms are `propext`, `Classical.choice` and `Quot.sound`. Every
new file builds with no `sorry`, no `admit`, no new axiom, no `native_decide` and no warnings.

## 1. Items 1–8: status, Lean names, files

All paths are under `MobilityMatters/Survey/CollaborativeExploration/`.

| # | Item (design §4.7) | Status | Lean names | File |
|---:|---|---|---|---|
| 1 | Local noninterference | proved (earlier, committed) | `compute_eq_of_localView`, `round_eq_of_self_eq`, `run_eq_of_self_eq` | `TreeSilentIndistinguishability.lean` |
| 2 | Isolated runs and the canonical execution | proved (earlier, committed) | `soloStep`, `soloRun`, `soloStep_transport`, `soloRun_eq_until`, `canonical`, `canonical_admitted`, `canonical_eq_solo` | `TreeSilentAdversary.lean` |
| 3a | Hard tree, ports, instance | proved (earlier, committed) | `hardGraph`, `parentGraph_isTree`, `hardGraph_compat`, `hardWorld`, `hardWorld_ok`, `hardWorld_parameters` | `TreeSilentAdversary.lean` |
| 3b | Dummy graph and boundary embedding; local tree shape | **proved (new)** | `LocalPorts`, `localRun`, `localRun_asLocalPorts`, `localRun_stays`, `localRun_eq_of_match`, `enter_through`, `hardRev_indep`, `mainBefore_congr`, `parent_main`, `leaf_nbr`, `leaf_entry`, `Below`, `subtree_entry`, `extendWord`, `frontierPorts`, `frontierPorts_closed`, `frontierPorts_match` | `TreeSilentHardTree.lean` (new) |
| 4 | Finite ranks | **proved** (draft repaired) | `dummyPos`, `frontier`, `dummyFirst`, `dummyFirst_spec`, `dummyFirst_le_of_visit`, `probeRanks`, `probeRanks_lt`, `probeRanks_predecessors` | `TreeSilentRanks.lean` |
| 5 | Pure finite counting | **proved** (draft repaired) | `lateCount`, `potential_step`, `potential_iterate`, `exponent_gap`, `many_late` (also `balanced_sum`, `earlyCount`, `potential_prefix`, `early_late_sum`, `lateCount_le`) | `TreeSilentPotential.lean` |
| 6 | Trace accounting | **proved (new)** | `FirstAt`, `hardPos`, `dummyPos_eq_hardPos`, `gap_card`, `probe_delay_strong`, `probe_delay`, `mainNode`, `no_lastMain_before_deadline`, `soloRun_coded`, `misses_before` | `TreeSilentDelay.lean` (new) |
| 7 | Offline certificate | **proved (new)** | `childOf`, `planPos`, `hardPlan`, `hard_offlineBound`, `hardWorld_tree`, `hard_opt` | `TreeSilentLower.lean` (new) |
| 8 | Time bridge and the restricted lower bound | **proved (new)**; rows not booked | `time_lower_of_misses`, `hard_instance`, `competitiveLower_countBlind` | `TreeSilentLower.lean` (new) |

The statements of `probeRanks_predecessors`, `potential_step`, `potential_iterate`,
`exponent_gap`, `many_late`, `lateCount`, `probe_delay`, `time_lower_of_misses` and
`hard_instance` are the design's statements verbatim. The only change is the extra
argument `hs : 1 ≤ s` that the committed `hardGraph`/`hardWorld` already take (see §2,
item 1). `hard_offlineBound` and `hard_opt` are verbatim up to that argument's position.

Module dependencies: `TreeSilentAdversary → TreeSilentHardTree → TreeSilentRanks`;
`TreeSilentAdversary → TreeSilentPotential`; `{Ranks, Potential} → TreeSilentDelay`;
`{Delay, TreeSilentCompetitive} → TreeSilentLower`. `TreeSilentPotential` now imports only
`TreeSilentAdversary`, for the abbreviations `k, m, b, q, Choice, Word`; it uses no engine
lemma.

## 2. Deviations from the design, and why

1. **The extra `1 ≤ s` argument.** The committed `hardGraph`, `hardWorld`, `lastMain` and
   `hardWorld_ok` take `hs : 1 ≤ s`. So `hardPos u s σ hs i t`, `lastMain s σ hs`, and the
   statements of `no_lastMain_before_deadline` and `misses_before` carry an argument
   `hs1 : 1 ≤ s` beside `hs : 8 ≤ s`. The argument is a proof, so every choice gives the
   same instance. This adds no hypothesis on the program.
2. **The dummy is local port data on `Node s`, not a `PortGraph` on a separate carrier.**
   Design §4.3 suggests `dummyGraph s p` on `Unit ⊕ (Fin (p.length+1) × Choice s)`, embedded
   into `Node s`, and transport by the committed `soloRun_eq_until`. That lemma needs
   agreement at **every** node except `z`, which fails for the unreachable nodes below the
   frontier. Instead:
   * `frontierPorts s p hs : LocalPorts (Node s) (k s + 2)` holds only the degree, neighbour
     and arrival-port functions. The isolated recurrence reads nothing else, so no graph
     axioms are needed. The boundary embedding is the identity.
   * `localRun_eq_of_match` transports runs that agree on a region the dummy run cannot
     leave (`frontierPorts_closed`: `level ≤ j + 1`), except at `z`.
   * `localRun_asLocalPorts` identifies `localRun` on a port graph with `soloRun`.

   Mathematically this is the same prefix lemma (§3.3). The committed `soloRun_eq_until`
   is left unused.
3. **Arrival ports never depend on the continuations** (`hardRev_indep`, for all `σ, σ'`).
   This is stronger than the design's matching requirement, and it simplifies
   `frontierPorts_match`.
4. **The charging lemma is proved in its strong form**, `τ + 2q + 1 ≤ τ'`
   (`probe_delay_strong`), as in §3.5. The design's `k s ≤ τ' - τ` follows. The excursion
   count is `gap_card`, an injection `x ↦ (x - τ - 1)/2` into `range ((τ' - τ - 1)/2)`,
   rather than a sort of the excursions. Its hypotheses are the three facts the tree gives:
   * a side leaf is entered only from its parent (`leaf_entry` with `enter_through`), so
     every leaf visit is after `τ`;
   * one round from a leaf reaches only the leaf or its parent (`leaf_nbr`), so the distinct
     leaves and the continued child are pairwise at least two rounds apart.
5. **Main-branch first arrivals** use `mainNode s σ j` for `j : ℕ`; values for `j > m` are
   never used. They also use `τ₀ = 0`, from the start at the root, and the cut lemma
   `subtree_entry`: the subtree of `v_{j+1}` is entered only from `v_j`. No default
   first-arrival time is assumed. Existence is derived downward from the hypothetical
   arrival at `v_m`.
6. **The offline plan differs from §3.6 but stays within its bound.** Agent `i` walks down
   to `v_i` in rounds `0..m`. Then, at round `m + 1 + 2c`, it is at the `c`-th child of
   `v_i`, and it is back at `v_i` in between. For `i < m` it visits all `b = k + 1`
   children, including the continued one; for `i = m` it visits the `k` bottom leaves.
   There is no final return, which `OfflineBound` does not require. Coverage holds by round
   `m + 2b - 1 = 3k + 1 ≤ 4k`. Positivity of `opt` comes from
   `TreeSilentCompetitive.offline_opt` (`n ≤ 1 + k·opt` with `n = k² + k ≥ 2`).
7. **`time_lower_of_misses` is proved by unfolding definitions.** For
   `collaborative-exploration`, `assembleUniform`'s `time`/`timeBounded` reduce to
   `instanceTime`/`TimeBound` of `u.runAlgorithm w.team`. Then `instanceTime_spec` applies
   to the canonical execution: its timing, initial configuration and `ExecOk` come from
   `canonical_admitted`, and its delay is 0. `uniform_run_transfer` is not needed. The
   bound is used only under `timeBounded`.
8. **Not written (left to the coordinator, as instructed):** `row8_countBlind`,
   `row8_nonvacuous` and `row9_countBlind`. Each closes in one line; see §4.

No statement of the design was found false. No hypothesis standing for a conclusion was
added. The count-blind restriction is used only through `canonical_eq_solo` (item 2) in
`misses_before`. `hard_instance` uses no solver hypothesis; the solver hypothesis of
`CompetitiveLower` is introduced and left unused, as the design intends.

**The drafts.** `TreeSilentRanks.lean` failed at `localRun_stays` (a `split` under `let`
bindings) and `frontierPorts_closed` (`simp` normalising `port.val ≠ 0`). Its
`LocalPorts`/`localRun`/`frontierPorts` part moved to `TreeSilentHardTree.lean`, and the
lemmas were reproved there. The rank part compiled unchanged. `TreeSilentPotential.lean`
failed only because it imported the broken Ranks module. Its proofs compiled unchanged
once the import was switched to `TreeSilentAdversary`; the only other edits were lint
fixes.

## 3. Builds

Targeted builds only, as instructed. A bare `lake build` from another session was running
when this work started; the port waited for it to finish rebuilding the upstream modules,
and never ran a bare build. Iteration used `lake env lean <file>`.

```sh
LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.CollaborativeExploration.TreeSilentHardTree   # exit 0
LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.CollaborativeExploration.TreeSilentRanks      # exit 0
LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.CollaborativeExploration.TreeSilentPotential  # exit 0
LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.CollaborativeExploration.TreeSilentDelay      # exit 0
LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.CollaborativeExploration.TreeSilentLower      # exit 0
# all five in one invocation: exit 0, "Build completed successfully (9073 jobs)."
```

* `lake env lean` on each of the five files reports **0 warnings**.
* `grep` finds no `sorry`, `admit`, `native_decide` or `axiom` in them.
* The only warnings in the build logs come from the committed `TreeSilentAdversary.lean`
  (`dif_pos` deprecation, `<;>` linter); that file was not edited.

Sizes: `TreeSilentHardTree` 465 lines, `TreeSilentRanks` ≈170, `TreeSilentPotential` 261,
`TreeSilentDelay` 405, `TreeSilentLower` 266. That is ≈1,570 new or repaired lines,
within the design's estimate.

## 4. Axiom audit

`#print axioms` was run from a scratch file (in the session scratchpad, not in the
repository) importing `TreeSilentLower`. It covered 28 theorems:

* `localRun_eq_of_match`, `enter_through`, `hardRev_indep`, `leaf_nbr`, `leaf_entry`,
  `subtree_entry`, `frontierPorts_closed` and `frontierPorts_match`;
* `dummyFirst_spec`, `dummyFirst_le_of_visit`, `probeRanks_lt` and
  `probeRanks_predecessors`;
* `potential_step`, `potential_iterate`, `exponent_gap` and `many_late`;
* `dummyPos_eq_hardPos`, `gap_card`, `probe_delay_strong`, `probe_delay`,
  `no_lastMain_before_deadline`, `soloRun_coded` and `misses_before`;
* `hard_offlineBound`, `hard_opt`, `time_lower_of_misses`, `hard_instance` and
  `competitiveLower_countBlind`.

Every one depends on a subset of `[propext, Classical.choice, Quot.sound]` (one, on
`[propext, Quot.sound]`). There is no `sorryAx` and no other axiom.

The same scratch file checked, **without adding them to the repository**:

```lean
theorem row8_check : TreeSilentPrecondition.row8_statement := by
  unfold TreeSilentPrecondition.row8_statement
  exact TreeSilentLower.competitiveLower_countBlind
theorem row9_check : TreeSilentPrecondition.row9_statement := by
  unfold TreeSilentPrecondition.row9_statement
  exact ⟨TreeSilentCompetitive.obligation_Fraigniaud2006Collective_tree_silent_0_cn,
    TreeSilentLower.competitiveLower_countBlind⟩
```

Both elaborate, and both have the axioms `[propext, Classical.choice, Quot.sound]`. Row 9
is the exact conjunction: the unrestricted upper half (row 7, `C = 2`) and the restricted
lower half. Neither side was changed.

## 5. Caveats

* The theorem is the **restricted** row: count-blind programs (`countBlindClass`). Nothing
  is claimed for programs that read co-location counts; `countReader` shows that the model
  admits such programs.
* The witnesses use the sparse family `k = 4s + 1`, `s ≥ 8`. This suffices for the
  `∀ N, ∃ w` shape of `CompetitiveLower`.
* The lower bound concerns first coverage (`TeamExploresBy`), the assembled goal. The
  offline optimum is the model's `offlineTime`, which is positive and at most `4k` (in fact
  at most `3k + 1`).
* The new files are not yet referee-reviewed.

## 6. Exact next step

1. **Coordinator:** add the five modules (`TreeSilentHardTree`, `TreeSilentRanks`,
   `TreeSilentPotential`, `TreeSilentDelay`, `TreeSilentLower`) to the library's import
   aggregation. This sub-agent did not touch `MobilityMatters.lean`.
2. **Coordinator:** book the rows from `TreeSilentLower.competitiveLower_countBlind`, using
   the two one-liners of §4:
   * `row8_countBlind`;
   * `row8_nonvacuous := ⟨countBlindClass_met, row8_countBlind⟩`;
   * `row9_countBlind := ⟨obligation_Fraigniaud2006Collective_tree_silent_0_cn,
     competitiveLower_countBlind⟩`.

   Then update the trackers and the site.
3. **Referee:** review `frontierPorts_match` (the boundary embedding), `probe_delay_strong`
   (the excursion count) and `hardPlan` (the offline plan) against design §3.3–§3.6.
4. Optional clean-up, not needed for correctness: the committed `soloRun_eq_until` is now
   unused.
